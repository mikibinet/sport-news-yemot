import hashlib
import hmac
import json
import logging
import os
import subprocess
import sys
import threading
import time
from datetime import datetime, timezone
from pathlib import Path
from flask import Flask, request, jsonify
from waitress import serve

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-7s | %(message)s",
    datefmt="%H:%M:%S",
    stream=sys.stdout,
    force=True,
)
logger = logging.getLogger("sport-news-keepalive")
app = Flask(__name__)
STATE_DIR = os.environ.get("STATE_DIR", ".")
os.makedirs(STATE_DIR, exist_ok=True)
MANUAL_SYNC_FILE = os.path.join(STATE_DIR, "manual_uploaded.json")
STATE_FILE = os.path.join(STATE_DIR, "state.json")
MANUAL_SYNC_TOKEN = os.environ.get("MANUAL_SYNC_TOKEN", "")
manual_file_lock = threading.Lock()
worker_lock = threading.Lock()
worker_process = None
worker_info = {
    "running": False,
    "pid": None,
    "started_at": None,
    "last_exit_code": None,
    "restart_count": 0,
    "last_error": None,
}


def read_manual_records():
    try:
        with open(MANUAL_SYNC_FILE, "r", encoding="utf-8") as handle:
            data = json.load(handle)
        if isinstance(data, dict) and isinstance(data.get("articles"), list):
            return data
    except FileNotFoundError:
        pass
    except Exception as exc:
        logger.exception("Could not read manual upload registry: %s", exc)
    return {"articles": []}


def write_manual_records(data):
    path = Path(MANUAL_SYNC_FILE)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp_path = Path(str(path) + ".tmp")
    with open(temp_path, "w", encoding="utf-8") as handle:
        json.dump(data, handle, ensure_ascii=False, indent=2)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temp_path, path)


def _normal_title(value):
    import re
    import unicodedata
    value = unicodedata.normalize("NFKC", str(value or "")).casefold()
    value = " ".join(ch if ch.isalnum() else " " for ch in value)
    return " ".join(value.split())


def _canonical_url(value):
    from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode
    raw = str(value or "").strip()
    if not raw:
        return ""
    try:
        parts = urlsplit(raw)
        host = (parts.hostname or "").lower()
        if host.startswith("www."):
            host = host[4:]
        path = parts.path.rstrip("/") or "/"
        query = [(k, v) for k, v in parse_qsl(parts.query, keep_blank_values=True)
                 if k.lower() not in {"fbclid", "gclid", "ref", "source"} and not k.lower().startswith("utm_")]
        query.sort()
        return urlunsplit((parts.scheme.lower(), host, path, urlencode(query, doseq=True), ""))
    except Exception:
        return raw.split("#", 1)[0].rstrip("/")


def _record_key(title, url):
    # Separate title and URL fingerprints allow matching when one source changes its tracking URL.
    return {
        "title_key": hashlib.sha256(_normal_title(title).encode("utf-8")).hexdigest() if _normal_title(title) else "",
        "url_key": hashlib.sha256(_canonical_url(url).encode("utf-8")).hexdigest() if _canonical_url(url) else "",
    }


@app.route("/")
def home():
    return "OK", 200


@app.route("/health")
@app.route("/healthz")
def health():
    with worker_lock:
        process = worker_process
        info = dict(worker_info)
        if process is not None:
            info["running"] = process.poll() is None
    state = {}
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as handle:
            saved = json.load(handle)
        if isinstance(saved, dict):
            state = {
                "waiting": len(saved.get("queue", [])) if isinstance(saved.get("queue"), list) else 0,
                "retry_pending": len(saved.get("retry_queue", [])) if isinstance(saved.get("retry_queue"), list) else 0,
                "bootstrapped": len(saved.get("bootstrapped_feeds", [])) if isinstance(saved.get("bootstrapped_feeds"), list) else 0,
            }
    except FileNotFoundError:
        state = {"state_file": "not_created_yet"}
    except Exception as exc:
        state = {"state_read_error": str(exc)[:200]}
    payload = {"service": "sport-news-yemot", "worker": info, "queue": state}
    return jsonify(payload), (200 if info.get("running") else 503)


@app.route("/register-manual-upload", methods=["POST"])
def register_manual_upload():
    """רישום כתבה שהועלתה ידנית. נבדקת מול כל חמשת המקורות."""
    if not MANUAL_SYNC_TOKEN:
        return jsonify({"error": "Manual sync is disabled. Set MANUAL_SYNC_TOKEN in Render."}), 503
    supplied = request.headers.get("X-Manual-Sync-Token", "")
    if not hmac.compare_digest(supplied, MANUAL_SYNC_TOKEN):
        return jsonify({"error": "Unauthorized"}), 401
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Send JSON with title and/or url."}), 400
    title = str(payload.get("title", "")).strip()[:500]
    url = str(payload.get("url", "")).strip()[:2000]
    feed = str(payload.get("feed", "")).strip()[:100] or None
    if not title and not url:
        return jsonify({"error": "At least one of title or url is required."}), 400

    keys = _record_key(title, url)
    record = {
        "title": title,
        "url": url,
        "feed": feed,
        "registered_at": datetime.now(timezone.utc).isoformat(),
    }
    with manual_file_lock:
        data = read_manual_records()
        articles = data.setdefault("articles", [])
        is_duplicate = False
        for old in articles:
            if not isinstance(old, dict):
                continue
            old_keys = _record_key(old.get("title", ""), old.get("url", ""))
            if ((keys["title_key"] and keys["title_key"] == old_keys["title_key"]) or
                (keys["url_key"] and keys["url_key"] == old_keys["url_key"])):
                is_duplicate = True
                break
        if not is_duplicate:
            articles.append(record)
            data["articles"] = articles[-3000:]
            write_manual_records(data)
            logger.info("Manual article registered globally: %s", title[:100] or url[:100])
            status = "registered"
        else:
            status = "already_registered"
    return jsonify({
        "status": status,
        "scope": "all_feeds",
        "message": "The scanner will suppress this article across all configured sources on its next scan.",
    }), 200


def run_bot():
    global worker_process
    env = os.environ.copy()
    env["PYTHONUNBUFFERED"] = "1"
    while True:
        try:
            logger.info("Starting main.py worker process (unbuffered logging)...")
            process = subprocess.Popen([sys.executable, "-u", "main.py", "--worker"], env=env)
            with worker_lock:
                worker_process = process
                worker_info.update({
                    "running": True,
                    "pid": process.pid,
                    "started_at": datetime.now(timezone.utc).isoformat(),
                    "last_error": None,
                })
            code = process.wait()
            with worker_lock:
                worker_info["running"] = False
                worker_info["last_exit_code"] = code
                worker_info["restart_count"] += 1
                worker_info["last_error"] = f"main.py exited with code {code}"
                worker_process = None
            logger.error("main.py exited with code %s; restarting in 10 seconds.", code)
        except Exception as exc:
            with worker_lock:
                worker_info["running"] = False
                worker_info["restart_count"] += 1
                worker_info["last_error"] = str(exc)[:300]
                worker_process = None
            logger.exception("Bot supervisor failure; restarting in 10 seconds: %s", exc)
        time.sleep(10)


def run_web_service():
    logger.info("Starting sport-news-yemot health server.")
    threading.Thread(target=run_bot, name="bot-supervisor", daemon=True).start()
    port = int(os.environ.get("PORT", "10000"))
    logger.info("Health server starting on 0.0.0.0:%s (Waitress).", port)
    serve(app, host="0.0.0.0", port=port, threads=4)


if __name__ == "__main__":
    run_web_service()
