from array import array
import argparse
import wave
import os
import re
import json
import asyncio
import hashlib
import logging
import sys
import time
import subprocess
import requests
import feedparser
import trafilatura
import concurrent.futures
import calendar
import copy
import html
import unicodedata
import tempfile
from urllib.parse import urlparse, urlsplit, urlunsplit, urljoin, parse_qsl, urlencode
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from functools import lru_cache
from zoneinfo import ZoneInfo
from bs4 import BeautifulSoup
from gtts import gTTS
from gtts.tts import gTTSError

logging.basicConfig(level=logging.INFO, format='%(asctime)s | %(levelname)-7s | %(message)s', datefmt='%H:%M:%S', stream=sys.stdout)
logger = logging.getLogger(__name__)

YEMOT_PHONE = os.environ.get("YEMOT_PHONE", "").strip()
YEMOT_PASS = os.environ.get("YEMOT_PASS", "").strip()
YEMOT_STATIC_TOKEN = os.environ.get("YEMOT_TOKEN", "").strip()
YEMOT_TOKEN = YEMOT_STATIC_TOKEN or (f"{YEMOT_PHONE}:{YEMOT_PASS}" if YEMOT_PHONE and YEMOT_PASS else "")
_CACHED_YEMOT_TOKEN = YEMOT_STATIC_TOKEN
_LAST_LOGIN_FAIL_AT = 0.0


def _yemot_request_error(exc):
    # Requests' exception strings can include the full URL and its credentials.
    if isinstance(exc, requests.exceptions.RequestException) and exc.response is not None:
        return f"HTTP {exc.response.status_code}"
    return type(exc).__name__


def get_yemot_token(force_refresh=False):
    global _CACHED_YEMOT_TOKEN, _LAST_LOGIN_FAIL_AT
    if YEMOT_STATIC_TOKEN:
        return YEMOT_STATIC_TOKEN
    if not YEMOT_PHONE or not YEMOT_PASS:
        return ""
    if _CACHED_YEMOT_TOKEN and not force_refresh:
        return _CACHED_YEMOT_TOKEN
    # הגנה מפני נעילת חשבון: אם נכשלה התחברות, ממתינים לפחות 5 דקות לפני ניסיון נוסף
    if time.time() - _LAST_LOGIN_FAIL_AT < 300:
        raise RuntimeError("Yemot login cooldown active (waiting 5m after failed login to prevent account lock)")
    try:
        r = requests.get(
            "https://www.call2all.co.il/ym/api/Login",
            params={"username": YEMOT_PHONE, "password": YEMOT_PASS},
            timeout=(8, 20),
        )
        r.raise_for_status()
        data = r.json()
        if data.get("responseStatus") == "OK" and data.get("token"):
            _CACHED_YEMOT_TOKEN = data["token"]
            logger.info("Yemot Login API succeeded; session token cached.")
            return _CACHED_YEMOT_TOKEN
    except requests.exceptions.RequestException as exc:
        _LAST_LOGIN_FAIL_AT = time.time()
        raise RuntimeError(f"Yemot Login API failed: {_yemot_request_error(exc)}") from None
    _LAST_LOGIN_FAIL_AT = time.time()
    raise RuntimeError("Yemot Login API did not return a session token")

# אפשר להגדיר ב-Render STATE_DIR=/var/data כאשר מחובר Persistent Disk.
# ללא משתנה כזה הקבצים נשמרים בתיקיית הפרויקט, כפי שהיה עד עכשיו.
STATE_DIR = os.environ.get("STATE_DIR", ".")
os.makedirs(STATE_DIR, exist_ok=True)
STATE_FILE = os.path.join(STATE_DIR, "state.json")
MANUAL_SYNC_FILE = os.path.join(STATE_DIR, "manual_uploaded.json")
YEMOT_UPLOADS_FILE = os.path.join(STATE_DIR, "yemot_uploads.json")
FEEDS_FILE = "feeds.json"
AUDIO_FILE = "message.wav"
DRY_RUN = os.environ.get("DRY_RUN", "0") == "1"

YEMOT_API_URL = "https://www.call2all.co.il/ym/api/UploadFile"
YEMOT_LIST_URL = "https://www.call2all.co.il/ym/api/GetIVR2Dir"
YEMOT_FILE_ACTION_URL = "https://www.call2all.co.il/ym/api/FileAction"

MAX_QUEUE_SIZE = 12
QUEUE_KEEP_AFTER_TRIM = 2
SCAN_INTERVAL_SECONDS = 30
RETRY_INITIAL_SECONDS = 30
RETRY_MAX_SECONDS = 600
RETRY_FAIRNESS_AFTER = 3  # אחרי 3 כתבות רגילות, נותנים הזדמנות לכתבה שנכשלה
MAX_SEEN_PER_FEED = 500
MAX_ARTICLE_KEYS_PER_FEED = MAX_SEEN_PER_FEED * 2
MAX_FILES_PER_FOLDER = 800
FEED_TIMEOUT = (6, 12)
FEED_ERROR_LOG_INTERVAL = 600

SPEECH_SPEED = 1.3529  # preserve original demo cadence, applied only once
TTS_REQUEST_GAP_SECONDS = 0.6
TTS_INITIAL_PAUSE_SECONDS = 300
TTS_MAX_BACKOFF_SECONDS = 1800
TTS_CLAUSE_SPLIT_CHARS = 200
_last_tts_request_at = 0.0
LINE_PAUSE_SECONDS = 0.35

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
    'Accept-Language': 'he-IL,he;q=0.9,en-US;q=0.8,en;q=0.7',
    'Accept': 'application/rss+xml, application/atom+xml, application/xml, text/xml, */*'
}

ISRAEL_SPORT_HOSTS = {"isport.co.il", "www.isport.co.il"}


def publisher_headers(url, accept):
    # Israel Sport rejects the shared browser headers. Use Requests' user agent
    # and ask for the content type expected by each endpoint.
    if urlsplit(url).hostname in ISRAEL_SPORT_HOSTS:
        return {"Accept": accept}
    return HEADERS


def load_json(path, default):
    if not os.path.exists(path):
        return default
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception as e:
        logger.warning(f"Could not read {path}; starting with defaults: {e}")
        return default


def save_json(path, data):
    """שמירה אטומית; מונעת השארת state.json חלקי במקרה של עצירה באמצע כתיבה."""
    directory = os.path.dirname(os.path.abspath(path))
    os.makedirs(directory, exist_ok=True)
    temp_path = f"{path}.tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temp_path, path)

SPONSORED = re.compile(
    r"(?<!\w)(?:תוכן\s+(?:ממומן|שיווקי|פרסומי)|כתבה\s+(?:ממומנת|שיווקית|פרסומית)|"
    r"(?:בשיתוף|בחסות|במימון)(?=\s)|ממומ(?:ן|נת|נים|נות)|פרסומת|פרסומי(?:ת)?|שיווקי(?:ת)?|מודעה|"
    r"sponsored|advertorial|paid[- _]?(?:content|partnership)|branded[- _]?content|commercial)(?!\w)",
    re.IGNORECASE,
)
LIVE = re.compile(
    r"(?<!\w)(?:מבזק(?:ים|י)?|עדכונ(?:ים|י)\s+(?:חיים|שוטפים|בזמן אמת)|עדכון\s+שוטף|כתבה\s+מתעדכנת|"
    r"(?:סיקור|דיווח|שידור)\s+חי|דקה\s+אחר\s+דקה|כל\s+העדכונים|דיווחים?\s+מתעדכנ(?:ים|ת)|live[-_ ]?blog(?:posting)?|"
    r"live[-_ ]?updates?|breaking[-_ ]?news|ticker|updates[-_ ]?feed)(?!\w)",
    re.IGNORECASE,
)
SERIAL_PATH = re.compile(r"(?:^|[/_-])(?:live(?:blog|id)?|mivzak(?:im)?|breaking|ticker|day-[0-9]{2,})(?:[/_.-]|$)", re.I)
SPONSORED_NODES = (
    '[data-sponsored="true"], [data-content-type="sponsored"], '
    '[class*="sponsored-label" i], [class*="sponsorLabel" i], [class*="commercial-label" i], '
    '[class*="sponsoredBadge" i], [class*="marketingLabel" i], [class*="sponsoredDisclosure" i]'
)
STANDALONE_DISCLOSURE = re.compile(r"^(?:תוכן ממומן|כתבה ממומנת|תוכן שיווקי|פרסומת|מודעה)(?:$|\s*[:|–-])")


class FilteredArticle(Exception):
    """Known non-editorial or live item, so the worker should not retry it."""


def _story_filter(title="", summary="", labels=(), link=""):
    if SPONSORED.search(" ".join((title, summary, *labels))):
        return "sponsored or promotional"
    if (LIVE.search(" ".join((title, *labels))) or SERIAL_PATH.search(urlsplit(link).path)
            or any(label.strip().casefold() in {"live", "מתעדכן", "מתעדכנת"} for label in labels)
            or re.search(r"(?:^|[|–:])\s*(?:מתעדכן|מתעדכנת|מתעדכנים)(?!\w)", title)):
        return "brief or live updates"
    return ""


def _entry_filter(entry):
    return _story_filter(entry.get("title", ""), entry.get("summary", ""),
                         entry.get("labels") or (), entry.get("link", ""))


def _article_filter(soup, url):
    meta = [node for node in soup.select("meta[content]")]
    labels = []
    for node in meta:
        key = node.get("property") or node.get("name") or node.get("itemprop")
        if key in {"article:section", "article:tag", "category", "dmp-category", "og:type",
                   "og:title", "og:description", "description", "article:type"}:
            labels.append(node["content"])
    for script in soup.select('script[type="application/ld+json"]'):
        try:
            data = json.loads(script.get_text())
        except (TypeError, ValueError):
            continue
        graph = data if isinstance(data, list) else [data]
        if isinstance(data, dict) and isinstance(data.get("@graph"), list):
            graph = [data, *data["@graph"]]
        for item in graph:
            if not isinstance(item, dict):
                continue
            schema_types = item.get("@type", "")
            types = schema_types if isinstance(schema_types, list) else [schema_types]
            if any(LIVE.search(str(schema_type)) for schema_type in types):
                return "brief or live updates"
            if any(isinstance(schema_type, str) and schema_type.endswith("Article") for schema_type in types):
                labels.extend(str(item[key]) for key in ("articleSection", "headline", "description")
                              if item.get(key))
                if item.get("sponsor"):
                    return "sponsored or promotional"
    reason = _story_filter(labels=labels, link=url)
    if reason:
        return reason
    article = soup.select_one("[itemprop='articleBody'], article, main") or soup
    if article.select_one(SPONSORED_NODES):
        return "sponsored or promotional"
    paragraphs = [_clean_html_text(node.get_text(" ", strip=True)) for node in article.select("p")[:20]]
    if any(STANDALONE_DISCLOSURE.search(text) for text in paragraphs[:8]):
        return "sponsored or promotional"
    labels_at_top = article.select("header span, header p, h1 + p, h1 + div, [class*='byline' i]")[:16]
    if any(len(text) <= 115 and SPONSORED.search(text)
           for text in (node.get_text(" ", strip=True) for node in labels_at_top)):
        return "sponsored or promotional"
    if sum(bool(re.match(r"^\d{1,2}:\d{2}\s*(?:[-–—|]|$)", text)) for text in paragraphs) >= 3:
        return "brief or live updates"
    return ""


CORE_ACRONYMS = {
    'רה"מ': "ראש הממשלה", 'רמטכ"ל': "ראש המטה הכללי", 'שב"כ': "שירות הביטחון הכללי",
    'צה"ל': "צבא הגנה לישראל", 'ח"כ': "חבר כנסת", 'ארה"ב': "ארצות הברית",
    'מפכ"ל': "המפקח הכללי", 'קמ"ש': "קילומטר לשעה", 'ש"ח': "שקלים חדשים",
    'מד"א': "מגן דוד אדום", 'מג"ב': "משמר הגבול", 'ת"א': "תל אביב",
    'י-ם': "ירושלים", 'ב"ש': "באר שבע", 'פ"ת': "פתח תקווה", 'ר"ג': "רמת גן",
    'מנכ"ל': "מנהל כללי", 'יו"ר': "יושב ראש", 'עו"ד': "עורך דין",
    'ד"ר': "דוקטור", 'פרופ\'': "פרופסור", 'מע"מ': "מס ערך מוסף",
    'NBA': "אן בי איי", 'MVP': "אם וי פי", 'VAR': "ואר", 'FIFA': "פיפא"
}

HEBREW_LETTERS = "א-ת"
HEBREW_MARKS = "\u05b0-\u05bd\u05bf\u05c1\u05c2\u05c4\u05c5\u05c7"
HEBREW_LETTER_NAMES = dict(zip(
    "אבגדהוזחטיכלמנסעפצקרשת",
    ("אָלֶף", "בֵּית", "גִּימֶל", "דָּלֶת", "הֵא", "וָו", "זַיִן", "חֵית", "טֵית", "יוֹד",
     "כַּף", "לָמֶד", "מֵם", "נוּן", "סָמֶךְ", "עַיִן", "פֵּא", "צָדִי", "קוֹף", "רֵישׁ",
     "שִׁין", "תָּו"),
))
FINAL_HEBREW_LETTERS = str.maketrans("ךםןףץ", "כמנפצ")
ENGLISH_LETTER_NAMES = dict(zip(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
    ("אֵיי", "בי", "סי", "די", "אִי", "אֶף", "ג׳י", "אייץ׳", "אַיי", "ג׳יי", "קיי", "אֶל",
     "אֶם", "אֶן", "או", "פי", "קיו", "אר", "אס", "טי", "יו", "וי", "דאבל יו", "אקס", "וואי", "זד"),
))
HORIZONTAL_SPACE = r"[^\S\r\n]"
SPEECH_PUNCTUATION = str.maketrans({
    "׳": "'", "’": "'", "‘": "'", "ʼ": "'", "`": "'", "＇": "'",
    "״": '"', "“": '"', "”": '"', "„": '"', "＂": '"',
    "\u200e": None, "\u200f": None, "\u061c": None, "\u202a": None,
    "\u202b": None, "\u202c": None, "\u202d": None, "\u202e": None,
    "\u2066": None, "\u2067": None, "\u2068": None, "\u2069": None,
})

HEBREW_MONTHS = (
    "ינואר", "פברואר", "מרץ", "אפריל", "מאי", "יוני", "יולי", "אוגוסט",
    "ספטמבר", "אוקטובר", "נובמבר", "דצמבר",
)
HEBREW_MONTH_NUMBERS = {month: index for index, month in enumerate(HEBREW_MONTHS, 1)}
HEBREW_MONTH_NUMBERS["מרס"] = 3
ENGLISH_MONTH_NUMBERS = {
    name: number
    for number, month in enumerate(
        ("January", "February", "March", "April", "May", "June", "July",
         "August", "September", "October", "November", "December"),
        1,
    )
    for name in (month.lower(), month[:3].lower())
}
ENGLISH_MONTH_NUMBERS["sept"] = 9
MALE_NUMBERS = ("", "אחד", "שניים", "שלושה", "ארבעה", "חמישה", "שישה", "שבעה", "שמונה", "תשעה", "עשרה")
FEMALE_NUMBERS = ("", "אחת", "שתיים", "שלוש", "ארבע", "חמש", "שש", "שבע", "שמונה", "תשע", "עשר")
TENS = ("", "", "עשרים", "שלושים", "ארבעים", "חמישים", "שישים", "שבעים", "שמונים", "תשעים")

_DAY = r"[0-9]{1,2}"
_YEAR = r"[0-9]{4}"
_SPACE = HORIZONTAL_SPACE + "*"
_GAP = HORIZONTAL_SPACE + "+"
_DATE_PREFIX = rf"(?<!\w)(?<![0-9][./-])(?:(?P<prefix>ו?[בלמכש]|[וה]){_SPACE}(?:[-־]{_SPACE})?)?"
_DATE_END = rf"(?!\w|[./-]{_SPACE}[0-9])"
_DATE_CUE = re.compile(r"(?:^|\W)(?:בתאריך|לתאריך|מתאריך|התאריך|תאריך|ביום|מיום|עד יום)[ \t]*:?[ \t]*$")
_EVENT_CUE = re.compile(r"(?:^|\W)(?:ייערך|תיערך|יתקיים|תתקיים|ייערכו|יתקיימו|נקבע|נקבעה|נקבעו)[ \t]+$")
_NUMERIC_DATE = re.compile(
    rf"{_DATE_PREFIX}(?:"
    rf"(?P<iso_year>{_YEAR})(?P<iso_separator>[-/])(?P<iso_month>{_DAY})(?P=iso_separator)(?P<iso_day>{_DAY})"
    rf"|(?P<day>{_DAY}){_SPACE}(?P<separator>[./-]){_SPACE}(?P<month>{_DAY})"
    rf"(?:{_SPACE}(?P=separator){_SPACE}(?P<year>{_YEAR}|[0-9]{{2}}))?"
    rf"){_DATE_END}(?!{_SPACE}%)"
)
_HEBREW_MONTH_PATTERN = "|".join(HEBREW_MONTH_NUMBERS)
_ENGLISH_MONTH_PATTERN = "|".join(sorted(ENGLISH_MONTH_NUMBERS, key=len, reverse=True))
_NAMED_DATE = re.compile(
    rf"{_DATE_PREFIX}(?:"
    rf"(?P<he_day>{_DAY}){_SPACE}(?:בחודש{_GAP}|[בל][-־]?{_SPACE})?"
    rf"(?P<he_month>{_HEBREW_MONTH_PATTERN})(?:{_GAP}(?:בשנת{_GAP})?(?P<he_year>{_YEAR}))?"
    rf"|(?P<en_day>{_DAY})(?:st|nd|rd|th)?{_GAP}"
    rf"(?P<en_month>{_ENGLISH_MONTH_PATTERN})(?:(?:\.,?|,)?{_GAP}(?P<en_year>{_YEAR}))?"
    rf"|(?P<us_month>{_ENGLISH_MONTH_PATTERN})\.?{_GAP}"
    rf"(?P<us_day>{_DAY})(?:st|nd|rd|th)?(?:(?:,{_SPACE}|{_GAP})(?P<us_year>{_YEAR}))?"
    rf"){_DATE_END}",
    re.IGNORECASE,
)

_ACRONYM = re.compile(
    rf"(?<!\w)(?:(?P<prefix>[ובכלמשה]{{1,3}})[-־])?(?P<token>"
    rf'[{HEBREW_LETTERS}]+["][{HEBREW_LETTERS}]+'
    rf"|[{HEBREW_LETTERS}]+'|י[-־]ם|[A-Z]{{2,5}})(?!\w)"
)
_TWO_HEBREW_INITIALS = re.compile(rf'([{HEBREW_LETTERS}])"([{HEBREW_LETTERS}])')
_PERCENT_NUMBER = r"[0-9]+(?:,[0-9]{3}(?![0-9]))*(?:[.,][0-9]+)?"
_PERCENT = re.compile(rf"(?P<before>{_PERCENT_NUMBER}){_SPACE}%|%(?P<after>{_PERCENT_NUMBER})?")
_STANDALONE_PREFIX = re.compile(
    rf"(?<![\w'{HEBREW_MARKS}])"
    rf"(?:[ובכלמשה][{HEBREW_MARKS}]*(?:{_GAP}[-־]?{_SPACE}|[-־]{_SPACE}))+"
    rf"(?=[{HEBREW_LETTERS}])"
)


def expand_acronyms(text):
    def replace_token(match):
        token = match["token"].replace("־", "-")
        spoken = CORE_ACRONYMS.get(token)
        if spoken is not None:
            return (match["prefix"] or "") + spoken

        # Hebrew acronyms can already contain attached prefix letters, such as בצה"ל.
        if match["prefix"] is None:
            for index in range(1, min(3, len(token) - 1) + 1):
                prefix = token[:index]
                if prefix[-1] not in "ובכלמשה":
                    break
                spoken = CORE_ACRONYMS.get(token[index:])
                if spoken is not None:
                    return prefix + spoken

        prefix = match["prefix"] or ""
        initials = _TWO_HEBREW_INITIALS.fullmatch(token)
        if initials:
            letters = "".join(initials.groups()).translate(FINAL_HEBREW_LETTERS)
            spoken = " ".join(HEBREW_LETTER_NAMES[letter] for letter in letters)
            return prefix + spoken
        if len(token) == 2 and all(letter in ENGLISH_LETTER_NAMES for letter in token):
            spoken = " ".join(ENGLISH_LETTER_NAMES[letter] for letter in token)
            return prefix + spoken
        return match[0]

    return _ACRONYM.sub(replace_token, text)


def _spoken_number_below_hundred(number, masculine):
    units = MALE_NUMBERS if masculine else FEMALE_NUMBERS
    if number <= 10:
        return units[number]
    if number < 20:
        unit = "שְׁנֵים" if masculine and number == 12 else units[number - 10]
        return f"{unit} {'עשר' if masculine else 'עשרה'}"
    tens, unit = divmod(number, 10)
    return TENS[tens] + (f" ו{units[unit]}" if unit else "")


def _replace_percent(match):
    number = match["before"] or match["after"]
    separator = " " if re.match(r"\w", match.string[match.end():match.end() + 1]) else ""
    if not number:
        return " אחוז" + separator
    unit = "אחוז"
    if len(number) <= 2 and number.isdigit():
        if len(number) == 2:
            unit = "אחוזים"
        value = int(number)
        if value == 0:
            number = "אפס"
        elif value == 2 and unit == "אחוז":
            number = "שני"
        else:
            number = _spoken_number_below_hundred(value, masculine=True)
    if match["after"]:
        number = " " + number
    return f"{number} {unit}{separator}"


def _spoken_year(year):
    thousands, remainder = divmod(year, 1000)
    hundreds, tail = divmod(remainder, 100)
    thousands_words = ("", "אלף", "אלפיים", "שלושת אלפים", "ארבעת אלפים",
                       "חמשת אלפים", "ששת אלפים", "שבעת אלפים", "שמונת אלפים", "תשעת אלפים")
    hundreds_words = ("", "מאה", "מאתיים", "שלוש מאות", "ארבע מאות",
                      "חמש מאות", "שש מאות", "שבע מאות", "שמונה מאות", "תשע מאות")
    parts = [thousands_words[thousands]]
    if hundreds:
        parts.append(hundreds_words[hundreds])
    if tail:
        connector = "ו" if tail <= 10 and (thousands or hundreds) else ""
        parts.append(connector + _spoken_number_below_hundred(tail, masculine=False))
    return " ".join(part for part in parts if part)


def _spoken_date(day, month, year, prefix):
    try:
        datetime(year if year is not None else 2000, month, day)
    except ValueError:
        return None

    # Examples: ב-10/12 -> בעשרה בדצמבר, ו-10/12 -> ועשרה בדצמבר.
    prefix = {"ש": "שב", "וש": "ושב"}.get(prefix, prefix) or ""
    spoken = f"{prefix}{_spoken_number_below_hundred(day, masculine=True)} ב{HEBREW_MONTHS[month - 1]}"
    return f"{spoken} {_spoken_year(year)}" if year is not None else spoken


def _replace_numeric_date(match):
    before = match.string[max(0, match.start() - 40):match.start()]
    has_date_cue = _DATE_CUE.search(before) is not None
    follows_event = match["prefix"] in ("ב", "וב") and _EVENT_CUE.search(before) is not None
    if match["iso_year"]:
        day, month, year = (int(match[key]) for key in ("iso_day", "iso_month", "iso_year"))
    else:
        day, month = int(match["day"]), int(match["month"])
        year_text = match["year"]
        if year_text is None and match["separator"] != "/" and not (has_date_cue or follows_event):
            return match[0]
        year = int(year_text) if year_text is not None else None
        if year_text is not None and len(year_text) == 2:
            year += 2000 if year <= 69 else 1900

    return _spoken_date(day, month, year, match["prefix"]) or match[0]


def _replace_named_date(match):
    if match["he_day"]:
        day = int(match["he_day"])
        month = HEBREW_MONTH_NUMBERS[match["he_month"].lower()]
        year_text = match["he_year"]
    elif match["en_day"]:
        day = int(match["en_day"])
        month = ENGLISH_MONTH_NUMBERS[match["en_month"].lower()]
        year_text = match["en_year"]
    else:
        day = int(match["us_day"])
        month = ENGLISH_MONTH_NUMBERS[match["us_month"].lower()]
        year_text = match["us_year"]

    year = int(year_text) if year_text is not None else None
    return _spoken_date(day, month, year, match["prefix"]) or match[0]


def clean_for_tts(text):
    if not text:
        return ""
    text = unicodedata.normalize("NFC", html.unescape(text)).translate(SPEECH_PUNCTUATION)
    text = re.sub(r"https?://[^\s<>\"']+?(?=[,.!?;:]*[\s<>\"']|[,.!?;:]*$)", "", text, flags=re.IGNORECASE)
    text = _NUMERIC_DATE.sub(_replace_numeric_date, text)
    text = _NAMED_DATE.sub(_replace_named_date, text)
    text = expand_acronyms(text)
    text = _PERCENT.sub(_replace_percent, text.replace("％", "%"))
    text = text.replace("#", " סולמית ")
    text = _STANDALONE_PREFIX.sub(lambda match: re.sub(r"[\s־-]+", "", match[0]), text)
    text = re.sub(rf'(?<=[{HEBREW_LETTERS}{HEBREW_MARKS}])"(?=[{HEBREW_LETTERS}])', "", text)
    text = text.replace("'", "")
    text = re.sub(r"(?<![0-9])[/-]|[/-](?![0-9])", " ", text)
    text = re.sub(rf"[^\u05d0-\u05ea{HEBREW_MARKS}׳a-zA-Z0-9\s.,?!:;/\-]", " ", text)
    text = re.sub(r" *[\r\n]+[ \r\n\t]*", "\n", text)
    text = re.sub(HORIZONTAL_SPACE + "+", " ", text)
    return text.strip()


def _clean_html_text(value):
    if not value:
        return ""
    soup = BeautifulSoup(str(value), "html.parser")
    return " ".join(soup.get_text(" ", strip=True).split())


def _article_paragraph_text(node):
    paragraphs = (
        paragraph.get_text(" ", strip=True) for paragraph in node.find_all("p")
        if paragraph.find_parent(["aside", "figure", "footer", "header", "nav"]) is None
    )
    return "\n".join(text for text in paragraphs if text)


def _israel_sport_article(url, source_id):
    source = urlsplit(source_id)
    if source.hostname not in ISRAEL_SPORT_HOSTS:
        return None
    post_id = dict(parse_qsl(source.query)).get("p", "")
    if not re.fullmatch(r"[0-9]{1,12}", post_id):
        return None
    endpoint = f"https://isport.co.il/wp-json/wp/v2/posts/{post_id}?_fields=link,content"
    response = requests.get(endpoint, headers=publisher_headers(endpoint, "application/json, */*"),
                            timeout=FEED_TIMEOUT)
    response.raise_for_status()
    post = response.json()
    if canonical_article_url(post.get("link")) != canonical_article_url(url):
        return None
    content = post["content"]
    if content.get("protected"):
        return None
    soup = BeautifulSoup(content.get("rendered", ""), "html.parser")
    reason = _article_filter(soup, url)
    if reason:
        raise FilteredArticle(reason)
    return _article_paragraph_text(soup) or None


def fetch_full_article(url, source_id=""):
    """מנסה לקרוא את הכתבה ישירות מהאתר. אין Google News ואין שירות תיווך."""
    if not url:
        logger.warning("Article has no link; cannot download full text.")
        return None, "missing_url"

    parts = urlsplit(url)
    host = (parts.hostname or "").lower()
    google_news_host = "news" + ".google.com"
    if host == google_news_host or host.endswith("." + google_news_host):
        logger.warning("Skipped Google News redirect URL; this project does not use Google News.")
        return None, "google_news_link_skipped"

    direct_error = None
    try:
        response = requests.get(url, headers=publisher_headers(url, "text/html, */*"),
                                timeout=(8, 22), allow_redirects=True)
        if response.status_code == 200:
            soup = BeautifulSoup(response.content, "html.parser")
            reason = _article_filter(soup, getattr(response, "url", "") or url)
            if reason:
                raise FilteredArticle(reason)
            article_body = soup.select_one("[itemprop='articleBody']")
            if article_body:
                candidate = _article_paragraph_text(article_body)
                if re.search(r"[א-תa-zA-Z]", candidate):
                    return candidate, "article_html"

            try:
                extracted = trafilatura.extract(
                    response.text,
                    include_comments=False,
                    include_tables=False,
                    include_links=False,
                )
            except Exception as exc:
                logger.info("Article text extractor failed (%s); trying article markup", type(exc).__name__)
                extracted = None
            if extracted and re.search(r"[א-תa-zA-Z]", extracted):
                return extracted.strip(), "article_page"

            for selector in ("article", "main"):
                node = soup.select_one(selector)
                if node:
                    candidate = _article_paragraph_text(node)
                    if selector == "main" and len(candidate) <= 250:
                        continue
                    if re.search(r"[א-תa-zA-Z]", candidate):
                        return candidate, "article_html"

            direct_error = "HTTP 200 but no usable article body"
        else:
            direct_error = f"HTTP {response.status_code}"
    except FilteredArticle:
        raise
    except requests.exceptions.RequestException as exc:
        direct_error = f"request error: {type(exc).__name__}: {str(exc)[:160]}"
    except Exception as exc:
        direct_error = f"extract error: {type(exc).__name__}: {str(exc)[:160]}"

    if host in ISRAEL_SPORT_HOSTS:
        try:
            body = _israel_sport_article(url, source_id)
            if body:
                return body, "wordpress_article"
        except (requests.exceptions.RequestException, ValueError, AttributeError, TypeError, KeyError) as exc:
            logger.info("Israel Sport article API unavailable (%s)", type(exc).__name__)

    logger.warning(f"Could not extract article text ({direct_error}); article will be retried.")
    return None, "unavailable"

def download_article_task(feed_cfg, entry):
    title = (entry.get("title") or "").strip()
    guid = entry.get("id") or entry.get("link") or hashlib.md5(title.encode("utf-8")).hexdigest()
    link = (entry.get("link") or "").strip()
    if not link:
        logger.warning(f"Article has no URL: {title[:100]}")
        return None

    reason = _entry_filter(entry)
    if reason:
        raise FilteredArticle(reason)
    body, body_source = fetch_full_article(link, source_id=guid)
    if not body:
        return None
    if body_source != "article_page":
        logger.info(f"  Article text source: {body_source}")

    return {
        "feed": feed_cfg["name"],
        "feed_display": feed_cfg.get("display_name", feed_cfg["name"]),
        "guid": guid,
        "text": body,
        "yemot_path": feed_cfg["yemot_path"],
        "text_source": body_source,
    }

def split_text_by_punctuation(text):
    chunks = []
    for sentence in re.split(r"\n+|(?<=[.!?:])\s+", text):
        sentence = sentence.strip()
        # gTTS splits long clauses into requests internally without a sentence pause.
        if len(sentence) > TTS_CLAUSE_SPLIT_CHARS:
            clauses = re.split(r"(?<=[,;])\s+", sentence)
        else:
            clauses = [sentence]
        chunks.extend(clause for clause in clauses if re.search(r"[א-תa-zA-Z0-9]", clause))
    return chunks

def soften_phone_audio(output_file):
    with wave.open(output_file, "rb") as source:
        params = source.getparams()
        samples = array("h")
        samples.frombytes(source.readframes(params.nframes))
    if sys.byteorder != "little":
        samples.byteswap()

    block_size = 80
    fade_size = 120
    quiet_start = None
    for offset in range(0, len(samples) + block_size, block_size):
        block = samples[offset:offset + block_size]
        if block and sum(value * value for value in block) < block_size * 45**2:
            if quiet_start is None:
                quiet_start = offset
            continue
        if quiet_start is not None and offset - quiet_start >= 6 * block_size:
            end = min(offset, len(samples))
            for index in range(quiet_start, end):
                gain = 0.0
                if quiet_start and index - quiet_start < fade_size:
                    gain = 1.0 - (index - quiet_start) / (fade_size - 1)
                if end < len(samples) and end - index <= fade_size:
                    gain = 1.0 - (end - index - 1) / (fade_size - 1)
                samples[index] = round(samples[index] * gain)
        quiet_start = None

    fade_in = min(240, len(samples))
    for index in range(fade_in):
        samples[index] = round(samples[index] * index / 239)

    if sys.byteorder != "little":
        samples.byteswap()
    with wave.open(output_file, "wb") as result:
        result.setparams(params)
        result.writeframes(samples.tobytes())

def ensure_silence_file(silence_path, duration=LINE_PAUSE_SECONDS):
    if os.path.exists(silence_path) and os.path.getsize(silence_path) > 0:
        return
    try:
        subprocess.run(
            ["ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=24000:cl=mono", "-t", str(duration), "-q:a", "9", "-acodec", "libmp3lame", silence_path],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=20,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError("FFmpeg timed out while creating silence file") from exc

class TTSRateLimited(RuntimeError):
    def __init__(self, retry_after):
        super().__init__("Google gTTS returned HTTP 429")
        self.retry_after = retry_after


def _tts_retry_after(response):
    value = response.headers.get("Retry-After", "").strip()
    if value.isascii() and value.isdigit() and len(value) <= 12:
        return int(value)
    if value:
        try:
            return max(0, int(parsedate_to_datetime(value).timestamp() - time.time()) + 1)
        except (TypeError, ValueError, OverflowError):
            pass
    return 0


@lru_cache(maxsize=96)
def _fetch_speech_mp3(text):
    global _last_tts_request_at
    tts = gTTS(text=text, lang="iw", timeout=(10, 60))
    stream = iter(tts.stream())
    audio = bytearray()
    while True:
        remaining = _last_tts_request_at + TTS_REQUEST_GAP_SECONDS - time.monotonic()
        if remaining > 0:
            time.sleep(remaining)
        try:
            chunk = next(stream)
        except StopIteration:
            break
        except gTTSError as exc:
            _last_tts_request_at = time.monotonic()
            response = exc.rsp
            if response is not None and response.status_code == 429:
                raise TTSRateLimited(_tts_retry_after(response)) from exc
            raise
        _last_tts_request_at = time.monotonic()
        audio.extend(chunk)
    if not audio:
        raise RuntimeError("Google gTTS returned no audio data")
    return bytes(audio)


def _approved_voice_cleanup(samples, denoised_samples):
    """Local-only restoration matching the accepted Telegram-Voice-Noise-Isolation sample.
    Input/output: mono signed 16-bit PCM at 8 kHz. No network or new speech generation.
    """
    import numpy as np
    from scipy import signal, ndimage
    sr = 8000
    x = np.asarray(samples, dtype=np.float64) / 32768.0
    r = np.asarray(denoised_samples, dtype=np.float64) / 32768.0
    if not len(x):
        raise RuntimeError("Empty audio before voice isolation")
    r = np.pad(r, (0, max(0, len(x) + 80 - len(r))))
    y = r[80:80 + len(x)]  # measured 10 ms FFmpeg anlmdn delay

    def filt(data, kind, hz, order=2):
        return signal.sosfiltfilt(signal.butter(order, hz, btype=kind, fs=sr, output="sos"), data)

    def rms(data, ms):
        return np.sqrt(np.maximum(ndimage.uniform_filter1d(
            data * data, size=max(1, round(sr * ms / 1000)), mode="nearest"), 1e-12))

    # Match the accepted preview's telephone passband and focused speech equalization.
    y = filt(filt(y, "highpass", 95), "lowpass", 3350, 3)
    bass = filt(y, "lowpass", 500)
    mid = filt(y, "lowpass", 2000) - bass
    upper = y - bass - mid
    high_strength = 20 * np.log10(np.maximum(rms(upper, 10), 1e-9)) - 20 * np.log10(np.maximum(rms(mid, 30), .002))
    attenuation = np.clip((high_strength + 15) * .40, 0, 6)
    upper_gain = ndimage.gaussian_filter1d(10 ** (-attenuation / 20), sigma=sr * .012, mode="nearest")
    y = bass * 1.04 + mid * 1.18 + upper * (.74 * upper_gain)
    active = ndimage.maximum_filter1d(rms(y, 65), size=round(sr * .13), mode="nearest")
    level = np.clip((.09 / np.maximum(active, .008)) ** .47, .75, 2.5)
    level = ndimage.gaussian_filter1d(level, sigma=sr * .075, mode="nearest")
    q = ndimage.maximum_filter1d(rms(x, 15), size=round(sr * .13), mode="nearest")
    gate = ndimage.gaussian_filter1d(np.clip((20 * np.log10(np.maximum(q, 1e-10)) + 61) / 15, 0, 1), sigma=sr * .014, mode="nearest")
    y *= level * gate
    n = min(40, len(y) // 2)
    if n:
        y[:n] *= np.linspace(0, 1, n)
        y[-n:] *= np.linspace(1, 0, n)
    energy = np.sqrt(np.mean(y*y))
    if energy < 1e-7:
        raise RuntimeError("No speech energy after voice cleanup")
    y *= min(8.0, 10 ** (-19 / 20) / energy)
    peak = ndimage.maximum_filter1d(abs(y), size=round(sr * .022), mode="nearest")
    limiter = ndimage.minimum_filter1d(np.minimum(1, .69 / np.maximum(peak, .001)), size=round(sr * .025), mode="nearest")
    y *= ndimage.gaussian_filter1d(limiter, sigma=sr * .005, mode="nearest")
    # The preview was quantized once at this intermediate stage.
    y = np.round(np.clip(y, -.99, .99) * 32768).astype(np.int16).astype(np.float64) / 32768

    # Isolate periodic voiced energy; preserve unvoiced consonants and transitions.
    # Pitch detector uses normalized autocorrelation; vectorized per-window for long articles.
    a = filt(x, "bandpass", [85, 1100])
    # Bounded STFT blocks preserve the exact accepted short-demo path and keep large
    # articles from multiplying memory use across the existing worker pool.
    def isolate_block(y, a):
        f, t, Z = signal.stft(y, sr, nperseg=384, noverlap=320, nfft=1024, boundary="zeros", padded=True)
        N = 480
        padded = np.pad(a, N // 2)
        lags = np.arange(22, 108)
        pitches, confidence = [], []
        for tt in t:
            i = round(tt * sr)
            v = padded[i:i+N]
            if len(v) < N:
                v = np.pad(v, (0, N-len(v)))
            v = v - np.mean(v)
            if np.sqrt(np.mean(v*v)) < .002:
                pitches.append(160.0); confidence.append(0.0); continue
            cumulative = np.r_[0., np.cumsum(v*v)]
            lhs = cumulative[N-lags]
            rhs = cumulative[N] - cumulative[lags]
            corr = np.correlate(v, v, mode="full")[N-1+lags] / (np.sqrt(np.maximum(lhs*rhs, 0)) + 1e-10)
            peaks = signal.find_peaks(corr)[0]
            if not len(peaks):
                pitches.append(160.0); confidence.append(0.0); continue
            top = np.max(corr[peaks])
            choices = peaks[corr[peaks] >= max(.58, top*.91)]
            if not len(choices):
                pitches.append(160.0); confidence.append(0.0); continue
            j = choices[0]
            lag = float(lags[j])
            if 0 < j < len(corr)-1:
                q3 = corr[j-1:j+2]
                denom = q3[0] - 2*q3[1] + q3[2]
                if abs(denom) > 1e-7:
                    lag += .5*(q3[0]-q3[2])/denom
            pitches.append(sr/lag); confidence.append(float(corr[j]))
        pitch = np.asarray(pitches)
        conf = np.asarray(confidence)
        voicing = np.clip((conf-.60)/.32, 0, 1)
        pmed = np.where(voicing > .35, ndimage.median_filter(pitch, size=3), pitch)
        ratio = f[:, None] / pmed[None, :]
        dist = abs(ratio - np.round(ratio)) * pmed[None, :]
        width = 24 + f[:, None] * .013
        harmonic = np.exp(-.5 * (dist/width)**2)
        mask = 1 - voicing[None, :] * (1 - (.16 + .84 * harmonic))
        mask = np.maximum(ndimage.gaussian_filter(mask, sigma=(1.2,.7)), .18)
        _, z = signal.istft(Z * mask, sr, nperseg=384, noverlap=320, nfft=1024, boundary=True)
        return z[:len(y)]
    block = 16 * sr
    context = 4096  # 512 ms, aligned to the 64-sample STFT hop
    if len(y) <= block:
        z = isolate_block(y, a)
    else:
        z = np.empty_like(y)
        for lo in range(0, len(y), block):
            hi = min(len(y), lo+block)
            start = max(0, lo-context)
            end = min(len(y), hi+context)
            part = isolate_block(y[start:end],a[start:end])
            z[lo:hi] = part[lo-start:hi-start]
    protected = ndimage.maximum_filter1d(rms(x, 15), size=800, mode="nearest")
    silent_gate = ndimage.gaussian_filter1d(np.clip((20*np.log10(np.maximum(protected,1e-10))+62)/16,0,1), sigma=80)
    z *= silent_gate
    z *= min(1.25, .75/max(np.max(abs(z)),1e-9))
    z = np.r_[np.zeros(1200), z, np.zeros(1200)]
    z = np.round(np.clip(z,-.999,.999)*32768).astype(np.int16).astype(np.float64)
    z = np.round(z * 10**(-.6/20)).astype("<i2")
    return z.tobytes()

def _phone_bass_cleanup(input_file, output_file):
    """Remove the excess bass measured on actual uploaded article WAVs."""
    import numpy as np
    from scipy import signal, ndimage
    sr=8000
    with wave.open(input_file,"rb") as f:
        if (f.getframerate(),f.getnchannels(),f.getsampwidth()) != (sr,1,2):
            raise RuntimeError("Unexpected phone audio format for bass cleanup")
        x=np.frombuffer(f.readframes(f.getnframes()),dtype="<i2").astype(np.float64)/32768
    if len(x)<800:
        raise RuntimeError("Phone audio too short for bass cleanup")
    def filt(y,kind,hz,order=2):
        return signal.sosfiltfilt(signal.butter(order,hz,btype=kind,fs=sr,output="sos"),y)
    y=filt(x,"highpass",240,3)
    low=filt(y,"lowpass",320)
    mid=filt(y,"lowpass",2200)-low
    high=y-low-mid
    y=low*.25+mid*1.12+high*.97
    energy=np.sqrt(np.mean(y*y))
    if energy<1e-7:
        raise RuntimeError("Silent phone audio after bass cleanup")
    y*=min(2.5,10**(-19.5/20)/energy)
    peak=ndimage.maximum_filter1d(abs(y),size=176,mode="nearest")
    limiter=ndimage.minimum_filter1d(np.minimum(1,.70/np.maximum(peak,.001)),size=200,mode="nearest")
    y*=ndimage.gaussian_filter1d(limiter,sigma=40,mode="nearest")
    n=min(80,len(y)//2)
    if n:
        y[:n]*=np.linspace(0,1,n)
        y[-n:]*=np.linspace(1,0,n)
    y=np.r_[np.zeros(1200),y,np.zeros(1200)]
    result=np.round(np.clip(y,-.99,.99)*32768).astype("<i2")
    with wave.open(output_file,"wb") as f:
        f.setnchannels(1); f.setsampwidth(2); f.setframerate(sr)
        f.writeframes(result.tobytes())

def master_telephony_wav(
    raw_wav_24k,
    output_file,
    temp_files,
    workdir,
):
    """Phone-ready local processing: clean source resample, click/noise removal,
    smooth level ride, pitch-selective noise isolation, 150 ms silent start/end.
    Retain existing synthesis and caller interface; do not apply legacy speed/EQ.
    """
    down8 = "aresample=8000"
    clean8 = os.path.join(workdir,"speech_clean8.wav")
    preclean = os.path.join(workdir,"speech_preclean8.wav")
    temp_files.extend([clean8, preclean])
    subprocess.run(
        ["ffmpeg","-y","-nostdin","-hide_banner","-loglevel","error",
         "-i",raw_wav_24k,"-af",down8,"-ar","8000","-ac","1","-vn","-c:a","pcm_s16le",clean8],
        check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180,
    )
    # Pad only the last 10 ms to preserve all original samples through the denoise filter.
    denoise_ok = True
    try:
        subprocess.run(
            ["ffmpeg","-y","-nostdin","-hide_banner","-loglevel","error",
             "-i",clean8,"-af","apad=pad_dur=0.01,adeclick=w=30:o=85:t=6:b=1,anlmdn=s=0.03:p=0.002:r=0.008:m=11",
             "-ar","8000","-ac","1","-vn","-c:a","pcm_s16le",preclean],
            check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180,
        )
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        denoise_ok = False
        logger.warning("AUDIO NOTICE: local FFmpeg denoiser unavailable; retaining PCM for voice isolation.")
    def read_pcm(path):
        with wave.open(path,"rb") as w:
            if (w.getframerate(),w.getnchannels(),w.getsampwidth()) != (8000,1,2):
                raise RuntimeError("Unexpected intermediate phone WAV format")
            values=array("h")
            values.frombytes(w.readframes(w.getnframes()))
        if sys.byteorder != "little":
            values.byteswap()
        return values
    pre_filter_chain=f"atempo={SPEECH_SPEED:.6f}"
    try:
        clean_samples = read_pcm(clean8)
        denoised = read_pcm(preclean) if denoise_ok else array("h", [0]*80) + clean_samples
        pcm = _approved_voice_cleanup(clean_samples,denoised)
    except ImportError:
        # Keep existing uploads alive if deployment omitted the two new local packages.
        # Make the difference visible rather than claiming the approved isolation ran.
        logger.warning("AUDIO NOTICE: install numpy and scipy for approved voice isolation; using safe local FFmpeg cleanup.")
        subprocess.run(
            ["ffmpeg","-y","-nostdin","-hide_banner","-loglevel","error","-i",clean8,
             "-af",f"{pre_filter_chain or 'anull'},highpass=f=240:p=2,lowpass=f=3350,equalizer=f=270:t=q:w=0.9:g=-8,acompressor=threshold=0.1:ratio=2:attack=18:release=160:makeup=1.7,volume=4dB,alimiter=limit=0.75:level=0:latency=1,adelay=150:all=1,apad=pad_dur=0.15",
             "-ar","8000","-ac","1","-vn","-c:a","pcm_s16le",output_file],
            check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180,
        )
        return
    isolated = os.path.join(workdir,"speech_isolated.wav")
    paced = os.path.join(workdir,"speech_paced.wav")
    temp_files.extend([isolated,paced])
    with wave.open(isolated,"wb") as wf:
        wf.setnchannels(1)
        wf.setsampwidth(2)
        wf.setframerate(8000)
        wf.writeframes(pcm)
    subprocess.run(
        ["ffmpeg","-y","-nostdin","-hide_banner","-loglevel","error",
         "-i",isolated,"-af",pre_filter_chain or "anull","-ar","8000","-ac","1","-vn","-c:a","pcm_s16le",paced],
        check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180,
    )
    _phone_bass_cleanup(paced,output_file)
    logger.info("AUDIO: approved local voice isolation applied (8 kHz PCM). Bass cleanup and demo cadence applied.")

def generate_structured_audio(text, output_file):
    chunks = split_text_by_punctuation(clean_for_tts(text))
    if not chunks:
        logger.warning("  -> No readable text (Hebrew/English) found after cleaning. Skipping.")
        return False

    temp_files = []
    concat_entries = []
    silence_file = "temp_line_silence.mp3"
    ensure_silence_file(silence_file, LINE_PAUSE_SECONDS)

    try:
        for i, chunk in enumerate(chunks):
            seg_file = f"temp_seg_{os.getpid()}_{i}.mp3"
            audio = _fetch_speech_mp3(chunk)
            temp_files.append(seg_file)
            with open(seg_file, "wb") as handle:
                handle.write(audio)
            concat_entries.append(seg_file)
            if i < len(chunks) - 1:
                concat_entries.append(silence_file)

        list_file = f"temp_concat_{os.getpid()}.txt"
        temp_files.append(list_file)
        with open(list_file, "w", encoding="utf-8") as f:
            for entry in concat_entries:
                abs_path = os.path.abspath(entry).replace("'", "'\\''")
                f.write(f"file '{abs_path}'\n")

        raw_wav = f"temp_joined24_{os.getpid()}.wav"
        temp_files.append(raw_wav)
        subprocess.run(
            ["ffmpeg","-y","-nostdin","-hide_banner","-loglevel","error","-f","concat","-safe","0","-i",list_file,
             "-ar","24000","-ac","1","-vn","-c:a","pcm_s16le",raw_wav],
            check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180,
        )
        master_telephony_wav(raw_wav,output_file,temp_files,os.getcwd())
        with wave.open(output_file,"rb") as result:
            if (result.getframerate(),result.getnchannels(),result.getsampwidth())!=(8000,1,2) or result.getnframes()<800:
                raise RuntimeError("Invalid telephone WAV after voice isolation")
        return os.path.exists(output_file) and os.path.getsize(output_file) > 0
    finally:
        for tf in temp_files:
            if os.path.exists(tf):
                try: os.remove(tf)
                except Exception: pass

def _yemot_path_parts(path):
    if not isinstance(path, str):
        return ()
    path = re.sub(r"^(?:ivr2?:|ivr2?/)", "", path, flags=re.IGNORECASE)
    return tuple(part for part in path.split("/") if part)


def _yemot_audio_identity(file):
    # Verify that a previously tracked name was not reused for a different file.
    unique_id = file.get("uniqueId")
    modified_at = file.get("mtime")
    size = str(file.get("size", ""))
    if not unique_id or not modified_at or not size.isascii() or not size.isdigit():
        return None
    return {"uniqueId": unique_id, "mtime": modified_at, "size": size}


def cleanup_yemot_folder(yemot_path, upload_response, token):
    folder_parts = _yemot_path_parts(yemot_path)
    uploaded_parts = _yemot_path_parts(upload_response.get("path"))
    if (not uploaded_parts or uploaded_parts[:-1] != folder_parts
            or not re.fullmatch(r"[0-9]+\.wav", uploaded_parts[-1], re.IGNORECASE)):
        logger.warning("Yemot returned no trackable audio path for %s; skipped cleanup", yemot_path)
        return

    uploaded_name = uploaded_parts[-1]
    try:
        r = requests.get(
            YEMOT_LIST_URL,
            params={"token": token, "path": yemot_path},
            timeout=(8, 30),
        )
        r.raise_for_status()
        data = r.json()
        files = data.get("files")
        if data.get("responseStatus") != "OK" or not isinstance(files, list):
            logger.warning("Yemot did not confirm folder listing for %s", yemot_path)
            return

        audio_files = {
            file["name"]: _yemot_audio_identity(file) for file in files
            if (isinstance(file, dict) and isinstance(file.get("name"), str)
                and file.get("exists", True) and file["name"].lower().endswith((".wav", ".mp3")))
        }
        uploaded_identity = audio_files.get(uploaded_name)
        uploaded_size = str(upload_response.get("convertedSize") or upload_response.get("size", ""))
        if not uploaded_identity or uploaded_identity["size"] != uploaded_size:
            logger.warning("Yemot did not verify the uploaded audio in %s; skipped cleanup", yemot_path)
            return

        registry = load_json(YEMOT_UPLOADS_FILE, {})
        if not isinstance(registry, dict):
            raise ValueError("Invalid Yemot upload registry")
        account = hashlib.sha256((YEMOT_PHONE or token).encode("utf-8")).hexdigest()
        folder_key = "/".join((account, *folder_parts))
        tracked = registry.get(folder_key, {})
        if not isinstance(tracked, dict):
            raise ValueError("Invalid Yemot folder upload registry")
        # Dict order is upload order, including when an old file name is assigned again.
        tracked = {
            name: identity for name, identity in tracked.items()
            if (name != uploaded_name and re.fullmatch(r"[0-9]+\.wav", name, re.IGNORECASE)
                and identity and audio_files.get(name) == identity)
        }
        tracked[uploaded_name] = uploaded_identity
        registry[folder_key] = tracked
        save_json(YEMOT_UPLOADS_FILE, registry)

        excess = len(audio_files) - MAX_FILES_PER_FOLDER
        for name in list(tracked)[:max(0, excess)]:
            if name == uploaded_name:
                break
            path = f"{yemot_path.rstrip('/')}/{name}"
            try:
                result = requests.get(
                    YEMOT_FILE_ACTION_URL,
                    params={"token": token, "action": "delete", "what": path},
                    timeout=(8, 30),
                )
                result.raise_for_status()
                deletion = result.json()
                reports = deletion.get("reports") or []
                confirmed = any(
                    isinstance(report, dict) and report.get("success") is True
                    and _yemot_path_parts(report.get("what")) == (*folder_parts, name)
                    for report in reports
                )
                if deletion.get("responseStatus") != "OK" or deletion.get("success") is not True or not confirmed:
                    logger.warning("Yemot did not confirm deletion of %s", path)
                    break
                tracked.pop(name)
                save_json(YEMOT_UPLOADS_FILE, registry)
                logger.info("Yemot cleanup: removed %s", path)
            except (requests.exceptions.RequestException, ValueError, AttributeError) as exc:
                logger.warning("Yemot deletion failed for %s (%s)", path, _yemot_request_error(exc))
                break
    except Exception as exc:
        logger.warning("Yemot folder cleanup failed for %s (%s); upload was already confirmed",
                       yemot_path, _yemot_request_error(exc))

def upload_to_yemot(file_path, yemot_path):
    global _CACHED_YEMOT_TOKEN
    token = get_yemot_token()
    with open(file_path, "rb") as f:
        files = {"file": (os.path.basename(file_path), f, "audio/wav")}
        params = {"token": token, "path": yemot_path, "convertAudio": "1", "autoNumbering": "true"}
        try:
            r = requests.post(YEMOT_API_URL, params=params, files=files, timeout=(15, 240))
            r.raise_for_status()
            res = r.json()
        except requests.exceptions.RequestException as exc:
            raise RuntimeError(f"Yemot UploadFile failed: {_yemot_request_error(exc)}") from None
    if res.get("responseStatus") == "OK":
        cleanup_yemot_folder(yemot_path, res, token)
    elif not YEMOT_STATIC_TOKEN:
        _CACHED_YEMOT_TOKEN = ""
    return res

def normalize_feed_entry(entry, index):
    """שומר את שדות ה-RSS הדרושים להמשך עיבוד בפורמט JSON פשוט."""
    title = (entry.get("title") or "").strip()
    link = (entry.get("link") or "").strip()
    raw_guid = entry.get("id") or link or hashlib.md5(title.encode("utf-8")).hexdigest()

    raw_summary = entry.get("summary") or entry.get("description") or ""
    if not raw_summary and entry.get("content"):
        try:
            raw_summary = entry.get("content", [])[0].get("value", "")
        except Exception:
            raw_summary = ""
    summary = _clean_html_text(raw_summary)[:2500]

    labels = [_clean_html_text(tag.get("term", "")) for tag in entry.get("tags", []) if isinstance(tag, dict)]
    published_struct = entry.get("published_parsed") or entry.get("updated_parsed")
    published_epoch = None
    if published_struct:
        try:
            published_epoch = int(calendar.timegm(published_struct))
        except Exception:
            published_epoch = None

    return {
        "entry": {"id": str(raw_guid), "link": link, "title": title, "summary": summary, "labels": labels},
        "guid": str(raw_guid),
        "published_epoch": published_epoch,
        "index": index,
    }


def feed_urls(feed_cfg):
    """כתובת ראשית ואחריה כתובות גיבוי, לפי הסדר שב-feeds.json."""
    primary = feed_cfg.get("url", "").strip()
    alternatives = feed_cfg.get("fallback_urls", []) or []
    urls = [u.strip() for u in [primary, *alternatives] if isinstance(u, str) and u.strip()]
    # מסירים כתובות כפולות בלי לשנות את סדר העדיפות.
    return list(dict.fromkeys(urls))


def _parse_israeli_datetime(value):
    """מחלץ תאריך/שעה בפורמט ישראלי ומחזיר Unix timestamp; None אם לא נמצא."""
    if not value:
        return None
    text = html.unescape(str(value)).replace("\u200f", " ").replace("\u202b", " ")
    if re.match(r"^\d{4}-\d{2}-\d{2}", text.strip()):
        try:
            parsed = datetime.fromisoformat(text.strip().replace("Z", "+00:00"))
            return int(parsed.replace(tzinfo=parsed.tzinfo or ZoneInfo("Asia/Jerusalem")).timestamp())
        except ValueError:
            pass
    patterns = [
        r"(?P<d>\d{1,2})[./](?P<m>\d{1,2})[./](?P<y>\d{2,4})(?:\s*[-|,]?\s*(?P<h>\d{1,2}):(?P<mi>\d{2}))?",
        r"(?P<h>\d{1,2}):(?P<mi>\d{2})\s+(?P<d>\d{1,2})[./](?P<m>\d{1,2})[./](?P<y>\d{2,4})",
    ]
    for pattern in patterns:
        match = re.search(pattern, text)
        if not match:
            continue
        try:
            day = int(match.group("d")); month = int(match.group("m")); year = int(match.group("y"))
            if year < 100:
                year += 2000 if year < 70 else 1900
            hour = int(match.groupdict().get("h") or 0)
            minute = int(match.groupdict().get("mi") or 0)
            local_dt = datetime(year, month, day, hour, minute, tzinfo=ZoneInfo("Asia/Jerusalem"))
            return int(local_dt.timestamp())
        except (ValueError, TypeError):
            continue
    return None


def _scrape_article_url_ok(url, mode):
    try:
        parts = urlsplit(url)
        host = (parts.hostname or "").lower()
        path = (parts.path or "").lower()
        if mode == "sport5":
            query = dict(parse_qsl(parts.query))
            return host.endswith("sport5.co.il") and bool(re.search(r"/articles\.aspx$", path)) and bool(query.get("docID"))
        if mode == "walla":
            return host.endswith("walla.co.il") and bool(re.search(r"/item/\d+", path))
        if mode == "wordpress":
            if host not in ISRAEL_SPORT_HOSTS:
                return False
            blocked = ("/category/", "/tag/", "/author/", "/wp-", "/feed", "/page/", "/search/")
            return path not in ("", "/") and not any(part in path for part in blocked)
    except Exception:
        return False
    return False


def _card_datetime(anchor, boundary=None):
    for node in [anchor, *list(anchor.parents)[:5]]:
        if getattr(node, "name", None) is None:
            continue
        for time_node in node.find_all("time", limit=2):
            candidate = time_node.get("datetime") or time_node.get_text(" ", strip=True)
            epoch = _parse_israeli_datetime(candidate)
            if epoch:
                return epoch
        for attr in ("data-date", "data-published", "datetime", "title"):
            epoch = _parse_israeli_datetime(node.get(attr))
            if epoch:
                return epoch
        text = node.get_text(" ", strip=True)
        # מונעים שימוש בתאריך של אזור גדול בעמוד במקום בתאריך של כרטיס הכתבה.
        if len(text) <= 700:
            epoch = _parse_israeli_datetime(text)
            if epoch:
                return epoch
        if node is boundary:
            break
    return None


def _wordpress_posts(feed_cfg):
    url = feed_cfg["wordpress_posts_url"]
    response = requests.get(url, headers=publisher_headers(url, "application/json, */*"), timeout=FEED_TIMEOUT)
    response.raise_for_status()
    posts = response.json()
    if not isinstance(posts, list):
        raise ValueError("WordPress did not return a list of posts")

    entries = []
    for post in posts:
        if not isinstance(post, dict):
            continue
        link = post.get("link") or ""
        title = _clean_html_text((post.get("title") or {}).get("rendered"))
        if not title or not _scrape_article_url_ok(link, "wordpress"):
            continue
        post_id = post.get("id")
        source_id = f"https://isport.co.il/?p={post_id}" if isinstance(post_id, int) and post_id > 0 else link
        entries.append({
            "entry": {
                "id": source_id,
                "link": link,
                "title": title,
                "summary": _clean_html_text((post.get("excerpt") or {}).get("rendered"))[:2500],
            },
            "guid": source_id,
            "published_epoch": _parse_israeli_datetime(f"{post['date_gmt']}Z") if post.get("date_gmt") else None,
            "index": len(entries),
        })
    if not entries:
        raise ValueError("WordPress returned no usable posts")
    return entries


def scrape_site_listing(feed_cfg):
    """קורא את עמוד הכתבות הציבורי של האתר, ללא Google News וללא שירות מתווך."""
    name = feed_cfg.get("name", "unknown")
    mode = feed_cfg.get("scrape_mode", "")
    urls = feed_cfg.get("scrape_urls", []) or []
    errors = []
    for page_url in urls:
        try:
            response = requests.get(page_url, headers=publisher_headers(page_url, "text/html, */*"),
                                    timeout=FEED_TIMEOUT)
            if response.status_code >= 400:
                errors.append(f"{urlparse(page_url).netloc}: HTTP {response.status_code}")
                continue
            soup = BeautifulSoup(response.content, "html.parser")
            candidates = []

            # ב-Sport5 כתבות מזוהות בכתובת articles.aspx עם docID.
            if mode == "wordpress":
                anchors = soup.select(
                    ".post-title a[href], .thumb-title a[href], "
                    ".post-item :is(h2, h3) a[href], article :is(h2, h3, h4) a[href]"
                )
            else:
                anchors = soup.find_all("a", href=True)

            seen_urls = set()
            for anchor in anchors:
                raw_href = (anchor.get("href") or "").strip()
                if not raw_href or raw_href.startswith(("#", "javascript:", "mailto:")):
                    continue
                absolute_url = urljoin(getattr(response, "url", None) or page_url, raw_href)
                if not _scrape_article_url_ok(absolute_url, mode):
                    continue

                title = " ".join((anchor.get_text(" ", strip=True) or anchor.get("aria-label") or anchor.get("title") or "").split())
                if len(title) < 12:
                    # לעיתים הטקסט בכותרת נמצא באלמנט heading סמוך.
                    heading = anchor.find_parent(["h1", "h2", "h3", "h4"])
                    if heading:
                        title = " ".join(heading.get_text(" ", strip=True).split())
                if len(title) < 12:
                    continue

                canonical = canonical_article_url(absolute_url)
                if canonical in seen_urls:
                    continue
                seen_urls.add(canonical)
                if mode == "wordpress":
                    card = anchor.find_parent(class_=["post-item", "grid-item"]) or anchor.find_parent("article")
                    published_epoch = _card_datetime(anchor, boundary=card) if card else None
                else:
                    card = anchor.find_parent(["article", "li"]) or anchor.find_parent(
                        class_=re.compile(r"(?:^|[-_])(?:card|story|post-item)(?:$|[-_])", re.I)
                    )
                    published_epoch = _card_datetime(anchor)
                paragraphs = [node.get_text(" ", strip=True) for node in card.select("p")[:3]] if card else []
                summary = " ".join(paragraphs)[:1800]
                label_nodes = (card or anchor).select(
                    '[class*="badge" i], [class*="category" i], [class*="label" i]'
                )
                labels = [node.get_text(" ", strip=True) for node in label_nodes if len(node.get_text(" ", strip=True)) <= 70]
                guid = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
                candidates.append({
                    "entry": {"id": guid, "link": absolute_url, "title": title, "summary": summary, "labels": labels},
                    "guid": guid,
                    "published_epoch": published_epoch,
                    # DOM order בדרך כלל חדש לישן; נשמר כפי שהופיע בעמוד.
                    "index": len(candidates),
                })
                if len(candidates) >= int(feed_cfg.get("scrape_max_items", 60)):
                    break

            if candidates:
                return {
                    "name": name,
                    "ok": True,
                    "entries": candidates,
                    "error": None,
                    "source_url": page_url,
                    "fallback_used": True,
                    "fallback_errors": errors,
                    "source_type": "html_scrape",
                    "skipped_entries": 0,
                    "parse_warning": None,
                }
            errors.append(f"{urlparse(page_url).netloc}: page loaded but no matching article links were recognized")
        except requests.exceptions.RequestException as e:
            errors.append(f"{urlparse(page_url).netloc}: {type(e).__name__}: {str(e)[:180]}")
        except Exception as e:
            errors.append(f"{urlparse(page_url).netloc}: {type(e).__name__}: {str(e)[:180]}")

    return {"name": name, "ok": False, "entries": [], "error": "; ".join(errors[-3:]) or "No direct-site scraper configured", "source_url": None, "fallback_used": False, "source_type": "html_scrape"}


def read_one_feed(feed_cfg):
    """מנסה RSS רגיל; אם הוא לא זמין/ריק, קורא ישירות את עמוד הכתבות באתר."""
    name = feed_cfg.get("name", "מקור ללא שם")
    urls = feed_urls(feed_cfg)
    errors = []
    for url_index, url in enumerate(urls):
        try:
            response = requests.get(url, headers=publisher_headers(url, "application/rss+xml, application/atom+xml, */*"),
                                    timeout=FEED_TIMEOUT)
            if response.status_code >= 400:
                errors.append(f"{urlparse(url).netloc}: HTTP {response.status_code}")
                continue

            parsed = feedparser.parse(response.content)
            parsed_entries = parsed.entries or []
            version = getattr(parsed, "version", "")
            if not version and not parsed_entries:
                errors.append(f"{urlparse(url).netloc}: HTTP 200 but response is not a recognized RSS/Atom feed")
                continue
            if not parsed_entries:
                errors.append(f"{urlparse(url).netloc}: valid RSS but returned no entries")
                continue

            entries = []
            skipped = 0
            for index, raw_entry in enumerate(parsed_entries):
                normalized = normalize_feed_entry(raw_entry, index)
                if not normalized["entry"]["title"] or not normalized["entry"]["link"]:
                    skipped += 1
                    continue
                entry_host = (urlsplit(normalized["entry"]["link"]).hostname or "").lower()
                google_news_host = "news" + ".google.com"
                if entry_host == google_news_host or entry_host.endswith("." + google_news_host):
                    skipped += 1
                    continue
                entries.append(normalized)
            if not entries:
                errors.append(f"{urlparse(url).netloc}: RSS entries did not contain usable titles and links")
                continue

            parse_warning = None
            if getattr(parsed, "bozo", 0):
                parse_warning = str(getattr(parsed, "bozo_exception", "RSS parse warning"))[:180]

            return {
                "name": name,
                "ok": True,
                "entries": entries,
                "error": None,
                "source_url": url,
                "fallback_used": url_index > 0,
                "fallback_errors": errors,
                "source_type": "rss",
                "skipped_entries": skipped,
                "parse_warning": parse_warning,
            }
        except requests.exceptions.RequestException as e:
            errors.append(f"{urlparse(url).netloc}: {type(e).__name__}: {str(e)[:180]}")
        except Exception as e:
            errors.append(f"{urlparse(url).netloc}: {type(e).__name__}: {str(e)[:180]}")

    if feed_cfg.get("wordpress_posts_url"):
        try:
            entries = _wordpress_posts(feed_cfg)
            return {
                "name": name,
                "ok": True,
                "entries": entries,
                "error": None,
                "source_url": feed_cfg["wordpress_posts_url"],
                "fallback_used": True,
                "fallback_errors": errors[-3:],
                "source_type": "wordpress",
            }
        except (requests.exceptions.RequestException, ValueError, AttributeError, TypeError) as exc:
            errors.append(f"WordPress posts: {exc}")

    if feed_cfg.get("scrape_urls"):
        scraped = scrape_site_listing(feed_cfg)
        scraped["fallback_errors"] = errors[-3:]
        if scraped.get("ok"):
            scraped["rss_error"] = "; ".join(errors[-3:])
            return scraped
        errors.extend([scraped.get("error", "direct website scrape failed")])

    return {
        "name": name,
        "ok": False,
        "entries": [],
        "error": "; ".join(errors[-3:]) if errors else "RSS unavailable",
        "source_url": None,
        "fallback_used": False,
        "source_type": "rss",
    }

def read_all_feeds(feed_configs):
    """קורא את כל המקורות במקביל כדי שמקור איטי לא יעכב את האחרים מעבר לזמן הקצוב."""
    if not feed_configs:
        return []
    workers = min(5, len(feed_configs))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as executor:
        return list(executor.map(read_one_feed, feed_configs))


def remember_guid(state, feed_name, guid):
    seen = state.setdefault("seen_guids", {})
    values = seen.setdefault(feed_name, [])
    if not isinstance(values, list):
        values = []
        seen[feed_name] = values
    if guid not in values:
        values.append(guid)
    if len(values) > MAX_SEEN_PER_FEED:
        del values[:-MAX_SEEN_PER_FEED]


def normalize_article_title(title):
    """נרמול כותרת כדי לזהות אותה כתבה גם אם ה-RSS שינה סימני פיסוק/גרשיים."""
    value = html.unescape(str(title or ""))
    value = unicodedata.normalize("NFKC", value).casefold()
    value = re.sub(r"\s*[|–—-]\s*(וואלה(?:\s+ספורט)?|ספורט\s*5|one|isport|ישראל\s+ספורט)\s*$", "", value, flags=re.IGNORECASE)
    value = " ".join(ch if ch.isalnum() else " " for ch in value)
    return " ".join(value.split())


def canonical_article_url(url):
    """מסיר פרמטרי מעקב ומאחד כתובות שקולות של אותה כתבה."""
    raw = str(url or "").strip()
    if not raw:
        return ""
    try:
        parts = urlsplit(raw)
        if not parts.scheme or not parts.netloc:
            return raw.split("#", 1)[0].rstrip("/")
        host = (parts.hostname or "").lower()
        if host.startswith("www."):
            host = host[4:]
        port = parts.port
        netloc = host if not port or (parts.scheme.lower() == "https" and port == 443) or (parts.scheme.lower() == "http" and port == 80) else f"{host}:{port}"
        tracking = {"fbclid", "gclid", "ref", "source", "from", "campaign", "cmpid", "ocid"}
        query = [
            (key, value) for key, value in parse_qsl(parts.query, keep_blank_values=True)
            if key.lower() not in tracking and not key.lower().startswith("utm_")
        ]
        query.sort()
        path = parts.path.rstrip("/") or "/"
        return urlunsplit((parts.scheme.lower(), netloc, path, urlencode(query, doseq=True), ""))
    except Exception:
        return raw.split("#", 1)[0].rstrip("/")


def article_identity_keys(title, url):
    """מפתחות זהות לפי קישור וכותרת. מפתח הכותרת מאפשר לזהות redirect/ID שונים."""
    keys = []
    normalized_url = canonical_article_url(url)
    normalized_title = normalize_article_title(title)
    if normalized_url:
        keys.append("url:" + hashlib.sha256(normalized_url.encode("utf-8")).hexdigest())
    if len(normalized_title) >= 8:
        keys.append("title:" + hashlib.sha256(normalized_title.encode("utf-8")).hexdigest())
    return keys


def remember_feed_article(state, feed_name, title, url):
    registry = state.setdefault("feed_article_keys", {})
    values = registry.setdefault(feed_name, [])
    if not isinstance(values, list):
        values = []
        registry[feed_name] = values
    for key in article_identity_keys(title, url):
        if key not in values:
            values.append(key)
    if len(values) > MAX_ARTICLE_KEYS_PER_FEED:
        del values[:-MAX_ARTICLE_KEYS_PER_FEED]


def feed_article_was_seen(state, feed_name, title, url):
    values = state.setdefault("feed_article_keys", {}).get(feed_name, [])
    if not isinstance(values, list):
        return False
    return bool(set(article_identity_keys(title, url)).intersection(values))


def register_manual_article(state, title, url="", feed_name=None, registered_at=None):
    """רושם העלאה ידנית לפי המקור, או לפי קישור כשמקור לא צוין."""
    keys = article_identity_keys(title, url)
    if not keys:
        return False
    registry = state.setdefault("manual_article_keys", {})
    record = {
        "title": str(title or "").strip()[:500],
        "url": str(url or "").strip()[:2000],
        "feed": str(feed_name).strip() if feed_name else None,
        "registered_at": registered_at or datetime.now(timezone.utc).isoformat(),
    }
    for key in keys:
        records = registry.setdefault(key, [])
        if not isinstance(records, list):
            records = [records] if isinstance(records, dict) else []
            registry[key] = records
        if not any(
            isinstance(item, dict)
            and item.get("feed") == record["feed"]
            and (
                article_identity_keys(item.get("title", ""), item.get("url", ""))
                and set(article_identity_keys(item.get("title", ""), item.get("url", ""))).intersection(keys)
            )
            for item in records
        ):
            records.append(record)
    return True


def _manual_record_matches(record, feed_name, title, url):
    if not isinstance(record, dict):
        return False
    registered_feed = record.get("feed")
    if registered_feed:
        return registered_feed == feed_name and bool(
            set(article_identity_keys(title, url)).intersection(
                article_identity_keys(record.get("title", ""), record.get("url", ""))
            )
        )
    link = canonical_article_url(url)
    return bool(link and link == canonical_article_url(record.get("url", "")))


def manual_article_was_uploaded(state, feed_name, title, url):
    registry = state.setdefault("manual_article_keys", {})
    for key in article_identity_keys(title, url):
        records = registry.get(key, [])
        if isinstance(records, dict):
            records = [records]
        for record in records:
            if _manual_record_matches(record, feed_name, title, url):
                return True
    return False


def manual_file_matches_item(item):
    """בדיקה נוספת ממש לפני העלאה, כדי לתפוס רישום ידני שהגיע בזמן עיבוד הכתבה."""
    data = load_json(MANUAL_SYNC_FILE, {"articles": []})
    articles = data.get("articles", []) if isinstance(data, dict) else []
    feed_name = item.get("feed_cfg", {}).get("name")
    title = item.get("entry", {}).get("title", "")
    url = item.get("entry", {}).get("link", "")
    return any(_manual_record_matches(record, feed_name, title, url) for record in articles)


def sync_manual_uploads(state):
    """טוען רישומים ידניים חדשים ומסיר כפילויות שעדיין ממתינות בתורים."""
    data = load_json(MANUAL_SYNC_FILE, {"articles": []})
    articles = data.get("articles", []) if isinstance(data, dict) else []
    if not isinstance(articles, list):
        articles = []
    before = sum(len(v) if isinstance(v, list) else 1 for v in state.setdefault("manual_article_keys", {}).values())
    for record in articles:
        if isinstance(record, dict):
            register_manual_article(
                state,
                record.get("title", ""),
                record.get("url", ""),
                record.get("feed"),
                record.get("registered_at"),
            )

    removed = 0
    for queue_name in ("queue", "retry_queue"):
        items = state.setdefault(queue_name, [])
        kept = []
        for item in items:
            cfg = item.get("feed_cfg", {})
            entry = item.get("entry", {})
            if manual_article_was_uploaded(state, cfg.get("name"), entry.get("title", ""), entry.get("link", "")):
                removed += 1
            else:
                kept.append(item)
        state[queue_name] = kept

    active = state.get("in_flight")
    active_manual = False
    if isinstance(active, dict):
        cfg = active.get("feed_cfg", {})
        entry = active.get("entry", {})
        active_manual = manual_article_was_uploaded(
            state, cfg.get("name"), entry.get("title", ""), entry.get("link", "")
        )
        if active_manual and not active.get("manual_duplicate_notice"):
            logger.warning(
                f"Manual upload registered while the same article was already in-flight: "
                f"{entry.get('title', '')[:100]}. The worker will check again before uploading."
            )
            active["manual_duplicate_notice"] = True

    after = sum(len(v) if isinstance(v, list) else 1 for v in state["manual_article_keys"].values())
    return {"registered": max(0, after - before), "removed_pending": removed, "active_match": active_manual}


def sort_candidate_key(candidate):
    epoch = candidate.get("published_epoch")
    # ישנות לפני חדשות, כדי שתור FIFO ישמור על סדר הפרסום.
    if epoch is None:
        # RSS/עמודי אתר מוצגים בדרך כלל מחדש לישן; להפוך את הסדר עבור התור הישן-לחדש.
        return (True, 0, candidate.get("feed_order", 0), -candidate.get("index", 0))
    return (False, epoch, candidate.get("feed_order", 0), candidate.get("index", 0))


def make_queue_item(feed_cfg, normalized):
    return {
        "feed_cfg": {
            "name": feed_cfg["name"],
            "display_name": feed_cfg.get("display_name", feed_cfg["name"]),
            "yemot_path": feed_cfg["yemot_path"],
        },
        "entry": normalized["entry"],
        "guid": normalized["guid"],
        "published_epoch": normalized.get("published_epoch"),
        "attempts": 0,
    }


def report_feed_health(state, snapshot):
    """מדווח על תקלה פעם אחת, שוב רק בשינוי או אחרי 10 דקות; מדווח גם על חזרה."""
    health = state.setdefault("feed_health", {})
    name = snapshot.get("name", "unknown")
    previous = health.get(name, {})
    now = int(time.time())

    if not snapshot.get("ok"):
        error = snapshot.get("error") or "Unknown source error"
        changed = previous.get("ok") is not False or previous.get("error") != error
        elapsed = now - int(previous.get("last_error_log_at", 0) or 0)
        if changed or elapsed >= FEED_ERROR_LOG_INTERVAL:
            logger.warning(f"  [{name}] RSS and direct website fallback unavailable; will retry next scan: {error}")
            previous["last_error_log_at"] = now
        previous.update({"ok": False, "error": error})
        health[name] = previous
        return

    source_type = snapshot.get("source_type", "rss")
    if source_type in ("html_scrape", "wordpress"):
        source_label = "WordPress posts API" if source_type == "wordpress" else "direct publisher page scraper"
        if previous.get("source_type") != source_type or previous.get("ok") is not True:
            reasons = snapshot.get("fallback_errors", [])
            reason_text = f" Earlier source errors: {'; '.join(reasons[-2:])}." if reasons else ""
            logger.warning(
                f"  [{name}] Using {source_label}.{reason_text} "
                f"Source: {snapshot.get('source_url', 'unknown')}"
            )
        elif previous.get("source_url") != snapshot.get("source_url"):
            logger.info(f"  [{name}] Publisher source changed: {snapshot.get('source_url')}")
    else:
        if previous.get("source_type") in ("html_scrape", "wordpress") or previous.get("ok") is False:
            logger.info(f"  ✅ [{name}] RSS feed connection restored; switched back to RSS.")
        if snapshot.get("fallback_used"):
            chosen = snapshot.get("source_url", "fallback")
            reasons = snapshot.get("fallback_errors", [])
            if previous.get("source_url") != chosen or not previous.get("fallback_used"):
                reason_text = f" Primary error(s): {'; '.join(reasons[-2:])}." if reasons else ""
                logger.warning(f"  [{name}] Primary RSS unavailable.{reason_text} Using RSS fallback: {chosen}")

    if snapshot.get("parse_warning"):
        logger.warning(f"  [{name}] RSS parsed with a warning: {snapshot['parse_warning']}")
    if snapshot.get("skipped_entries", 0):
        logger.warning(f"  [{name}] Ignored {snapshot['skipped_entries']} RSS item(s) without a title or link.")

    previous.update({
        "ok": True,
        "error": None,
        "source_url": snapshot.get("source_url"),
        "fallback_used": bool(snapshot.get("fallback_used")),
        "source_type": source_type,
    })
    health[name] = previous

def trim_waiting_queue(queue):
    if len(queue) < MAX_QUEUE_SIZE:
        return 0
    dropped = len(queue) - QUEUE_KEEP_AFTER_TRIM
    del queue[:dropped]
    logger.warning(
        "QUEUE TRIM: removed %d older waiting article(s); kept the %d newest.",
        dropped, len(queue),
    )
    return dropped


def scan_and_enqueue(state, snapshots, feed_configs):
    """אתחול חד-פעמי + FIFO. זיהוי כפילויות לפי GUID, קישור וכותרת."""
    state.setdefault("seen_guids", {})
    state.setdefault("feed_article_keys", {})
    state.setdefault("manual_article_keys", {})
    state.setdefault("queue", [])
    state.setdefault("bootstrapped_feeds", [])
    state.setdefault("bootstrap_complete", False)
    state.setdefault("in_flight", None)

    bootstrapped = set(state.get("bootstrapped_feeds", []))
    candidates = []
    snapshot_by_name = {snapshot["name"]: snapshot for snapshot in snapshots}
    new_counts = {}
    duplicate_counts = {"feed_identity": 0, "manual": 0}

    for feed_order, feed_cfg in enumerate(feed_configs):
        name = feed_cfg["name"]
        snapshot = snapshot_by_name.get(name)
        if not snapshot or not snapshot.get("ok"):
            continue

        entries = []
        for item in snapshot.get("entries", []):
            entry = item["entry"]
            why = _entry_filter(entry)
            if why:
                if item["guid"] not in state["seen_guids"].get(name, []):
                    logger.info("  [%s] Skipped %s", name, why)
                    remember_guid(state, name, item["guid"])
                continue
            entries.append(item)
        if name not in bootstrapped:
            # מקור ריק/לא זמין לא נחשב מאותחל; מנסים שוב בסריקה הבאה.
            if not entries:
                continue
            dated_entries = [item for item in entries if item.get("published_epoch") is not None]
            newest = max(dated_entries, key=lambda item: item.get("published_epoch", 0)) if dated_entries else min(
                entries, key=lambda item: item.get("index", 0)
            )
            for item in entries:
                remember_guid(state, name, item["guid"])
                remember_feed_article(state, name, item["entry"].get("title", ""), item["entry"].get("link", ""))

            if manual_article_was_uploaded(
                state, name, newest["entry"].get("title", ""), newest["entry"].get("link", "")
            ):
                duplicate_counts["manual"] += 1
                logger.info(f"  [{name}] Bootstrap latest article already registered as manually uploaded; skipped duplicate.")
            else:
                candidates.append({
                    **make_queue_item(feed_cfg, newest),
                    "feed_order": feed_order,
                    "index": newest.get("index", 0),
                })
                logger.info(
                    f"  [{name}] Bootstrap complete: latest article selected: "
                    f"{newest['entry'].get('title', '')[:100]}"
                )
            bootstrapped.add(name)
            continue

        seen_before = set(state["seen_guids"].get(name, []))
        seen_this_scan = set()
        new_for_feed = 0
        for item in entries:
            guid = item["guid"]
            title = item["entry"].get("title", "")
            link = item["entry"].get("link", "")
            if guid in seen_before or guid in seen_this_scan:
                continue

            # GUIDs עשויים להשתנות בין גרסאות RSS; קישור/כותרת נותנים זיהוי יציב יותר.
            if feed_article_was_seen(state, name, title, link):
                remember_guid(state, name, guid)
                duplicate_counts["feed_identity"] += 1
                continue

            if manual_article_was_uploaded(state, name, title, link):
                remember_guid(state, name, guid)
                remember_feed_article(state, name, title, link)
                duplicate_counts["manual"] += 1
                logger.info(f"  [{name}] Skipped manually-uploaded duplicate: {title[:100]}")
                continue

            candidates.append({
                **make_queue_item(feed_cfg, item),
                "feed_order": feed_order,
                "index": item.get("index", 0),
            })
            seen_this_scan.add(guid)
            remember_guid(state, name, guid)
            remember_feed_article(state, name, title, link)
            new_for_feed += 1
        if new_for_feed:
            new_counts[name] = new_for_feed

    state["bootstrapped_feeds"] = sorted(bootstrapped)
    configured_names = {cfg["name"] for cfg in feed_configs}
    state["bootstrap_complete"] = configured_names.issubset(bootstrapped)

    candidates.sort(key=sort_candidate_key)
    queue = state.setdefault("queue", [])
    queue.extend(candidates)
    dropped_count = trim_waiting_queue(queue)

    return {
        "added": len(candidates),
        "resets": int(dropped_count > 0),
        "dropped": dropped_count,
        "new_counts": new_counts,
        "duplicate_feed_identity": duplicate_counts["feed_identity"],
        "duplicate_manual": duplicate_counts["manual"],
    }


def load_feed_configs():
    """מקבל את שני המבנים: {"feeds": [...]} וגם רשימה ישירה [...]."""
    data = load_json(FEEDS_FILE, {"feeds": []})
    if isinstance(data, dict):
        feeds = data.get("feeds", [])
    elif isinstance(data, list):
        feeds = data
    else:
        feeds = []

    if not isinstance(feeds, list):
        logger.error("Invalid feeds.json: 'feeds' must be a list.")
        return []

    valid = []
    names = set()
    for index, feed in enumerate(feeds, start=1):
        if not isinstance(feed, dict):
            logger.error(f"Feed #{index} is not an object; skipped.")
            continue
        name = str(feed.get("name", "")).strip()
        path = str(feed.get("yemot_path", "")).strip()
        urls = feed.get("scrape_urls", [])
        if not isinstance(urls, list):
            urls = []
        primary_url = str(feed.get("url", "") or "").strip()
        if not name or not path or (not primary_url and not urls):
            logger.error(f"Feed #{index} is incomplete (name/path/url or scrape_urls); skipped.")
            continue
        if name in names:
            logger.error(f"Duplicate feed name '{name}' in feeds.json; the duplicate entry was skipped.")
            continue
        names.add(name)
        normalized = dict(feed)
        normalized["name"] = name
        normalized["yemot_path"] = path
        normalized["url"] = primary_url
        normalized["scrape_urls"] = [str(u).strip() for u in urls if str(u).strip()]
        valid.append(normalized)

    if not valid:
        logger.error("No valid feed sources loaded from feeds.json.")
    else:
        logger.info(
            f"Successfully loaded {len(valid)} feed sources: "
            + ", ".join(feed["name"] for feed in valid)
        )
    if len(valid) != 5:
        logger.warning(f"Configured {len(valid)} valid source(s); expected 5.")
    return valid


def warn_duplicate_sources(feed_configs):
    grouped = {}
    for feed in feed_configs:
        url = feed.get("url", "").strip()
        if url:
            grouped.setdefault(url, []).append(feed)
    for url, group in grouped.items():
        if len(group) > 1:
            names = ", ".join(f"{item.get('name')} -> {item.get('yemot_path')}" for item in group)
            logger.warning(
                f"Duplicate RSS URL configured for multiple destinations: {names}. "
                "The same feed may be uploaded to each destination."
            )


def log_scan_summary(scan_number, snapshots, result, state, configured_count):
    ok_count = sum(1 for item in snapshots if item.get("ok"))
    rss_count = sum(1 for item in snapshots if item.get("ok") and item.get("source_type", "rss") == "rss")
    scrape_count = sum(1 for item in snapshots if item.get("ok") and item.get("source_type") == "html_scrape")
    api_count = sum(1 for item in snapshots if item.get("ok") and item.get("source_type") == "wordpress")
    waiting = len(state.get("queue", []))
    retrying = len(state.get("retry_queue", []))
    bootstrapped = len(state.get("bootstrapped_feeds", []))
    added = result.get("added", 0)
    new_counts = result.get("new_counts", {})
    if new_counts:
        details = ", ".join(f"{name}: +{count}" for name, count in new_counts.items())
        logger.info(f"New articles detected: {details}")
    logger.info(
        f"Scan #{scan_number:04d} complete: sources {ok_count}/{configured_count} OK "
        f"(RSS {rss_count}, WordPress {api_count}, direct pages {scrape_count}) | "
        f"+{added} detected | duplicates feed/manual "
        f"{result.get('duplicate_feed_identity', 0)}/{result.get('duplicate_manual', 0)} | "
        f"discarded {result.get('dropped', 0)} | trims {result.get('resets', 0)} | "
        f"waiting {waiting}/{MAX_QUEUE_SIZE} | retry pending {retrying} | "
        f"bootstrap {bootstrapped}/{configured_count}. Next scan in {SCAN_INTERVAL_SECONDS}s."
    )

def process_queued_article(item):
    """מפיק קריינות ומעלה כתבה אחת. נקרא ב-worker יחיד, כך שאין העלאות במקביל."""
    feed_cfg = item["feed_cfg"]
    entry = item["entry"]
    display_name = feed_cfg.get("display_name", feed_cfg["name"])
    yemot_path = feed_cfg["yemot_path"]

    if manual_file_matches_item(item):
        logger.info(f"  ⏭️ Manual upload sync: skipped duplicate before processing [{display_name}].")
        return "manual_duplicate"

    try:
        article = download_article_task(feed_cfg, entry)
    except FilteredArticle as exc:
        logger.info("  [%s] Skipped %s", display_name, exc)
        return "filtered"
    if not article:
        raise RuntimeError("Could not extract a full article (fetch returned empty text)")

    logger.info(f"  Downloaded: [{display_name}] ({len(article['text'])} chars)")

    # מוודאים שלא יועלה בטעות קובץ WAV ישן במקרה של כשל ביצירה.
    if os.path.exists(AUDIO_FILE):
        os.remove(AUDIO_FILE)

    success = generate_structured_audio(article["text"], AUDIO_FILE)
    if not success:
        raise RuntimeError("Audio generation failed")

    if manual_file_matches_item(item):
        logger.info(f"  ⏭️ Manual upload sync: article was registered during processing; Yemot upload skipped [{display_name}].")
        return "manual_duplicate"

    if DRY_RUN:
        logger.info(f"  DRY_RUN: audio generated; upload skipped for [{display_name}].")
        return "dry_run"

    if not YEMOT_TOKEN:
        raise RuntimeError("Missing YEMOT_PHONE / YEMOT_PASS environment variables")

    response = upload_to_yemot(AUDIO_FILE, yemot_path)
    if response.get("responseStatus") != "OK":
        raise RuntimeError(f"Yemot did not confirm upload to {yemot_path}")
    logger.info(f"  ✅ Upload OK: [{display_name}] -> {yemot_path}")
    return "uploaded"


async def scanner_loop(state, state_lock, feed_configs):
    """סריקה ראשונה מיד, ואז בקצב של 30 שניות בלי לחסום את עובד הקריינות."""
    scan_number = 0
    loop = asyncio.get_running_loop()
    next_scan_at = loop.time()

    while True:
        scan_number += 1
        snapshots = []
        result = {"added": 0, "resets": 0, "dropped": 0, "new_counts": {}}
        try:
            snapshots = await asyncio.to_thread(read_all_feeds, feed_configs)
            async with state_lock:
                manual_sync = sync_manual_uploads(state)
                if manual_sync["registered"] or manual_sync["removed_pending"]:
                    logger.info(
                        f"Manual upload sync: +{manual_sync['registered']} registered | "
                        f"{manual_sync['removed_pending']} pending duplicate(s) removed."
                    )
                for snapshot in snapshots:
                    report_feed_health(state, snapshot)
                result = scan_and_enqueue(state, snapshots, feed_configs)
                result["manual_sync"] = manual_sync
                save_json(STATE_FILE, state)
                log_scan_summary(scan_number, snapshots, result, state, len(feed_configs))
        except Exception as e:
            logger.exception(f"Scanner error on scan #{scan_number}: {e}")

        # קצב לפי תחילת סריקה; אם סריקה ארכה מעל 30 שניות, הבאה תתחיל מיד.
        next_scan_at += SCAN_INTERVAL_SECONDS
        delay = next_scan_at - loop.time()
        if delay <= 0:
            next_scan_at = loop.time()
            delay = 0
        await asyncio.sleep(delay)


async def choose_next_work(state, state_lock):
    """FIFO רגיל; ניסיונות חוזרים משתלבים בתור באופן הוגן ולא תוקעים כתבות חדשות."""
    async with state_lock:
        now = int(time.time())
        if state.get("tts_resume_epoch", 0) > now:
            return None, len(state.get("queue", [])), False
        if state.get("in_flight") is not None:
            active = copy.deepcopy(state["in_flight"])
            return active, len(state.get("queue", [])), bool(active.get("is_retry", False))

        queue = state.setdefault("queue", [])
        retry_queue = state.setdefault("retry_queue", [])
        due_indices = [
            index for index, item in enumerate(retry_queue)
            if int(item.get("retry_after_epoch", 0) or 0) <= now
        ]
        due_index = min(
            due_indices,
            key=lambda index: int(retry_queue[index].get("retry_after_epoch", 0) or 0),
        ) if due_indices else None

        processed_since_retry = int(state.get("processed_since_retry", 0))
        select_retry = due_index is not None and (
            not queue or processed_since_retry >= RETRY_FAIRNESS_AFTER
        )

        is_retry = False
        if select_retry:
            item = retry_queue.pop(due_index)
            item.pop("retry_after_epoch", None)
            is_retry = True
            item["is_retry"] = True
        elif queue:
            item = queue.pop(0)
            item["is_retry"] = False
        elif due_index is not None:
            item = retry_queue.pop(due_index)
            item.pop("retry_after_epoch", None)
            is_retry = True
            item["is_retry"] = True
        else:
            return None, len(queue), False

        state["in_flight"] = item
        save_json(STATE_FILE, state)
        return copy.deepcopy(item), len(queue), is_retry


def _record_tts_pause(state, error, now):
    consecutive = state.get("tts_rate_limit_count", 0) + 1
    backoff = min(TTS_MAX_BACKOFF_SECONDS, TTS_INITIAL_PAUSE_SECONDS * 2 ** min(consecutive - 1, 3))
    delay = max(backoff, error.retry_after)
    state.update(tts_rate_limit_count=consecutive, tts_resume_epoch=now + delay)
    return delay


async def worker_loop(state, state_lock):
    """עובד יחיד: כתבה אחת בכל פעם; כישלון עובר לניסיון חוזר מתוזמן ולא תוקע את כל התור."""
    while True:
        try:
            item, waiting, is_retry = await choose_next_work(state, state_lock)
            if item is None:
                await asyncio.sleep(1)
                continue

            feed_cfg = item.get("feed_cfg", {})
            feed_name = feed_cfg.get("display_name", feed_cfg.get("name", "unknown"))
            guid = item.get("guid")
            title = item.get("entry", {}).get("title", "")[:100]
            attempt_text = f" | retry #{int(item.get('attempts', 0))}" if is_retry else ""
            logger.info(
                f"Processing [{feed_name}] -> {feed_cfg.get('yemot_path', '?')}"
                f" | queue waiting: {waiting} | {title}{attempt_text}"
            )

            process_result = await asyncio.to_thread(process_queued_article, item)

            async with state_lock:
                active = state.get("in_flight")
                if active and active.get("guid") == guid:
                    state["in_flight"] = None
                if process_result in ("uploaded", "dry_run"):
                    state.pop("tts_rate_limit_count", None)
                    state.pop("tts_resume_epoch", None)
                if is_retry:
                    state["processed_since_retry"] = 0
                else:
                    state["processed_since_retry"] = int(state.get("processed_since_retry", 0)) + 1
                save_json(STATE_FILE, state)

            if process_result == "manual_duplicate":
                logger.info(f"⏭️ Duplicate prevented by manual-upload sync: [{feed_name}] | {title}")
            elif is_retry and process_result != "filtered":
                logger.info(f"✅ Retry succeeded: [{feed_name}] | {title}")
            await asyncio.sleep(1)

        except Exception as e:
            async with state_lock:
                now = int(time.time())
                tts_delay = _record_tts_pause(state, e, now) if isinstance(e, TTSRateLimited) else 0
                active = state.get("in_flight")
                if active is not None:
                    active = copy.deepcopy(active)
                    active["attempts"] = int(active.get("attempts", 0)) + 1
                    attempts = active["attempts"]
                    delay = min(RETRY_MAX_SECONDS, RETRY_INITIAL_SECONDS * (2 ** min(attempts - 1, 5)))
                    delay = max(delay, tts_delay)
                    active["retry_after_epoch"] = now + delay
                    active["last_error"] = str(e)[:500]
                    active["is_retry"] = False
                    state.setdefault("retry_queue", []).append(active)
                    feed_name = active.get("feed_cfg", {}).get("display_name", active.get("feed_cfg", {}).get("name", "unknown"))
                    title = active.get("entry", {}).get("title", "")[:100]
                    state["in_flight"] = None
                    save_json(STATE_FILE, state)
                else:
                    attempts = 0
                    delay = RETRY_INITIAL_SECONDS
                    feed_name = "unknown"
                    title = ""

            if tts_delay:
                logger.warning(
                    "Google gTTS returned HTTP 429. Pausing speech for %ss across all sources. "
                    "Feed scanning continues; [%s] is queued for retry.",
                    tts_delay, feed_name,
                )
            else:
                logger.error(
                    f"❌ Processing failed [{feed_name}] (attempt {attempts}); "
                    f"saved for retry in {delay}s. The main queue will continue. "
                    f"{title} | {e}"
                )
            await asyncio.sleep(1)


async def main_loop():
    logger.info("=== BOT STARTED: NO GOOGLE NEWS, FIFO QUEUE, MANUAL DEDUPE, 30-SECOND SCAN ===")
    logger.info(
        f"Settings: scan={SCAN_INTERVAL_SECONDS}s | trim waiting queue at {MAX_QUEUE_SIZE} to {QUEUE_KEEP_AFTER_TRIM} | "
        f"article retries=enabled | DRY_RUN={DRY_RUN}"
    )
    logger.info(f"State file: {os.path.abspath(STATE_FILE)}")
    logger.info("Network operations use explicit timeouts; speech uses the full body from the publisher.")
    if os.path.normpath(STATE_DIR) == ".":
        logger.warning(
            "STATE_DIR is not configured. State is saved in the service's local filesystem; "
            "Render can clear it after a restart or deploy. For persistent state, attach a Render Persistent Disk "
            "mounted at /var/data and set STATE_DIR=/var/data."
        )
    if DRY_RUN:
        logger.warning("DRY_RUN is enabled: audio will be generated, but nothing will be uploaded to Yemot.")
    elif not YEMOT_TOKEN:
        logger.error("YEMOT_PHONE / YEMOT_PASS are missing; article uploads cannot succeed until they are configured.")

    state = load_json(STATE_FILE, {})
    if not isinstance(state, dict):
        logger.warning("state.json did not contain an object; initializing a fresh state.")
        state = {}

    if not isinstance(state.get("seen_guids"), dict):
        state["seen_guids"] = {}
    if not isinstance(state.get("feed_article_keys"), dict):
        state["feed_article_keys"] = {}
    if not isinstance(state.get("manual_article_keys"), dict):
        state["manual_article_keys"] = {}
    if not isinstance(state.get("queue"), list):
        logger.warning("Saved queue was invalid; starting with an empty queue.")
        state["queue"] = []
    if not isinstance(state.get("retry_queue"), list):
        logger.warning("Saved retry queue was invalid; starting with an empty retry queue.")
        state["retry_queue"] = []
    state["queue"] = [item for item in state["queue"] if isinstance(item, dict) and isinstance(item.get("entry"), dict) and isinstance(item.get("feed_cfg"), dict)]
    state["retry_queue"] = [item for item in state["retry_queue"] if isinstance(item, dict) and isinstance(item.get("entry"), dict) and isinstance(item.get("feed_cfg"), dict)]
    if not isinstance(state.get("bootstrapped_feeds"), list):
        state["bootstrapped_feeds"] = []
    if not isinstance(state.get("feed_health"), dict):
        state["feed_health"] = {}
    if state.get("in_flight") is not None and not isinstance(state.get("in_flight"), dict):
        state["in_flight"] = None
    for feed_name, values in list(state["seen_guids"].items()):
        if not isinstance(values, list):
            state["seen_guids"][feed_name] = []
    state.setdefault("bootstrap_complete", False)
    state.setdefault("processed_since_retry", 0)
    try:
        state["processed_since_retry"] = max(0, int(state["processed_since_retry"]))
    except (TypeError, ValueError):
        state["processed_since_retry"] = 0

    feeds = load_feed_configs()
    if not feeds:
        logger.error("The bot will stay alive but cannot scan until feeds.json contains valid sources.")
    warn_duplicate_sources(feeds)

    for index, feed in enumerate(feeds, start=1):
        missing = [field for field in ("name", "yemot_path") if not feed.get(field)]
        if not feed.get("url") and not feed.get("scrape_urls"):
            missing.append("url or scrape_urls")
        if missing:
            logger.error(f"Feed #{index} is missing required fields: {', '.join(missing)}")

    state_lock = asyncio.Lock()
    async with state_lock:
        manual_sync = sync_manual_uploads(state)
        if manual_sync["registered"] or manual_sync["removed_pending"]:
            logger.info(
                f"Startup manual sync: +{manual_sync['registered']} registered | "
                f"{manual_sync['removed_pending']} pending duplicate(s) removed."
            )
        trim_waiting_queue(state["queue"])
        save_json(STATE_FILE, state)

    logger.info(
        f"Startup state: waiting={len(state.get('queue', []))} | "
        f"retry pending={len(state.get('retry_queue', []))} | "
        f"active={'yes' if state.get('in_flight') else 'no'} | "
        f"bootstrapped={len(state.get('bootstrapped_feeds', []))}/{len(feeds)}"
    )

    await asyncio.gather(
        scanner_loop(state, state_lock, feeds),
        worker_loop(state, state_lock),
    )

def check_feed(name, check_yemot=False):
    feed = next((feed for feed in load_feed_configs() if feed["name"] == name), None)
    if feed is None:
        logger.error("Unknown source: %s", name)
        return 1
    snapshot = read_one_feed(feed)
    if not snapshot["ok"]:
        logger.error("[%s] %s", name, snapshot["error"])
        return 1
    state = {}
    scan_and_enqueue(state, [snapshot], [feed])
    if not state["queue"]:
        logger.info("[%s] No eligible articles in the latest scan", name)
        return 1
    try:
        article = download_article_task(feed, state["queue"][0]["entry"])
    except FilteredArticle as exc:
        logger.info("[%s] Skipped %s", name, exc)
        return 1
    if not article or not re.search(r"[א-תa-zA-Z]", clean_for_tts(article["text"])):
        logger.error("[%s] Could not prepare the newest article for narration", name)
        return 1
    path = article["yemot_path"]
    logger.info("[%s] %s | %s article(s) | %s | %s", name, snapshot["source_type"],
                len(snapshot["entries"]), article["text_source"], path)

    if check_yemot:
        if not YEMOT_TOKEN:
            logger.error("Set YEMOT_TOKEN or YEMOT_PHONE and YEMOT_PASS before checking the folder.")
            return 1
        try:
            response = requests.get(YEMOT_LIST_URL, params={"token": get_yemot_token(), "path": path},
                                    timeout=(8, 20))
            response.raise_for_status()
            if response.json().get("responseStatus") != "OK":
                logger.error("Yemot did not confirm access to %s", path)
                return 1
        except (requests.exceptions.RequestException, RuntimeError, ValueError, AttributeError) as exc:
            logger.error("Yemot folder check failed for %s (%s)", path, type(exc).__name__)
            return 1
        logger.info("Yemot folder access confirmed: %s", path)
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check-feed", metavar="NAME", help="Read a source and prepare its latest article without uploading")
    parser.add_argument("--check-yemot", action="store_true", help="Also check read access to the destination folder")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.check_feed:
        sys.exit(check_feed(args.check_feed, args.check_yemot))
    if args.check_yemot:
        parser.error("--check-yemot requires --check-feed")
    if os.environ.get("RENDER_SERVICE_TYPE") == "web" and not args.worker:
        from keep_alive import run_web_service

        run_web_service()
    else:
        asyncio.run(main_loop())

