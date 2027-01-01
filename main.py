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


def _yemot_headers(token):
    if not token or not token.strip():
        raise RuntimeError("Missing Yemot credentials")
    return {"Authorization": token.strip()}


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

MAX_QUEUE_SIZE = 15
QUEUE_KEEP_AFTER_TRIM = 3
SCHEDULED_WORK_SECONDS = 30 * 60  # preserve state within the job timeout
ARTICLE_LOOKBACK_SECONDS = 35 * 60  # recover unuploaded articles from the last 35 minutes
SCHEDULED_PENDING_LIMIT = MAX_QUEUE_SIZE * 10
SCAN_INTERVAL_SECONDS = 30
RETRY_INITIAL_SECONDS = 30
RETRY_MAX_SECONDS = 600
RETRY_FAIRNESS_AFTER = 3  # אחרי 3 כתבות רגילות, נותנים הזדמנות לכתבה שנכשלה
MAX_SEEN_PER_FEED = 500
MAX_ARTICLE_KEYS_PER_FEED = MAX_SEEN_PER_FEED * 2
MAX_FILES_PER_FOLDER = 150
FEED_TIMEOUT = (6, 12)
FEED_ERROR_LOG_INTERVAL = 600

SPEECH_SPEED = 1.3529
TTS_REQUEST_GAP_SECONDS = 0.6
PCM_SAMPLE_RATE = 24000
GTTS_API_MAX_CHARS = 200
GTTS_CHUNK_MAX_CHARS = 195
SENTENCE_PAUSE_MS = 200
COMMA_PAUSE_MS = 100
WORD_STITCH_MS = 0
TTS_INITIAL_PAUSE_SECONDS = 300
TTS_MAX_BACKOFF_SECONDS = 1800
_last_tts_request_at = 0.0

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


NON_EDITORIAL_TITLE = re.compile(
    r"^(?:תנאי\s+ה?שימוש(?:\s+ו?מדיניות\s+ה?פרטיות)?|מדיניות\s+ה?פרטיות|"
    r"תקנון(?:\s+האתר)?|הצהרת\s+נגישות|צור\s+קשר|אודות(?:ינו)?|"
    r"terms(?:\s+of\s+(?:use|service))?|privacy\s+policy|accessibility\s+statement|contact\s+us|about\s+us)"
    r"(?:\s+(?:של\s+)?(?:אתר(?:\s+ה)?|ערוץ\s+הספורט|ספורט\s*5|"
    r"וואלה(?:\s+ספורט)?|וואן|ynet(?:\s+sport)?|sport\s*5))*$",
    re.IGNORECASE,
)
NON_EDITORIAL_PATH = re.compile(
    r"(?:^|/)(?:terms(?:-of-(?:use|service))?|privacy(?:-policy)?|accessibility|"
    r"contact(?:-us)?|about(?:-us)?)(?:/|\.aspx|\.html?$|$)", re.IGNORECASE
)

def _non_editorial_title(value):
    # Only match a standalone page heading, never a news story that mentions privacy/terms.
    value = " ".join(html.unescape(str(value or "")).split()).strip()
    value = re.split(r"\s+[|–—]\s+", value, maxsplit=1)[0].rstrip(" :.-–—")
    return bool(NON_EDITORIAL_TITLE.fullmatch(value))


def _story_filter(title="", summary="", labels=(), link=""):
    if _non_editorial_title(title) or NON_EDITORIAL_PATH.search(urlsplit(link).path):
        return "non-editorial site information"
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
    headings = [node.get_text(" ", strip=True) for node in soup.select("title, h1")[:5]]
    headings.extend(node.get("content", "") for node in soup.select('meta[property="og:title"], meta[name="twitter:title"]'))
    if any(_non_editorial_title(title) for title in headings):
        return "non-editorial site information"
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
                if _non_editorial_title(item.get("headline")):
                    return "non-editorial site information"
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
        paragraph.get_text(" ", strip=True) for paragraph in node.find_all(["p","h2","h3","blockquote"])
        if paragraph.find_parent(["aside", "figure", "footer", "header", "nav","p","h2","h3","blockquote"]) is None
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

def natural_tts_chunks(text):
    """KAV-BOT's original gTTS boundary policy, with genuine paragraph breaks."""
    cleaned = clean_for_tts(text)
    chunks = []
    for paragraph in cleaned.splitlines():
        paragraph = re.sub(r"\s+", " ", paragraph).strip()
        if not re.search(r"[א-תa-zA-Z0-9]", paragraph):
            continue
        while len(paragraph) > GTTS_CHUNK_MAX_CHARS:
            limit = GTTS_CHUNK_MAX_CHARS
            window = paragraph[:limit + 1]
            end = [m.end() for m in re.finditer(r"[.!?](?=\s)", window) if m.end() <= limit]
            comma = [m.end() for m in re.finditer(r",(?=\s)", window) if m.end() <= limit]
            if end:
                cut, boundary = end[-1], "sentence"
            elif comma:
                cut, boundary = comma[-1], "comma"
            else:
                cut, boundary = window.rfind(" ", 0, limit + 1), "word"
                if cut <= 0:
                    cut = limit
            chunk, paragraph = paragraph[:cut].strip(), paragraph[cut:].lstrip()
            if re.search(r"[א-תa-zA-Z0-9]", chunk):
                chunks.append((chunk, boundary))
        if re.search(r"[א-תa-zA-Z0-9]", paragraph):
            chunks.append((paragraph, "paragraph"))
        elif chunks:
            chunks[-1] = (chunks[-1][0], "paragraph")
    if chunks:
        chunks[-1] = (chunks[-1][0], "end")
    return chunks


def decode_mp3_to_pcm24k(mp3_path):
    result = subprocess.run(
        ["ffmpeg", "-nostdin", "-hide_banner", "-loglevel", "error", "-i", mp3_path,
         "-ar", str(PCM_SAMPLE_RATE), "-ac", "1", "-f", "s16le", "-"],
        capture_output=True, check=True, timeout=60,
    )
    samples = array("h")
    samples.frombytes(result.stdout)
    if sys.byteorder != "little":
        samples.byteswap()
    return samples


def trim_pcm_edges(samples, sr=PCM_SAMPLE_RATE, threshold=180, keep_head_ms=18, keep_tail_ms=22):
    """KAV-BOT original gTTS edge trim; retain quiet consonants and fade 4 ms."""
    n = len(samples)
    if not n:
        return samples
    win = max(1, int(sr * 0.005))
    start, end = 0, n
    for i in range(0, n, win):
        seg = samples[i:i + win]
        if max(abs(x) for x in seg) >= threshold:
            start = max(0, i - int(sr * keep_head_ms / 1000))
            break
    for i in range(n, 0, -win):
        seg = samples[max(0, i - win):i]
        if max(abs(x) for x in seg) >= threshold:
            end = min(n, i + int(sr * keep_tail_ms / 1000))
            break
    if end <= start:
        return samples
    trimmed = array("h", samples[start:end])
    fade = min(int(sr * 0.004), len(trimmed) // 4)
    if fade > 1:
        for k in range(fade):
            gain = k / fade
            trimmed[k] = round(trimmed[k] * gain)
            trimmed[-1-k] = round(trimmed[-1-k] * gain)
    return trimmed


def assemble_natural_pcm(chunks, workdir):
    combined = array("h")
    for idx, (text, boundary) in enumerate(chunks):
        mp3 = os.path.join(workdir, f"speech-{idx}.mp3")
        with open(mp3, "wb") as handle:
            handle.write(_fetch_speech_mp3(text))
        pcm = decode_mp3_to_pcm24k(mp3)
        if not pcm or max(abs(x) for x in pcm) < 80:
            raise RuntimeError("Google TTS segment has no usable speech signal")
        if boundary == "word":
            pcm = trim_pcm_edges(pcm, keep_head_ms=14, keep_tail_ms=14)
        else:
            pcm = trim_pcm_edges(pcm, keep_head_ms=18, keep_tail_ms=22)
        combined.extend(pcm)
        if idx < len(chunks) - 1:
            pause_ms = {"word": WORD_STITCH_MS, "comma": COMMA_PAUSE_MS,
                        "sentence": SENTENCE_PAUSE_MS, "paragraph": SENTENCE_PAUSE_MS}[boundary]
            combined.extend([0] * int(PCM_SAMPLE_RATE * pause_ms / 1000))
    if len(combined) < PCM_SAMPLE_RATE // 10:
        raise RuntimeError("Combined PCM audio is unexpectedly short")
    return combined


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
    tts = gTTS(text=text, lang="iw", timeout=(10, 60), tokenizer_func=lambda s: [s], pre_processor_funcs=[])
    tts.GOOGLE_TTS_MAX_CHARS = GTTS_API_MAX_CHARS
    stream = iter(tts.stream())
    audio = bytearray()
    expected=len(tts.get_bodies())
    received=0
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
        received+=1
        audio.extend(chunk)
    if received!=expected:
        raise RuntimeError("Google gTTS returned incomplete audio")
    if not audio:
        raise RuntimeError("Google gTTS returned no audio data")
    return bytes(audio)


def generate_structured_audio(text, output_file):
    chunks = natural_tts_chunks(text)
    if not chunks:
        logger.warning("  -> No readable text (Hebrew/English) found after cleaning. Skipping.")
        return False

    # Join decoded PCM rather than inserting MP3 silence between every clause.
    # Preserve original provider, rate-limit policy, speed, and telephone EQ.
    with tempfile.TemporaryDirectory(prefix="sport-tts-") as workdir:
        speech_file = os.path.join(workdir, "joined.wav")
        output_dir = os.path.dirname(os.path.abspath(output_file))
        # Keep the output temp file on the output filesystem for atomic publish.
        with tempfile.NamedTemporaryFile(prefix=".sport-tts-", suffix=".wav",
                                         dir=output_dir, delete=False) as target:
            temp_output = target.name
        try:
            combined = assemble_natural_pcm(chunks, workdir)
            if sys.byteorder != "little":
                combined.byteswap()
            with wave.open(speech_file, "wb") as joined:
                joined.setnchannels(1)
                joined.setsampwidth(2)
                joined.setframerate(PCM_SAMPLE_RATE)
                joined.writeframes(combined.tobytes())
            subprocess.run(
                [
                    "ffmpeg", "-y", "-i", speech_file,
                "-filter:a", ("afade=t=in:st=0:d=0.005,apad=pad_dur=0.15,aresample=8000,aformat=sample_fmts=s16,"
                             "highpass=f=200:p=2,equalizer=f=265:t=q:w=1:g=-4,aformat=sample_fmts=s16,"
                             "afftdn=nr=4:nf=-54:tn=0:gs=5,equalizer=f=320:t=q:w=1.4:g=-1.3,"
                             "aformat=sample_fmts=s16,asetpts=PTS-STARTPTS,"
                             f"apad=pad_len=200,atempo={SPEECH_SPEED},aformat=sample_fmts=s16,"
                             "highpass=f=240:p=2,lowpass=f=3450:p=2,"
                             "agate=threshold=0.0025:ratio=1.8:attack=2:release=90:range=0.35"),
                    "-ar", "8000", "-ac", "1", "-vn", "-c:a", "pcm_s16le", temp_output,
                ],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180,
            )
            soften_phone_audio(temp_output)
            with wave.open(temp_output, "rb") as verified:
                if verified.getnframes() <= 0 or verified.getframerate() != 8000 or verified.getnchannels() != 1 or verified.getsampwidth() != 2:
                    raise RuntimeError("Invalid phone narration WAV")
            os.replace(temp_output, output_file)
            return True
        finally:
            if os.path.exists(temp_output):
                os.remove(temp_output)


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


SPORT_KEEP_RECENT = MAX_FILES_PER_FOLDER
SPORT_RENUMBER_THRESHOLD = 700
SPORT_ROLLOVER_THRESHOLD = 950
SPORT_FOLDERS = {("3", "2", str(i)) for i in range(1, 6)}
SPORT_MAINTENANCE_FILE = os.path.join(STATE_DIR, "last_sport_maintenance.json")
_sports_maintenance_next = 0.0


def _sport_folder(path):
    parts = _yemot_path_parts(path)
    if parts not in SPORT_FOLDERS:
        raise ValueError("Refusing sports retention outside the approved five folders")
    return "ivr2:" + "/".join(parts) + "/"


def _sport_directory(folder, token):
    folder = _sport_folder(folder)
    resp = requests.post(YEMOT_LIST_URL, data={"path": folder}, headers=_yemot_headers(token), timeout=(8, 60))
    resp.raise_for_status()
    d=resp.json()
    if d.get("responseStatus")!="OK" or _yemot_path_parts(d.get("thisPath")) != _yemot_path_parts(folder) or not isinstance(d.get("files"),list):
        raise RuntimeError(f"Directory listing not confirmed: {str(d.get('responseStatus','unknown'))[:24]} / code {d.get('messageCode','unknown')}")
    return {f["name"]:f for f in d["files"] if isinstance(f,dict)
            and isinstance(f.get("name"),str) and f.get("exists",True)}


def _sport_numbered(files):
    result=[(int(name.split(".")[0]),name) for name in files
            if re.fullmatch(r"\d+\.wav",name,re.IGNORECASE)]
    result.sort()
    # Ambiguous duplicate numeric slots must not be moved or deleted.
    if len({num for num,_ in result}) != len(result):
        raise RuntimeError("Duplicated numeric WAV slot; retention skipped")
    return result


def _sport_file_action(token,action,paths,target=None):
    for path in paths + ([target] if target else []):
        parts=_yemot_path_parts(path)
        if parts[:-1] not in SPORT_FOLDERS or not re.fullmatch(r"\d+\.wav",parts[-1],re.IGNORECASE):
            raise ValueError("Non-article path rejected")
    if target and _yemot_path_parts(target)[:-1] != _yemot_path_parts(paths[0])[:-1]:
        raise ValueError("Cross-folder move refused")
    if any(_yemot_path_parts(p)[:-1] != _yemot_path_parts(paths[0])[:-1] for p in paths):
        raise ValueError("Mixed-folder batch refused")
    payload={"action":action}
    payload.update({f"what{i}":path for i,path in enumerate(paths)})
    if target:
        payload["target"]=target
    r=requests.post(YEMOT_FILE_ACTION_URL,data=payload,headers=_yemot_headers(token),timeout=(8,90))
    r.raise_for_status()
    d=r.json()
    return d if isinstance(d,dict) else {}


def _sport_retention(folder, token, *, nightly=False):
    """Keep at most 150 newest numbered article recordings after uploads, plus a daily safeguard.
    At slot 950 the same rollover executes immediately. Only numeric WAVs are eligible.
    """
    folder=_sport_folder(folder)
    files=_sport_directory(folder,token)
    numbered=_sport_numbered(files)
    if not numbered:
        return True
    high=numbered[-1][0]
    if nightly:
        if len(numbered)<=SPORT_KEEP_RECENT and high<SPORT_RENUMBER_THRESHOLD:
            return True
    elif len(numbered)<=SPORT_KEEP_RECENT and high<SPORT_ROLLOVER_THRESHOLD-1:
        return True
    keep=numbered[-SPORT_KEEP_RECENT:]
    keep_names={name for _,name in keep}
    old=[name for _,name in numbered if name not in keep_names]
    protected={n:_yemot_audio_identity(f) for n,f in files.items()
               if not re.fullmatch(r"\d+\.wav",n,re.IGNORECASE)}
    for i in range(0,len(old),15):
        batch=old[i:i+15]
        # Do not delete a name that was overwritten after the original listing.
        current=_sport_directory(folder,token)
        safe=[n for n in batch if _yemot_audio_identity(files[n])
              and n in current and _yemot_audio_identity(current[n])==_yemot_audio_identity(files[n])]
        if safe:
            try:
                result=_sport_file_action(token,"delete",[folder+n for n in safe])
                if result.get("responseStatus")!="OK":
                    logger.warning("Sports retention: deletion batch not fully confirmed in %s",folder)
                    return False
            except Exception as e:
                logger.warning("Sports retention: batch error %s (%s)",folder,_yemot_request_error(e))
                return False
    current=_sport_directory(folder,token)
    if any(n in current for n in old):
        logger.warning("Sports retention: old audio remains in %s; no renumbering attempted.",folder)
        return False
    # New external uploads or modified files abort renumbering instead of risking collisions.
    current_numbered=_sport_numbered(current)
    if set(n for _,n in current_numbered)!=keep_names:
        logger.warning("Sports retention: folder changed during cleanup %s; no renumbering attempted.",folder)
        return False
    if any(_yemot_audio_identity(files[n])!=_yemot_audio_identity(current[n]) for n in keep_names):
        logger.warning("Sports retention: a kept recording changed in %s; skipped moves.",folder)
        return False
    should_renumber=high>=SPORT_RENUMBER_THRESHOLD
    if should_renumber:
        occupied=set(current)
        for slot,(_,name) in enumerate(keep):
            dest=f"{slot:03d}.wav"
            if name==dest:
                continue
            # Never overwrite a surviving recording or a protected filename.
            if dest in occupied:
                logger.warning("Sports retention: occupied target in %s; stopping safely.",folder)
                return False
            try:
                d=_sport_file_action(token,"move",[folder+name],target=folder+dest)
                reports=d.get("reports") or []
                if d.get("responseStatus")!="OK" or d.get("success") is False or any(
                    isinstance(report,dict) and report.get("success") is False for report in reports
                ):
                    logger.warning("Sports retention: move not confirmed in %s; original retained.",folder)
                    return False
            except Exception as e:
                logger.warning("Sports retention: move failed in %s (%s); original retained.",folder,_yemot_request_error(e))
                return False
            occupied.remove(name);occupied.add(dest)
    final=_sport_directory(folder,token)
    final_wavs=_sport_numbered(final)
    protected_ok=all(name in final and _yemot_audio_identity(final[name])==identity for name,identity in protected.items())
    expected_names={f"{i:03d}.wav" for i in range(len(keep))} if should_renumber else keep_names
    expected_sizes={f"{i:03d}.wav" if should_renumber else name: str(files[name].get("size",""))
                    for i,(_,name) in enumerate(keep)}
    sizes_ok=all(name in final and str(final[name].get("size",""))==size
                 for name,size in expected_sizes.items())
    if not protected_ok or not sizes_ok or set(n for _,n in final_wavs)!=expected_names:
        logger.warning("Sports retention: final verification not confirmed in %s.",folder)
        return False
    logger.info("Sports retention verified: %s, before=%d, deleted=%d, kept=%d, renumbered=%s",
                folder,len(numbered),len(old),len(keep),should_renumber)
    return True


def cleanup_yemot_folder(yemot_path, upload_response, token):
    """After a confirmed upload, enforce the 150-file cap and slot limit. Never touch other folders."""
    try:
        _sport_retention(yemot_path,token,nightly=False)
    except Exception as e:
        logger.warning("Sports retention failed (%s); upload already confirmed.",_yemot_request_error(e))


def _sports_nightly_if_due():
    global _sports_maintenance_next
    if DRY_RUN or not YEMOT_TOKEN:
        return
    now=time.time()
    if now<_sports_maintenance_next:
        return
    # The free server may cold-start; a successful sweep is idempotent if state is lost.
    from zoneinfo import ZoneInfo
    from datetime import datetime
    local=datetime.now(ZoneInfo("Asia/Jerusalem"))
    _sports_maintenance_next=now+600
    if not 5<=local.hour<=9:
        return
    today=local.date().isoformat()
    saved=load_json(SPORT_MAINTENANCE_FILE,{})
    if isinstance(saved,dict) and saved.get("last_completed")==today:
        return
    try:
        token=get_yemot_token()
        ok=True
        for i in range(1,6):
            ok=_sport_retention(f"ivr2:3/2/{i}/",token,nightly=True) and ok
        if ok:
            save_json(SPORT_MAINTENANCE_FILE,{"last_completed":today})
            logger.info("Sports nightly retention complete: five sports folders verified.")
    except Exception as e:
        logger.warning("Sports nightly retention will retry later (%s)",_yemot_request_error(e))

def upload_to_yemot(file_path, yemot_path):
    global _CACHED_YEMOT_TOKEN
    yemot_path = _sport_folder(yemot_path)
    token = get_yemot_token()
    with open(file_path, "rb") as f:
        files = {"file": (os.path.basename(file_path), f, "audio/wav")}
        params = {"path": yemot_path, "convertAudio": "1", "autoNumbering": "true"}
        try:
            r = requests.post(YEMOT_API_URL, params=params, files=files, headers=_yemot_headers(token), timeout=(15, 240))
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


def reset_bootstrap_on_update(state, revision, preserve=False):
    if state.get("bootstrap_revision") != revision:
        state["bootstrap_revision"] = revision
        if not preserve:
            state["bootstrapped_feeds"] = []
            state["bootstrap_complete"] = False
        logger.info("New code/feed revision: existing source checkpoints %s.", "preserved" if preserve else "reset")


def update_revision():
    digest = hashlib.sha256()
    for path in (__file__, FEEDS_FILE):
        with open(path, "rb") as handle:
            digest.update(handle.read())
    return digest.hexdigest()


def uploaded_article_was_seen(state, name, title, link):
    keys = state.get("uploaded_article_keys", {}).get(name, [])
    return bool(set(article_identity_keys(title, link)).intersection(keys))


def remember_uploaded_article(state, name, title, link):
    keys = state.setdefault("uploaded_article_keys", {}).setdefault(name, [])
    for key in article_identity_keys(title, link):
        if key not in keys:
            keys.append(key)
    if len(keys) > MAX_ARTICLE_KEYS_PER_FEED:
        del keys[:-MAX_ARTICLE_KEYS_PER_FEED]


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
        "entry": {key: normalized["entry"].get(key, "") for key in ("id", "link", "title")},
        "guid": normalized["guid"],
        "published_epoch": normalized.get("published_epoch"),
        "attempts": 0,
        "detected_epoch": int(time.time()),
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


def scheduled_priority(item):
    # Latest publication first; for RSS without timestamps, latest feed index first.
    epoch = item.get("published_epoch")
    return (epoch is not None, epoch or 0, -item.get("index", 0))


def trim_scheduled_pending(queue, state=None):
    """Keep a bounded backlog; the 15-item run cap must not discard normal pending work."""
    if len(queue) <= SCHEDULED_PENDING_LIMIT:
        return 0
    queue.sort(key=scheduled_priority, reverse=True)
    dropped = len(queue) - SCHEDULED_PENDING_LIMIT
    if state is not None:
        ledger=state.setdefault("scheduled_deferred",[])
        now=int(time.time())
        ledger.extend(dict(item,deferred_epoch=now,deferred_reason="queue-cap") for item in queue[SCHEDULED_PENDING_LIMIT:])
        state["scheduled_deferred"]=ledger[-150:]
    del queue[SCHEDULED_PENDING_LIMIT:]
    logger.warning("Scheduled backlog safety trim: discarded %d oldest waiting articles.", dropped)
    return dropped


def scheduled_next_index(queue, per_feed):
    """Prefer up to three per source, then use any spare capacity for busy sources."""
    eligible = [i for i, item in enumerate(queue)
                if per_feed.get(item.get("feed_cfg", {}).get("name"), 0) < QUEUE_KEEP_AFTER_TRIM]
    return max(eligible or range(len(queue)), key=lambda i: scheduled_priority(queue[i]))


def recent_unuploaded_entry(item, now, lookback=ARTICLE_LOOKBACK_SECONDS):
    """A known publication time must fall within the 35-minute recovery window."""
    published = item.get("published_epoch")
    return published is not None and now - lookback <= published <= now + 120


def scheduled_terminal_seen(state, name, title, link):
    return bool(set(article_identity_keys(title, link)).intersection(
        state.get("scheduled_terminal_keys", {}).get(name, [])))


def remember_scheduled_terminal(state, name, title, link):
    keys = state.setdefault("scheduled_terminal_keys", {}).setdefault(name, [])
    for key in article_identity_keys(title, link):
        if key not in keys:
            keys.append(key)
    if len(keys) > MAX_ARTICLE_KEYS_PER_FEED:
        del keys[:-MAX_ARTICLE_KEYS_PER_FEED]


def scan_and_enqueue(state, snapshots, feed_configs, once=False):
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
    now = int(time.time())
    gaps = state.setdefault("source_gap_since", {})
    if once and now-state.get("last_scan_at", now)>ARTICLE_LOOKBACK_SECONDS:
        for name in bootstrapped:
            gaps.setdefault(name,state["last_scan_at"])

    for feed_order, feed_cfg in enumerate(feed_configs):
        name = feed_cfg["name"]
        snapshot = snapshot_by_name.get(name)
        if not snapshot or not snapshot.get("ok"):
            if once: gaps.setdefault(name,now)
            continue
        lookback = min(150*60, ARTICLE_LOOKBACK_SECONDS+max(0,now-gaps[name])) if once and name in gaps else ARTICLE_LOOKBACK_SECONDS
        gaps.pop(name,None)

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
            # Choose the latest article not known to have been uploaded previously.
            # Older seen-but-not-uploaded items are eligible only for this one-time update.
            ordered = sorted(entries, key=lambda item: (
                item.get("published_epoch") is not None,
                item.get("published_epoch") or 0, -item.get("index", 0)), reverse=True)
            pending = [*state.get("queue", []), *state.get("retry_queue", [])]
            if state.get("in_flight"):
                pending.append(state["in_flight"])
            pending_keys = set()
            for queued in pending:
                if queued.get("feed_cfg", {}).get("name") == name:
                    ent=queued.get("entry", {})
                    pending_keys.update(article_identity_keys(ent.get("title", ""), ent.get("link", "")))
            newest = next((item for item in ordered if
                not uploaded_article_was_seen(state, name, item["entry"].get("title", ""), item["entry"].get("link", ""))
                and not manual_article_was_uploaded(state, name, item["entry"].get("title", ""), item["entry"].get("link", ""))
                and not scheduled_terminal_seen(state, name, item["entry"].get("title", ""), item["entry"].get("link", ""))
                and not pending_keys.intersection(article_identity_keys(item["entry"].get("title", ""), item["entry"].get("link", "")))
            ), None)
            for item in entries:
                remember_guid(state, name, item["guid"])
                remember_feed_article(state, name, item["entry"].get("title", ""), item["entry"].get("link", ""))
            if newest is not None:
                candidates.append({
                    **make_queue_item(feed_cfg, newest),
                    "feed_order": feed_order,
                    "index": newest.get("index", 0),
                })
                logger.info("  [%s] Update bootstrap: one article selected: %s",name,newest["entry"].get("title", "")[:100])
            else:
                logger.info("  [%s] Update bootstrap: no unuploaded article available; no duplicate created.",name)
            bootstrapped.add(name)
            continue

        seen_before = set(state["seen_guids"].get(name, []))
        seen_this_scan = set()
        pending_keys = set()
        pending_guids = set()
        if once:
            pending = [*state.get("queue", []), *state.get("retry_queue", [])]
            if state.get("in_flight"):
                pending.append(state["in_flight"])
            for queued in pending:
                if queued.get("feed_cfg", {}).get("name") == name:
                    ent = queued.get("entry", {})
                    pending_keys.update(article_identity_keys(ent.get("title", ""), ent.get("link", "")))
                    pending_guids.add(queued.get("guid"))
        new_for_feed = 0
        for item in entries:
            guid = item["guid"]
            title = item["entry"].get("title", "")
            link = item["entry"].get("link", "")
            if guid in seen_this_scan:
                continue
            recovery = once and recent_unuploaded_entry(item, now,lookback)
            if once and item.get("published_epoch") is not None and not recovery:
                continue
            if once and (guid in pending_guids or pending_keys.intersection(article_identity_keys(title, link))
                          or uploaded_article_was_seen(state, name, title, link)
                          or scheduled_terminal_seen(state, name, title, link)):
                continue
            if not recovery and guid in seen_before:
                continue

            # Recent dated items may have been seen but not uploaded (bootstrap or missed run).
            # Undated items still require a genuinely new identity.
            if not recovery and feed_article_was_seen(state, name, title, link):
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
            if once:
                pending_keys.update(article_identity_keys(title, link))
                pending_guids.add(guid)
            remember_guid(state, name, guid)
            remember_feed_article(state, name, title, link)
            new_for_feed += 1
        if new_for_feed:
            new_counts[name] = new_for_feed

    if once: state["last_scan_at"]=now
    state["bootstrapped_feeds"] = sorted(bootstrapped)
    configured_names = {cfg["name"] for cfg in feed_configs}
    state["bootstrap_complete"] = configured_names.issubset(bootstrapped)

    candidates.sort(key=sort_candidate_key)
    queue = state.setdefault("queue", [])
    queue.extend(candidates)
    dropped_count = trim_waiting_queue(queue) if not once else trim_scheduled_pending(queue,state)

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
        if re.search(r"\bחידון(?:\s+מיוחד)?\s*[.!?]?$", entry.get("title","")):
            logger.info("Interactive quiz without full article: filtered [%s]",display_name)
            return "filtered"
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


async def scanner_loop(state, state_lock, feed_configs, once=False):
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
                result = scan_and_enqueue(state, snapshots, feed_configs, once=once)
                result["manual_sync"] = manual_sync
                save_json(STATE_FILE, state)
                log_scan_summary(scan_number, snapshots, result, state, len(feed_configs))
        except Exception as e:
            logger.exception("Scanner error on scan #%s: %s",scan_number,type(e).__name__)
            if once:
                raise
        if once:
            return

        # קצב לפי תחילת סריקה; אם סריקה ארכה מעל 30 שניות, הבאה תתחיל מיד.
        next_scan_at += SCAN_INTERVAL_SECONDS
        delay = next_scan_at - loop.time()
        if delay <= 0:
            next_scan_at = loop.time()
            delay = 0
        await asyncio.sleep(delay)


async def choose_next_work(state, state_lock, per_feed=None, remaining=MAX_QUEUE_SIZE):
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
        if per_feed is not None and (queue or due_indices):
            def name(p): return p[1].get("feed_cfg",{}).get("name","")
            pool=[("queue",x) for x in queue]+[("retry",retry_queue[i]) for i in due_indices]
            virtual=dict(per_feed); selected=[]
            while pool and len(selected)<remaining:
                preferred=[p for p in pool if virtual.get(name(p),0)<QUEUE_KEEP_AFTER_TRIM]
                p=max(preferred or pool,key=lambda p:scheduled_priority(p[1]))
                selected.append(p); pool.remove(p); virtual[name(p)]=virtual.get(name(p),0)+1
            if not selected: return None,len(queue),False
            route=name(selected[0])
            k,item=min((p for p in selected if name(p)==route),key=lambda p:scheduled_priority(p[1]))
            is_retry=k=="retry"
            (retry_queue if is_retry else queue).remove(item)
            item.pop("retry_after_epoch",None)
            item["is_retry"]=is_retry
        elif select_retry:
            item = retry_queue.pop(due_index)
            item.pop("retry_after_epoch", None)
            is_retry = True
            item["is_retry"] = True
        elif queue:
            item = queue.pop(0 if per_feed is None else scheduled_next_index(queue, per_feed))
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


async def worker_loop(state, state_lock, once=False, deadline=None):
    """עובד יחיד: כתבה אחת בכל פעם; כישלון עובר לניסיון חוזר מתוזמן ולא תוקע את כל התור."""
    if deadline is None:
        deadline = time.monotonic() + SCHEDULED_WORK_SECONDS if once else float("inf")
    attempted = 0
    per_feed = {} if once else None
    while True:
        try:
            if once and (attempted >= MAX_QUEUE_SIZE or time.monotonic() >= deadline):
                logger.info("Batch budget reached; pending work saved for the next run.")
                return
            await asyncio.to_thread(_sports_nightly_if_due)
            item, waiting, is_retry = await choose_next_work(state, state_lock, per_feed, MAX_QUEUE_SIZE-attempted)
            if item is None:
                if once:
                    return
                await asyncio.sleep(1)
                continue
            attempted += 1

            feed_cfg = item.get("feed_cfg", {})
            if per_feed is not None:
                name = feed_cfg.get("name")
                per_feed[name] = per_feed.get(name, 0) + 1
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
                if process_result == "uploaded":
                    ent=item.get("entry", {})
                    remember_uploaded_article(state,feed_cfg.get("name","unknown"),ent.get("title",""),ent.get("link",""))
                if once and process_result in ("filtered", "manual_duplicate"):
                    ent = item.get("entry", {})
                    remember_scheduled_terminal(state, feed_cfg.get("name", "unknown"), ent.get("title", ""), ent.get("link", ""))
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
            if not once:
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
                    active["last_error"] = type(e).__name__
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
                    f"{title} | {type(e).__name__}"
                )
            await asyncio.sleep(1)


async def main_loop(once=False):
    batch_deadline = time.monotonic() + SCHEDULED_WORK_SECONDS if once else None
    logger.info("=== BOT STARTED: NO GOOGLE NEWS, MANUAL DEDUPE, %s ===", "SCHEDULED NEWEST-FIRST" if once else "FIFO QUEUE, 30-SECOND SCAN")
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
        logger.error("Yemot credentials are missing.")
        if once:
            raise RuntimeError("Missing Yemot credentials")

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
    if not isinstance(state.get("uploaded_article_keys"), dict):
        # During the initial migration the existing feed keys are the confirmed Render upload titles.
        state["uploaded_article_keys"] = copy.deepcopy(state["feed_article_keys"]) if not state.get("bootstrapped_feeds") else {}
    reset_bootstrap_on_update(state, update_revision(), preserve=once)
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
        if once:
            now=int(time.time())
            deferred=state.setdefault("scheduled_deferred",[])
            for key in ("queue","retry_queue"):
                active=[]
                for item in state[key]:
                    detected=item.get("detected_epoch") or item.get("published_epoch") or now
                    item.setdefault("detected_epoch",detected)
                    if now-detected>150*60:
                        deferred.append(dict(item,deferred_epoch=now,deferred_reason="pending-expired"))
                        logger.warning("Deferred stale %s: %s",key,item.get("entry",{}).get("title","")[:80])
                    else:
                        active.append(item)
                state[key]=active
            state["scheduled_deferred"]=deferred[-150:]
            trim_scheduled_pending(state["queue"],state)
        else:
            trim_waiting_queue(state["queue"])
        save_json(STATE_FILE, state)

    logger.info(
        f"Startup state: waiting={len(state.get('queue', []))} | "
        f"retry pending={len(state.get('retry_queue', []))} | "
        f"active={'yes' if state.get('in_flight') else 'no'} | "
        f"bootstrapped={len(state.get('bootstrapped_feeds', []))}/{len(feeds)}"
    )

    if once:
        if not DRY_RUN:
            # Read-only authentication check before any article uploads or retention.
            try:
                token = await asyncio.to_thread(get_yemot_token)
                await asyncio.to_thread(_sport_directory, "ivr2:3/2/5/", token)
            except Exception as exc:
                detail = str(exc) if isinstance(exc, RuntimeError) and str(exc).startswith("Directory listing not confirmed:") else _yemot_request_error(exc)
                raise RuntimeError(f"Yemot read-only credential check failed: {detail}") from None
            logger.info("Yemot read-only credential check passed.")
        await scanner_loop(state, state_lock, feeds, once=True)
        await worker_loop(state, state_lock, once=True, deadline=batch_deadline)
        logger.info("SCHEDULED BATCH COMPLETE | waiting=%d | retry pending=%d",len(state.get("queue",[])),len(state.get("retry_queue",[])))
    else:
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
            response = requests.post(YEMOT_LIST_URL, data={"path": path}, headers=_yemot_headers(get_yemot_token()),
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
    parser.add_argument("--once", action="store_true", help="One scan and bounded queue processing, then exit")
    args = parser.parse_args()
    if args.check_feed:
        sys.exit(check_feed(args.check_feed, args.check_yemot))
    if args.check_yemot:
        parser.error("--check-yemot requires --check-feed")
    if args.once:
        asyncio.run(main_loop(once=True))
    elif os.environ.get("RENDER_SERVICE_TYPE") == "web" and not args.worker:
        from keep_alive import run_web_service

        run_web_service()
    else:
        asyncio.run(main_loop())





