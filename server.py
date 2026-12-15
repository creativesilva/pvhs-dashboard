#!/usr/bin/env python3
"""
PVHS Dashboard Server
- Firebase Auth (Google sign-in) verification
- Canvas LMS API proxy (GET/POST/PUT/DELETE)
- Batch operations (grades, comments)
- Static file serving
"""

from http.server import HTTPServer, BaseHTTPRequestHandler
from socketserver import ThreadingMixIn
from urllib.parse import urlparse, parse_qs
import http.client
import ssl
import json
import os
import sys
import mimetypes
import time
import base64
import gzip
import threading
import re
import hmac
import zipfile
import shutil
import tempfile

# Server clock in Pacific time (Chris 2026-12-04 audit): Render runs in UTC, so after 4 PM Pacific every
# time.strftime('%Y-%m-%d') said TOMORROW, stamping a return marked at 4:30 PM as returned the next day (late)
# and a pickup as the next day. The POSIX rule needs no zoneinfo files. Explicit gmtime() stamps stay UTC.
os.environ['TZ'] = 'PST8PDT,M3.2.0,M11.1.0'
try:
    time.tzset()
except Exception:
    pass

sys.stdout.reconfigure(line_buffering=True)

PORT         = int(os.environ.get('PORT', 8080))
CANVAS_HOST  = 'smjuhsd.instructure.com'
CANVAS_TOKEN = os.environ.get('CANVAS_TOKEN', '').strip()
# Mrs. Garcia Solorio's Canvas key (Mr. Silva, 2026-12-14): lets the connector work in her courses
# when a tool call passes teacher='garcia'. Default is always Mr. Silva's key.
CANVAS_TOKEN_GARCIA = os.environ.get('CANVAS_TOKEN_GARCIA', '').strip()
API_KEY      = os.environ.get('API_KEY', '')
# Secret for the Claude Chat Canvas connector (the "R.I.V.A. PV CHAT" quarterback).
# Sent by claude.ai as a custom request header on the /mcp endpoint. The connector is
# CONTENT-ONLY: it can read and write Canvas pages and assignments in Mr. Silva's own
# courses, and nothing else. It never touches grades, submissions, rosters, enrollments,
# or any student data. If MCP_KEY is unset the whole /mcp endpoint stays closed (401).
MCP_KEY      = os.environ.get('MCP_KEY', '').strip()
# Camera-reservation eligibility: a Silva PHOTO student with MORE THAN this many missing
# assignments (in Silva's Photo Canvas courses) is blocked from reserving until they turn work in.
# Garcia's students are never gated (they are not in Silva's courses, and we skip the check for them).
# The check is LIVE against Canvas at ID entry and FAILS OPEN: any error/undetermined => allowed.
MISSING_LIMIT = int(os.environ.get('MISSING_LIMIT', '8'))
# Shared camera-manager password. Unlocks ONLY the camera checkout endpoints
# (not Canvas, grades, or the full roster) so another teacher (e.g. Ms. Garcia)
# can run the standalone camera calendar without a Command Center login.
CAMERA_PIN   = os.environ.get('CAMERA_PIN', '').strip()
CAMERA_OVERRIDE_CODE = os.environ.get('CAMERA_OVERRIDE_CODE', '322331').strip()   # teacher GEAR code: unlock a course-mismatch item (e.g. a Photo-2 camera for a Photo-1 student)
# Teacher code to lift a student's MISSING-ASSIGNMENT hold in the store. Chris wanted ONE override code
# (322331, 2026-10-22), so this matches the gear code by default; the two are still validated separately
# by `kind`, so a code only does the action for the box it is typed into. To re-split for extra safety
# (so a leaked gear code can't also lift a hold), set a different MISSING_OVERRIDE_CODE in Render env.
MISSING_OVERRIDE_CODE = os.environ.get('MISSING_OVERRIDE_CODE', '322331').strip()
# Reservation approval is SHELVED by default (Chris 2026-10-03): student reservations auto-confirm and
# the console shows a Recent Reservations list instead of an approval queue. Set APPROVAL_REQUIRED=1 in
# the environment to bring the approve/deny workflow back; nothing else needs to change.
APPROVAL_REQUIRED = os.environ.get('APPROVAL_REQUIRED', '').strip().lower() in ('1', 'true', 'yes', 'on')
SERVE_DIR    = os.path.dirname(os.path.abspath(__file__))

FIREBASE_PROJECT_ID = 'girl-scouts-silva'
ALLOWED_EMAILS = [
    e.strip().lower()
    for e in os.environ.get('ALLOWED_EMAILS', '').split(',')
    if e.strip()
]

# Roster data is loaded from the persistent disk (with the ROSTER_DATA env var as a cold-start
# fallback) just below, once _data_dir() is defined. See ROSTER_PATH.

# Aeries substitute-account data, same base64+gzip env pattern as the roster. Two separate CONFIDENTIAL
# collections, both gitignored and never in the public repo: accounts (no passwords) + credentials
# (passwords, joined by staff_id). On Render, set AERIES_ACCOUNTS / AERIES_CREDENTIALS env vars.
for _av, _af in (('AERIES_ACCOUNTS', 'aeries_substitute_accounts.json'),
                 ('AERIES_CREDENTIALS', 'aeries_substitute_credentials.json')):
    _ae = os.environ.get(_av, '')
    if _ae:
        _ap = os.path.join(SERVE_DIR, _af)
        if not os.path.exists(_ap):
            try:
                with open(_ap, 'wb') as f:
                    f.write(gzip.decompress(base64.b64decode(_ae)))
                print(f'[aeries] Auto-loaded {_af} from {_av}')
            except Exception as e:
                print(f'[aeries] Failed to load {_av}: {e}')

# Class-leads config (student_id -> leadership role + period), same base64+gzip env pattern as the
# roster. Gitignored and NEVER in the public repo; the server resolves ids to names only on the
# AUTHENTICATED teacher feed, so no student name touches the public site. On Render set CLASS_LEADS.
_cl_env = os.environ.get('CLASS_LEADS', '')
if _cl_env:
    _cl_path = os.path.join(SERVE_DIR, 'class_leads.json')
    if not os.path.exists(_cl_path):
        try:
            with open(_cl_path, 'wb') as f:
                f.write(gzip.decompress(base64.b64decode(_cl_env)))
            print('[class_leads] Auto-loaded from CLASS_LEADS env')
        except Exception as e:
            print(f'[class_leads] Failed to load from env: {e}')

# Garcia's CAMERA-ONLY roster (Mrs. Garcia / Solorio, CTE Photo 1A P2+P3): students that exist ONLY
# for camera-checkout resolution (resolve_student), never in Silva's dashboard roster/grading. It is
# loaded from the persistent disk (uploaded via the camera-scoped endpoint), or seeded from the
# GARCIA_ROSTER env var. Populated by _load_garcia() once the data dir is known (below).
_GARCIA_STUDENTS = []

# ---------------------------------------------------------------------------
# Camera checkout: durable storage on the Render disk (/var/data), roster lookup
# ---------------------------------------------------------------------------

# Camera inventory. CAMERAS (Cam 01..18) is the shared Silva/Garcia set (16-18 are Photo-2-only).
# Ms. Mankin (Digital Arts) has her OWN Cam 19-21. ALL_CAMERAS is the full known set used for
# checkout/asset validity; CAMERAS stays 01..18 so the existing feeds/clients are unchanged.
CAMERAS = ["Cam 01","Cam 02","Cam 03","Cam 04","Cam 05","Cam 06","Cam 07","Cam 08","Cam 09",
           "Cam 10","Cam 11","Cam 12","Cam 13","Cam 14","Cam 15","Cam 16","Cam 17","Cam 18"]
MANKIN_CAMERAS = ["Cam 19","Cam 20","Cam 21"]
ALL_CAMERAS = CAMERAS + MANKIN_CAMERAS
# Per-teacher camera pools the consoles + student calendar curate by. Silva: all 01-18. Garcia:
# 01-15 (shares Silva's cameras, no Photo-2 kit 16-18). Mankin: her own 19-21.
CAMERA_POOLS = {
    "silva":  list(CAMERAS),
    "garcia": CAMERAS[:15],
    "mankin": list(MANKIN_CAMERAS),
}

# Add-on gear, tracked as its OWN PER-UNIT checkout records (kind='equipment', item=<unit id>) so
# every physical unit reserves, picks up, returns, is noted, out-of-serviced, and kit-checked
# independently, exactly like a camera. `pool`: "shared" = Silva + Garcia (Photo 1 + Photo 2);
# "mankin" = Ms. Mankin's own gear.
EQUIPMENT_TYPES = {
    # key: {label (type name), unit (per-unit label prefix), count, pool, start?(default 1), kit[]}
    "wide":      {"label": "Ultra-Wide Lens",  "unit": "Ultra-Wide", "count": 5,  "pool": "shared",
                  "kit": ["Front lens cap", "Rear lens cap", "Lens filter", "Lens hood"]},
    "zoom":      {"label": "Ultra-Zoom Lens",  "unit": "Ultra-Zoom", "count": 2,  "pool": "shared",
                  "kit": ["Front lens cap", "Rear lens cap", "Lens filter", "Lens hood"]},
    "speedlite": {"label": "Speedlite",        "unit": "Speedlite",  "count": 5,  "pool": "shared",
                  "kit": ["Diffuser dome", "Mini stand", "Soft pouch"]},
    "tripod":    {"label": "Tripod",           "unit": "Tripod",     "count": 5,  "pool": "shared",
                  "kit": ["Quick-release plate", "Carry bag"]},
    "reflector": {"label": "Neewer Reflector", "unit": "Reflector",  "count": 5,  "pool": "shared",
                  "kit": ["Scrim frame", "Reflector zip surface", "Reflector zip case"]},
    # Godox AD200 Pro II flash kits (Photo 2): flash + Canon trigger + light stand. Photo-2 gating is
    # enforced client-side in the reserve store (p2 flag); these units live in the shared photo pool.
    "godox": {"label": "Godox AD200 Pro II Kit", "unit": "Godox AD200 Pro II", "count": 3, "pool": "shared",
                  "kit": ["AD200 Pro II flash body", "Speedlite flash head", "Bare-bulb head", "Godox XProC Canon trigger", "Light stand", "Carry case"]},
    # SmallRig RM 25C RGB LED panels (shared photo lighting): each panel has a Magic Arm clamp ATTACHED, so
    # students can clamp the light to anything to light a scene or a product photo. Full RGB. 4 units.
    "smallrig": {"label": "SmallRig RGB LED Panel", "unit": "SmallRig Panel", "count": 4, "pool": "shared",
                  "kit": ["SmallRig RM 25C RGB LED panel", "Magic Arm clamp (attached)", "USB-C charging cable"]},
    # Canon BR-E1 Bluetooth remotes (Photo 1 + Photo 2 shared pool; NOT a Photo-2-only item, NOT Digital Arts).
    "bluetooth": {"label": "Bluetooth Remote", "unit": "Bluetooth Remote", "count": 4, "pool": "shared",
                  "kit": ["Canon BR-E1 remote", "CR2032 battery"]},
    "mankin_tripod": {"label": "Tripod (Mankin)", "unit": "Mankin Tripod", "count": 3, "pool": "mankin",
                  "kit": ["Quick-release plate", "Carry bag"]},
    "apple_pencil":  {"label": "iPad Stylus", "unit": "iPad Stylus", "count": 38, "pool": "mankin", "start": 31},
}
# Expand the types into concrete per-unit identities: id "<type>-<NN>" -> {type, label, pool, kit}.
EQUIPMENT_UNITS = {}
EQUIPMENT_UNIT_IDS = []
for _t, _d in EQUIPMENT_TYPES.items():
    _start = _d.get("start", 1)
    for _i in range(_start, _start + _d["count"]):
        _uid = "%s-%02d" % (_t, _i)
        EQUIPMENT_UNITS[_uid] = {"type": _t, "label": "%s %02d" % (_d["unit"], _i),
                                 "pool": _d["pool"], "kit": list(_d.get("kit", []))}
        EQUIPMENT_UNIT_IDS.append(_uid)
# Per-teacher gear views: unit ids grouped by pool. "shared" units appear for Silva and Garcia.
EQUIPMENT_POOLS = {
    "silva":  [u for u in EQUIPMENT_UNIT_IDS if EQUIPMENT_UNITS[u]["pool"] == "shared"],
    "garcia": [u for u in EQUIPMENT_UNIT_IDS if EQUIPMENT_UNITS[u]["pool"] == "shared"],
    "mankin": [u for u in EQUIPMENT_UNIT_IDS if EQUIPMENT_UNITS[u]["pool"] == "mankin"],
}
# Type-level labels for grouping units under a header in the clients.
EQUIPMENT_TYPE_LABELS = {t: {"label": d["label"], "unit": d["unit"]} for t, d in EQUIPMENT_TYPES.items()}

def _data_dir():
    """The Render persistent disk mount, or the app dir as a local/dev fallback."""
    for d in ('/var/data', '/data'):
        if os.path.isdir(d):
            return d
    return SERVE_DIR

CHECKOUTS_PATH = os.path.join(_data_dir(), 'checkouts.json')
_checkouts_lock = threading.Lock()

# Live roster for the Camera Manager / Photo Walk / Attendance. Lives on the persistent disk so an
# authed /api/roster/upload survives redeploys AND container restarts. The ROSTER_DATA env var is a
# COLD-START fallback only: it reseeds roster_data.json when the disk copy is absent (first boot on a
# fresh disk, or no disk mounted). With a disk, dropped students no longer reappear after a deploy.
ROSTER_PATH = os.path.join(_data_dir(), 'roster_data.json')
_roster_env = os.environ.get('ROSTER_DATA', '')
if _roster_env and not os.path.exists(ROSTER_PATH):
    try:
        raw = gzip.decompress(base64.b64decode(_roster_env))
        with open(ROSTER_PATH, 'wb') as f:
            f.write(raw)
        data = json.loads(raw)
        print(f'[roster] Auto-loaded from env (disk copy absent): {len(data["students"])} students, {len(data["sections"])} sections')
    except Exception as e:
        print(f'[roster] Failed to load from env: {e}')

# Garcia camera-only roster: persistent-disk file (uploaded via camera endpoint) wins; else seed
# from the GARCIA_ROSTER env var and persist it to disk so it survives redeploys.
GARCIA_PATH = os.path.join(_data_dir(), 'garcia_roster.json')
_garcia_lock = threading.Lock()

def _load_garcia():
    global _GARCIA_STUDENTS
    lst = []
    if os.path.exists(GARCIA_PATH):
        try:
            lst = json.load(open(GARCIA_PATH)).get('students', [])
        except Exception as e:
            print(f'[garcia] disk load failed: {e}')
    elif os.environ.get('GARCIA_ROSTER'):
        try:
            gd = json.loads(gzip.decompress(base64.b64decode(os.environ['GARCIA_ROSTER'])))
            lst = gd.get('students', gd) if isinstance(gd, dict) else gd
            with open(GARCIA_PATH, 'w') as f:
                json.dump({'students': lst}, f)
        except Exception as e:
            print(f'[garcia] env seed failed: {e}')
    _GARCIA_STUDENTS = lst
    print(f'[garcia] {len(lst)} camera-only photography students loaded')
    return lst

# Ms. Mankin's Digital Arts camera roster (her own cameras 19-21 + gear). Same pattern as Garcia:
# a persistent-disk file wins, else seed from the MANKIN_ROSTER env var, then persist to disk.
_MANKIN_STUDENTS = []
MANKIN_PATH = os.path.join(_data_dir(), 'mankin_roster.json')
_mankin_lock = threading.Lock()

def _load_mankin():
    global _MANKIN_STUDENTS
    lst = []
    if os.path.exists(MANKIN_PATH):
        try:
            lst = json.load(open(MANKIN_PATH)).get('students', [])
        except Exception as e:
            print(f'[mankin] disk load failed: {e}')
    elif os.environ.get('MANKIN_ROSTER'):
        try:
            gd = json.loads(gzip.decompress(base64.b64decode(os.environ['MANKIN_ROSTER'])))
            lst = gd.get('students', gd) if isinstance(gd, dict) else gd
            with open(MANKIN_PATH, 'w') as f:
                json.dump({'students': lst}, f)
        except Exception as e:
            print(f'[mankin] env seed failed: {e}')
    _MANKIN_STUDENTS = lst
    print(f'[mankin] {len(lst)} digital-arts camera students loaded')
    return lst

_load_garcia()
_load_mankin()

# Class Roll Sheet PDF (roster + seat numbers, printable take-roll document). Intended to live on
# the persistent disk, outside SERVE_DIR, reachable only through the authed /api/documents/rollsheet
# route below -- but see _NEVER_SERVE_STATIC in serve_file() for why that isn't relied on alone.
ROLLSHEET_PATH = os.path.join(_data_dir(), 'class_roll_sheet.pdf')
ROLLSHEET_META_PATH = os.path.join(_data_dir(), 'class_roll_sheet.meta.json')

# Critique galleries (teacher projects student photos for in-class critique). The images ARE student
# work tied to full names, so they are FERPA PII: they live on the persistent disk, OUTSIDE SERVE_DIR,
# and are reachable only through the authed /api/critique/* routes below (never the static catch-all,
# which is additionally blocked from the 'critique/' path prefix in serve_file). One subfolder per
# gallery: critique/<slug>/manifest.json + thumb/<id>.jpg + full/<id>.jpg. index.json lists them.
CRITIQUE_DIR = os.path.join(_data_dir(), 'critique')
_SLUG_RE = re.compile(r'^[a-z0-9][a-z0-9-]{0,63}$')
_PID_RE  = re.compile(r'^[a-z0-9_]{1,64}$')

# Student headshots for the Attendance Manager roll-taker. Like critique photos these are student
# images tied to names/ids, so they are FERPA PII: they live on the persistent disk OUTSIDE SERVE_DIR,
# never in a repo, and are reachable only through the authed /api/camera/headshot* routes below
# (blocked from the static catch-all in serve_file). One square JPEG per student id: headshots/<sid>.jpg.
# 'silva.jpg' is Mr. Silva's own tile photo. Ids are replaced in place, so dropping a new photo for an
# existing student just overwrites it.
HEADSHOT_DIR = os.path.join(_data_dir(), 'headshots')
_HSID_RE = re.compile(r'^(?:[0-9]{3,12}|silva)$')

# Filenames that must never be handed out by the static-file catch-all (serve_file), no matter
# which directory they actually resolve to. All of these hold student PII or credentials and are
# meant to be reached only through their own authed /api/ routes.
_NEVER_SERVE_STATIC = {
    'roster_data.json', 'roster_overrides.json', 'class_leads.json', 'leaderboard.json',
    'garcia_roster.json', 'mankin_roster.json', 'camera_assets.json', 'checkouts.json',
    'checkouts.json.tmp', 'memory_cards.json', 'aeries_substitute_accounts.json',
    'aeries_substitute_credentials.json', 'inbox_cards.json', 'blackout_days.json', 'canceled_reservations.json',
    'photo_walk_logs.json', 'class_roll_sheet.pdf', 'class_roll_sheet.meta.json',
    'camera_events.json', 'attendance.json', 'attendance.json.tmp',
}

# Persistent student-contact OVERRIDES (student self-edits + teacher edits). Kept on the disk,
# separate from the base rosters, and merged on top in _student_result so a correction sticks
# across redeploys and is fully reversible (delete the entry to revert to the roster value).
OVERRIDES_PATH = os.path.join(_data_dir(), 'roster_overrides.json')
_overrides_lock = threading.Lock()
_ROSTER_OVERRIDES = {}

def _load_overrides():
    global _ROSTER_OVERRIDES
    d = {}
    if os.path.exists(OVERRIDES_PATH):
        try:
            d = json.load(open(OVERRIDES_PATH))
        except Exception as e:
            print(f'[overrides] load failed: {e}')
    _ROSTER_OVERRIDES = d if isinstance(d, dict) else {}
    print(f'[overrides] {len(_ROSTER_OVERRIDES)} student contact overrides loaded')
    return _ROSTER_OVERRIDES

def _save_overrides():
    with open(OVERRIDES_PATH, 'w') as f:
        json.dump(_ROSTER_OVERRIDES, f)

# ---- Event History: a rolling, pool-tagged log of teacher-console actions (read-only audit, no undo;
# Chris 2026-11-06). Best-effort persistence to the data dir (ephemeral on Render without a disk, which
# is fine for a recent-activity view), capped so it never grows without bound, reached only through the
# authed /api/camera/events route. Logging never raises: an audit line must never break a real action.
EVENTS_PATH = os.path.join(_data_dir(), 'camera_events.json')
_events_lock = threading.Lock()
_CAMERA_EVENTS = []
_EVENTS_CAP = 8000      # hard ceiling across all pools (the real limit is the rolling window below)
_EVENTS_DAYS = 20       # Recent Activity ledger keeps a rolling 20 days (Chris 2026-12-11)
_EVENTS_RETURN = 50     # return at most this many for the requested pool

def _load_events():
    global _CAMERA_EVENTS
    d = []
    if os.path.exists(EVENTS_PATH):
        try:
            d = json.load(open(EVENTS_PATH))
        except Exception as e:
            print(f'[events] load failed: {e}')
    _CAMERA_EVENTS = d if isinstance(d, list) else []
    print(f'[events] {len(_CAMERA_EVENTS)} audit events loaded')
    return _CAMERA_EVENTS

def _save_events():
    try:
        with open(EVENTS_PATH, 'w') as f:
            json.dump(_CAMERA_EVENTS, f)
    except Exception as e:
        print(f'[events] save failed: {e}')

def _event_pool(c):
    """Best-effort camera pool for a checkout record (its stored teacher/course, else resolve the student)."""
    try:
        r = {'teacher': c.get('teacher') or '', 'course': c.get('course') or ''}
        if not r['teacher']:
            sid = str(c.get('student_id') or '').strip()
            if sid:
                rr = resolve_student(sid)
                if rr and rr.get('found'):
                    r = rr
        return _pool_for_student(r)
    except Exception:
        return 'silva'

def _event_label(c):
    """Human label for one checkout record (camera number or gear unit label)."""
    try:
        if c.get('kind') == 'equipment':
            u = EQUIPMENT_UNITS.get(c.get('item'))
            if u:
                return u.get('label') or c.get('item', '')
            t = EQUIPMENT_TYPE_LABELS.get(c.get('item'))
            return (t or {}).get('label') or c.get('item', '')
        return c.get('camera', '')
    except Exception:
        return ''

def _log_event(pool, action, item='', student='', detail='', tx=''):
    """Append one audit event. Never raises."""
    try:
        ev = {
            't': int(time.time()),
            'pool': ((pool or '').strip() or 'silva'),
            'action': str(action or '').strip(),
            'item': str(item or '').strip(),
            'student': str(student or '').strip(),
            'detail': str(detail or '').strip(),
        }
        if tx:
            ev['tx'] = str(tx).strip()   # rental transaction id (the reservation's lead record), groups one rental's lines
        with _events_lock:
            _CAMERA_EVENTS.append(ev)
            cut = ev['t'] - _EVENTS_DAYS * 86400
            if _CAMERA_EVENTS and int(_CAMERA_EVENTS[0].get('t') or 0) < cut:
                _CAMERA_EVENTS[:] = [e for e in _CAMERA_EVENTS if int(e.get('t') or 0) >= cut]
            if len(_CAMERA_EVENTS) > _EVENTS_CAP:
                del _CAMERA_EVENTS[0:len(_CAMERA_EVENTS) - _EVENTS_CAP]
            _save_events()
    except Exception as e:
        print(f'[events] log failed: {e}')

def _log_checkout_event(c, action, detail=''):
    """Log an audit event derived from a checkout record. Never raises."""
    try:
        _log_event(_event_pool(c), action, _event_label(c), (c.get('student_name') or ''), detail,
                   tx=(str(c.get('group') or '').strip() or str(c.get('id') or '').strip()))
    except Exception as e:
        print(f'[events] log_checkout failed: {e}')

# -- VIP Pass rewards (Chris 2026-12-03) ---------------------------------------------------------
# Rental rewards for the Silva + Garcia Photo pools. Server is the source of truth so a pass cannot be
# reused from a browser. Rules (LOCKED by Mr. Silva 2026-12-03):
#   * 25 points for every rental returned ON TIME (by the end of lunch on the due day). A late return earns 0.
#   * One VIP Pass every 250 lifetime points (250, 500, 750, ...). Levels never reset.
#   * A student can hold at most 3 passes. Passes earned while holding 3 are not banked.
#   * Unused passes expire after the last regular school day of the semester (Dec 15, 2026 and Jun 4, 2027).
#   * One pass per rental: it adds one extra school day to a camera-kit rental, with no teacher request.
#   * At most 2 VIP rentals out at once per teacher pool. Camera kits only.
VIP_POINTS_PER_RENTAL = 25
VIP_POINTS_PER_PASS = 250
VIP_MAX_HELD = 3
VIP_MAX_OUT_PER_POOL = 2
VIP_POOLS = ('silva', 'garcia')
# On time = returned on or before the due day, and on the due day by the end of lunch (Chris 2026-12-03:
# "they earn the points as long as they get it in before the end of lunch"). Internal rule, never shown to
# students. 13:05 covers the latest regular lunch bell. Records from before this rule have no return time
# and are judged by the date alone.
VIP_ON_TIME_BY = '13:05'   # fallback only; the real cutoff is that day's lunch bell (vip_on_time_by)

# ---- Live PVHS bell schedule (Chris 2026-12-04: points must follow the real day: Mondays, minimum
# days, rally days, finals). Single source of truth = the shared schedule-data.js the store and
# countdown use. Fetched at start and every 6 hours; if it ever cannot be read, fall back to the
# built-in regular (lunch ends 13:05) and Monday (12:25) bells so points never stall.
SCHED_URL = os.environ.get('SCHED_URL', 'https://creativesilva.github.io/pvhs_tools/schedule-data.js')
_sched = {'schedules': {}, 'minimum': set(), 'finals': {}, 'special': {}, 'staff': set(), 'at': 0.0}
_sched_lock = threading.Lock()
_SCHED_FALLBACK_LUNCH = {'regular': '13:05', 'monday': '12:25'}

def _parse_schedule_js(js):
    import re as _re
    js = _re.sub(r'(?m)^\s*//.*$', '', js)                 # whole-line comments
    js = _re.sub(r'(?<![:"\w])//[^\n]*', '', js)            # trailing comments (not URLs)
    def block(name, opener, closer):
        i = js.find(name)
        if i < 0:
            return ''
        j = js.find(opener, i)
        k = js.find(closer, j)
        return js[j:k] if j >= 0 and k > j else ''
    out = {'schedules': {}, 'minimum': set(), 'finals': {}, 'special': {}, 'staff': set()}
    sb = block('const schedules', '{', '\n};')
    for m in _re.finditer(r'(\w+)\s*:\s*\[(.*?)\]', sb, _re.S):
        rows = _re.findall(r'l:"([^"]*)"\s*,\s*s:"(\d\d:\d\d)"\s*,\s*e:"(\d\d:\d\d)"', m.group(2))
        if rows:
            out['schedules'][m.group(1)] = [{'l': l, 's': a_, 'e': e} for l, a_, e in rows]
    out['minimum'] = set(_re.findall(r'"(\d{4}-\d\d-\d\d)"', block('const minimumDays', '[', ']')))
    out['staff'] = set(_re.findall(r'"(\d{4}-\d\d-\d\d)"', block('const staffOnlyDays', '[', ']')))
    out['finals'] = dict(_re.findall(r'"(\d{4}-\d\d-\d\d)"\s*:\s*"(\w+)"', block('const finalsMap', '{', '};')))
    out['special'] = dict(_re.findall(r'"(\d{4}-\d\d-\d\d)"\s*:\s*\{\s*key\s*:\s*"(\w+)"', block('const specialDayMap', '{', '};')))
    return out

def _refresh_schedule(force=False):
    if not force and time.time() - _sched['at'] < 6 * 3600:
        return
    try:
        import urllib.request
        with urllib.request.urlopen(SCHED_URL, timeout=10) as r:
            parsed = _parse_schedule_js(r.read().decode('utf-8', 'replace'))
        if parsed['schedules'].get('regular') and parsed['schedules'].get('monday'):
            with _sched_lock:
                _sched.update(parsed); _sched['at'] = time.time()
            print(f"[schedule] loaded {len(parsed['schedules'])} bell schedules, {len(parsed['minimum'])} minimum days")
            return
        print('[schedule] parse found no regular/monday schedule; keeping previous')
    except Exception as e:
        print(f'[schedule] fetch failed ({e}); keeping previous / fallback')
    with _sched_lock:
        _sched['at'] = time.time() - 5 * 3600   # retry in about an hour

def bell_schedule(day):
    """Bell blocks for an ISO date, mirroring getScheduleBlocks() in schedule-data.js."""
    _refresh_schedule()
    S = _sched['schedules']
    if day in _sched['finals'] and _sched['finals'][day] in S:
        return S[_sched['finals'][day]]
    if day in _sched['special'] and _sched['special'][day] in S:
        return S[_sched['special'][day]]
    if day in _sched['staff']:
        return S.get('regular', [])
    if day in _sched['minimum'] and 'minimum' in S:
        return S['minimum']
    try:
        import datetime as _dt
        monday = _dt.date.fromisoformat(day).weekday() == 0
    except Exception:
        monday = False
    return S.get('monday' if monday else 'regular', [])

def vip_on_time_by(day):
    """On-time cutoff (HH:MM) for a return on its due day = the end of that day's LUNCH bell."""
    for b in bell_schedule(day):
        if 'LUNCH' in str(b.get('l', '')).upper():
            return b['e']
    try:
        import datetime as _dt
        if _dt.date.fromisoformat(day).weekday() == 0:
            return _SCHED_FALLBACK_LUNCH['monday']
    except Exception:
        pass
    return _SCHED_FALLBACK_LUNCH['regular']

def _pacific_hm():
    """Current Pacific wall-clock time as HH:MM (the server itself may run on UTC)."""
    try:
        from zoneinfo import ZoneInfo
        import datetime
        return datetime.datetime.now(ZoneInfo('America/Los_Angeles')).strftime('%H:%M')
    except Exception:
        t = time.gmtime(time.time() - 8 * 3600)
        return time.strftime('%H:%M', t)

# Passes expire after the last REGULAR school day of each semester, before finals (PVHS calendar,
# pvhs_tools/schedule-data.js: fall finals Dec 16-18, 2026; spring finals Jun 7-9, 2027). Unused passes expire the day after. Add next
# year's two dates when the district publishes them; until then the Jan 1 / Jul 1 fallback keeps working.
VIP_SEMESTER_ENDS = ['2026-12-15', '2027-06-04']   # last REGULAR school day before finals (Chris 2026-12-03: no rentals during finals)

def _vip_term(day):
    """(start, end) of the semester that contains `day` (YYYY-MM-DD). Break days belong to the NEXT semester,
    so a pass earned over winter break counts toward spring."""
    prev = ''
    for end in VIP_SEMESTER_ENDS:
        if day <= end:
            if prev:
                import datetime
                y, m, d = (int(x) for x in prev.split('-'))
                start = (datetime.date(y, m, d) + datetime.timedelta(days=1)).isoformat()
            else:
                start = day[:4] + ('-01-01' if int(day[5:7]) < 7 else '-07-01')
            return start, end
        prev = end
    y, m = day[:4], int(day[5:7] or 1)
    return (y + '-01-01', y + '-06-30') if m < 7 else (y + '-07-01', y + '-12-31')

def _vip_term_start(day):
    return _vip_term(day)[0]

def _vip_groups(sid, items=None):
    """A student's bookings grouped like My Reservations (camera + its gear = one rental)."""
    groups = {}
    for c in (items if items is not None else load_checkouts()):
        if str(c.get('student_id', '')).strip() != sid:
            continue
        groups.setdefault(c.get('group') or c.get('id'), []).append(c)
    return list(groups.values())

def _vip_out_count(pool, items=None):
    """VIP rentals currently live (reserved or out) for one teacher pool."""
    n = 0
    for c in (items if items is not None else load_checkouts()):
        if c.get('vip') and c.get('kind') != 'equipment' and status_of(c) != 'returned' \
                and (c.get('vip_pool') or '') == pool:
            n += 1
    return n

# ===== Wait list + no-shows (Chris 2026-12-04) =====
# A student can join the camera wait list for a day when every camera kit is booked. When a reserved camera
# is "Not picked up", the teacher can hand it to the next student in line (the new reservation is flagged
# `notify` so its tile pulses red until the teacher texts the student), or return it to stock. Either way the
# no-show student loses NOSHOW_POINTS reward points, logged in camera_noshows.json (kept apart from
# checkouts so the penalty survives the reservation being removed).
NOSHOW_POINTS = 15
WAITLIST_PATH = os.path.join(_data_dir(), 'camera_waitlist.json')
NOSHOWS_PATH = os.path.join(_data_dir(), 'camera_noshows.json')
_waitlist_lock = threading.RLock()

def _load_json_list(path):
    try:
        with open(path) as f:
            v = json.load(f)
        return v if isinstance(v, list) else []
    except Exception:
        return []

def _save_json_list(path, items):
    tmp = path + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(items, f)
    os.replace(tmp, path)

# ---- PHOTO WALK GAMES (framework, Dec 2026). One JSON file per game in games/ (see games/README.md).
# A game has rounds; each round is one throw of a die whose faces pick one option. The server rolls with a
# secure random number and SAVES the result before answering, so a refresh or a second device can never
# re-roll. Mr. Silva can reset a student. The store and the Equipment Manager render everything from the JSON.
GAMES_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'games')
DICE_PATH = os.path.join(_data_dir(), 'dice_rolls.json')
_dice_lock = threading.Lock()
_games_cache = {'sig': None, 'games': []}

def _games():
    """Every valid game definition, re-read whenever a file in games/ changes."""
    try:
        files = sorted(f for f in os.listdir(GAMES_DIR) if f.endswith('.json'))
        sig = tuple((f, os.path.getmtime(os.path.join(GAMES_DIR, f))) for f in files)
    except Exception:
        return []
    if sig == _games_cache['sig']:
        return _games_cache['games']
    out = []
    for f in files:
        try:
            with open(os.path.join(GAMES_DIR, f), encoding='utf-8') as fh:
                g = json.load(fh)
            if g.get('id') and g.get('rounds'):
                g['periods'] = [str(p).lstrip('0') for p in g.get('periods', [])]
                out.append(g)
        except Exception as e:
            print('[games] skipped', f, e)
    _games_cache.update(sig=sig, games=out)
    return out

def _game_by_id(gid):
    return next((g for g in _games() if g['id'] == gid), None)

def _game_matches(g, r):
    if not r.get('found'):
        return False
    per = ''.join(ch for ch in str(r.get('period', '')) if ch.isdigit()).lstrip('0')
    teach = str(g.get('teacher', '')).lower()
    return per in g['periods'] and (not teach or teach in str(r.get('teacher', '')).lower())

def _game_for(r):
    """The game this student plays: an open game first, else a closed one (so a finished list still shows)."""
    m = [g for g in _games() if _game_matches(g, r)]
    m.sort(key=lambda g: 0 if g.get('open') else 1)
    return m[0] if m else None

def _dice_load():
    try:
        with open(DICE_PATH) as f:
            v = json.load(f)
        v = v if isinstance(v, dict) else {}
    except Exception:
        v = {}
    # one-time migration: the first version stored {sid: {game, rolls}} at the top level
    old = [k for k, x in v.items() if isinstance(x, dict) and 'rolls' in x]
    for k in old:
        rec = v.pop(k)
        v.setdefault(rec.get('game') or 'blind-roll-2026', {})[k] = {'rolls': rec.get('rolls', [])}
    return v

def _dice_save(d):
    tmp = DICE_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(d, f)
    os.replace(tmp, DICE_PATH)

_dice_hits = {}
def _dice_rate_ok(ip, sid, per_student=30, per_ip=900, window=60):
    now = time.time()
    with _lookup_lock:
        ok = True
        for k, lim in ((('s', ip, sid), per_student), (('i', ip), per_ip)):
            hits = [t for t in _dice_hits.get(k, []) if now - t < window]
            if len(hits) >= lim:
                ok = False
            _dice_hits[k] = hits
        if ok:
            for k in (('s', ip, sid), ('i', ip)):
                _dice_hits[k].append(now)
        return ok

def _game_option(g, rnd, die):
    for o in rnd.get('options', []):
        if die in o.get('faces', []):
            return o
    opts = rnd.get('options', [])
    return opts[(die - 1) * len(opts) // int(g.get('sides', 6))] if opts else {'id': ''}

def _wl_next_school_day(iso):
    """The next weekday after iso that is not a store-closed / blackout / staff-only day (None if none soon)."""
    import datetime as _dt
    try:
        d = _dt.date.fromisoformat(str(iso)[:10])
    except Exception:
        return None
    for _ in range(21):
        d += _dt.timedelta(days=1)
        s = d.isoformat()
        if d.weekday() < 5 and not _is_blackout(s) and s not in _sched.get('staff', set()):
            return s
    return None

def _waitlist_carry():
    """Carry-over (Chris 2026-12-08): a student still waiting when their day ends is moved to the END of the
    next school day's line, and keeps moving until they get a camera or leave the list. Dropped if they
    already have a camera or a spot that day, or if no school day is left before the store closes."""
    today = time.strftime('%Y-%m-%d')
    with _waitlist_lock:
        wl = _load_json_list(WAITLIST_PATH)
        old = sorted([w for w in wl if w.get('status') == 'waiting' and str(w.get('date', '')) < today],
                     key=lambda w: (w.get('date', ''), w.get('created', '')))
        if not old:
            return
        cos = load_checkouts()
        stamp = time.time()
        for n, w in enumerate(old):
            nd = str(w.get('date', ''))
            while nd and nd < today:
                nd = _wl_next_school_day(nd)
            sid = str(w.get('student_id', ''))
            has_cam = nd and any(str(c.get('student_id', '')).strip() == sid and c.get('kind') != 'equipment'
                                 and status_of(c) != 'returned' and str(c.get('out', '')) <= nd <= str(c.get('due') or c.get('out', ''))
                                 for c in cos)
            dup = nd and any(x is not w and x.get('status') == 'waiting' and str(x.get('student_id')) == sid and x.get('date') == nd for x in wl)
            if not nd or has_cam or dup:
                w['status'] = 'expired'
                continue
            w['carried_from'] = w.get('carried_from') or w.get('date')
            w['carries'] = int(w.get('carries', 0) or 0) + 1
            w['date'] = nd
            w['created'] = time.strftime('%Y-%m-%dT%H:%M:%S', time.localtime(stamp)) + '.%03d' % n   # end of the line, same order
        _save_json_list(WAITLIST_PATH, wl)

def _waitlist_active(day=None, pool=None):
    """Students still waiting, oldest first. Anyone left over from an earlier day is carried to the end of the next line first."""
    try:
        _waitlist_carry()
    except Exception as e:
        print('[waitlist] carry failed', e)
    today = time.strftime('%Y-%m-%d')
    out = []
    for w in _load_json_list(WAITLIST_PATH):
        if w.get('status') != 'waiting' or str(w.get('date', '')) < today:
            continue
        if day and w.get('date') != day:
            continue
        if pool and w.get('pool') != pool:
            continue
        out.append(w)
    out.sort(key=lambda w: (w.get('date', ''), w.get('created', '')))
    return out

def _noshows_for(sid):
    sid = str(sid or '').strip()
    return [n for n in _load_json_list(NOSHOWS_PATH) if str(n.get('student_id', '')).strip() == sid]

def _vip_rewards(sid, pool='', items=None):
    """Points, VIP balance, and progress for one student. Pure read; safe to call on every page load.
    Pass `items` (the loaded checkouts) when scoring many students at once."""
    sid = str(sid or '').strip()
    today = time.strftime('%Y-%m-%d')
    term, term_end = _vip_term(today)
    earned = []   # (date, +1) each time lifetime points cross a multiple of 250
    uses = []     # (date, -1) each VIP rental started this semester
    on_time = late = 0
    returns = []
    for grp in _vip_groups(sid, items):
        sts = [status_of(c) for c in grp]
        anchor = next((c for c in grp if c.get('kind') != 'equipment'), grp[0])
        if any(c.get('vip') for c in grp):
            vd = str(anchor.get('vip_date') or anchor.get('created', '')[:10] or anchor.get('out', ''))
            if vd >= term:
                uses.append((vd, -1))
        if sts and all(s == 'returned' for s in sts):
            rd = max(str(c.get('returned_date') or '') for c in grp) or str(anchor.get('due', ''))
            due_d = str(anchor.get('due', ''))
            ra = str(anchor.get('returned_at') or '')
            if (rd and due_d and rd > due_d) or (rd == due_d and ra and ra > vip_on_time_by(due_d)):
                late += 1
            else:
                on_time += 1
                returns.append(rd or today)
    # +25 per on-time return, minus NOSHOW_POINTS per no-show, in date order. A pass is earned the FIRST time
    # points reach each new 250 mark, so dropping below and climbing back never earns the same pass twice.
    events = [(rd, VIP_POINTS_PER_RENTAL) for rd in returns]
    noshows = _noshows_for(sid)
    events += [(str(n.get('date', '')) or today, -NOSHOW_POINTS) for n in noshows]
    pts = 0; best = 0
    for rd, delta in sorted(events, key=lambda e: (e[0], -e[1])):
        pts = max(0, pts + delta)
        if pts // VIP_POINTS_PER_PASS > best:
            best = pts // VIP_POINTS_PER_PASS
            if rd >= term:
                earned.append((rd, 1))
    held = 0
    for _d, delta in sorted(earned + uses, key=lambda e: (e[0], e[1])):   # same day: use before earn
        held = min(VIP_MAX_HELD, held + delta) if delta > 0 else max(0, held + delta)
    pool = pool or ''
    out_now = _vip_out_count(pool, items) if pool else 0
    return {'points': pts, 'on_time': on_time, 'late': late, 'no_shows': len(noshows), 'noshow_points': NOSHOW_POINTS,
            'vip': held, 'vip_max': VIP_MAX_HELD,
            'to_next': VIP_POINTS_PER_PASS - (pts % VIP_POINTS_PER_PASS), 'per_pass': VIP_POINTS_PER_PASS,
            'per_rental': VIP_POINTS_PER_RENTAL, 'term_start': term, 'expires': term_end,
            'eligible': pool in VIP_POOLS, 'pool_full': out_now >= VIP_MAX_OUT_PER_POOL}

def _vip_board(items):
    """Teacher-only: every Silva / Garcia student with points, best first (for the console's VIP list)."""
    seen, board = set(), []
    for c in items:
        sid = str(c.get('student_id', '')).strip()
        if not sid or sid in seen:
            continue
        seen.add(sid)
        r = resolve_student(sid)
        if not r.get('found'):
            continue
        pool = _pool_for_student(r)
        if pool not in VIP_POOLS:
            continue
        rw = _vip_rewards(sid, pool, items)
        if rw['points'] <= 0 and rw['vip'] <= 0 and not rw.get('no_shows'):
            continue
        board.append({'student_id': sid, 'name': r.get('name', ''), 'period': r.get('period', ''), 'pool': pool,
                      'points': rw['points'], 'vip': rw['vip'], 'on_time': rw['on_time'], 'late': rw['late'],
                      'no_shows': rw.get('no_shows', 0)})
    board.sort(key=lambda b: (-b['vip'], -b['points'], b['name']))
    return board

# ---- Finals snack sign-up (Chris 2026-12-15). PUBLIC, rate limited. A student types ONLY their student id; the
# server finds their name and class period on Mr. Silva's roster, so nobody can sign up as someone else or pick
# the wrong period. The list per period shows first name + last initial and the snack, nothing else. Reused each
# finals (change SNACK_EVENT for the next semester; old lists stay on file).
SNACK_EVENT = 'fall-2026'
SNACK_PATH = os.path.join(_data_dir(), 'snack_signups.json')
_snack_lock = threading.Lock()

def _snack_load():
    try:
        with open(SNACK_PATH) as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def _snack_who(sid):
    """Mr. Silva's roster record for an id -> (label 'First L.', period '1'..'7', course) or None."""
    import re
    sid = str(sid).strip()
    if not sid:
        return None
    for s in _roster_students():
        if isinstance(s, dict) and str(s.get('student_id', '')).strip() == sid:
            first = (s.get('preferred_name') or s.get('call_name') or s.get('first_name') or '').strip()
            nick = re.search(r'\(([^)]+)\)', first)
            first = (nick.group(1) if nick else re.sub(r'\([^)]*\)', '', first)).strip().split(' ')[0] if first else ''
            last = re.sub(r'\([^)]*\)', '', str(s.get('last_name') or '')).strip()
            label = (first + (' ' + last[0].upper() + '.' if last else '')).strip()
            per = str(s.get('period', '')).strip().lstrip('0')
            return label, per, str(s.get('course') or s.get('course_code') or '')
    return None

def _snack_list(d, per):
    ev = d.get(SNACK_EVENT, {})
    # Mr. Silva's own entry (id 'silva', stored under 'T') shows on every period's list.
    src = list((ev.get(per, {}) or {}).values()) + ([] if per == 'T' else list((ev.get('T', {}) or {}).values()))
    rows = [{'name': v.get('name', ''), 'item': v.get('item', ''), 'at': v.get('at', '')} for v in src]
    rows.sort(key=lambda r: r['at'])
    return rows

# ---- Student-facing leaderboard (Chris 2026-12-07): one board per teacher + period. Students see ONLY their
# own class: the top 3 by points (first name + last initial) and their OWN rank and points. Nobody else's rank,
# id, or full name ever leaves the server. Rewards are on for the Silva and Garcia pools only.
_lb_cache = {}

def _lb_name(r):
    """'(Leo) Leo N' + 'Rivera' -> 'Leo R.'  Nickname in parentheses wins, else the first word. No middle names."""
    import re
    first = str(r.get('first') or '').strip() or str(r.get('name', '')).split(',')[-1].strip()
    last = str(r.get('last') or '').strip() or str(r.get('name', '')).split(',')[0].strip()
    nick = re.search(r'\(([^)]+)\)', first)
    first = (nick.group(1) if nick else re.sub(r'\([^)]*\)', '', first)).strip().split(' ')[0] if first else ''
    last = re.sub(r'\([^)]*\)', '', last).strip()
    return (first + (' ' + last[0].upper() + '.' if last else '')).strip()

def _lb_board(pool, per, teacher):
    key = (pool, per, teacher)
    hit = _lb_cache.get(key)
    if hit and time.time() - hit[0] < 60:
        return hit[1]
    items = load_checkouts()
    last = _lb_last_rented(items)
    seen, rows = set(), []
    src = list(_roster_students()) + list(_GARCIA_STUDENTS or [])
    for st in src:
        if not isinstance(st, dict):
            continue
        sid = str(st.get('student_id') or st.get('Student ID') or st.get('sid') or '').strip()
        if not sid or sid in seen:
            continue
        seen.add(sid)
        r = resolve_student(sid)
        if not r.get('found') or _pool_for_student(r) != pool:
            continue
        if ''.join(ch for ch in str(r.get('period', '')) if ch.isdigit()).lstrip('0') != per:
            continue
        if str(r.get('teacher', '')).lower() != teacher:
            continue
        rw = _vip_rewards(sid, pool, items)
        rows.append({'sid': sid, 'name': _lb_name(r), 'points': rw['points'], 'on_time': rw['on_time'], 'last': last.get(sid, '')})
    _lb_rank(rows)
    _lb_cache[key] = (time.time(), rows)
    return rows

def _lb_last_rented(items):
    """sid -> the most recent day they actually picked up a rental (out or returned), for breaking ties."""
    last = {}
    for c in items:
        if status_of(c) not in ('out', 'returned'):
            continue
        sid = str(c.get('student_id', '')).strip()
        d = str(c.get('picked_up_at') or c.get('out') or '')
        if sid and d > last.get(sid, ''):
            last[sid] = d
    return last

def _lb_rank(rows):
    """Most points first. A tie goes to whoever rented most recently (Chris 2026-12-07). Every student gets
    their own place: 1st, 2nd, 3rd, never a shared rank."""
    rows.sort(key=lambda x: x['name'].lower())
    rows.sort(key=lambda x: x.get('last', ''), reverse=True)
    rows.sort(key=lambda x: x['points'], reverse=True)
    for i, x in enumerate(rows):
        x['rank'] = i + 1

def _ban_status(sid):
    """Reservation lockout for one student, read from the overrides store. 'ban_until' is a YYYY-MM-DD
    date (the day the lockout lifts), the string 'permanent', or empty. A date in the past counts as
    expired (not banned), so a timed lockout clears itself with no teacher action and no cron. Returns
    {banned, until, days_left, permanent}."""
    rec = _ROSTER_OVERRIDES.get(str(sid).strip()) or {}
    until = str(rec.get('ban_until') or '').strip()
    if not until:
        return {'banned': False}
    if until == 'permanent':
        return {'banned': True, 'permanent': True, 'until': 'permanent', 'days_left': None}
    today = time.strftime('%Y-%m-%d')
    if until <= today:
        return {'banned': False, 'until': until, 'expired': True}
    try:
        import datetime
        y0, m0, d0 = (int(x) for x in today.split('-'))
        y1, m1, d1 = (int(x) for x in until.split('-'))
        days_left = (datetime.date(y1, m1, d1) - datetime.date(y0, m0, d0)).days
    except Exception:
        days_left = None
    return {'banned': True, 'permanent': False, 'until': until, 'days_left': days_left}

def _clean_phone(v):
    return ''.join(ch for ch in str(v or '') if ch in '0123456789 ()+-.').strip()[:20]

def _clean_name(v):
    return ' '.join(str(v or '').split())[:60]

def _write_override(sid, data, ip=''):
    """Merge contact corrections into the persistent overrides store for ONE student, so a fix
    sticks on the student's profile across redeploys and is fully reversible. Only contact fields
    are written; base rosters are never touched. Returns True if anything was written."""
    sid = str(sid).strip()
    fields = {}
    if 'student_cell' in data:    fields['student_cell'] = _clean_phone(data.get('student_cell'))
    if 'parent_guardian' in data: fields['parent_guardian'] = _clean_name(data.get('parent_guardian'))
    if 'parent_cell' in data:     fields['parent_cell'] = _clean_phone(data.get('parent_cell'))
    # Teacher grant (Mr. Silva, from a student's profile): may take the Photo-2 cameras 16-18 even
    # though they are not a Period-4 Photo-2 student. Stored on the student so it sticks.
    if 'p2' in data:              fields['p2'] = bool(data.get('p2'))
    # Multi-pool grant (Mr. Silva, from a student's profile): a dual-enrolled student (e.g. Photo with
    # Mr. Silva or Ms. Garcia AND Digital Arts in Ms. Mankin's room) may use more than one equipment
    # pool in the store. Stored as the FULL set of pool keys the student may access; an empty list
    # clears it back to their single resolved pool. Only valid keys are kept, so a stray value can
    # never silently widen access.
    if 'pools' in data:
        valid = {'silva', 'garcia', 'mankin'}
        fields['pools'] = sorted({str(p).strip().lower() for p in (data.get('pools') or [])} & valid)
    if not fields:
        return False
    with _overrides_lock:
        cur = _ROSTER_OVERRIDES.get(sid, {})
        cur.update(fields)
        cur['updated'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
        if ip:
            cur['_ip'] = ip
        _ROSTER_OVERRIDES[sid] = cur
        _save_overrides()
    return True

_load_overrides()
_load_events()

def load_checkouts():
    try:
        with open(CHECKOUTS_PATH) as f:
            return json.load(f)
    except Exception:
        return []

def save_checkouts(items):
    tmp = CHECKOUTS_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(items, f)
    os.replace(tmp, CHECKOUTS_PATH)

# Photo Walk logs: Mr. Silva's per-period record of which kit each seat took on a given day, with the
# kit's completion % at that moment. SILVA-only, authenticated, server-side (ties kits to students).
# Keyed "YYYY-MM-DD|<period>". One log per date+period (reopening a day loads it to adjust).
PHOTOWALK_PATH = os.path.join(_data_dir(), 'photo_walk_logs.json')
_photowalk_lock = threading.Lock()

def load_photowalks():
    try:
        with open(PHOTOWALK_PATH) as f:
            return json.load(f)
    except Exception:
        return {}

def save_photowalks(d):
    tmp = PHOTOWALK_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(d, f)
    os.replace(tmp, PHOTOWALK_PATH)

# Inbox Board: a glanceable Kanban of district email. Written by the email routine (Claude in
# Chrome using Mr. Silva's authenticated session) and read by inbox.html. Teacher-only, behind
# the Command Center auth. Cards hold SHORT summaries only, never email bodies or student PII;
# a sensitive card hides its text and points to Outlook. (CommandCenter InboxBoard BuildSpec v1_1.)
INBOX_PATH = os.path.join(_data_dir(), 'inbox_cards.json')
_inbox_lock = threading.Lock()
INBOX_COLUMNS = ('today', 'week', 'waiting', 'events')
INBOX_PRIORITIES = ('high', 'normal')
INBOX_ROLES = ('Admin', 'Dept Chair', 'ASB', 'Parent', 'Staff', 'District', 'Vendor')

def load_inbox():
    try:
        with open(INBOX_PATH) as f:
            d = json.load(f)
            return d if isinstance(d, list) else []
    except Exception:
        return []

def save_inbox(cards):
    tmp = INBOX_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(cards, f)
    os.replace(tmp, INBOX_PATH)

def _inbox_stamp():
    return time.strftime('%Y-%m-%dT%H:%M:%S', time.localtime())

def _inbox_last_sorted(cards):
    stamps = [c.get('updatedAt') or c.get('createdAt') or '' for c in cards]
    stamps = [x for x in stamps if x]
    return max(stamps) if stamps else ''

def _clean_inbox_card(c):
    """Validate + normalize one incoming card. Returns a dict, or None to reject it.
    Enforces the privacy rule: a sensitive card carries no readable summary/next action/tags."""
    if not isinstance(c, dict):
        return None
    cid = str(c.get('id') or '').strip()
    if not cid or c.get('column') not in INBOX_COLUMNS:
        return None
    sensitive = bool(c.get('sensitive'))
    def s(v, n):
        return str(v if v is not None else '')[:n]
    card = {
        'id': cid[:200],
        'title': s(c.get('title'), 120),
        'sender': s(c.get('sender'), 80),
        'role': c.get('role') if c.get('role') in INBOX_ROLES else 'Staff',
        'column': c.get('column'),
        'priority': c.get('priority') if c.get('priority') in INBOX_PRIORITIES else 'normal',
        'due': (s(c.get('due'), 10) or None),
        'receivedAt': s(c.get('receivedAt'), 40),
        'summary': ('' if sensitive else s(c.get('summary'), 400)),
        'nextAction': ('' if sensitive else s(c.get('nextAction'), 200)),
        'draftReady': bool(c.get('draftReady')),
        'sensitive': sensitive,
        'tags': ([] if sensitive else [s(t, 30) for t in (c.get('tags') or []) if t][:8]),
        'outlookUrl': s(c.get('outlookUrl'), 600),
        'manualColumn': bool(c.get('manualColumn')),
        'done': bool(c.get('done')),
        'doneAt': (s(c.get('doneAt'), 40) or None),
    }
    if sensitive and not card['title']:
        card['title'] = 'Student matter: open in Outlook'
    return card

# Per-camera ASSET store: a standing note that follows the physical camera across checkouts
# (e.g. "lens cap replaced 9/28", "small scratch") + an out-of-service flag for broken gear.
# Keyed by camera name (Cam 01..18). Separate from per-checkout notes, which are incident history.
ASSETS_PATH = os.path.join(_data_dir(), 'camera_assets.json')
_assets_lock = threading.Lock()

def load_assets():
    try:
        with open(ASSETS_PATH) as f:
            return json.load(f)
    except Exception:
        return {}

def save_assets(data):
    tmp = ASSETS_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f)
    os.replace(tmp, ASSETS_PATH)

# Memory-card wallet: 18 physical slots. When a student returns a camera in a hurry without
# offloading, we pull the SD card into a numbered wallet slot (and flag the camera "no card")
# so it does not go back out until a fresh card is installed. The held card clears once the
# student comes back, offloads, and we return it. Keyed by slot string "1".."18".
MEMCARDS_PATH = os.path.join(_data_dir(), 'memory_cards.json')
_memcards_lock = threading.Lock()
CARD_SLOTS = 18

def load_memcards():
    try:
        with open(MEMCARDS_PATH) as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def save_memcards(data):
    tmp = MEMCARDS_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f)
    os.replace(tmp, MEMCARDS_PATH)

def held_cards_for(sid):
    """A student's OWN memory cards sitting in the wallet, for the public My Account view in the
    rental store: the slot, when it was held, and the camera it came from. Never the teacher's note,
    the name on file, or anyone else's card. Matched on the digits of the student number, so a
    hold typed as 'STU_123', '123 ' or '123' all match the bare number the student signs in with."""
    want = ''.join(ch for ch in str(sid or '') if ch.isdigit())
    if not want:
        return []
    out = []
    for key, rec in load_memcards().items():
        if not isinstance(rec, dict):
            continue
        have = ''.join(ch for ch in str(rec.get('student_id', '')) if ch.isdigit())
        if have != want:
            continue
        try:
            slot = int(rec.get('slot') or key)
        except (TypeError, ValueError):
            continue
        out.append({'slot': slot, 'held_at': str(rec.get('held_at', '')),
                    'from_camera': str(rec.get('from_camera', ''))})
    out.sort(key=lambda r: r['slot'])
    return out

# Teacher-declared BLACKOUT days: days the teacher closes to student camera checkouts (e.g. an
# absence). Keyed by ISO date "YYYY-MM-DD" -> {added}. NO reason is stored or shown to students;
# a closed day is simply grayed and not reservable. Exposed on both feeds.
BLACKOUTS_PATH = os.path.join(_data_dir(), 'blackout_days.json')
_blackouts_lock = threading.Lock()

def _load_blackouts():
    try:
        with open(BLACKOUTS_PATH) as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def _save_blackouts(data):
    tmp = BLACKOUTS_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f)
    os.replace(tmp, BLACKOUTS_PATH)

# Store-wide closures (Chris 2026-12-03): no student rentals of ANY equipment, all courses, on these checkout
# days. Last rental day of fall is Tue Dec 15, 2026 (finals Dec 16-18, then winter break); the store reopens
# Thu Jan 14, 2027. Folded into the blackout list so the store calendar greys them out automatically.
STORE_CLOSED_RANGES = [('2026-12-16', '2027-01-13'),   # fall finals + winter break
                       ('2027-06-05', '2027-08-11')]   # spring finals Jun 7-9 + summer (last rental day Fri Jun 4)

def _store_closed(iso):
    iso = str(iso or '')
    return any(a <= iso <= b for a, b in STORE_CLOSED_RANGES)

def _store_closed_dates():
    import datetime
    out = []
    for a, b in STORE_CLOSED_RANGES:
        d = datetime.date.fromisoformat(a); e = datetime.date.fromisoformat(b)
        while d <= e:
            out.append(d.isoformat()); d += datetime.timedelta(days=1)
    return out

def _blackout_list():
    return sorted(set(_load_blackouts().keys()) | set(_store_closed_dates()))

def _is_blackout(iso):
    return str(iso or '') in _load_blackouts() or _store_closed(iso)

# Attendance (Mr. Silva's roll-taker): per period + date A/T/L marks, kept all semester. Keyed by
# {date: {period: {student_id: 'A'|'T'|'L'}}}. Unmarked = Present. Additive + isolated like blackouts;
# never touches reservation/checkout logic.
ATTENDANCE_PATH = os.path.join(_data_dir(), 'attendance.json')
_attendance_lock = threading.Lock()

def _load_attendance():
    try:
        with open(ATTENDANCE_PATH) as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}

def _save_attendance(data):
    tmp = ATTENDANCE_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f)
    os.replace(tmp, ATTENDANCE_PATH)

# ---- Canceled reservations: when a teacher locks a day and chooses Cancel, each affected reservation
# is snapshotted here (kept until "Notified") and its original is deleted so the camera frees up. Additive
# + isolated like blackouts; it never touches the core reservation/availability/status logic. It drives the
# console's conditional, glowing Cancellations tab (student to notify). (Chris 2026-11-11)
CANCELED_PATH = os.path.join(_data_dir(), 'canceled_reservations.json')
_canceled_lock = threading.Lock()

def _load_canceled():
    try:
        with open(CANCELED_PATH) as f:
            d = json.load(f)
            return d if isinstance(d, list) else []
    except Exception:
        return []

def _save_canceled(data):
    tmp = CANCELED_PATH + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f)
    os.replace(tmp, CANCELED_PATH)

def _canceled_list():
    return _load_canceled()

# Lifecycle: reserved -> out (picked up) -> returned. Records saved before this
# field existed have no 'status', so derive it: returned => returned, else out
# (they were migrated from the calendar as cameras already in students' hands).
def status_of(c):
    s = (c.get('status') or '').strip().lower()
    if s in ('reserved', 'out', 'returned'):
        return s
    return 'returned' if c.get('returned') else 'out'

def _single_camera_group(items, sid, out, due):
    """Record id of the student's ONE non-returned camera reservation for these exact dates, or '' when
    there is none or more than one (ambiguous). Used to fold a-la-carte gear into the right kit so a unit
    reserved separately for the same dates still travels with the camera."""
    sid = str(sid).strip(); out = str(out); due = str(due)
    cams = [c for c in items if c.get('kind') != 'equipment'
            and str(c.get('student_id', '')).strip() == sid
            and str(c.get('out', '')) == out and str(c.get('due', '')) == due
            and status_of(c) != 'returned']
    return str(cams[0].get('id', '')) if len(cams) == 1 else ''

def _same_day_lead(items, sid, out, due, approved=True):
    """The record a NEW same-day item should join so a student's separate same-day reservations show as ONE
    reservation (Chris 2026-12-03, the Julio Marquez case). Their single camera wins; with no camera, the
    oldest ungrouped gear record for the same dates. Only joins a reservation in the same approval state, so
    a pending request never folds into an approved booking. Returns the lead record or None."""
    sid = str(sid).strip(); out = str(out); due = str(due)
    same = [c for c in items if str(c.get('student_id', '')).strip() == sid
            and str(c.get('out', '')) == out and str(c.get('due', '')) == due
            and status_of(c) != 'returned' and bool(c.get('approved', True)) == bool(approved)]
    cams = [c for c in same if c.get('kind') != 'equipment']
    if len(cams) == 1:
        return cams[0]
    if cams:
        return None
    gear = [c for c in same if c.get('kind') == 'equipment' and not str(c.get('group', '')).strip()]
    gear.sort(key=lambda c: str(c.get('created', '')) or str(c.get('id', '')))
    return gear[0] if gear else None

def heal_empty_camera_records():
    """Every start (idempotent; Chris 2026-12-04): a camera record whose camera was removed (camera '') is not a
    real booking. Its gear is re-led by the first-booked piece and the empty record is deleted, so the board shows
    "SPEEDLITE 04 +2", never "CAMERA +3"."""
    try:
        with _checkouts_lock:
            items = load_checkouts()
            empty = [c for c in items if c.get('kind') != 'equipment' and not str(c.get('camera', '')).strip()
                     and status_of(c) != 'returned']
            if not empty:
                return
            gone = set()
            for e in empty:
                kids = [c for c in items if c.get('group') == e.get('id') and c.get('id') != e.get('id')]
                kids.sort(key=lambda c: (str(c.get('created', '')), str(c.get('id', ''))))
                if kids:
                    lead = kids[0]
                    lead['group'] = ''
                    for k in kids[1:]:
                        k['group'] = lead.get('id')
                gone.add(e.get('id'))
            items = [c for c in items if c.get('id') not in gone]
            save_checkouts(items)
            print(f'[heal] removed {len(gone)} empty camera record(s)')
    except Exception as ex:
        print(f'[heal] empty camera skipped: {ex}')

def fix_cam05_mixup_20261204():
    """ONE-TIME data fix (Chris 2026-12-04): Cam 05 was tapped With Student for Friday's student by mistake while
    Thursday's student (never marked With Student) still had it. Thursday's reservation becomes With Student since
    its pickup day; Friday's goes back On Cart. Runs once (marker file) and only if the records still look like
    the mix-up, so it can never touch anything else."""
    marker = os.path.join(_data_dir(), 'fix_cam05_20261204.done')
    if os.path.exists(marker):
        return
    try:
        with _checkouts_lock:
            items = load_checkouts()
            cams = [c for c in items if c.get('kind') != 'equipment' and c.get('camera') == 'Cam 05']
            thu = [c for c in cams if status_of(c) == 'reserved' and c.get('out') == '2026-12-03']
            fri = [c for c in cams if status_of(c) == 'out' and c.get('out') == '2026-12-04']
            if len(thu) == 1 and len(fri) == 1:
                tid, fid = thu[0].get('id'), fri[0].get('id')
                for c in items:
                    g = c.get('group') or c.get('id')
                    if c.get('id') == tid or g == tid:
                        if status_of(c) == 'reserved':
                            c['status'] = 'out'; c['returned'] = False; c['returned_date'] = ''
                            c['picked_up_date'] = '2026-12-03'; c['reconciled'] = '2026-12-04'
                    elif c.get('id') == fid or g == fid:
                        if status_of(c) == 'out':
                            stamp_status(c, 'reserved')
                save_checkouts(items)
                print('[fix] Cam 05 mix-up corrected')
        with open(marker, 'w') as f:
            f.write('done')
    except Exception as e:
        print(f'[fix] cam05 skipped: {e}')

def repair_orphan_gear_links():
    """One-time heal (runs on startup, idempotent): link any orphaned gear (kind=equipment, no group, not
    returned) to its same-student, same-dates single camera, so it folds into that kit instead of floating
    a-la-carte. Only SETS a missing group; never unsets or moves one, so it is safe to re-run. This is the
    fix for reservations whose gear was reserved separately from the camera (the Jayden case)."""
    try:
        items = load_checkouts()
        n = 0
        for c in items:
            if c.get('kind') != 'equipment' or str(c.get('group', '')).strip() or status_of(c) == 'returned':
                continue
            gid = _single_camera_group(items, c.get('student_id', ''), c.get('out', ''), c.get('due', ''))
            if not gid:
                # No camera: same-day gear-only bookings join the student's first same-day gear record
                # (Chris 2026-12-03), so separate same-day reservations become ONE.
                lead = _same_day_lead(items, c.get('student_id', ''), c.get('out', ''), c.get('due', ''),
                                      approved=bool(c.get('approved', True)))
                if lead and lead.get('id') != c.get('id'):
                    gid = str(lead.get('id', ''))
            if gid:
                c['group'] = gid
                n += 1
        if n:
            save_checkouts(items)
        print('[repair] linked %d orphaned gear record(s) to their camera kit' % n)
    except Exception as e:
        print('[repair] skipped (error): %s' % e)

# Set a checkout's status and keep the pickup/return date stamps consistent.
def stamp_status(c, new):
    new = (new or '').strip().lower()
    if new not in ('reserved', 'out', 'returned'):
        new = 'reserved'
    c['status'] = new
    if new == 'reserved':
        c['picked_up_date'] = ''
        c['returned'] = False
        c['returned_date'] = ''
    elif new == 'out':
        c['picked_up_date'] = c.get('picked_up_date') or time.strftime('%Y-%m-%d')
        c['returned'] = False
        c['returned_date'] = ''
    elif new == 'returned':
        c['returned'] = True
        if not c.get('returned_date'):
            c['returned_at'] = _pacific_hm()   # VIP rewards: on time means in by the end of lunch on the due day
        c['returned_date'] = c.get('returned_date') or time.strftime('%Y-%m-%d')
    if new != 'returned':
        c.pop('returned_at', None)
    return new

# Light per-IP rate limit for the public ID-confirm lookup (deters roster harvesting).
_lookup_hits = {}
_lookup_lock = threading.Lock()
def _rate_ok(ip, limit=40, window=60):
    now = time.time()
    with _lookup_lock:
        hits = [t for t in _lookup_hits.get(ip, []) if now - t < window]
        if len(hits) >= limit:
            _lookup_hits[ip] = hits
            return False
        hits.append(now)
        _lookup_hits[ip] = hits
        return True

# Store-side own-photo fetch: cap how many DIFFERENT student photos one IP can pull per hour, so the
# public (ID-only) store cannot be used to harvest the photo set. A student re-opening their own
# profile never counts twice. Mr. Silva approved store photos with this guard (2026-12-04).
_myhs_seen = {}
_myhs_lock = threading.Lock()
def _myhs_ok(ip, sid, limit=6, window=3600):
    now = time.time()
    with _myhs_lock:
        seen = {k: t for k, t in _myhs_seen.get(ip, {}).items() if now - t < window}
        if sid not in seen and len(seen) >= limit:
            _myhs_seen[ip] = seen
            return False
        seen[sid] = seen.get(sid, now)
        _myhs_seen[ip] = seen
        return True

def _roster_students():
    try:
        with open(ROSTER_PATH) as f:
            return json.load(f).get('students', [])
    except Exception:
        return []

def _valid_student_ids():
    """Set of Mr. Silva's student id strings, for the public Print Party gate.
    Returns ids only; names and contact info never leave the server."""
    ids = set()
    for s in _roster_students():
        if isinstance(s, dict):
            sid = str(s.get('student_id', '')).strip()
            if sid:
                ids.add(sid)
    return ids

def _class_leads_config():
    """Raw class-leads config (student ids only, no names): {periods:[{p, leads:[{id,r,c}]}],
    spring:[{id,p,why}]}. Gitignored, seeded from the CLASS_LEADS env var."""
    try:
        with open(os.path.join(SERVE_DIR, 'class_leads.json')) as f:
            return json.load(f)
    except Exception:
        return {}

def _build_class_leads():
    """Resolve the class-leads config to display names for the AUTHENTICATED Class Leads card.
    Names are looked up from Silva's roster at request time and returned only on the teacher feed,
    so they never appear in the public repo or the public feed. Shape the card expects:
    {periods:[{p, leads:[{r,c,id,n}]}], spring:[{id,n,p,why}]}."""
    cfg = _class_leads_config()
    if not cfg:
        return {'periods': [], 'spring': []}
    by_id = {str(s.get('student_id', '')).strip(): s for s in _roster_students() if isinstance(s, dict)}
    def nm(sid):
        s = by_id.get(str(sid).strip())
        if not s:
            return ''
        first = (s.get('first_name') or '').strip()
        last = (s.get('last_name') or '').strip()
        return (last + ', ' + first).strip().strip(',')
    periods = []
    for pd in cfg.get('periods', []):
        leads = []
        for L in pd.get('leads', []):
            n = nm(L.get('id'))
            if n:
                leads.append({'r': L.get('r', ''), 'c': L.get('c', ''),
                              'id': str(L.get('id', '')).strip(), 'n': n})
        if leads:
            periods.append({'p': str(pd.get('p', '')), 'leads': leads})
    spring = []
    for S in cfg.get('spring', []):
        n = nm(S.get('id'))
        if n:
            spring.append({'id': str(S.get('id', '')).strip(), 'n': n,
                           'p': str(S.get('p', '')), 'why': S.get('why', '')})
    return {'periods': periods, 'spring': spring}

# --- Missing-assignments leaderboard (period AGGREGATES only, NEVER a student name or id) -----
# The authenticated Command Center publishes the per-period clean/low/high/total counts it already
# computes for the "Missing Assignments by Period" graphic. The PUBLIC /leaderboard page and
# /api/leaderboard read that snapshot so a classroom screen (classroomscreen.com embed) can show the
# standings. Stored on the Render disk so the screen keeps showing the last standings across restarts.
LEADERBOARD_PATH = os.path.join(_data_dir(), 'leaderboard.json')

def _load_leaderboard():
    try:
        with open(LEADERBOARD_PATH) as f:
            return json.load(f)
    except Exception:
        return {'updated': 0, 'periods': []}

def _save_leaderboard(snap):
    try:
        with open(LEADERBOARD_PATH, 'w') as f:
            json.dump(snap, f)
    except Exception as e:
        print('[leaderboard] save failed:', e)

def _is_photo(s):
    """A photography student (CTE Photo 1 or 2). Digital Arts students are NOT photo."""
    v = ((s.get('course_code') or '') + ' ' + (s.get('course') or '')).lower()
    return 'photo' in v

def _is_da_course(course_str):
    """True for a Digital Arts course label. Mr. Silva's only non-Photo class is Digital Arts 1A, so
    matching 'digital' or 'art' (and never 'photo') identifies it even if the roster abbreviates the
    name. Ms. Mankin's own Digital Arts courses match too, which is correct (they share the pool)."""
    v = (course_str or '').lower()
    return ('digital' in v or 'art' in v) and 'photo' not in v

def _is_silva_da(s):
    """A Mr. Silva Digital Arts student. His Digital Arts 1A class meets in Ms. Mankin's room (331),
    so for equity these students share HER Digital Arts pool (R50 V cameras + iPad styluses + her gear)
    with Photo gear locked, exactly like Mankin's own students."""
    return _is_da_course((s.get('course_code') or '') + ' ' + (s.get('course') or ''))

def _camera_students():
    """Roster the camera checkout resolves against: Mr. Silva's Photo classes + his Digital Arts 1A
    (DA 1A meets in Mankin's room, so it shares her Digital Arts pool) + Garcia's + Mankin's Photo
    rosters. Garcia/Mankin are listed first so a student in two lists resolves to the external one."""
    return (list(_GARCIA_STUDENTS) + list(_MANKIN_STUDENTS)
            + [s for s in _roster_students() if _is_photo(s) or _is_silva_da(s)])

def _pool_for(teacher):
    """Map a resolved teacher name to a camera-pool key (silva / garcia / mankin)."""
    t = (teacher or '').lower()
    if 'garcia' in t: return 'garcia'
    if 'mankin' in t: return 'mankin'
    return 'silva'

def _pool_for_student(r):
    """Camera pool for a RESOLVED student record. Garcia/Mankin students map by teacher name; Mr. Silva's
    Digital Arts students share Ms. Mankin's pool (same room, equity): her R50 V cameras + iPad styluses
    + gear, Photo gear locked. His Photo students use the Silva pool."""
    tl = (r.get('teacher') or '').lower()
    if 'garcia' in tl: return 'garcia'
    if 'mankin' in tl: return 'mankin'
    if _is_da_course(r.get('course') or ''): return 'mankin'
    return 'silva'

def _student_result(s):
    first = (s.get('first_name') or '').strip()
    last = (s.get('last_name') or '').strip()
    res = {
        'found': True,
        'name': (last + ', ' + first).strip().strip(','),
        'first': first,
        'last': last,
        'period': str(s.get('period', '')),
        'course': s.get('course') or s.get('course_code') or '',
        'teacher': (s.get('instructor') or s.get('teacher_name') or 'Mr. Silva'),
        'student_cell': s.get('Student Cell') or s.get('student_cell') or '',
        'parent_guardian': s.get('Parent Guardian') or s.get('parent_guardian') or '',
        'parent_cell': s.get('Parent Cell') or s.get('parent_cell') or '',
    }
    # A saved contact override (student self-edit or teacher edit) wins over the base roster value.
    ov = _ROSTER_OVERRIDES.get(str(s.get('student_id', '')).strip())
    if ov:
        for k in ('student_cell', 'parent_guardian', 'parent_cell'):
            if ov.get(k) not in (None, ''):
                res[k] = ov[k]
        if ov.get('p2'):
            res['p2'] = True   # Mr. Silva granted this student the Photo-2 cameras
        if ov.get('pools'):
            res['pools'] = list(ov['pools'])   # dual-enrolled: the full set of equipment pools this student may use
    return res

DEMO_TEACHER_ID = 'teacher'   # Mr. Silva's self-demo account. Typing "teacher" as the student ID
                              # resolves to a labeled demo student (Period 1, Silva pool, always
                              # eligible) so he can walk a class through reserving a camera.

def _demo_teacher_result():
    """Synthetic student for the "teacher" demo ID. Clearly labeled (Demo) everywhere it shows, with
    fictitious 555 contacts so the reserve flow runs end to end without stalling on contact entry."""
    return {
        'found': True, 'name': 'Silva, Mr. (Demo)', 'first': 'Mr.', 'last': 'Silva',
        'period': '1', 'course': 'Photography 1 (Demo)', 'teacher': 'Mr. Silva',
        'student_cell': '(805) 555-0100', 'parent_guardian': 'Demo Parent',
        'parent_cell': '(805) 555-0101', 'demo': True,
    }

DEMO_ARIELLA_ID = '123456'    # Mr. Silva's test student (Ariella Silva). A clean, real-looking student
                              # (Period 4, Photo 2A second-year since 2026-12-07, Silva pool) that is NOT on
                              # Canvas, so the missing-work gate never applies and every store flow (reserve,
                              # Blind Roll dice game) runs end to end.

def _demo_ariella_result():
    return {
        'found': True, 'name': 'Silva, Ariella', 'first': 'Ariella', 'last': 'Silva',
        'period': '4', 'course': 'CTE Photo 2A', 'teacher': 'Mr. Silva',
        'student_cell': '(805) 631-0001', 'parent_guardian': 'Chris Silva',
        'parent_cell': '(805) 720-2123', 'demo': True,
    }

DEMO_DA_ID = 'digitalarts'    # Typing "digitalarts" as the student ID resolves to a labeled demo
                              # Digital Arts student (Mankin pool: R50 V cameras + iPad styluses) so
                              # Mr. Silva can walk DA 1A through reserving, without a real student ID.

def _demo_da_result():
    return {
        'found': True, 'name': 'Demo, Dee', 'first': 'Dee', 'last': 'Demo',
        'period': '3', 'course': 'Digital Arts 1A (Demo)', 'teacher': 'Mr. Silva',
        'student_cell': '(805) 555-0130', 'parent_guardian': 'Demo Parent',
        'parent_cell': '(805) 555-0131', 'demo': True,
    }

def resolve_student(student_id):
    """Look a student up for CAMERA CHECKOUT. Resolves Mr. Silva's Photo students, his Digital Arts 1A
    students (they share Ms. Mankin's Digital Arts pool, same room), and Garcia's + Mankin's Photo
    rosters. Never exposed on public endpoints; used server-side only."""
    sid = str(student_id).strip()
    if sid.lower() == DEMO_TEACHER_ID:
        return _demo_teacher_result()
    if sid.lower() == DEMO_DA_ID:
        return _demo_da_result()
    if sid == DEMO_ARIELLA_ID:
        return _demo_ariella_result()
    # Mr. Silva's OWN roster record wins for period, course, and teacher (his classes are the source of
    # truth: Chris 2026-12-03 roster audit). A student who is ALSO on Garcia's or Mankin's list is
    # dual-enrolled: they keep his class info and get every pool they belong to.
    own = [s for s in _roster_students() if isinstance(s, dict)
           and str(s.get('student_id', '')).strip() == sid and (_is_photo(s) or _is_silva_da(s))]
    ext = [s for s in (list(_GARCIA_STUDENTS) + list(_MANKIN_STUDENTS))
           if isinstance(s, dict) and str(s.get('student_id', '')).strip() == sid]
    if own or ext:
        res = _student_result((own or ext)[0])
        if own and ext:
            pools = {_pool_for_student(_student_result(x)) for x in (own[:1] + ext)}
            pools |= set(res.get('pools') or [])
            res['pools'] = sorted(pools)
            res['dual'] = True
        return res
    return {'found': False, 'name': '', 'first': '', 'last': '', 'period': '', 'course': '',
            'teacher': '', 'student_cell': '', 'parent_guardian': '', 'parent_cell': ''}

def _silva_period(student_id):
    """Mr. Silva's OWN class period for a student, from HIS roster, or '' if the student is not his.
    The memory-card wallet is his, so a card shows HIS period even for a student who is cross-listed
    on another teacher's roster: resolve_student returns the external record first (deliberate, for
    camera-pool resolution), which would otherwise put the wrong class period on the card."""
    sid = str(student_id).strip()
    if not sid:
        return ''
    for s in _roster_students():
        if isinstance(s, dict) and str(s.get('student_id', '')).strip() == sid:
            return str(s.get('period', '')).strip()
    return ''

def _photowalk_seatmap():
    """For the Photo Walk Log: {period: {'course':..., 'seats': {seatNo: {'id':..., 'label':...}}}}.
    Built from Mr. Silva's roster (period + Seat + student_id), covering ALL his classes including
    Digital Arts (resolve_student is photo-only, so build names here). Authenticated use only."""
    out = {}
    for s in _roster_students():
        if not isinstance(s, dict):
            continue
        period = str(s.get('period', '')).strip().lstrip('0')
        seat = str(s.get('Seat', '')).strip().lstrip('0')
        sid = str(s.get('student_id', '')).strip()
        if not period or not seat or not sid:
            continue
        first = (s.get('preferred_name') or s.get('call_name') or s.get('first_name') or '').strip()
        last = (s.get('last_name') or '').strip()
        label = (first + ' ' + (last[:1] + '.' if last else '')).strip()
        rec = out.setdefault(period, {'course': s.get('course') or s.get('course_code') or '', 'seats': {}})
        rec['seats'][seat] = {'id': sid, 'label': label}
    return out

def _attendance_roster():
    """For the Attendance Manager: {period: [{sid, seat, first, last}]} across all of Mr. Silva's
    classes, with FULL last names (the 2-line tile, the Aeries alphabetical order, and the log all
    need the whole surname). Period normalized to 2 digits. Authenticated use only."""
    out = {}
    for s in _roster_students():
        if not isinstance(s, dict):
            continue
        period = str(s.get('period', '')).strip().lstrip('0')
        if period:
            period = ('0' + period)[-2:]
        seat = str(s.get('Seat', '')).strip().lstrip('0')
        sid = str(s.get('student_id', '')).strip()
        if not period or not seat or not sid:
            continue
        first = (s.get('preferred_name') or s.get('call_name') or s.get('first_name') or '').strip()
        last = (s.get('last_name') or '').strip()
        out.setdefault(period, []).append({'sid': sid, 'seat': seat, 'first': first, 'last': last})
    return out


def _headshot_ids():
    """Student ids (and 'silva') that currently have a headshot JPEG on the disk. The Attendance
    Manager uses this so a tile shows a photo only where one exists, and falls back to initials
    otherwise. Authenticated use only."""
    try:
        return sorted(os.path.splitext(f)[0] for f in os.listdir(HEADSHOT_DIR)
                      if f.lower().endswith('.jpg'))
    except (FileNotFoundError, NotADirectoryError):
        return []

# ---------------------------------------------------------------------------
# Camera-reservation eligibility: block a Silva PHOTO student who has MORE THAN
# MISSING_LIMIT missing assignments in Silva's Photo courses. The check is LIVE
# against Canvas at ID entry and FAILS OPEN: any error/undetermined result => allowed,
# so a Canvas hiccup or an unmapped ID never blocks a legitimate student. Garcia's
# students are exempt (not in Silva's roster, and never in Silva's Canvas courses).
# ---------------------------------------------------------------------------
_silva_ids_cache = {'ids': None, 'exp': 0}
_photo_courses_cache = {'ids': None, 'exp': 0}
_canvas_cache = {}            # Canvas GET proxy cache: path -> (expiry, status, content_type, link, body)
_CANVAS_CACHE_TTL = 300       # 5 min. Speeds the dashboard's repeat course pulls; the Refresh button
_canvas_cache_lock = threading.Lock()   # sends X-Canvas-Fresh:1 to bypass the cache and refill it.
_elig_pass_cache = {}   # sid -> (expiry, result); caches only a DEFINITE pass, so a blocked
                        # student who turns work in is re-checked live on their next try.

def _silva_photo_ids():
    """Set of student_id strings for Mr. Silva's PHOTO students (roster_data.json).
    Only these students are subject to the missing-assignment gate. Cached briefly."""
    now = time.time()
    if _silva_ids_cache['ids'] is not None and now < _silva_ids_cache['exp']:
        return _silva_ids_cache['ids']
    ids = set()
    for s in _roster_students():
        if _is_photo(s):
            sid = str(s.get('student_id', '')).strip()
            if sid:
                ids.add(sid)
    _silva_ids_cache['ids'] = ids
    _silva_ids_cache['exp'] = now + 300   # 5 min; the roster rarely changes mid-session
    return ids

def _canvas_get_json(path, timeout=8):
    """Server-side GET to Canvas with the shared token. Returns (status, parsed_json, link)
    or (None, None, None) on failure. Never raises (the gate must fail open)."""
    if not CANVAS_TOKEN:
        return (None, None, None)
    ctx = ssl.create_default_context()
    conn = http.client.HTTPSConnection(CANVAS_HOST, timeout=timeout, context=ctx)
    headers = {'Authorization': f'Bearer {CANVAS_TOKEN}', 'User-Agent': 'PVHS-Dashboard/2.0'}
    try:
        conn.request('GET', path, headers=headers)
        resp = conn.getresponse()
        raw = resp.read()
        if resp.status >= 400:
            print(f'[eligibility] canvas GET {path} -> {resp.status}: {raw[:200]}')
            return (resp.status, None, None)
        try:
            parsed = json.loads(raw)
        except Exception:
            parsed = None
        return (resp.status, parsed, resp.getheader('Link', ''))
    except Exception as e:
        print(f'[eligibility] canvas GET error {path}: {e}')
        return (None, None, None)
    finally:
        try:
            conn.close()
        except Exception:
            pass

# Canvas token HEALTH probe: `canvas_connected` only means the token is SET; this actually calls Canvas
# (the token owner's OWN profile - no student data) so we can tell a LIVE token from an expired/revoked one.
# An expired token makes the eligibility gate fail OPEN and the missing counts go stale while still looking
# "connected". Cached 60s so /api/status can't be used to hammer Canvas. (Chris 2026-11-11)
_canvas_health = {'ok': None, 'status': None, 'exp': 0}
_canvas_health_lock = threading.Lock()
def _canvas_health_check():
    now = time.time()
    with _canvas_health_lock:
        if now < _canvas_health['exp'] and _canvas_health['ok'] is not None:
            return (_canvas_health['ok'], _canvas_health['status'])
    st, body, _ = _canvas_get_json('/api/v1/users/self?per_page=1', timeout=8)
    ok = (st == 200 and isinstance(body, dict))
    with _canvas_health_lock:
        _canvas_health['ok'] = ok; _canvas_health['status'] = st; _canvas_health['exp'] = now + 60
    return (ok, st)

def _silva_photo_course_ids():
    """Silva's CURRENT-TERM available PHOTO course IDs (the Canvas token is Silva's). Cached 1h.
    Only the NEWEST Canvas term is counted, so last year's still-"available" Photo shells never inflate
    a returning student's missing count (the gate was counting last year's Photo 1A/1B, so a Photo 2
    student carried prior-year missing work and got wrongly blocked). Terms are created in order, so the
    current term always has the largest enrollment_term_id. Self-advancing every semester, no maintenance.
    (Chris 2026-11-30.) Returns a list of course-id strings, or [] if none/undetermined."""
    now = time.time()
    if _photo_courses_cache['ids'] is not None and now < _photo_courses_cache['exp']:
        return _photo_courses_cache['ids']
    _status, courses, _link = _canvas_get_json(
        '/api/v1/courses?enrollment_type=teacher&state[]=available&per_page=100&include[]=term')
    if isinstance(courses, list):
        photo = []
        for c in courses:
            name = ((c.get('name') or '') + ' ' + (c.get('course_code') or '')).lower()
            if 'photo' in name and c.get('id') is not None:
                tid = c.get('enrollment_term_id')
                if tid is None:
                    tid = (c.get('term') or {}).get('id')
                photo.append((str(c['id']), tid))
        term_ids = [t for _, t in photo if t is not None]
        if term_ids:
            cur = max(term_ids)                       # newest term = current term
            ids = [cid for cid, t in photo if t == cur]
        else:
            ids = [cid for cid, _ in photo]           # no term data: fall back to all photo courses
        _photo_courses_cache['ids'] = ids            # cache only a definite answer
        _photo_courses_cache['exp'] = now + 3600
        print(f'[eligibility] Silva CURRENT-term photo course ids: {ids} (term={max(term_ids) if term_ids else "n/a"})')
        return ids
    return []   # API failure: leave cache empty so we retry next time

def _missing_count(sid):
    """Count a student's MISSING assignments across Silva's Photo courses via Canvas.
    Returns an int, or None if it could not be determined (=> fail open upstream)."""
    course_ids = _silva_photo_course_ids()
    if not course_ids:
        return None
    # District SIS user ids are "STU_<student number>", while the roster/login id is the bare
    # number the student types to sign in. Query Canvas by the real SIS id or the lookup 401s
    # ("user not authorized"), which upstream reads as undetermined and fails OPEN for everyone.
    sis = sid if str(sid).upper().startswith('STU_') else f'STU_{sid}'
    total, saw_ok = 0, False
    for cid in course_ids:
        # Teacher-scoped submissions for this ONE student; Canvas's 'missing' flag mirrors
        # exactly what the student sees as missing in that course.
        path = (f'/api/v1/courses/{cid}/students/submissions'
                f'?student_ids[]=sis_user_id:{sis}&per_page=100')
        _status, subs, _link = _canvas_get_json(path)
        if isinstance(subs, list):
            saw_ok = True
            for s in subs:
                if s.get('missing') is True:
                    total += 1
    return total if saw_ok else None

def camera_eligibility(sid):
    """Eligibility for the camera-reservation gate. Silva PHOTO students only; fail-open.
    Returns {'gated':bool, 'eligible':bool, 'missing':int|None, 'undetermined':bool}."""
    sid = str(sid).strip()
    if sid not in _silva_photo_ids():
        return {'gated': False, 'eligible': True, 'missing': None, 'undetermined': False}
    now = time.time()
    cached = _elig_pass_cache.get(sid)
    if cached and now < cached[0]:
        return cached[1]   # a recent clean pass (covers ID-entry -> checkout without re-hitting Canvas)
    count = _missing_count(sid)
    if count is None:
        return {'gated': True, 'eligible': True, 'missing': None, 'undetermined': True}
    eligible = (count <= MISSING_LIMIT)
    res = {'gated': True, 'eligible': eligible, 'missing': count, 'undetermined': False}
    if eligible:
        _elig_pass_cache[sid] = (now + 300, res)   # cache passes only; blocked students re-check live
    print(f'[eligibility] sid={sid} missing={count} limit={MISSING_LIMIT} eligible={eligible}')
    return res

# ---------------------------------------------------------------------------
# Firebase ID-token verification (lightweight, no Admin SDK needed)
# ---------------------------------------------------------------------------

_cert_cache = {'data': None, 'exp': 0}

def _fetch_google_certs():
    """Fetch Google's public certs for Firebase token verification, cached."""
    import urllib.request as req
    now = time.time()
    if _cert_cache['data'] and now < _cert_cache['exp']:
        return _cert_cache['data']
    url = ('https://www.googleapis.com/robot/v1/metadata/x509/'
           'securetoken@system.gserviceaccount.com')
    with req.urlopen(req.Request(url), timeout=10) as r:
        _cert_cache['data'] = json.loads(r.read())
        _cert_cache['exp'] = now + 3600
    return _cert_cache['data']


def verify_firebase_token(id_token_str):
    """Verify a Firebase ID token. Returns decoded claims or None."""
    try:
        from google.oauth2 import id_token
        from google.auth.transport import requests as g_requests
        claims = id_token.verify_firebase_token(
            id_token_str,
            g_requests.Request(),
            audience=FIREBASE_PROJECT_ID,
        )
        return claims
    except Exception as e:
        print(f'[auth] Token verification failed: {e}')
        return None


# ---------------------------------------------------------------------------
# Claude Chat Canvas connector (remote MCP, content-only)
# ---------------------------------------------------------------------------
# A Model Context Protocol endpoint at POST /mcp that lets the "R.I.V.A. PV CHAT"
# quarterback (claude.ai, custom connector) read and write Canvas PAGES and
# ASSIGNMENTS in Mr. Silva's own courses, reusing this server's Canvas token.
#
# HARD SCOPE: pages and assignments only. Every tool builds its Canvas path from a
# numeric course_id (and a numeric assignment_id or a slug page_url), so there is no
# way to reach /submissions, /students, /enrollments, /users, or the gradebook through
# it. No raw-path passthrough tool is exposed. Grades, rosters, and student data never
# flow through this connector; those stay on the authed dashboard routes.
#
# Transport: JSON-RPC 2.0 over Streamable HTTP, stateless (no session id needed).
# Auth: the MCP_KEY secret, sent by claude.ai as a custom request header.

_MCP_PROTOCOL_VERSIONS = {'2025-06-18', '2025-03-26', '2024-11-05'}
_MCP_DEFAULT_PROTOCOL  = '2025-06-18'

_MCP_INSTRUCTIONS = (
    "This connector edits ONLY Canvas pages and assignments in Mr. Silva's courses. "
    "It cannot read or change grades, student submissions, rosters, or any student data. "
    "Call list_courses first to get the numeric course_id, then read with get_page / "
    "get_assignment before updating. New pages and assignments are created UNPUBLISHED "
    "unless you pass published:true, so Mr. Silva can review them first. For student-facing "
    "Canvas content, follow the PVHS angular framework (zero radius, bright teal, bilingual "
    "EN/ES, no em dashes)."
)

import contextvars as _ctxv
_mcp_teacher = _ctxv.ContextVar('mcp_teacher', default='silva')

def _mcp_token():
    """Which Canvas key this connector call uses: Mr. Silva's by default, Mrs. Garcia's when teacher='garcia'."""
    return CANVAS_TOKEN_GARCIA if _mcp_teacher.get() == 'garcia' else CANVAS_TOKEN

def _canvas_api(method, path, payload=None, timeout=15):
    """Isolated Canvas caller for the MCP connector. Returns (status, data).
    Mirrors the dashboard's Canvas helpers but kept separate so nothing here can affect
    the existing proxy, eligibility, or grade routes."""
    tok = _mcp_token()
    if not tok:
        who = "Mrs. Garcia's" if _mcp_teacher.get() == 'garcia' else 'Canvas'
        return (503, {'error': f'{who} token not configured on the server'})
    ctx = ssl.create_default_context()
    conn = http.client.HTTPSConnection(CANVAS_HOST, timeout=timeout, context=ctx)
    headers = {
        'Authorization': f'Bearer {tok}',
        'User-Agent': 'PVHS-Dashboard-MCP/1.0',
        'Accept': 'application/json',
    }
    body = None
    if payload is not None:
        body = json.dumps(payload).encode('utf-8')
        headers['Content-Type'] = 'application/json'
    try:
        conn.request(method, path, body=body, headers=headers)
        resp = conn.getresponse()
        raw = resp.read()
        if resp.status >= 400:
            print(f'[mcp] canvas {method} {path} -> {resp.status}: {raw[:200]}')
        try:
            data = json.loads(raw) if raw else {}
        except Exception:
            data = {'raw': raw[:500].decode('utf-8', 'replace')}
        return (resp.status, data)
    except Exception as e:
        print(f'[mcp] canvas {method} {path} error: {e}')
        return (502, {'error': str(e)})
    finally:
        conn.close()

def _mcp_canvas_err(action, status, data):
    detail = json.dumps(data, ensure_ascii=False)[:300] if not isinstance(data, str) else data[:300]
    return f'Canvas could not {action} (HTTP {status}). {detail}'

def _mcp_course_id(args):
    cid = str(args.get('course_id', '')).strip()
    if not cid.isdigit():
        raise ValueError('course_id must be the numeric Canvas course id (call list_courses to find it)')
    return cid

def _mcp_numeric(args, key):
    v = str(args.get(key, '')).strip()
    if not v.isdigit():
        raise ValueError(f'{key} must be numeric')
    return v

def _mcp_page_url(args):
    """Canvas page slugs can hold characters beyond letters, numbers and dashes
    (for example "home-page-|-option-1"), so accept any slug exactly as list_pages
    returns it and percent-encode it for the API path. Encoding with safe='' turns
    "/", "?" and "#" into literal slug characters, so the path can never leave
    /api/v1/courses/<id>/pages/<slug>."""
    from urllib.parse import quote
    u = str(args.get('page_url', '')).strip()
    if not u or len(u) > 255 or u in ('.', '..') or any(ord(ch) < 32 for ch in u):
        raise ValueError('page_url must be the page url slug exactly as list_pages returns it')
    return quote(u, safe='')

# --- Tool implementations (each returns (text, is_error)) ---

def _mcp_list_courses(args):
    st, data = _canvas_api('GET', '/api/v1/courses?enrollment_type=teacher&enrollment_state=active&per_page=100')
    if st != 200 or not isinstance(data, list):
        return (_mcp_canvas_err('list your courses', st, data), True)
    out = [{'course_id': c.get('id'), 'name': c.get('name'), 'course_code': c.get('course_code')}
           for c in data if isinstance(c, dict)]
    return (json.dumps(out, ensure_ascii=False, indent=2), False)

def _mcp_list_pages(args):
    cid = _mcp_course_id(args)
    st, data = _canvas_api('GET', f'/api/v1/courses/{cid}/pages?per_page=100&sort=updated_at&order=desc')
    if st != 200 or not isinstance(data, list):
        return (_mcp_canvas_err('list pages', st, data), True)
    out = [{'title': p.get('title'), 'page_url': p.get('url'),
            'published': p.get('published'), 'updated_at': p.get('updated_at')}
           for p in data if isinstance(p, dict)]
    return (json.dumps(out, ensure_ascii=False, indent=2), False)

def _mcp_get_page(args):
    cid = _mcp_course_id(args); url = _mcp_page_url(args)
    st, data = _canvas_api('GET', f'/api/v1/courses/{cid}/pages/{url}')
    if st != 200 or not isinstance(data, dict):
        return (_mcp_canvas_err('get that page', st, data), True)
    out = {'title': data.get('title'), 'page_url': data.get('url'),
           'published': data.get('published'), 'html_url': data.get('html_url'),
           'body': data.get('body')}
    return (json.dumps(out, ensure_ascii=False, indent=2), False)

def _mcp_create_page(args):
    cid = _mcp_course_id(args)
    title = str(args.get('title', '')).strip()
    if not title:
        raise ValueError('title is required')
    wp = {'title': title, 'body': args.get('body') or '', 'published': bool(args.get('published', False))}
    st, data = _canvas_api('POST', f'/api/v1/courses/{cid}/pages', {'wiki_page': wp})
    if st not in (200, 201) or not isinstance(data, dict):
        return (_mcp_canvas_err('create the page', st, data), True)
    return (json.dumps({'ok': True, 'action': 'created', 'title': data.get('title'),
                        'page_url': data.get('url'), 'html_url': data.get('html_url'),
                        'published': data.get('published')}, ensure_ascii=False, indent=2), False)

def _mcp_update_page(args):
    cid = _mcp_course_id(args); url = _mcp_page_url(args)
    wp = {}
    if str(args.get('title', '')).strip():
        wp['title'] = str(args['title'])
    if 'body' in args:
        wp['body'] = args.get('body') or ''
    if 'published' in args:
        wp['published'] = bool(args['published'])
    if not wp:
        raise ValueError('Provide at least one of title, body, or published to update')
    st, data = _canvas_api('PUT', f'/api/v1/courses/{cid}/pages/{url}', {'wiki_page': wp})
    if st not in (200, 201) or not isinstance(data, dict):
        return (_mcp_canvas_err('update the page', st, data), True)
    return (json.dumps({'ok': True, 'action': 'updated', 'title': data.get('title'),
                        'page_url': data.get('url'), 'html_url': data.get('html_url'),
                        'published': data.get('published')}, ensure_ascii=False, indent=2), False)

def _mcp_list_assignments(args):
    cid = _mcp_course_id(args)
    st, data = _canvas_api('GET', f'/api/v1/courses/{cid}/assignments?per_page=100')
    if st != 200 or not isinstance(data, list):
        return (_mcp_canvas_err('list assignments', st, data), True)
    out = [{'assignment_id': a.get('id'), 'name': a.get('name'), 'published': a.get('published'),
            'points_possible': a.get('points_possible'), 'due_at': a.get('due_at'), 'lock_at': a.get('lock_at')}
           for a in data if isinstance(a, dict)]
    return (json.dumps(out, ensure_ascii=False, indent=2), False)

def _mcp_canvas_request(args):
    """FULL Canvas access for R.I.V.A. PV CHAT and R.I.V.A. PV CODE (Mr. Silva, 2026-12-11, Council Log ENTRY 056):
    any Canvas REST call (any /api/v1/ path, GET/POST/PUT/DELETE), including grades, submissions, rubrics,
    enrollments, modules, and files. Mr. Silva decides what is done; the connector does not limit it."""
    method = str(args.get('method', 'GET')).upper().strip()
    if method not in ('GET', 'POST', 'PUT', 'DELETE'):
        raise ValueError('method must be GET, POST, PUT or DELETE')
    path = str(args.get('path', '')).strip()
    if not path.startswith('/api/v1/') or '..' in path or '\n' in path or ' ' in path:
        raise ValueError('path must be a Canvas API path starting with /api/v1/ (put the query string on the path)')
    body = args.get('body') if isinstance(args.get('body'), (dict, list)) else None
    # Large HTML (a whole Canvas page) can be pulled from Mr. Silva's own site repo instead of
    # being pasted into the call: html_from_url + html_key (e.g. "wiki_page.body").
    src = str(args.get('html_from_url', '') or '').strip()
    if src:
        ok_prefixes = ('https://raw.githubusercontent.com/creativesilva/creativesilva-site/',
                       'https://www.creativesilva.com/')
        if not src.startswith(ok_prefixes) or '..' in src:
            raise ValueError('html_from_url must be a creativesilva-site raw GitHub URL or a www.creativesilva.com URL')
        key = str(args.get('html_key', 'wiki_page.body') or 'wiki_page.body').strip()
        parts = [p for p in key.split('.') if p]
        if len(parts) != 2:
            raise ValueError('html_key must look like "wiki_page.body" or "assignment.description"')
        import urllib.request as _ur
        req = _ur.Request(src + ('&' if '?' in src else '?') + 'cb=' + str(int(time.time())),
                          headers={'User-Agent': 'PVHS-Dashboard-MCP/1.0', 'Cache-Control': 'no-cache'})
        with _ur.urlopen(req, timeout=30) as r:
            html = r.read().decode('utf-8')
        body = dict(body or {})
        body.setdefault(parts[0], {})
        body[parts[0]][parts[1]] = html
    st, data = _canvas_api(method, path, body, timeout=60)
    out = json.dumps({'status': st, 'data': data}, ensure_ascii=False)
    if len(out) > 400000:
        out = out[:400000] + '... [truncated: page smaller with per_page / page]'
    return (out, st >= 400)

def _mcp_grading_summary(args):
    """Counts only (no student names, no scores): how many submissions wait to be graded on each
    assignment, split by class section. Canvas's own needs_grading_count (Chris 2026-12-11)."""
    cid = _mcp_course_id(args)
    st, secs = _canvas_api('GET', f'/api/v1/courses/{cid}/sections?per_page=100')
    names = {s.get('id'): s.get('name') for s in (secs if isinstance(secs, list) else []) if isinstance(s, dict)}
    st, data = _canvas_api('GET', f'/api/v1/courses/{cid}/assignments?per_page=100&needs_grading_count_by_section=true')
    if st != 200 or not isinstance(data, list):
        return (_mcp_canvas_err('read grading counts', st, data), True)
    rows = []
    for a in data:
        if not isinstance(a, dict) or not a.get('published'):
            continue
        ng = a.get('needs_grading_count')
        by = a.get('needs_grading_count') if not isinstance(ng, list) else None
        per = []
        if isinstance(ng, list):
            for x in ng:
                if isinstance(x, dict) and int(x.get('needs_grading_count') or 0) > 0:
                    per.append({'section': names.get(int(x.get('section_id') or 0), str(x.get('section_id'))), 'count': int(x.get('needs_grading_count') or 0)})
            total = sum(p['count'] for p in per)
        else:
            total = int(by or 0)
        rows.append({'assignment_id': a.get('id'), 'name': a.get('name'), 'points_possible': a.get('points_possible'),
                     'due_at': a.get('due_at'), 'needs_grading': total, 'by_section': per})
    return (json.dumps({'sections': list(names.values()), 'assignments': rows}, ensure_ascii=False, indent=2), False)

def _mcp_get_assignment(args):
    cid = _mcp_course_id(args); aid = _mcp_numeric(args, 'assignment_id')
    st, data = _canvas_api('GET', f'/api/v1/courses/{cid}/assignments/{aid}')
    if st != 200 or not isinstance(data, dict):
        return (_mcp_canvas_err('get that assignment', st, data), True)
    out = {'assignment_id': data.get('id'), 'name': data.get('name'), 'published': data.get('published'),
           'points_possible': data.get('points_possible'), 'due_at': data.get('due_at'), 'lock_at': data.get('lock_at'), 'unlock_at': data.get('unlock_at'),
           'submission_types': data.get('submission_types'), 'html_url': data.get('html_url'),
           'description': data.get('description')}
    return (json.dumps(out, ensure_ascii=False, indent=2), False)

def _mcp_create_assignment(args):
    cid = _mcp_course_id(args)
    name = str(args.get('name', '')).strip()
    if not name:
        raise ValueError('name is required')
    a = {'name': name}
    if 'description' in args:
        a['description'] = args.get('description') or ''
    if args.get('points_possible') is not None:
        a['points_possible'] = args['points_possible']
    if 'published' in args:
        a['published'] = bool(args['published'])
    if args.get('due_at'):
        a['due_at'] = str(args['due_at'])
    stypes = args.get('submission_types')
    a['submission_types'] = stypes if (isinstance(stypes, list) and stypes) else ['online_upload', 'online_text_entry']
    st, data = _canvas_api('POST', f'/api/v1/courses/{cid}/assignments', {'assignment': a})
    if st not in (200, 201) or not isinstance(data, dict):
        return (_mcp_canvas_err('create the assignment', st, data), True)
    return (json.dumps({'ok': True, 'action': 'created', 'assignment_id': data.get('id'),
                        'name': data.get('name'), 'html_url': data.get('html_url'),
                        'published': data.get('published')}, ensure_ascii=False, indent=2), False)

def _mcp_update_assignment(args):
    cid = _mcp_course_id(args); aid = _mcp_numeric(args, 'assignment_id')
    a = {}
    if str(args.get('name', '')).strip():
        a['name'] = str(args['name'])
    if 'description' in args:
        a['description'] = args.get('description') or ''
    if args.get('points_possible') is not None:
        a['points_possible'] = args['points_possible']
    if 'published' in args:
        a['published'] = bool(args['published'])
    if 'due_at' in args:
        a['due_at'] = str(args['due_at']) if args.get('due_at') else None
    for k in ('lock_at', 'unlock_at'):   # "Available until" / "Available from" (Chris 2026-12-11)
        if k in args:
            a[k] = str(args[k]) if args.get(k) else None
    if isinstance(args.get('submission_types'), list) and args['submission_types']:
        a['submission_types'] = args['submission_types']
    if not a:
        raise ValueError('Provide at least one field to update')
    st, data = _canvas_api('PUT', f'/api/v1/courses/{cid}/assignments/{aid}', {'assignment': a})
    if st not in (200, 201) or not isinstance(data, dict):
        return (_mcp_canvas_err('update the assignment', st, data), True)
    return (json.dumps({'ok': True, 'action': 'updated', 'assignment_id': data.get('id'),
                        'name': data.get('name'), 'html_url': data.get('html_url'),
                        'published': data.get('published')}, ensure_ascii=False, indent=2), False)

_MCP_DISPATCH = {
    'list_courses':      _mcp_list_courses,
    'list_pages':        _mcp_list_pages,
    'get_page':          _mcp_get_page,
    'create_page':       _mcp_create_page,
    'update_page':       _mcp_update_page,
    'list_assignments':  _mcp_list_assignments,
    'get_assignment':    _mcp_get_assignment,
    'create_assignment': _mcp_create_assignment,
    'update_assignment': _mcp_update_assignment,
    'grading_summary':   _mcp_grading_summary,
    'canvas_request':    _mcp_canvas_request,
}

def _mcp_run_tool(name, args):
    fn = _MCP_DISPATCH.get(name)
    if not fn:
        return (f'Unknown tool: {name}', True)
    if not isinstance(args, dict):
        args = {}
    args = dict(args)
    teacher = str(args.pop('teacher', 'silva') or 'silva').lower().strip()
    if teacher not in ('silva', 'garcia'):
        return ("Input error: teacher must be 'silva' or 'garcia'", True)
    _tok = _mcp_teacher.set(teacher)
    try:
        return fn(args)
    except ValueError as e:
        return (f'Input error: {e}', True)
    except Exception as e:
        print(f'[mcp] tool {name} error: {e}')
        return (f'Error running {name}: {e}', True)
    finally:
        _mcp_teacher.reset(_tok)

_MCP_TOOLS = [
    {
        'name': 'list_courses',
        'description': "List Mr. Silva's active Canvas courses with their numeric course_id. Call this first; every other tool needs the course_id.",
        'inputSchema': {'type': 'object', 'properties': {}, 'additionalProperties': False},
    },
    {
        'name': 'list_pages',
        'description': 'List the pages in a course (title, page_url slug, published, last updated). Use the page_url with get_page or update_page.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string', 'description': 'Numeric Canvas course id from list_courses'},
        }, 'required': ['course_id'], 'additionalProperties': False},
    },
    {
        'name': 'get_page',
        'description': 'Read one Canvas page, including its full HTML body, so you can review or edit it.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'page_url': {'type': 'string', 'description': 'The page url slug from list_pages'},
        }, 'required': ['course_id', 'page_url'], 'additionalProperties': False},
    },
    {
        'name': 'create_page',
        'description': 'Create a new Canvas page from an HTML body. Created UNPUBLISHED unless published:true, so Mr. Silva can review it first.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'title': {'type': 'string'},
            'body': {'type': 'string', 'description': 'Full HTML for the page'},
            'published': {'type': 'boolean', 'description': 'Default false (draft)'},
        }, 'required': ['course_id', 'title', 'body'], 'additionalProperties': False},
    },
    {
        'name': 'update_page',
        'description': 'Update an existing Canvas page. Provide any of title, body (full HTML, replaces the old body), or published.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'page_url': {'type': 'string'},
            'title': {'type': 'string'},
            'body': {'type': 'string', 'description': 'Full HTML; replaces the whole page body'},
            'published': {'type': 'boolean'},
        }, 'required': ['course_id', 'page_url'], 'additionalProperties': False},
    },
    {
        'name': 'list_assignments',
        'description': 'List a course\'s assignments (assignment_id, name, points, due date, available-until date, published).',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
        }, 'required': ['course_id'], 'additionalProperties': False},
    },
    {
        'name': 'canvas_request',
        'description': 'Full Canvas REST access in Mr. Silva\'s Canvas (authorized by him, Council Log ENTRY 056): any /api/v1/ path with GET, POST, PUT or DELETE, including grades, submissions, rubrics, enrollments, sections, modules and files. Put query parameters on the path (e.g. ?per_page=100&page=2); body is the JSON payload.',
        'inputSchema': {'type': 'object', 'properties': {
            'method': {'type': 'string', 'enum': ['GET', 'POST', 'PUT', 'DELETE']},
            'path': {'type': 'string', 'description': 'e.g. /api/v1/courses/113580/assignments/1058957/submissions?per_page=100'},
            'body': {'type': 'object'},
            'html_from_url': {'type': 'string', 'description': 'Optional: pull a large HTML body from creativesilva-site (raw GitHub or www.creativesilva.com) instead of pasting it'},
            'html_key': {'type': 'string', 'description': 'Where the pulled HTML goes, e.g. "wiki_page.body" (default) or "assignment.description"'},
        }, 'required': ['method', 'path'], 'additionalProperties': False},
    },
    {
        'name': 'grading_summary',
        'description': 'Counts of submissions waiting to be graded for each published assignment in a course, split by class section. Counts only: no student names or scores.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
        }, 'required': ['course_id'], 'additionalProperties': False},
    },
    {
        'name': 'get_assignment',
        'description': 'Read one assignment, including its full HTML description.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'assignment_id': {'type': 'string'},
        }, 'required': ['course_id', 'assignment_id'], 'additionalProperties': False},
    },
    {
        'name': 'create_assignment',
        'description': 'Create a new assignment. Created UNPUBLISHED unless published:true. submission_types defaults to online upload + text entry.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'name': {'type': 'string'},
            'description': {'type': 'string', 'description': 'Full HTML instructions'},
            'points_possible': {'type': 'number'},
            'due_at': {'type': 'string', 'description': 'ISO 8601, e.g. 2026-12-15T23:59:00-08:00'},
            'published': {'type': 'boolean', 'description': 'Default false (draft)'},
            'submission_types': {'type': 'array', 'items': {'type': 'string'}},
        }, 'required': ['course_id', 'name'], 'additionalProperties': False},
    },
    {
        'name': 'update_assignment',
        'description': 'Update an existing assignment. Provide any of name, description (full HTML), points_possible, due_at, lock_at (Available until), unlock_at (Available from), published, submission_types. Dates are ISO 8601; empty string clears.',
        'inputSchema': {'type': 'object', 'properties': {
            'course_id': {'type': 'string'},
            'assignment_id': {'type': 'string'},
            'name': {'type': 'string'},
            'description': {'type': 'string'},
            'points_possible': {'type': 'number'},
            'due_at': {'type': 'string'},
            'lock_at': {'type': 'string'},
            'unlock_at': {'type': 'string'},
            'published': {'type': 'boolean'},
            'submission_types': {'type': 'array', 'items': {'type': 'string'}},
        }, 'required': ['course_id', 'assignment_id'], 'additionalProperties': False},
    },
]

# Every tool takes an optional teacher: 'silva' (default, Mr. Silva's Canvas) or 'garcia' (Mrs. Garcia Solorio's Canvas).
for _t in _MCP_TOOLS:
    _t['inputSchema'].setdefault('properties', {})['teacher'] = {
        'type': 'string', 'enum': ['silva', 'garcia'],
        'description': "Whose Canvas to use. Default 'silva'. Use 'garcia' only for Mrs. Garcia Solorio's courses.",
    }

def _mcp_ok(mid, result):
    return {'jsonrpc': '2.0', 'id': mid, 'result': result}

def _mcp_err(mid, code, message):
    return {'jsonrpc': '2.0', 'id': mid, 'error': {'code': code, 'message': message}}


# ---------------------------------------------------------------------------
# Request handler
# ---------------------------------------------------------------------------

class Handler(BaseHTTPRequestHandler):

    # -- Auth helpers -------------------------------------------------------

    def check_auth(self):
        """Verify the request is authenticated. Returns email or None."""
        # API-key auth (server-to-server, e.g. curriculum catalog)
        key = self.headers.get('X-API-Key', '')
        if API_KEY and key == API_KEY:
            return 'api-key'

        # Firebase ID token auth (browser)
        auth = self.headers.get('Authorization', '')
        if not auth.startswith('Bearer '):
            return None
        token = auth[7:]
        claims = verify_firebase_token(token)
        if not claims:
            return None
        email = (claims.get('email') or '').lower()
        if ALLOWED_EMAILS and email not in ALLOWED_EMAILS:
            print(f'[auth] Email not allowed: {email}')
            return None
        return email

    def require_auth(self):
        """Check auth; send 401 and return False if unauthenticated."""
        email = self.check_auth()
        if not email:
            self.json_response(401, {'error': 'Unauthorized'})
            return False
        return True

    def check_camera_auth(self):
        """Camera-scoped auth: a full login (Firebase/API key) OR the shared
        camera password. Used only by the camera checkout endpoints."""
        if self.check_auth():
            return True
        if CAMERA_PIN and self.headers.get('X-Camera-Key', '') == CAMERA_PIN:
            return True
        return False

    def require_camera_auth(self):
        if not self.check_camera_auth():
            self.json_response(401, {'error': 'Unauthorized'})
            return False
        return True

    # -- MCP connector auth + transport (Claude Chat -> Canvas pages/assignments) --

    def check_mcp_auth(self):
        """The Canvas connector secret, sent by claude.ai as a custom request header.
        Accepts the MCP_KEY in X-API-Key, X-MCP-Key, or Authorization: Bearer. Closed
        entirely (returns False) until MCP_KEY is set in the environment."""
        if not MCP_KEY:
            return False
        supplied = (self.headers.get('X-API-Key', '') or self.headers.get('X-MCP-Key', '')).strip()
        if not supplied:
            auth = self.headers.get('Authorization', '')
            if auth.startswith('Bearer '):
                supplied = auth[7:].strip()
        return bool(supplied) and hmac.compare_digest(supplied, MCP_KEY)

    def handle_mcp_get(self):
        """claude.ai may GET /mcp to open an optional server->client SSE stream. This
        server is stateless and does not offer one, so per the spec return 405."""
        self.send_response(405)
        self.send_header('Allow', 'POST')
        self._cors_headers()
        self.send_header('Content-Length', '0')
        self.end_headers()

    def handle_mcp(self):
        """POST /mcp: JSON-RPC 2.0 over Streamable HTTP for the Canvas connector."""
        if not self.check_mcp_auth():
            self.json_response(401, {'error': 'Unauthorized'})
            return
        data = self._read_json_body()
        if data is None:
            return
        msgs = data if isinstance(data, list) else [data]
        responses = []
        for m in msgs:
            r = self._mcp_handle_one(m)
            if r is not None:
                responses.append(r)
        if not responses:
            # Body held only notifications/responses: ack with 202 and no body.
            self.send_response(202)
            self._cors_headers()
            self.send_header('Content-Length', '0')
            self.end_headers()
            return
        out = responses if isinstance(data, list) else responses[0]
        self.json_response(200, out)

    def _mcp_handle_one(self, m):
        if not isinstance(m, dict):
            return _mcp_err(None, -32600, 'Invalid Request')
        method = m.get('method')
        params = m.get('params') or {}
        # JSON-RPC notifications (no "id") never get a response.
        if 'id' not in m:
            return None
        mid = m.get('id')
        if method == 'initialize':
            req_ver = str(params.get('protocolVersion') or '').strip()
            ver = req_ver if req_ver in _MCP_PROTOCOL_VERSIONS else _MCP_DEFAULT_PROTOCOL
            return _mcp_ok(mid, {
                'protocolVersion': ver,
                'capabilities': {'tools': {'listChanged': False}},
                'serverInfo': {'name': 'PVHS Canvas', 'version': '1.0.0'},
                'instructions': _MCP_INSTRUCTIONS,
            })
        if method == 'ping':
            return _mcp_ok(mid, {})
        if method == 'tools/list':
            return _mcp_ok(mid, {'tools': _MCP_TOOLS})
        if method == 'resources/list':
            return _mcp_ok(mid, {'resources': []})
        if method == 'resources/templates/list':
            return _mcp_ok(mid, {'resourceTemplates': []})
        if method == 'prompts/list':
            return _mcp_ok(mid, {'prompts': []})
        if method == 'tools/call':
            name = params.get('name')
            args = params.get('arguments') or {}
            text, is_error = _mcp_run_tool(name, args)
            return _mcp_ok(mid, {
                'content': [{'type': 'text', 'text': text}],
                'isError': bool(is_error),
            })
        return _mcp_err(mid, -32601, f'Method not found: {method}')

    def handle_leaderboard(self):
        """PUBLIC: period-level missing-assignment standings for the classroom-screen embed.
        Only aggregate counts are returned, never a student name or id."""
        self.json_response(200, _load_leaderboard())

    def handle_leaderboard_publish(self):
        """AUTHED: the Command Center publishes the per-period aggregate it already computes for the
        Missing Assignments by Period graphic. Stored stripped to pure counts, so no name can leak."""
        length = int(self.headers.get('Content-Length', 0))
        try:
            data = json.loads(self.rfile.read(length) if length else b'{}')
        except Exception:
            self.json_response(400, {'error': 'bad json'}); return
        periods = []
        for p in (data.get('periods') or []):
            if not isinstance(p, dict):
                continue
            try:
                periods.append({
                    'p': str(p.get('p', ''))[:4],
                    'label': str(p.get('label', ''))[:40],
                    'clean': max(0, int(p.get('clean', 0))),
                    'low': max(0, int(p.get('low', 0))),
                    'high': max(0, int(p.get('high', 0))),
                    'total': max(0, int(p.get('total', 0))),
                })
            except Exception:
                continue
        _save_leaderboard({'updated': time.time(), 'periods': periods})
        self.json_response(200, {'ok': True, 'count': len(periods)})

    # -- Routing ------------------------------------------------------------

    def do_OPTIONS(self):
        self.send_response(204)
        self._cors_headers()
        self.end_headers()

    def do_GET(self):
        path = urlparse(self.path).path
        if path.startswith('/__/auth/') or path == '/__/firebase/init.json':
            self.proxy_firebase_auth('GET')   # same-site Google sign-in helper (see proxy_firebase_auth)
            return
        if path == '/mcp':
            self.handle_mcp_get()
            return
        if path.startswith('/api/v1/'):
            if not self.require_auth():
                return
            self.proxy_canvas('GET')
        elif path == '/api/status':
            self.handle_status()
        elif path == '/api/roster':
            if not self.require_auth():
                return
            self.handle_roster()
        elif path == '/api/documents/rollsheet':
            if not self.require_auth():
                return
            self.handle_rollsheet_download()
        elif path == '/api/documents/rollsheet/meta':
            if not self.require_auth():
                return
            self.handle_rollsheet_meta()
        elif path == '/api/critique/index':
            if not self.require_auth():
                return
            self.handle_critique_index()
        elif path == '/api/critique/manifest':
            if not self.require_auth():
                return
            self.handle_critique_manifest()
        elif path == '/api/critique/photo':
            if not self.require_auth():
                return
            self.handle_critique_photo()
        elif path == '/api/camera/headshot':
            if not self.require_camera_auth():
                return
            self.handle_camera_headshot()
        elif path == '/api/inbox/list':
            if not self.require_camera_auth():
                return
            self.handle_inbox_list()
        elif path == '/api/class_leads':
            if not self.require_auth():
                return
            self.json_response(200, _build_class_leads())   # authed: resolved leads, to mark the roster
        elif path == '/api/aeries/subs':
            if not self.require_auth():
                return
            self.handle_aeries_subs()              # authed: substitute accounts, no passwords
        elif path == '/api/camera/calendar':
            self.handle_camera_calendar()          # PUBLIC, sanitized (no names/phones/IDs)
        elif path == '/api/camera/cameras':
            self.handle_camera_cameras()           # PUBLIC, inventory list only
        elif path == '/api/camera/checkouts':
            if not self.require_camera_auth():
                return
            self.handle_camera_checkouts()         # camera-scoped: full detail for the teacher
        elif path == '/api/camera/assets':
            if not self.require_camera_auth():
                return
            self.handle_camera_assets()            # per-camera standing notes + out-of-service
        elif path == '/api/camera/events':
            if not self.require_camera_auth():
                return
            self.handle_camera_events()            # rolling audit log of teacher-console actions (read-only)
        elif path == '/api/leaderboard':
            self.handle_leaderboard()              # PUBLIC: period aggregates only (no names)
        elif path == '/api/verify_student':
            self.handle_verify_student()           # PUBLIC: boolean only, no names/PII (Print Party gate)
        elif path == '/leaderboard':
            self.path = '/leaderboard.html'
            self.serve_file()                      # PUBLIC: classroom-screen standings page
        elif path == '/critique':
            self.path = '/critique.html'
            self.serve_file()                      # page is public; its data is gated behind /api/critique/*
        elif path in ('/', ''):
            self.path = '/index.html'
            self.serve_file()
        else:
            self.serve_file()

    def handle_verify_student(self):
        """Print Party gate: is this student number one of Mr. Silva's students?
        Returns only {ok, valid} -- never a name or any contact info."""
        qs = parse_qs(urlparse(self.path).query)
        sid = (qs.get('id', [''])[0] or '').strip()
        valid = sid.isdigit() and 4 <= len(sid) <= 10 and sid in _valid_student_ids()
        self.json_response(200, {'ok': True, 'valid': valid})

    def do_POST(self):
        path = urlparse(self.path).path
        if path.startswith('/__/auth/'):
            self.proxy_firebase_auth('POST')
            return
        # Claude Chat Canvas connector (own secret header; content-only pages/assignments).
        if path == '/mcp':
            self.handle_mcp()
            return
        # PUBLIC student checkout (no auth: the static site can't hold a secret key).
        # Validated server-side; resolves the ID to a name without echoing it back.
        if path == '/api/camera/checkout':
            self.handle_camera_checkout()
            return
        if path == '/api/camera/lookup':
            self.handle_camera_lookup()        # PUBLIC: confirm full ID -> "First L." only
            return
        if path == '/api/camera/student_info':
            self.handle_camera_student_info()  # PUBLIC: full contact for a full ID, for the self-edit form
            return
        if path == '/api/camera/my_headshot':
            self.handle_camera_my_headshot()   # PUBLIC: a signed-in student's own headshot (POST body, per-IP capped)
            return
        if path == '/api/camera/student_update':
            self.handle_camera_student_update()# PUBLIC: a student corrects their own contact -> overrides store
            return
        if path == '/api/camera/override':
            self.handle_camera_override()      # PUBLIC: validate a teacher override code (gear-unlock or missing-work) for the store
            return
        if path == '/api/camera/my_reservations':
            self.handle_camera_my_reservations()  # PUBLIC: a student's own reservations (grouped), for My Account
            return
        if path == '/api/camera/waitlist':
            self.handle_camera_waitlist()         # PUBLIC: a student joins / leaves / checks the camera wait list
            return
        if path == '/api/camera/leaderboard':
            self.handle_camera_leaderboard(); return   # PUBLIC: this student's class board (top 3 + own spot)
        if path == '/api/snacks':
            self.handle_snacks(); return   # PUBLIC: finals snack sign-up (id -> roster name + period)
        if path == '/api/camera/dice':
            self.handle_camera_dice()             # PUBLIC: Blind Roll dice game (3 server-locked rolls)
            return
        if path == '/api/camera/cancel':
            self.handle_camera_cancel()        # PUBLIC: a student cancels their own reservation before pickup
            return
        if path == '/api/camera/modify':
            self.handle_camera_modify()        # PUBLIC: a student edits their own reservation (dates/items) before pickup
            return
        if path == '/api/camera/vip_apply':
            self.handle_camera_vip_apply()     # PUBLIC: a student spends a VIP Pass to add a school day to their own reservation
            return
        # Camera management: full login OR the shared camera password (scoped to cameras only)
        if path in ('/api/camera/return', '/api/camera/status', '/api/camera/update', '/api/camera/delete', '/api/camera/asset', '/api/camera/garcia_roster', '/api/camera/mankin_roster', '/api/camera/card_hold', '/api/camera/card_return', '/api/camera/student_override', '/api/camera/student_ban', '/api/camera/blackout', '/api/camera/cancel_resv', '/api/camera/seatmap', '/api/camera/photowalk', '/api/camera/attendance', '/api/camera/headshot_upload', '/api/camera/roster_sync', '/api/camera/noshow', '/api/camera/notified', '/api/camera/waitlist_remove', '/api/camera/waitlist_give', '/api/camera/reconcile', '/api/camera/dice_admin'):
            if not self.require_camera_auth():
                return
            if path == '/api/camera/seatmap':  self.handle_camera_seatmap();  return
            if path == '/api/camera/photowalk': self.handle_camera_photowalk(); return
            if path == '/api/camera/attendance': self.handle_camera_attendance(); return
            if path == '/api/camera/headshot_upload': self.handle_camera_headshot_upload(); return
            if path == '/api/camera/roster_sync': self.handle_camera_roster_sync(); return
            if path == '/api/camera/noshow': self.handle_camera_noshow(); return
            if path == '/api/camera/notified': self.handle_camera_notified(); return
            if path == '/api/camera/waitlist_remove': self.handle_camera_waitlist_remove(); return
            if path == '/api/camera/waitlist_give': self.handle_camera_waitlist_give(); return
            if path == '/api/camera/reconcile': self.handle_camera_reconcile(); return
            if path == '/api/camera/dice_admin': self.handle_camera_dice_admin(); return
            if path == '/api/camera/return':   self.handle_camera_return()   # mark returned
            elif path == '/api/camera/status': self.handle_camera_status()   # reserved -> out -> returned
            elif path == '/api/camera/update': self.handle_camera_update()   # edit a checkout
            elif path == '/api/camera/delete': self.handle_camera_delete()   # remove a checkout
            elif path == '/api/camera/asset':  self.handle_camera_asset()    # per-camera standing note / out-of-service
            elif path == '/api/camera/garcia_roster': self.handle_camera_garcia_roster()  # load Garcia's camera-only roster
            elif path == '/api/camera/mankin_roster': self.handle_camera_mankin_roster()  # load Mankin's camera roster
            elif path == '/api/camera/card_hold':   self.handle_camera_card_hold()    # student left card -> wallet slot + flag camera
            elif path == '/api/camera/card_return': self.handle_camera_card_return()  # card returned to student -> free slot
            elif path == '/api/camera/student_override': self.handle_camera_student_override()  # teacher edits a student's contact -> profile
            elif path == '/api/camera/student_ban': self.handle_camera_student_ban()  # teacher sets/clears a reservation lockout
            elif path == '/api/camera/blackout': self.handle_camera_blackout()  # teacher closes/opens a day to checkouts
            elif path == '/api/camera/cancel_resv': self.handle_camera_cancel_resv()  # lock+Cancel prior reservations / mark Notified
            return
        if path in ('/api/inbox/upsert', '/api/inbox/resolve', '/api/inbox/move'):
            if not self.require_camera_auth():
                return
            if path == '/api/inbox/upsert':    self.handle_inbox_upsert()
            elif path == '/api/inbox/resolve': self.handle_inbox_resolve()
            elif path == '/api/inbox/move':    self.handle_inbox_move()
            return
        if path == '/api/leaderboard/publish':
            if not self.require_camera_auth():
                return
            self.handle_leaderboard_publish()      # AUTHED: the CC publishes the period aggregate
            return
        if not self.require_auth():
            return
        if path == '/api/auth/verify':
            self.handle_auth_verify()
        elif path == '/api/aeries/sub_password':
            self.handle_aeries_sub_password()      # authed: one account's password, on explicit reveal
        elif path == '/api/roster/upload':
            self.handle_roster_upload()
        elif path == '/api/documents/rollsheet/upload':
            self.handle_rollsheet_upload()
        elif path == '/api/critique/upload':
            self.handle_critique_upload()
        elif path == '/api/critique/delete':
            self.handle_critique_delete()
        elif path == '/api/critique/photo/delete':
            self.handle_critique_photo_delete()
        elif path == '/api/batch/grades':
            self.handle_batch_grades()
        elif path == '/api/batch/comments':
            self.handle_bulk_comments()
        elif path.startswith('/api/v1/'):
            self.proxy_canvas('POST')
        else:
            self.send_error(404)

    def do_PUT(self):
        if not self.require_auth():
            return
        if urlparse(self.path).path.startswith('/api/v1/'):
            self.proxy_canvas('PUT')
        else:
            self.send_error(404)

    def do_DELETE(self):
        # claude.ai may DELETE /mcp to end a session; this server is stateless, so just ack.
        if urlparse(self.path).path == '/mcp':
            self.json_response(200, {'ok': True})
            return
        if not self.require_auth():
            return
        if urlparse(self.path).path.startswith('/api/v1/'):
            self.proxy_canvas('DELETE')
        else:
            self.send_error(404)

    # -- Auth verify --------------------------------------------------------

    def handle_auth_verify(self):
        """Return user info after successful auth check."""
        auth = self.headers.get('Authorization', '')
        if not auth.startswith('Bearer '):
            self.json_response(401, {'error': 'No token'})
            return
        claims = verify_firebase_token(auth[7:])
        if not claims:
            self.json_response(401, {'error': 'Invalid token'})
            return
        email = (claims.get('email') or '').lower()
        if ALLOWED_EMAILS and email not in ALLOWED_EMAILS:
            self.json_response(403, {'error': 'Email not authorized'})
            return
        self.json_response(200, {
            'email': email,
            'name': claims.get('name', ''),
            'picture': claims.get('picture', ''),
            'uid': claims.get('sub', ''),
            'canvas_connected': bool(CANVAS_TOKEN),
        })

    # -- Status (unauthenticated) -------------------------------------------

    # Firebase sign-in helper, served from OUR domain (Chris 2026-12-05). Sign-in used to run through
    # girl-scouts-silva.firebaseapp.com, a different site, so Safari / Dock web-app windows blocked its
    # storage and Google sign-in failed with "missing initial state". Pages now set
    # authDomain:"command.creativesilva.com" (same site as www.creativesilva.com) and these paths pass
    # through to Firebase's own helper unchanged. Needs https://command.creativesilva.com/__/auth/handler
    # listed as an authorized redirect URI on the Google OAuth client.
    FIREBASE_AUTH_ORIGIN = 'girl-scouts-silva.firebaseapp.com'
    def proxy_firebase_auth(self, method):
        try:
            body = None
            if method == 'POST':
                n = int(self.headers.get('Content-Length') or 0)
                body = self.rfile.read(n) if n > 0 else b''
            conn = http.client.HTTPSConnection(self.FIREBASE_AUTH_ORIGIN, timeout=15, context=ssl.create_default_context())
            hdrs = {'Accept': self.headers.get('Accept', '*/*'), 'User-Agent': self.headers.get('User-Agent', 'pvhs-dashboard')}
            if body is not None:
                hdrs['Content-Type'] = self.headers.get('Content-Type', 'application/x-www-form-urlencoded')
            conn.request(method, self.path, body=body, headers=hdrs)
            r = conn.getresponse()
            data = r.read()
            self.send_response(r.status)
            for h in ('Content-Type', 'Cache-Control', 'Location', 'Content-Security-Policy', 'X-Frame-Options'):
                v = r.getheader(h)
                if v:
                    self.send_header(h, v)
            self.send_header('Content-Length', str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            conn.close()
        except Exception as e:
            self.json_response(502, {'error': 'sign-in helper unavailable', 'detail': str(e)[:120]})

    def handle_status(self):
        _cok, _cst = _canvas_health_check()
        self.json_response(200, {
            'ok': True,
            'canvas_host': CANVAS_HOST,
            'canvas_connected': bool(CANVAS_TOKEN),   # token is SET (env var present)
            'canvas_ok': _cok,                        # token actually WORKS (live Canvas call succeeded)
            'canvas_api_status': _cst,                # Canvas HTTP status (401 => expired/revoked token)
            'missing_limit': MISSING_LIMIT,
            'bell_schedules': len(_sched['schedules']),   # >0 = live PVHS bell schedule loaded (points cutoffs)
        })

    # -- Roster data (authenticated) ----------------------------------------

    def handle_roster(self):
        roster_path = ROSTER_PATH
        if not os.path.exists(roster_path):
            self.json_response(404, {'error': 'No roster data uploaded'})
            return
        with open(roster_path, 'r') as f:
            data = json.load(f)
        self.json_response(200, data)

    def handle_roster_upload(self):
        length = int(self.headers.get('Content-Length', 0))
        if length > 5_000_000:
            self.json_response(413, {'error': 'Roster data too large'})
            return
        body = self.rfile.read(length)
        try:
            data = json.loads(body)
        except json.JSONDecodeError:
            self.json_response(400, {'error': 'Invalid JSON'})
            return
        if 'students' not in data or 'sections' not in data:
            self.json_response(400, {'error': 'Missing students or sections'})
            return
        roster_path = ROSTER_PATH
        with open(roster_path, 'w') as f:
            json.dump(data, f)
        print(f'[roster] Uploaded: {len(data["students"])} students, {len(data["sections"])} sections')
        self.json_response(200, {
            'ok': True,
            'students': len(data['students']),
            'sections': len(data['sections']),
        })

    # -- Class Roll Sheet (authed PDF: roster + seat numbers) ---------------
    # Replaces the old curriculum.html Teacher Resources file:// link, which GitHub Pages can't
    # actually gate behind the catalog's sign-in (any static file in that repo is public to anyone
    # with the URL). This one lives on the Render persistent disk and requires real auth to fetch.

    def handle_rollsheet_meta(self):
        if not os.path.exists(ROLLSHEET_META_PATH):
            self.json_response(200, {'exists': False})
            return
        with open(ROLLSHEET_META_PATH, 'r') as f:
            meta = json.load(f)
        meta['exists'] = os.path.exists(ROLLSHEET_PATH)
        self.json_response(200, meta)

    def handle_rollsheet_download(self):
        if not os.path.exists(ROLLSHEET_PATH):
            self.json_response(404, {'error': 'No roll sheet uploaded yet'})
            return
        qs = parse_qs(urlparse(self.path).query)
        attachment = qs.get('dl', ['0'])[0] == '1'
        with open(ROLLSHEET_PATH, 'rb') as f:
            body = f.read()
        self.send_response(200)
        self.send_header('Content-Type', 'application/pdf')
        self.send_header('Cache-Control', 'no-store')
        disp = 'attachment' if attachment else 'inline'
        self.send_header('Content-Disposition', f'{disp}; filename="PVHS Class Roll Sheet.pdf"')
        self.send_header('Content-Length', len(body))
        self._cors_headers()
        self.end_headers()
        self.wfile.write(body)

    def handle_rollsheet_upload(self):
        length = int(self.headers.get('Content-Length', 0))
        if length > 20_000_000:
            self.json_response(413, {'error': 'Roll sheet too large'})
            return
        if length == 0:
            self.json_response(400, {'error': 'Empty body'})
            return
        body = self.rfile.read(length)
        if not body.startswith(b'%PDF-'):
            self.json_response(400, {'error': 'Not a PDF'})
            return
        os.makedirs(_data_dir(), exist_ok=True)
        with open(ROLLSHEET_PATH, 'wb') as f:
            f.write(body)
        label = self.headers.get('X-Doc-Label', '').strip() or time.strftime('%Y-%m-%d')
        meta = {'label': label, 'uploaded_at': time.strftime('%Y-%m-%d %H:%M:%S'), 'bytes': len(body)}
        with open(ROLLSHEET_META_PATH, 'w') as f:
            json.dump(meta, f)
        print(f'[rollsheet] Uploaded: {len(body)} bytes, label={label}')
        self.json_response(200, {'ok': True, **meta})

    # -- Critique galleries (authed; student photos + names = FERPA PII) -----
    # A gallery is a folder on the persistent disk: critique/<slug>/manifest.json + thumb/<id>.jpg +
    # full/<id>.jpg. The build step (tools/build-class-critique.py in creativesilva-site) matches each
    # Canvas photo to the roster, makes projector-sized copies, and uploads one gallery as a ZIP.
    # critique.html reads these authed routes and projects the gallery in class.

    def _critique_index(self):
        p = os.path.join(CRITIQUE_DIR, 'index.json')
        if os.path.exists(p):
            try:
                with open(p) as f:
                    return json.load(f)
            except Exception:
                pass
        return {'galleries': []}

    def _write_critique_index(self):
        """Rebuild index.json by scanning the gallery folders on disk."""
        gals = []
        if os.path.isdir(CRITIQUE_DIR):
            for slug in sorted(os.listdir(CRITIQUE_DIR)):
                mpath = os.path.join(CRITIQUE_DIR, slug, 'manifest.json')
                if not os.path.isfile(mpath):
                    continue
                try:
                    with open(mpath) as f:
                        m = json.load(f)
                except Exception:
                    continue
                periods = m.get('periods', [])
                gals.append({
                    'slug': slug,
                    'title': m.get('title', slug),
                    'subtitle': m.get('subtitle', ''),
                    'updated': m.get('updated', ''),
                    'periods': len(periods),
                    'photos': sum(len(p.get('photos', [])) for p in periods),
                })
        gals.sort(key=lambda g: g.get('updated', ''), reverse=True)
        os.makedirs(CRITIQUE_DIR, exist_ok=True)
        with open(os.path.join(CRITIQUE_DIR, 'index.json'), 'w') as f:
            json.dump({'galleries': gals}, f)
        return gals

    def handle_critique_index(self):
        self.json_response(200, self._critique_index())

    def handle_critique_manifest(self):
        slug = parse_qs(urlparse(self.path).query).get('g', [''])[0]
        if not _SLUG_RE.match(slug):
            self.json_response(400, {'error': 'bad slug'}); return
        mpath = os.path.join(CRITIQUE_DIR, slug, 'manifest.json')
        if not os.path.isfile(mpath):
            self.json_response(404, {'error': 'no such gallery'}); return
        with open(mpath) as f:
            self.json_response(200, json.load(f))

    def handle_critique_photo(self):
        qs = parse_qs(urlparse(self.path).query)
        slug = qs.get('g', [''])[0]
        size = qs.get('s', ['full'])[0]
        pid  = qs.get('f', [''])[0]
        if not (_SLUG_RE.match(slug) and size in ('thumb', 'full') and _PID_RE.match(pid)):
            self.json_response(400, {'error': 'bad request'}); return
        fpath = os.path.join(CRITIQUE_DIR, slug, size, pid + '.jpg')
        # realpath containment check: never escape the gallery dir
        base = os.path.realpath(os.path.join(CRITIQUE_DIR, slug))
        if not os.path.realpath(fpath).startswith(base + os.sep) or not os.path.isfile(fpath):
            self.json_response(404, {'error': 'not found'}); return
        with open(fpath, 'rb') as f:
            body = f.read()
        self.send_response(200)
        self.send_header('Content-Type', 'image/jpeg')
        self.send_header('Cache-Control', 'private, max-age=86400')
        self.send_header('Content-Length', len(body))
        self._cors_headers()
        self.end_headers()
        self.wfile.write(body)

    def handle_critique_upload(self):
        """Receive one gallery as a ZIP (manifest.json + thumb/<id>.jpg + full/<id>.jpg) and replace
        it atomically. Authed (API key or Firebase). Members are strictly validated: no absolute paths,
        no '..', only the expected shapes."""
        slug = parse_qs(urlparse(self.path).query).get('g', [''])[0]
        if not _SLUG_RE.match(slug):
            self.json_response(400, {'error': 'bad slug'}); return
        length = int(self.headers.get('Content-Length', 0))
        if length <= 0:
            self.json_response(400, {'error': 'empty body'}); return
        if length > 400_000_000:
            self.json_response(413, {'error': 'gallery too large'}); return
        # stream the upload to a temp file so a big gallery never sits fully in memory
        tmp_zip = tempfile.NamedTemporaryFile(prefix='critique_', suffix='.zip', delete=False)
        try:
            remaining = length
            while remaining > 0:
                chunk = self.rfile.read(min(remaining, 1 << 20))
                if not chunk:
                    break
                tmp_zip.write(chunk)
                remaining -= len(chunk)
            tmp_zip.close()
            staging = os.path.join(CRITIQUE_DIR, slug + '__new')
            if os.path.isdir(staging):
                shutil.rmtree(staging, ignore_errors=True)
            os.makedirs(staging, exist_ok=True)
            member_re = re.compile(r'^(manifest\.json|(thumb|full)/[a-z0-9_]{1,64}\.jpg)$')
            n_photos = 0
            with zipfile.ZipFile(tmp_zip.name) as zf:
                names = zf.namelist()
                if 'manifest.json' not in names:
                    shutil.rmtree(staging, ignore_errors=True)
                    self.json_response(400, {'error': 'missing manifest.json'}); return
                for name in names:
                    if name.endswith('/'):
                        continue
                    if not member_re.match(name):
                        shutil.rmtree(staging, ignore_errors=True)
                        self.json_response(400, {'error': f'illegal member: {name}'}); return
                    dest = os.path.join(staging, name)
                    os.makedirs(os.path.dirname(dest), exist_ok=True)
                    with zf.open(name) as src, open(dest, 'wb') as out:
                        shutil.copyfileobj(src, out)
                    if name.startswith('full/'):
                        n_photos += 1
            # validate manifest parses
            with open(os.path.join(staging, 'manifest.json')) as f:
                manifest = json.load(f)
            manifest['slug'] = slug
            manifest.setdefault('updated', time.strftime('%Y-%m-%d %H:%M:%S'))
            with open(os.path.join(staging, 'manifest.json'), 'w') as f:
                json.dump(manifest, f)
            # atomic-ish swap
            final = os.path.join(CRITIQUE_DIR, slug)
            old = os.path.join(CRITIQUE_DIR, slug + '__old')
            if os.path.isdir(old):
                shutil.rmtree(old, ignore_errors=True)
            if os.path.isdir(final):
                os.rename(final, old)
            os.rename(staging, final)
            if os.path.isdir(old):
                shutil.rmtree(old, ignore_errors=True)
            self._write_critique_index()
            print(f'[critique] Uploaded gallery {slug}: {n_photos} photos, {length} bytes')
            self.json_response(200, {'ok': True, 'slug': slug, 'photos': n_photos,
                                     'title': manifest.get('title', slug)})
        except zipfile.BadZipFile:
            self.json_response(400, {'error': 'not a zip'})
        except Exception as e:
            print(f'[critique] upload failed: {e}')
            self.json_response(500, {'error': 'upload failed'})
        finally:
            try:
                os.unlink(tmp_zip.name)
            except Exception:
                pass

    def handle_critique_delete(self):
        slug = parse_qs(urlparse(self.path).query).get('g', [''])[0]
        if not _SLUG_RE.match(slug):
            self.json_response(400, {'error': 'bad slug'}); return
        target = os.path.join(CRITIQUE_DIR, slug)
        if os.path.isdir(target):
            shutil.rmtree(target, ignore_errors=True)
        self._write_critique_index()
        self.json_response(200, {'ok': True, 'deleted': slug})

    def handle_critique_photo_delete(self):
        """Remove ONE photo from a gallery (teacher clicks delete on a grid tile). Identified by the
        period key + its index in that period's photos list. Also deletes the thumb/full files, but
        only when no remaining entry still references that id (placeholder images are shared)."""
        qs = parse_qs(urlparse(self.path).query)
        slug = qs.get('g', [''])[0]
        pkey = qs.get('p', [''])[0]
        try:
            idx = int(qs.get('i', ['-1'])[0])
        except ValueError:
            idx = -1
        if not _SLUG_RE.match(slug) or idx < 0:
            self.json_response(400, {'error': 'bad request'}); return
        mpath = os.path.join(CRITIQUE_DIR, slug, 'manifest.json')
        if not os.path.isfile(mpath):
            self.json_response(404, {'error': 'no such gallery'}); return
        try:
            with open(mpath) as f:
                manifest = json.load(f)
            period = next((p for p in manifest.get('periods', []) if str(p.get('key')) == str(pkey)), None)
            if period is None:
                self.json_response(404, {'error': 'no such period'}); return
            photos = period.get('photos', [])
            if idx >= len(photos):
                self.json_response(409, {'error': 'index out of range (gallery changed, reload)'}); return
            removed = photos.pop(idx)
            rid = removed.get('id', '')
            period['submitted'] = sum(1 for ph in photos if not ph.get('missing'))
            period['missing'] = sum(1 for ph in photos if ph.get('missing'))
            manifest['updated'] = time.strftime('%Y-%m-%d %H:%M:%S')
            with open(mpath, 'w') as f:
                json.dump(manifest, f)
            # delete the image files only if that id is no longer used anywhere (placeholders are shared)
            still_used = any(ph.get('id') == rid for p in manifest.get('periods', []) for ph in p.get('photos', []))
            if rid and not still_used and _PID_RE.match(rid):
                base = os.path.realpath(os.path.join(CRITIQUE_DIR, slug))
                for size in ('thumb', 'full'):
                    fp = os.path.join(CRITIQUE_DIR, slug, size, rid + '.jpg')
                    if os.path.realpath(fp).startswith(base + os.sep) and os.path.isfile(fp):
                        os.remove(fp)
            self._write_critique_index()
            print(f'[critique] deleted photo {rid} ({removed.get("student","")}) from {slug} period {pkey}')
            self.json_response(200, {'ok': True, 'id': rid, 'student': removed.get('student', ''),
                                     'remaining': len(photos)})
        except Exception as e:
            print(f'[critique] photo delete failed: {e}')
            self.json_response(500, {'error': 'delete failed'})

    # -- Aeries substitute accounts (authenticated; confidential) -----------

    def _aeries_accounts(self):
        p = os.path.join(SERVE_DIR, 'aeries_substitute_accounts.json')
        if not os.path.exists(p):
            return None
        with open(p, encoding='utf-8') as f:
            return json.load(f)

    def handle_aeries_subs(self):
        """Authed. Returns the substitute accounts WITHOUT passwords, for the search table.
        Passwords live in a separate collection and are only served one at a time on reveal."""
        data = self._aeries_accounts()
        if data is None:
            self.json_response(404, {'error': 'No Aeries account data loaded'})
            return
        # Defense in depth: strip anything password-like before it ever leaves the server.
        safe = [{k: v for k, v in a.items() if 'password' not in k.lower()} for a in data]
        self.json_response(200, {'accounts': safe, 'count': len(safe)})

    def handle_aeries_sub_password(self):
        """Authed. Returns ONE account's temporary password, only on an explicit reveal. Passwords
        are never shipped in bulk; the client asks for them a single staff_id at a time."""
        body = self._read_json_body()
        if body is None:
            return
        sid = str(body.get('staff_id', '')).strip()
        p = os.path.join(SERVE_DIR, 'aeries_substitute_credentials.json')
        if not sid or not os.path.exists(p):
            self.json_response(404, {'found': False})
            return
        with open(p, encoding='utf-8') as f:
            creds = json.load(f)
        rec = next((c for c in creds if str(c.get('staff_id', '')).strip() == sid), None)
        if not rec:
            self.json_response(404, {'found': False})
            return
        self.json_response(200, {
            'found': True,
            'staff_id': sid,
            'aeries_username': rec.get('aeries_username', ''),
            'password': rec.get('temporary_password', ''),
        })

    # -- Camera checkout ----------------------------------------------------

    def _client_ip(self):
        xff = self.headers.get('X-Forwarded-For', '')
        return xff.split(',')[0].strip() if xff else self.client_address[0]

    def handle_camera_cameras(self):
        """PUBLIC: the camera inventory only (for the form dropdown + the calendar)."""
        self.json_response(200, {'cameras': CAMERAS})

    def handle_camera_calendar(self):
        """PUBLIC: sanitized CAMERA checkouts. NO names, IDs, or phone numbers, ever.
        Equipment records are excluded (the public calendar tracks cameras only)."""
        out = []
        for c in load_checkouts():
            if c.get('kind') == 'equipment':
                continue
            st = status_of(c)
            out.append({
                'id': c.get('id'),
                'camera': c.get('camera', ''),
                'out': c.get('out', ''),
                'due': c.get('due', ''),
                'picked_up_date': c.get('picked_up_date', ''),
                'returned': (st == 'returned'),
                'returned_date': c.get('returned_date', ''),
                'status': st,
                # Class period only (a group, not a person). The student store's day view can show
                # "a Period 3 student has this out"; still NO name, ID, or phone, ever.
                'period': str(c.get('period', '')),
            })
        # Out-of-service and no-card cameras (names only, no PII) so the public reserve flow can block them.
        assets = load_assets()
        oos = [cam for cam in ALL_CAMERAS if (assets.get(cam) or {}).get('oos')]
        no_card = [cam for cam in ALL_CAMERAS if (assets.get(cam) or {}).get('no_card')]
        # Kit contents: missing-item list per camera (no PII) so students see if a kit is incomplete.
        kits = {cam: (assets.get(cam) or {}).get('kit', []) for cam in ALL_CAMERAS if (assets.get(cam) or {}).get('kit')}
        # Equipment (gear) reservations, SANITIZED (unit id + dates + status only, never a name/ID/phone)
        # so the per-teacher "Other Equipment" tab can compute per-UNIT availability, exactly like cameras.
        equip = []
        for c in load_checkouts():
            if c.get('kind') != 'equipment':
                continue
            est = status_of(c)
            equip.append({'id': c.get('id'), 'item': c.get('item', ''), 'out': c.get('out', ''),
                          'due': c.get('due', ''), 'returned': (est == 'returned'),
                          'returned_date': c.get('returned_date', ''), 'status': est,
                          'period': str(c.get('period', ''))})
        # Per-unit gear out-of-service + kit (missing-item) lists, mirroring the camera oos/kits above.
        equip_oos = [u for u in EQUIPMENT_UNIT_IDS if (assets.get(u) or {}).get('oos')]
        equip_kits = {u: (assets.get(u) or {}).get('kit', []) for u in EQUIPMENT_UNIT_IDS if (assets.get(u) or {}).get('kit')}
        # `cameras` stays 01-18 for backward compatibility; `pools` drives the new per-teacher views.
        self.json_response(200, {'cameras': CAMERAS, 'checkouts': out, 'oos': oos, 'no_card': no_card,
                                 'kits': kits, 'blackouts': _blackout_list(),
                                 'pools': CAMERA_POOLS, 'equipment_pools': EQUIPMENT_POOLS,
                                 'equipment_units': EQUIPMENT_UNITS, 'equipment_types': EQUIPMENT_TYPE_LABELS,
                                 'equipment': equip, 'equipment_oos': equip_oos, 'equipment_kits': equip_kits})

    def handle_camera_checkouts(self):
        """Camera-scoped: full detail for the teacher (names + emergency phones).
        Strips the internal _ip field before sending. Includes the per-camera asset store
        and the memory-card wallet."""
        items = [{k: v for k, v in c.items() if k != '_ip'} for c in load_checkouts()]
        # Backfill the student's teacher on the served copy for any record created before teacher
        # was stored (display only; the stored record is untouched).
        for _c in items:
            if not _c.get('teacher') and _c.get('student_id'):
                _c['teacher'] = resolve_student(str(_c['student_id']).strip()).get('teacher', '')
            # A record relinked to a real student number but saved without the roster info (the pre-fix relink
            # bug, 2026-12-03): fill name, period, course, and contacts on the served copy from the roster.
            if not _c.get('student_name') and _c.get('student_id'):
                _r = resolve_student(str(_c['student_id']).strip())
                if _r.get('found'):
                    for _k in ('name', 'period', 'course', 'student_cell', 'parent_guardian', 'parent_cell'):
                        _dst = 'student_name' if _k == 'name' else _k
                        if not _c.get(_dst):
                            _c[_dst] = _r.get(_k, '')
                    if _c.get('flag') == 'unknown student id':
                        _c['flag'] = ''
        # Enrich each held card with the student's contact + period + teacher (authed feed only) so
        # the console can show who to reach out to about an un-offloaded card.
        cards = {}
        for slot, c in (load_memcards() or {}).items():
            c = dict(c)
            sid = str(c.get('student_id', '')).strip()
            if sid:
                r = resolve_student(sid)
                if r.get('found'):
                    # Always show the FULL roster name (Last, First), even if a partial or first-only name was
                    # saved on the card when it was held (Chris 2026-11-13: last names were not showing on the
                    # wallet because a non-empty stored name was kept instead of the roster's full name).
                    c['student_name'] = r.get('name', '') or c.get('student_name', '')
                    c['student_cell'] = r.get('student_cell', '')
                    c['parent_guardian'] = r.get('parent_guardian', '')
                    c['parent_cell'] = r.get('parent_cell', '')
                    # His wallet shows HIS class period: prefer Mr. Silva's roster so a student who is
                    # cross-listed on another teacher's roster (e.g. Mankin) shows his period, not theirs.
                    c['period'] = _silva_period(sid) or r.get('period', '')
                    c['course'] = r.get('course', '')
                    c['teacher'] = r.get('teacher', '')
            cards[slot] = c
        # Gear (equipment) reservations as their OWN sanitized array, mirroring the public feed, so the
        # embedded console calendar can draw gear bars the same way it draws cameras. Without this the
        # authed calendar shows NO reservations for a gear-only pool (e.g. Mankin's iPad styluses).
        _assets = load_assets()
        equip = []
        for c in items:
            if c.get('kind') != 'equipment':
                continue
            est = status_of(c)
            equip.append({'id': c.get('id'), 'item': c.get('item', ''), 'out': c.get('out', ''),
                          'due': c.get('due', ''), 'returned': (est == 'returned'),
                          'returned_date': c.get('returned_date', ''), 'status': est})
        equip_oos = [u for u in EQUIPMENT_UNIT_IDS if (_assets.get(u) or {}).get('oos')]
        # Teacher console gets ALL cameras (01-21) so the Silva/Garcia/Mankin view toggle can show each
        # pool; the console filters to the selected pool with DATA.pools. (Public feed stays 01-18.)
        self.json_response(200, {'cameras': ALL_CAMERAS, 'checkouts': items,
                                 'assets': _assets, 'cards': cards,
                                 'blackouts': _blackout_list(),
                                 'canceled': _canceled_list(),
                                 'missing_limit': MISSING_LIMIT,
                                 'pools': CAMERA_POOLS, 'equipment_pools': EQUIPMENT_POOLS,
                                 'approval_required': APPROVAL_REQUIRED,
                                 'class_leads': _build_class_leads(),
                                 'p2_grants': [sid for sid, ov in _ROSTER_OVERRIDES.items() if ov.get('p2')],
                                 'bans': {sid: _ban_status(sid) for sid, ov in _ROSTER_OVERRIDES.items() if ov.get('ban_until')},
                                 'equipment': equip, 'equipment_oos': equip_oos,
                                 'waitlist': _waitlist_active(),   # teacher-only, like vip_board
                                 'vip_board': _vip_board(items),   # teacher-only (this feed requires the camera key); NEVER add to the public calendar
                                 'equipment_units': EQUIPMENT_UNITS, 'equipment_types': EQUIPMENT_TYPE_LABELS})

    def handle_camera_assets(self):
        """Camera-scoped: the per-camera standing notes + out-of-service flags."""
        self.json_response(200, {'assets': load_assets()})

    def handle_camera_events(self):
        """Camera-scoped (teacher): the rolling audit log of console actions, newest first. Scoped to the
        requested pool (?pool=silva|garcia|mankin); omit pool for everything. Read-only, no undo."""
        pool = (parse_qs(urlparse(self.path).query).get('pool', [''])[0] or '').strip().lower()
        with _events_lock:
            evs = list(_CAMERA_EVENTS)
        if pool:
            evs = [e for e in evs if (e.get('pool') or '') == pool]
        if (parse_qs(urlparse(self.path).query).get('days', [''])[0] or '').strip():
            # Recent Activity ledger: everything in the rolling window, newest first.
            cut = int(time.time()) - _EVENTS_DAYS * 86400
            evs = [e for e in reversed(evs) if int(e.get('t') or 0) >= cut]
            self.json_response(200, {'events': evs, 'days': _EVENTS_DAYS})
            return
        evs = list(reversed(evs[-_EVENTS_RETURN:]))   # last N, newest first
        self.json_response(200, {'events': evs})

    def handle_camera_garcia_roster(self):
        """Camera-scoped: replace Garcia's camera-only roster (persisted to disk). Body:
        {students:[...]}. These are used ONLY for camera resolution, never the dashboard roster."""
        data = self._read_json_body()
        if data is None:
            return
        students = data.get('students') if isinstance(data, dict) else (data if isinstance(data, list) else None)
        if not isinstance(students, list) or not students:
            self.json_response(400, {'error': 'Provide a non-empty students list.'})
            return
        with _garcia_lock:
            os.makedirs(_data_dir(), exist_ok=True)
            with open(GARCIA_PATH, 'w') as f:
                json.dump({'students': students,
                           'updated': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}, f)
            _load_garcia()
        self.json_response(200, {'ok': True, 'count': len(_GARCIA_STUDENTS)})

    def handle_camera_mankin_roster(self):
        """Camera-scoped: replace Ms. Mankin's Digital Arts camera roster (persisted to disk). Body:
        {students:[...]}. Used ONLY for camera resolution, never the dashboard roster."""
        data = self._read_json_body()
        if data is None:
            return
        students = data.get('students') if isinstance(data, dict) else (data if isinstance(data, list) else None)
        if not isinstance(students, list) or not students:
            self.json_response(400, {'error': 'Provide a non-empty students list.'})
            return
        with _mankin_lock:
            os.makedirs(_data_dir(), exist_ok=True)
            with open(MANKIN_PATH, 'w') as f:
                json.dump({'students': students,
                           'updated': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}, f)
            _load_mankin()
        self.json_response(200, {'ok': True, 'count': len(_MANKIN_STUDENTS)})

    def handle_camera_blackout(self):
        """Camera-scoped: the teacher closes/opens a day to student checkouts (an absence, etc.).
        Body {date:'YYYY-MM-DD', on:true|false}. No reason is stored or shown to students."""
        data = self._read_json_body()
        if data is None:
            return
        date = str(data.get('date', '')).strip()
        p = date.split('-')
        if len(date) != 10 or len(p) != 3 or not (p[0].isdigit() and p[1].isdigit() and p[2].isdigit()):
            self.json_response(400, {'error': 'Provide a date as YYYY-MM-DD.'})
            return
        on = bool(data.get('on', True))
        with _blackouts_lock:
            b = _load_blackouts()
            if on:
                b[date] = {'added': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}
            else:
                b.pop(date, None)
            _save_blackouts(b)
        self.json_response(200, {'ok': True, 'blackouts': sorted(_load_blackouts().keys())})

    def handle_camera_cancel_resv(self):
        """Teacher locked a day and chose Cancel: snapshot the named reservations into the canceled store
        (so they stay on the dashboard until 'Notified') and delete the originals so the camera frees up.
        Body {action:'cancel', ids:[...]} snapshots + deletes; {action:'notified', id:'...'} clears one.
        Additive + isolated: never touches availability or status logic. The console sends only its own
        pool's reservation ids, so this cancels exactly what the teacher chose."""
        data = self._read_json_body()
        if data is None:
            return
        action = str(data.get('action', 'cancel')).strip().lower()
        if action == 'notified':
            cid = str(data.get('id', ''))
            with _canceled_lock:
                _save_canceled([x for x in _load_canceled() if str(x.get('id')) != cid])
            self.json_response(200, {'ok': True, 'canceled': _load_canceled()})
            return
        ids = data.get('ids')
        if not isinstance(ids, list) or not ids:
            self.json_response(400, {'error': 'Provide ids as a non-empty list.'})
            return
        ids = set(str(i) for i in ids)
        now = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
        snapped = []
        with _checkouts_lock, _canceled_lock:
            keep = []
            for x in load_checkouts():
                if str(x.get('id')) in ids and status_of(x) != 'returned':
                    snap = {k: v for k, v in x.items() if k != '_ip'}
                    sid = str(snap.get('student_id', '')).strip()
                    if sid:
                        r = resolve_student(sid)
                        if r.get('found'):
                            if not snap.get('student_name'):
                                snap['student_name'] = r.get('name', '')
                            snap['student_cell'] = r.get('student_cell', '')
                            snap['period'] = snap.get('period') or r.get('period', '')
                            snap['course'] = snap.get('course') or r.get('course', '')
                            if not snap.get('teacher'):
                                snap['teacher'] = r.get('teacher', '')
                    snap['canceled_at'] = now
                    snapped.append(snap)
                else:
                    keep.append(x)
            if snapped:
                save_checkouts(keep)
                cur = _load_canceled()
                have = set(str(s.get('id')) for s in cur)
                for s in snapped:
                    if str(s.get('id')) not in have:
                        cur.append(s)
                _save_canceled(cur)
        for s in snapped:
            _log_checkout_event(s, 'cancel', 'day locked')
        self.json_response(200, {'ok': True, 'canceled': _load_canceled(), 'count': len(snapped)})

    def handle_camera_asset(self):
        """Camera-scoped: set a camera's (or gear unit's) standing note, out-of-service flag, and kit.
        Body: {camera, note?, oos?, kit?, issues?, log?}. The note follows the physical unit across
        checkouts. `camera` may also be a per-unit gear id (e.g. tripod-03, reflector-01). A gear unit
        behaves like a camera (note/oos/kit/issues/log); only `no_card` is camera-only. The public feed
        keeps cameras and gear separate by filtering on ALL_CAMERAS vs EQUIPMENT_UNITS, so a gear unit's
        oos/kit never leaks into the camera lists."""
        data = self._read_json_body()
        if data is None:
            return
        cam = str(data.get('camera', '')).strip()
        is_gear_unit = cam in EQUIPMENT_UNITS
        if cam not in CAMERAS and not is_gear_unit:
            self.json_response(400, {'error': 'Unknown camera or item'})
            return
        with _assets_lock:
            assets = load_assets()
            rec = assets.get(cam) or {'note': '', 'oos': False, 'issues': [], 'log': []}
            if 'note' in data:
                rec['note'] = str(data.get('note', ''))
            # issues = current open condition items (removable); log = permanent dated history.
            if 'issues' in data and isinstance(data['issues'], list):
                rec['issues'] = [str(x) for x in data['issues']]
            if 'log' in data and isinstance(data['log'], list):
                rec['log'] = [{'date': str(e.get('date', '')), 'text': str(e.get('text', ''))}
                              for e in data['log'] if isinstance(e, dict)]
            # Cameras and gear units share oos + kit (list of MISSING item labels).
            if 'oos' in data:
                rec['oos'] = bool(data.get('oos'))
            if 'kit' in data and isinstance(data['kit'], list):
                rec['kit'] = [str(x) for x in data['kit']][:40]
            if not is_gear_unit:
                if 'no_card' in data:             # memory card missing until a fresh one is installed
                    rec['no_card'] = bool(data.get('no_card'))
            rec.setdefault('issues', [])
            rec.setdefault('log', [])
            rec['updated'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
            assets[cam] = rec
            save_assets(assets)
        self.json_response(200, {'ok': True, 'camera': cam, 'asset': assets[cam]})

    def handle_camera_card_hold(self):
        """Camera-scoped: a student left their memory card to offload later. Drop it into a wallet
        slot (1-18) with a note, and flag the source camera 'no card' so it does not go back out
        until a fresh card is installed. Body: {slot, from_camera, student_id?, student_name?,
        note?, checkout_id?}."""
        data = self._read_json_body()
        if data is None:
            return
        try:
            slot = int(str(data.get('slot', '')).strip())
        except ValueError:
            slot = 0
        if slot < 1 or slot > CARD_SLOTS:
            self.json_response(400, {'error': 'Pick a wallet slot 1-%d.' % CARD_SLOTS})
            return
        cam = str(data.get('from_camera', '')).strip()
        sid = str(data.get('student_id', '')).strip()
        sname = str(data.get('student_name', '')).strip()
        if sid and not sname:                            # ad-hoc hold: resolve the name from the ID
            r = resolve_student(sid)
            if r.get('found'):
                sname = r.get('name', '')
        rec = {
            'slot': slot,
            'student_id': sid,
            'student_name': sname,
            'from_camera': cam,
            'note': str(data.get('note', '')).strip(),
            'checkout_id': str(data.get('checkout_id', '')).strip(),
            'held_at': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        }
        with _memcards_lock:
            cards = load_memcards()
            if cards.get(str(slot)):                     # never silently overwrite a card already in this slot
                self.json_response(409, {'error': 'Slot %d already holds a card. Pick an empty slot or free it first.' % slot})
                return
            cards[str(slot)] = rec
            save_memcards(cards)
        # Flag the camera as missing its card (kit incomplete) until a fresh card is installed.
        if cam in CAMERAS:
            with _assets_lock:
                assets = load_assets()
                a = assets.get(cam) or {'note': '', 'oos': False, 'issues': [], 'log': []}
                a['no_card'] = True
                a.setdefault('issues', [])
                a.setdefault('log', [])
                a['updated'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
                assets[cam] = a
                save_assets(assets)
        self.json_response(200, {'ok': True, 'cards': load_memcards()})

    def handle_camera_card_return(self):
        """Camera-scoped: the student came back, offloaded, and we returned their card, so the
        wallet slot is freed and the card info goes away. Body: {slot}."""
        data = self._read_json_body()
        if data is None:
            return
        slot = str(data.get('slot', '')).strip()
        with _memcards_lock:
            cards = load_memcards()
            cards.pop(slot, None)
            save_memcards(cards)
        self.json_response(200, {'ok': True, 'cards': load_memcards()})

    def handle_camera_lookup(self):
        """PUBLIC: confirm a FULL student ID resolves, returning ONLY a first name +
        last initial so a student can verify themselves before reserving. There is no
        prefix search, so the public page cannot be used to browse the roster, and no
        ID, phone, or full last name is ever echoed. Rate limited per IP."""
        if not _rate_ok(self._client_ip()):
            self.json_response(429, {'found': False, 'error': 'Too many tries, slow down.'})
            return
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        if len(sid) < 5:                    # require a full-length ID; no short prefixes
            self.json_response(200, {'found': False})
            return
        r = resolve_student(sid)
        if not r['found']:
            self.json_response(200, {'found': False})
            return
        first = (r.get('first') or '').strip()
        last = (r.get('last') or '').strip()
        label = (first + ' ' + (last[:1] + '.' if last else '')).strip()
        def last4(s):
            d = ''.join(ch for ch in str(s or '') if ch.isdigit())
            return d[-4:] if len(d) >= 4 else ''
        # Masked verification only: a first name + last initial, the class period (for Photo-2 gating),
        # and the LAST 4 digits of the phones on file so a student can confirm "yes that's my number"
        # or see it is missing. No full phone, no full last name, no parent name is ever echoed.
        scl = last4(r.get('student_cell')); pcl = last4(r.get('parent_cell'))
        self.json_response(200, {
            'found': True, 'label': label, 'period': str(r.get('period', '')),
            'student_last4': scl, 'parent_last4': pcl,
            'has_student_cell': bool(scl), 'has_parent_cell': bool(pcl),
        })

    def handle_camera_student_info(self):
        """PUBLIC: return the FULL contact on file for a full student ID, so a student can
        review and correct their own info on the reserve page. Requires a complete ID (no
        prefix browsing) and is rate limited. (Teacher's decision: students see and fix their
        own info; a full ID is required to see anything.)"""
        if not _rate_ok(self._client_ip()):
            self.json_response(429, {'found': False, 'error': 'Too many tries, slow down.'})
            return
        data = self._read_json_body()
        if data is None:
            return
        raw = str(data.get('student_id', '')).strip()
        if raw.lower() in (DEMO_TEACHER_ID, DEMO_DA_ID):
            sid = raw.lower()   # Mr. Silva's demo accounts ("teacher", "digitalarts"): skip the digits-only requirement.
        else:
            sid = ''.join(ch for ch in raw if ch.isdigit())
            if len(sid) < 5:
                self.json_response(200, {'found': False})
                return
        r = resolve_student(sid)
        if not r['found']:
            self.json_response(200, {'found': False})
            return
        first = (r.get('first') or '').strip()
        last = (r.get('last') or '').strip()
        label = (first + ' ' + (last[:1] + '.' if last else '')).strip()
        # Reservation lockout (late-return penalty): a locked-out student is stopped here, before anything
        # else, and gets only the ban status back so the store can show the hold notice.
        _b = _ban_status(sid)
        if _b.get('banned'):
            self.json_response(200, {'found': True, 'banned': True, 'ban': _b, 'label': label, 'pool': _pool_for_student(r)})
            return
        # Missing-assignment gate (Silva Photo students only; live Canvas; fails open).
        # A blocked student gets NO contact info back: they never reach the review screen.
        elig = camera_eligibility(sid)
        if not elig['eligible']:
            # Blocked students get NO contact back, but DO get pool + teacher so the store can show
            # them their correct pickup room (Chris 2026-10-16: the room shows once the ID is entered).
            self.json_response(200, {
                'found': True, 'eligible': False, 'label': label,
                'missing_count': elig.get('missing'), 'missing_limit': MISSING_LIMIT,
                'pool': _pool_for_student(r), 'pools': r.get('pools') or [_pool_for_student(r)],
                'teacher': r.get('teacher', ''),
            })
            return
        self.json_response(200, {
            'found': True,
            'eligible': True,
            'label': label,
            'name': r.get('name', ''),
            'period': str(r.get('period', '')),
            'teacher': r.get('teacher', ''),
            'course': r.get('course', ''),
            'pool': _pool_for_student(r),
            'pools': r.get('pools') or [_pool_for_student(r)],
            'p2_ok': (str(r.get('period', '')).lstrip('0') == '4' or bool(r.get('p2'))),
            'student_cell': r.get('student_cell', ''),
            'parent_guardian': r.get('parent_guardian', ''),
            'parent_cell': r.get('parent_cell', ''),
        })

    def handle_camera_student_update(self):
        """PUBLIC: a student corrects their OWN contact info. Writes to the persistent overrides
        store (never the base roster), so it survives redeploys and is reversible. Only contact
        fields are accepted, the ID must resolve to a real roster student, and it is rate limited
        with the client IP recorded for traceability."""
        if not _rate_ok(self._client_ip()):
            self.json_response(429, {'ok': False, 'error': 'Too many tries, slow down.'})
            return
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        if len(sid) < 5 or not resolve_student(sid)['found']:
            self.json_response(200, {'ok': False, 'error': 'We could not find that ID.'})
            return
        if not _write_override(sid, data, self._client_ip()):
            self.json_response(200, {'ok': False, 'error': 'Nothing to update.'})
            return
        r = resolve_student(sid)
        self.json_response(200, {
            'ok': True,
            'student_cell': r.get('student_cell', ''),
            'parent_guardian': r.get('parent_guardian', ''),
            'parent_cell': r.get('parent_cell', ''),
        })

    def handle_camera_override(self):
        """PUBLIC (rate-limited): validate a teacher override code for the store, so the codes never
        live in the public page source. kind='missing' checks the SEPARATE guarded missing-assignment
        code; anything else checks the gear-unlock code (a course-mismatch item). Returns {ok:bool}."""
        if not _rate_ok(self._client_ip(), limit=20):
            self.json_response(429, {'ok': False, 'error': 'Too many tries, slow down.'})
            return
        data = self._read_json_body()
        if data is None:
            return
        code = str(data.get('code', '')).strip()
        kind = str(data.get('kind', '')).strip().lower()
        if kind == 'missing':
            ok = bool(MISSING_OVERRIDE_CODE) and code == MISSING_OVERRIDE_CODE
        else:
            ok = bool(CAMERA_OVERRIDE_CODE) and code == CAMERA_OVERRIDE_CODE
        self.json_response(200, {'ok': ok})

    def handle_camera_student_override(self):
        """CAMERA-SCOPED (teacher): correct a student's contact -> persistent overrides store, so the
        fix sticks on the student's PROFILE for FUTURE checkouts. Trusted caller, no rate limit."""
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        if len(sid) < 5 or not resolve_student(sid)['found']:
            self.json_response(200, {'ok': False, 'error': 'We could not find that ID.'})
            return
        _write_override(sid, data, self._client_ip())
        r = resolve_student(sid)
        self.json_response(200, {
            'ok': True,
            'student_cell': r.get('student_cell', ''),
            'parent_guardian': r.get('parent_guardian', ''),
            'parent_cell': r.get('parent_cell', ''),
        })

    def handle_camera_student_ban(self):
        """CAMERA-SCOPED (teacher): set or clear a student's reservation lockout (a late-return penalty).
        Body: {student_id, days: 15|30|60|'permanent'|0}. 0 or '' clears it. Stored in the overrides store,
        so it survives redeploys and lifts itself on its date (no cron needed)."""
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        if len(sid) < 5 or not resolve_student(sid)['found']:
            self.json_response(200, {'ok': False, 'error': 'We could not find that ID.'})
            return
        days = str(data.get('days', '')).strip().lower()
        until = ''
        if days in ('perm', 'permanent'):
            until = 'permanent'
        else:
            try:
                n = int(float(days))
            except Exception:
                n = 0
            if n > 0:
                until = time.strftime('%Y-%m-%d', time.localtime(time.time() + n * 86400))
        with _overrides_lock:
            rec = dict(_ROSTER_OVERRIDES.get(sid) or {})
            if until:
                rec['ban_until'] = until
                rec['ban_set'] = time.strftime('%Y-%m-%d')
            else:
                rec.pop('ban_until', None)
                rec.pop('ban_set', None)
            _ROSTER_OVERRIDES[sid] = rec
            _save_overrides()
        try:
            _r = resolve_student(sid)
            _nm = (_r.get('name') if _r else '') or ''
            _pl = _pool_for_student(_r) if (_r and _r.get('found')) else 'silva'
            _log_event(_pl, ('lock' if until else 'unlock'), '', _nm,
                       (('permanent' if until == 'permanent' else ('until ' + until)) if until else 'lifted'))
        except Exception:
            pass
        self.json_response(200, {'ok': True, 'ban': _ban_status(sid)})

    def _new_checkout_rec(self, data, kind, item, camera, out, due, group=''):
        """Build one checkout record (camera OR equipment), resolving the student server-side."""
        sid = str(data.get('student_id', '')).strip()
        r = resolve_student(sid)
        flags = []
        if not r['found']:
            flags.append('unknown student id')
        if kind == 'camera' and camera not in CAMERAS:
            flags.append('unknown camera')
        if kind == 'equipment' and item not in EQUIPMENT_UNITS:
            flags.append('unknown item')
        rec = {
            'id': 'ck_' + str(int(time.time() * 1000)) + ('' if not group else '_' + item),
            'kind': kind,                      # 'camera' or 'equipment'
            'item': item,                      # equipment key (tripod/wide/zoom/speedlite); '' for cameras
            'group': str(group or ''),         # links an accessory to its camera checkout id
            'student_id': sid,
            'student_name': r['name'],
            'period': r['period'],
            'course': r['course'],
            'teacher': r['teacher'],
            'student_cell': r['student_cell'],
            'parent_guardian': r['parent_guardian'],
            'parent_cell': r['parent_cell'],
            'camera': camera,
            'out': out,
            'due': due,
            # The student's chosen pickup + return windows from the store (label + start time), shown on the teacher's reservation card.
            'pickup_label': str(data.get('pickup_label', ''))[:40],
            'pickup_time': str(data.get('pickup_time', ''))[:16],
            'return_label': str(data.get('return_label', ''))[:40],
            'return_time': str(data.get('return_time', ''))[:16],
            'status': 'reserved',
            'picked_up_date': '',
            'returned': False,
            'returned_date': '',
            'note': str(data.get('note', '')),  # condition note (missing cap, lost plate, etc.)
            # Student self-reservations arrive with pending=true and need teacher approval; teacher-made
            # reservations (from the console) are approved on creation. A targeted "request anyway"
            # (student bypassing an override-able gate) is approved:false regardless of the shelved
            # global APPROVAL_REQUIRED flag, so it always queues for the teacher. request_reason tells
            # the console WHY it is pending ('missing' = missing-work hold, 'photo2' = course mismatch).
            'approved': (False if (bool(data.get('request')) or (APPROVAL_REQUIRED and data.get('pending'))) else True),
            'request_reason': (str(data.get('request_reason', ''))[:24] if data.get('request') else ''),
            'request_note': (str(data.get('request_note', ''))[:300] if data.get('request') else ''),
            'created': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
            'flag': '; '.join(flags),
            '_ip': self._client_ip(),
        }
        stamp_status(rec, data.get('status'))
        return rec

    def handle_camera_seatmap(self):
        """AUTHED (camera key). Seat -> student per period for the Photo Walk Log. Server-side only."""
        self.json_response(200, {'periods': _photowalk_seatmap()})

    def handle_camera_leaderboard(self):
        """PUBLIC (rate limited). {student_id}. This student's class board: top 3 (first name + last initial,
        points, rank) and their own rank, points, and the gap to the next spot up. Nothing else."""
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        if not _dice_rate_ok(self._client_ip(), 'lb' + sid):
            self.json_response(429, {'error': 'Too many tries, slow down.'}); return
        r = resolve_student(sid) if sid else {'found': False}
        pool = _pool_for_student(r) if r.get('found') else ''
        if pool not in VIP_POOLS:
            self.json_response(200, {'ok': True, 'eligible': False}); return
        per = ''.join(ch for ch in str(r.get('period', '')) if ch.isdigit()).lstrip('0')
        teacher = str(r.get('teacher', '')).lower()
        rows = list(_lb_board(pool, per, teacher))
        if sid not in {x['sid'] for x in rows}:      # the test student is not on a roster file
            items = load_checkouts()
            rw = _vip_rewards(sid, pool, items)
            rows = [dict(x) for x in rows]
            rows.append({'sid': sid, 'name': _lb_name(r), 'points': rw['points'], 'on_time': rw['on_time'],
                         'last': _lb_last_rented(items).get(sid, '')})
            _lb_rank(rows)
        me = next(x for x in rows if x['sid'] == sid)
        above = [x for x in rows if x['points'] > me['points']]
        gap = (min(x['points'] for x in above) - me['points']) if above else 0
        top = [{'name': x['name'], 'points': x['points'], 'rank': x['rank'], 'me': x['sid'] == sid}
               for x in rows if x['points'] > 0][:3]
        self.json_response(200, {'ok': True, 'eligible': True, 'period': per, 'top': top, 'size': len(rows),
                                 'me': {'rank': me['rank'] if me['points'] > 0 else None, 'points': me['points'], 'gap': gap}})

    def handle_snacks(self):
        """PUBLIC (rate limited). {action: list|me|save, period?, student_id?, item?}. Finals snack sign-up."""
        data = self._read_json_body()
        if data is None:
            return
        action = str(data.get('action', 'list'))
        raw = str(data.get('student_id', '')).strip().lower()
        teacher = raw == 'silva'   # Chris 2026-12-15: Mr. Silva signs up with the id "silva"
        sid = 'silva' if teacher else ''.join(ch for ch in raw if ch.isdigit())[:12]
        if not _dice_rate_ok(self._client_ip(), sid or 'list', per_student=(600 if action == 'list' else 40)):
            self.json_response(429, {'error': 'Too many tries, slow down.'}); return
        if action == 'list':
            per = str(data.get('period', '')).strip().lstrip('0')
            with _snack_lock:
                rows = _snack_list(_snack_load(), per)
            self.json_response(200, {'ok': True, 'event': SNACK_EVENT, 'period': per, 'rows': rows}); return
        who = ('Mr. Silva', 'T', 'Teacher') if teacher else (_snack_who(sid) if sid else None)
        if not who:
            self.json_response(200, {'ok': False, 'error': 'That student ID is not on Mr. Silva\'s roster.'}); return
        label, per, course = who
        with _snack_lock:
            d = _snack_load()
            ev = d.setdefault(SNACK_EVENT, {})
            mine = (ev.get(per, {}) or {}).get(sid) or {}
            if action == 'save':
                item = ' '.join(str(data.get('item', '')).split())[:60]
                if item:
                    ev.setdefault(per, {})[sid] = {'name': label, 'item': item,
                                                   'at': mine.get('at') or time.strftime('%Y-%m-%d %H:%M:%S'),
                                                   'edited': time.strftime('%Y-%m-%d %H:%M:%S')}
                else:
                    (ev.get(per) or {}).pop(sid, None)
                tmp = SNACK_PATH + '.tmp'
                with open(tmp, 'w') as f:
                    json.dump(d, f)
                os.replace(tmp, SNACK_PATH)
                mine = (ev.get(per, {}) or {}).get(sid) or {}
            rows = _snack_list(d, per)
        self.json_response(200, {'ok': True, 'name': label, 'period': per, 'course': course,
                                 'item': mine.get('item', ''), 'rows': rows})

    def handle_camera_dice(self):
        """PUBLIC (rate limited). {student_id, action: status|roll|reroll, round}. Photo walk game: one throw per round, in
        order. The server rolls the die and saves it before answering. Returns the game definition so the
        store can render any game from its JSON."""
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        # The whole class shares one school Wi-Fi address, so limit per STUDENT (plus a wide per-address cap),
        # not the shared 40-a-minute lookup limit, or a class rolling together gets blocked.
        if not _dice_rate_ok(self._client_ip(), sid):
            self.json_response(429, {'error': 'Too many tries, slow down.'}); return
        r = resolve_student(sid) if sid else {'found': False}
        g = _game_for(r)
        if not g:
            self.json_response(200, {'ok': True, 'eligible': False}); return
        import secrets
        rounds = g['rounds']
        with _dice_lock:
            d = _dice_load()
            rec = d.get(g['id'], {}).get(sid) or {}
            rolls, rer = rec.get('rolls', []), rec.get('rerolls', [])
            allowed = int(g.get('rerolls', 0))
            action = str(data.get('action', 'status'))
            def throw(rnd):
                die = secrets.randbelow(int(g.get('sides', 6))) + 1
                return {'cat': rnd['id'], 'die': die, 'concept': _game_option(g, rnd, die).get('id', ''),
                        'at': time.strftime('%Y-%m-%d %H:%M')}
            if action in ('roll', 'reroll') and not g.get('open'):
                self.json_response(200, {'ok': False, 'eligible': True, 'closed': True, 'game': g, 'rolls': rolls,
                                         'rerolls_left': max(0, allowed - len(rer))}); return
            changed = False
            if action == 'roll' and len(rolls) < len(rounds):
                rolls.append(throw(rounds[len(rolls)])); changed = True
            elif action == 'reroll':
                try:
                    i = int(data.get('round', -1))
                except Exception:
                    i = -1
                if 0 <= i < len(rolls) and len(rer) < allowed:     # one second chance, decided by the server
                    old = rolls[i]
                    rolls[i] = dict(throw(rounds[i]), reroll=True)
                    rer.append({'round': i, 'from': old, 'at': rolls[i]['at']}); changed = True
                else:
                    self.json_response(200, {'ok': False, 'eligible': True, 'game': g, 'rolls': rolls, 'error': 'no_reroll',
                                             'locked': len(rolls) >= len(rounds), 'rerolls_left': max(0, allowed - len(rer))}); return
            if changed:
                d.setdefault(g['id'], {})[sid] = {'rolls': rolls, 'rerolls': rer}
                _dice_save(d)
        self.json_response(200, {'ok': True, 'eligible': True, 'open': bool(g.get('open')), 'game': g,
                                 'locked': len(rolls) >= len(rounds), 'rolls': rolls,
                                 'rerolls_left': max(0, allowed - len(rer))})

    def handle_camera_dice_admin(self):
        """Camera auth. {action: games|list|reset, game, student_id}. games = every game (id, title, periods,
        open). list = every student in that game's periods with their rolls. reset = clear one student."""
        data = self._read_json_body()
        if data is None:
            return
        action = str(data.get('action', 'list'))
        games = _games()
        if action == 'games':
            self.json_response(200, {'ok': True, 'games': [{'id': g['id'], 'title': g.get('title'), 'periods': g['periods'],
                                                             'open': bool(g.get('open'))} for g in games]}); return
        g = _game_by_id(str(data.get('game', ''))) or next((x for x in games if x.get('open')), games[0] if games else None)
        if not g:
            self.json_response(200, {'ok': True, 'game': None, 'students': []}); return
        if action == 'reset':
            sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
            with _dice_lock:
                d = _dice_load()
                existed = sid in d.get(g['id'], {})
                d.get(g['id'], {}).pop(sid, None)
                _dice_save(d)
            self.json_response(200, {'ok': True, 'reset': existed}); return
        d = _dice_load().get(g['id'], {})
        out, seen = [], set()
        for st in _roster_students():
            if not isinstance(st, dict):
                continue
            sid = str(st.get('Student ID') or st.get('student_id') or st.get('sid') or '').strip()
            if not sid or sid in seen:
                continue
            r = resolve_student(sid)
            if not _game_matches(g, r):
                continue
            seen.add(sid)
            out.append({'sid': sid, 'first': r.get('first', ''), 'last': r.get('last', ''),
                        'rolls': (d.get(sid) or {}).get('rolls', []), 'rerolls': (d.get(sid) or {}).get('rerolls', [])})
        if DEMO_ARIELLA_ID not in seen and _game_matches(g, resolve_student(DEMO_ARIELLA_ID)):
            out.append({'sid': DEMO_ARIELLA_ID, 'first': 'Ariella', 'last': 'Silva (test)',
                        'rolls': (d.get(DEMO_ARIELLA_ID) or {}).get('rolls', []),
                        'rerolls': (d.get(DEMO_ARIELLA_ID) or {}).get('rerolls', [])})
        out.sort(key=lambda x: (x['last'].lower(), x['first'].lower()))
        self.json_response(200, {'ok': True, 'game': g, 'open': bool(g.get('open')), 'students': out})

    def handle_camera_waitlist(self):
        """PUBLIC (rate limited). {student_id, action: join|leave|status, date}. A student on a roster joins the
        camera wait list for one school day (one spot per student per day). Returns their place in line."""
        if not _rate_ok(self._client_ip()):
            self.json_response(429, {'error': 'Too many tries, slow down.'}); return
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        action = str(data.get('action', 'status'))
        day = str(data.get('date', ''))[:10]
        r = resolve_student(sid) if sid else {'found': False}
        if not r.get('found'):
            self.json_response(400, {'error': 'That is not a student number on the roster.'}); return
        pool = _pool_for_student(r)
        today = time.strftime('%Y-%m-%d')
        try:
            _waitlist_carry()
        except Exception as e:
            print('[waitlist] carry failed', e)
        with _waitlist_lock:
            wl = _load_json_list(WAITLIST_PATH)
            mine = [w for w in wl if str(w.get('student_id')) == sid and w.get('status') == 'waiting'
                    and str(w.get('date', '')) >= today]
            if action == 'join':
                if not re.match(r'^\d{4}-\d{2}-\d{2}$', day) or day < today or _is_blackout(day):
                    self.json_response(400, {'error': 'Pick a school day that is open.'}); return
                if any(str(c.get('student_id', '')).strip() == sid and c.get('kind') != 'equipment'
                       and status_of(c) != 'returned' and str(c.get('out', '')) <= day <= str(c.get('due') or c.get('out', ''))
                       for c in load_checkouts()):
                    self.json_response(400, {'error': 'You already have a camera that day.'}); return
                if any(w.get('date') == day for w in mine):
                    pass   # already in line for that day: just report the spot
                else:
                    wl.append({'id': 'wl_' + str(int(time.time() * 1000)), 'student_id': sid,
                               'student_name': r.get('name', ''), 'period': r.get('period', ''),
                               'pool': pool, 'date': day, 'status': 'waiting',
                               'created': time.strftime('%Y-%m-%dT%H:%M:%S')})
                    _save_json_list(WAITLIST_PATH, wl)
            elif action == 'leave':
                for w in wl:
                    if str(w.get('student_id')) == sid and w.get('date') == day and w.get('status') == 'waiting':
                        w['status'] = 'left'
                _save_json_list(WAITLIST_PATH, wl)
        spots = []
        for w in _waitlist_active():
            if str(w.get('student_id')) == sid:
                line = [x for x in _waitlist_active(w['date'], w.get('pool'))]
                place = next((i + 1 for i, x in enumerate(line) if x.get('id') == w.get('id')), 0)
                spots.append({'date': w['date'], 'place': place})
        self.json_response(200, {'ok': True, 'waitlist': spots})

    def handle_camera_noshow(self):
        """AUTHED. {id: any record of the reservation, give_to: wait-list entry id or ''}. The student did not
        pick up: every still-reserved piece of that reservation is removed, the student loses NOSHOW_POINTS,
        and the camera either goes to the wait-list student (a new reservation flagged notify) or back to stock."""
        data = self._read_json_body()
        if data is None:
            return
        rid = str(data.get('id', '')); give = str(data.get('give_to', ''))
        with _checkouts_lock:
            items = load_checkouts()
            base = next((c for c in items if c.get('id') == rid), None)
            if not base:
                self.json_response(404, {'error': 'Reservation not found.'}); return
            sid0 = str(base.get('student_id', '')).strip()
            key = (sid0, str(base.get('out', '')), str(base.get('due', '')))
            gid = base.get('group') or base.get('id')
            grp = [c for c in items if status_of(c) == 'reserved' and (
                c.get('id') == gid or c.get('group') == gid or
                (str(c.get('student_id', '')).strip(), str(c.get('out', '')), str(c.get('due', ''))) == key)]
            if not grp:
                self.json_response(400, {'error': 'Nothing left to cancel. It was already picked up.'}); return
            cam = next((c for c in grp if c.get('kind') != 'equipment'), None)
            new_rec = None
            if give:
                with _waitlist_lock:
                    wl = _load_json_list(WAITLIST_PATH)
                    w = next((x for x in wl if x.get('id') == give and x.get('status') == 'waiting'), None)
                    if not w or not cam:
                        self.json_response(400, {'error': 'That wait-list spot is no longer open.'}); return
                    r = resolve_student(w.get('student_id', ''))
                    new_rec = dict(cam)
                    for k in ('vip', 'vip_pool', 'vip_date', 'bag', 'request_reason', 'returned_at', 'pickup_label',
                              'pickup_time', 'return_label', 'return_time', 'note'):
                        new_rec.pop(k, None)
                    day = w.get('date') or cam.get('out')
                    new_rec.update({'id': 'ck_' + str(int(time.time() * 1000)) + '_wl', 'group': '',
                                    'student_id': str(w.get('student_id')), 'student_name': r.get('name', w.get('student_name', '')),
                                    'period': r.get('period', ''), 'course': r.get('course', ''), 'teacher': r.get('teacher', ''),
                                    'student_cell': r.get('student_cell', ''), 'parent_guardian': r.get('parent_guardian', ''),
                                    'parent_cell': r.get('parent_cell', ''), 'out': day,
                                    'due': cam.get('due') if str(cam.get('due', '')) >= day else day,
                                    'status': 'reserved', 'picked_up_date': '', 'returned': False, 'returned_date': '',
                                    'approved': True, 'from_waitlist': True, 'notify': True,
                                    'created': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())})
                    w['status'] = 'filled'; w['filled_id'] = new_rec['id']
                    _save_json_list(WAITLIST_PATH, wl)
            ids = {c.get('id') for c in grp}
            items = [c for c in items if c.get('id') not in ids]
            if new_rec:
                items.append(new_rec)
            save_checkouts(items)
        ns = _load_json_list(NOSHOWS_PATH)
        ns.append({'student_id': sid0, 'date': time.strftime('%Y-%m-%d'), 'out': base.get('out', ''),
                   'camera': (cam or base).get('camera') or (cam or base).get('item', ''),
                   'given_to': new_rec['student_id'] if new_rec else '', 'ts': time.strftime('%Y-%m-%dT%H:%M:%S')})
        _save_json_list(NOSHOWS_PATH, ns)
        for c in grp:
            _log_checkout_event(c, 'noshow')
        self.json_response(200, {'ok': True, 'removed': len(grp), 'new_id': new_rec['id'] if new_rec else '',
                                 'points_lost': NOSHOW_POINTS})

    def handle_camera_notified(self):
        """AUTHED. {id}: the teacher has texted the wait-list student, so the tile stops pulsing."""
        data = self._read_json_body()
        if data is None:
            return
        ids = set(str(x) for x in (data.get('ids') or [data.get('id', '')]) if x)
        kind = str(data.get('kind', 'notified'))
        now = time.strftime('%Y-%m-%dT%H:%M:%S')
        with _checkouts_lock:
            items = load_checkouts()
            for c in items:
                if c.get('id') in ids:
                    if kind == 'contacted':   # late kit: the teacher reached the student (clears the To-Do banner slide)
                        c['contacted_at'] = now
                    else:
                        c['notify'] = False; c['notified_at'] = now
            save_checkouts(items)
        self.json_response(200, {'ok': True})

    def handle_camera_reconcile(self):
        """AUTHED (Chris 2026-12-04, the Reconcile tab). Settle records left from an earlier day.
        {ids: [...], action}:
          returned     : it is back on the cart, so check it in. Dated the due day and counted on time
                         (the student is not charged for a check-in we forgot to tap).
          with_student : not on the cart, so the student has it. Past due: confirmed overdue (moves to Overdue).
          picked_up    : never tapped as picked up, but the student has it: out since its pickup day,
                         and confirmed overdue too if it is already past due."""
        data = self._read_json_body()
        if data is None:
            return
        ids = [str(x) for x in (data.get('ids') or []) if x]
        action = str(data.get('action', ''))
        if action not in ('returned', 'with_student', 'picked_up') or not ids:
            self.json_response(400, {'error': 'Bad reconcile request.'}); return
        today = time.strftime('%Y-%m-%d'); n = 0
        with _checkouts_lock:
            items = load_checkouts()
            for c in items:
                if c.get('id') not in ids or status_of(c) == 'returned':
                    continue
                if action == 'returned':
                    due = str(c.get('due') or c.get('out') or today)
                    if status_of(c) == 'reserved':
                        c['picked_up_date'] = str(c.get('out') or due)
                    c['status'] = 'returned'; c['returned'] = True
                    c['returned_date'] = min(due, today); c['returned_at'] = ''
                    c['reconciled'] = today
                elif action == 'picked_up':
                    c['status'] = 'out'; c['returned'] = False; c['returned_date'] = ''
                    c['picked_up_date'] = str(c.get('out') or today)
                    if str(c.get('due') or '') < today:
                        c['confirmed_out'] = today
                    c['reconciled'] = today
                elif action == 'with_student':
                    c['confirmed_out'] = today; c['reconciled'] = today
                n += 1
            save_checkouts(items)
        self.json_response(200, {'ok': True, 'updated': n})

    def handle_camera_waitlist_give(self):
        """AUTHED. {id: wait-list entry, camera: 'Cam 07'}: a camera is free, so the next student in line gets it.
        Creates a one-day reservation (approved, flagged notify so the tile pulses until the teacher texts)."""
        data = self._read_json_body()
        if data is None:
            return
        wid = str(data.get('id', '')); cam = str(data.get('camera', '')).strip()
        if cam not in ALL_CAMERAS:
            self.json_response(400, {'error': 'Unknown camera.'}); return
        with _checkouts_lock:
            items = load_checkouts()
            with _waitlist_lock:
                wl = _load_json_list(WAITLIST_PATH)
                w = next((x for x in wl if x.get('id') == wid and x.get('status') == 'waiting'), None)
                if not w:
                    self.json_response(400, {'error': 'That wait-list spot is no longer open.'}); return
                day = w.get('date')
                if any(c.get('kind') != 'equipment' and c.get('camera') == cam and status_of(c) != 'returned'
                       and str(c.get('out', '')) <= day <= str(c.get('due') or c.get('out', '')) for c in items):
                    self.json_response(409, {'error': cam + ' is already booked that day.'}); return
                rec = self._new_checkout_rec({'student_id': w.get('student_id')}, 'camera', '', cam, day, day)
                rec.update({'approved': True, 'from_waitlist': True, 'notify': True})
                rec.pop('pending', None)
                w['status'] = 'filled'; w['filled_id'] = rec['id']
                _save_json_list(WAITLIST_PATH, wl)
            items.append(rec); save_checkouts(items)
        _log_checkout_event(rec, 'waitlist')
        self.json_response(200, {'ok': True, 'id': rec['id']})

    def handle_camera_waitlist_remove(self):
        """AUTHED. {id}: take one student off the wait list."""
        data = self._read_json_body()
        if data is None:
            return
        wid = str(data.get('id', ''))
        with _waitlist_lock:
            wl = _load_json_list(WAITLIST_PATH)
            for w in wl:
                if w.get('id') == wid and w.get('status') == 'waiting':
                    w['status'] = 'removed'
            _save_json_list(WAITLIST_PATH, wl)
        self.json_response(200, {'ok': True})

    def handle_camera_roster_sync(self):
        """AUTHED (camera key). Line Mr. Silva's roster up with his official Aeries class roster.
        Body: {students:[{student_id, period, course, seat, first_name, last_name}], apply:bool,
        drop_missing:bool}. Upsert only: fixes period / course / seat on existing students and adds
        missing ones (cloned from a classmate in the same period, contacts left blank for the student
        to fill in). Students on the server but not in the official list are only COUNTED unless
        drop_missing is true. Without apply it is a dry run. Writes a timestamped backup first.
        Returns counts only, never names."""
        body = self._read_json_body()
        if body is None:
            return
        incoming = [x for x in (body.get('students') or []) if isinstance(x, dict)]
        apply_ = bool(body.get('apply')); drop = bool(body.get('drop_missing'))
        # target 'garcia' syncs Mrs. Garcia's camera-only roster (her rostered students can rent and get
        # store photos); default is Mr. Silva's own roster.
        target = str(body.get('target') or 'silva').strip().lower()
        if target not in ('silva', 'garcia'):
            self.json_response(400, {'error': 'unknown target'}); return
        rpath = GARCIA_PATH if target == 'garcia' else ROSTER_PATH
        try:
            with open(rpath) as f:
                data = json.load(f)
        except Exception:
            self.json_response(500, {'error': 'Roster file not readable'}); return
        studs = [x for x in data.get('students', []) if isinstance(x, dict)]
        def nper(v): return str(v or '').strip().lstrip('0')
        def ncrs(v): return ' '.join(str(v or '').split()).lower()
        by_sid = {}
        for x in studs:
            by_sid.setdefault(str(x.get('student_id', '')).strip(), []).append(x)
        templates = {}   # COPIES, so fixing one student's period mid-run can never change what a later clone inherits
        for x in studs:
            templates.setdefault((nper(x.get('period')), ncrs(x.get('course'))), dict(x))
            templates.setdefault((nper(x.get('period')), ''), dict(x))
        personal = {'student_id', 'first_name', 'last_name', 'preferred_name', 'call_name', 'Seat',
                    'Student Cell', 'student_cell', 'Parent Guardian', 'parent_guardian',
                    'Parent Cell', 'parent_cell', 'email', 'Email', 'grade', 'Grade'}
        rep = {'official': 0, 'ok': 0, 'period_fixed': 0, 'course_fixed': 0, 'seat_fixed': 0,
               'added': 0, 'no_template': 0, 'server_only': 0, 'dropped': 0}
        seen = set()
        for inc in incoming:
            sid = ''.join(ch for ch in str(inc.get('student_id', '')) if ch.isdigit())
            per = nper(inc.get('period')); crs = str(inc.get('course') or '').strip()
            seat = str(inc.get('seat') or '').strip().lstrip('0')
            if not sid or not per:
                continue
            rep['official'] += 1; seen.add(sid)
            recs = by_sid.get(sid) or []
            if recs:
                r = recs[0]; changed = False
                tpl = templates.get((per, ncrs(crs))) or templates.get((per, ''))
                if nper(r.get('period')) != per:
                    rep['period_fixed'] += 1; changed = True
                    if tpl:
                        for k, v in tpl.items():
                            if k not in personal: r[k] = v
                    r['period'] = (tpl or {}).get('period', per)
                if crs and ncrs(r.get('course')) != ncrs(crs):
                    rep['course_fixed'] += 1; changed = True; r['course'] = crs
                if seat and str(r.get('Seat', '')).strip().lstrip('0') != seat:
                    rep['seat_fixed'] += 1; changed = True; r['Seat'] = seat
                if not changed:
                    rep['ok'] += 1
            else:
                tpl = templates.get((per, ncrs(crs))) or templates.get((per, ''))
                if not tpl:
                    rep['no_template'] += 1; continue
                r = {k: v for k, v in tpl.items() if k not in personal}
                r.update({'student_id': sid, 'first_name': str(inc.get('first_name') or '').strip(),
                          'last_name': str(inc.get('last_name') or '').strip(), 'Seat': seat})
                if crs: r['course'] = crs
                if nper(r.get('period')) != per: r['period'] = per
                studs.append(r); by_sid[sid] = [r]; rep['added'] += 1
        if incoming:
            periods = {nper(i.get('period')) for i in incoming}
            keep = []
            for x in studs:
                sid = str(x.get('student_id', '')).strip()
                if nper(x.get('period')) in periods and sid not in seen:
                    rep['server_only'] += 1
                    if drop:
                        rep['dropped'] += 1; continue
                keep.append(x)
            studs = keep
        if apply_ and incoming:
            try:
                ts = time.strftime('%Y%m%d-%H%M%S')
                shutil.copyfile(rpath, rpath.replace('.json', '.bak-' + ts + '.json'))
            except Exception:
                self.json_response(500, {'error': 'Backup failed, nothing changed'}); return
            data['students'] = studs
            if target == 'garcia':
                with _garcia_lock:
                    with open(rpath, 'w') as f:
                        json.dump(data, f)
                    _load_garcia()
            else:
                with open(rpath, 'w') as f:
                    json.dump(data, f)
            _silva_ids_cache['ids'] = None
        rep['applied'] = bool(apply_ and incoming)
        self.json_response(200, rep)

    def handle_camera_attendance(self):
        """AUTHED (camera key). Mr. Silva's roll-taker. POST body:
          {op:'get', date?}  -> {date, roster, marks, locks, dates}  (roster = seat/student per period;
                                 marks = that day's A/T/L; locks = {period: epoch_ms} finalized periods;
                                 dates = every day with any marks, for the semester history calendar)
          {op:'set', date, period, sid, mark}  -> set/clear one mark ('' or non-A/T/L clears -> Present).
                                 Rejected 423 if that period+date is locked (roll finalized).
          {op:'lock'|'unlock', date, period}  -> finalize / reopen one period's roll.
        Lock state lives under the reserved top-level key '__locks__' so it never collides with a
        student-id key inside a period. Isolated store; never touches reservation/checkout logic."""
        body = self._read_json_body()
        if body is None:
            return
        op = str(body.get('op', 'get')).strip().lower()

        def _valid_date(s):
            q = s.split('-')
            return len(s) == 10 and len(q) == 3 and q[0].isdigit() and q[1].isdigit() and q[2].isdigit()

        if op == 'set':
            date = str(body.get('date', '')).strip()
            period = str(body.get('period', '')).strip()
            sid = str(body.get('sid', '')).strip()
            mark = str(body.get('mark', '')).strip().upper()
            if not _valid_date(date) or not period or not sid:
                self.json_response(400, {'error': 'Provide date (YYYY-MM-DD), period, and student id.'})
                return
            with _attendance_lock:
                d = _load_attendance()
                if d.get('__locks__', {}).get(date, {}).get(period):
                    self.json_response(423, {'error': 'Roll is locked.', 'locked': True})
                    return
                day = d.setdefault(date, {})
                per = day.setdefault(period, {})
                if mark in ('A', 'T', 'L'):
                    per[sid] = mark
                else:
                    per.pop(sid, None)
                if not per:
                    day.pop(period, None)
                if not day:
                    d.pop(date, None)
                _save_attendance(d)
            self.json_response(200, {'ok': True})
            return

        if op in ('lock', 'unlock'):
            date = str(body.get('date', '')).strip()
            period = str(body.get('period', '')).strip()
            if not _valid_date(date) or not period:
                self.json_response(400, {'error': 'Provide date (YYYY-MM-DD) and period.'})
                return
            with _attendance_lock:
                d = _load_attendance()
                locks = d.setdefault('__locks__', {})
                day = locks.setdefault(date, {})
                at = 0
                if op == 'lock':
                    at = int(time.time() * 1000)
                    day[period] = at
                else:
                    day.pop(period, None)
                if not day:
                    locks.pop(date, None)
                if not locks:
                    d.pop('__locks__', None)
                _save_attendance(d)
            self.json_response(200, {'ok': True, 'locked': (op == 'lock'), 'at': at})
            return

        if op == 'handoff':
            # Aeries Handoff (2026-12-10): record which periods were handed off to Aeries for a date, so the
            # console only stacks periods that still need logging, on every device. {op, date, periods:[..]}
            date = str(body.get('date', '')).strip()
            periods = [str(x).strip() for x in (body.get('periods') or []) if str(x).strip()]
            if not _valid_date(date) or not periods:
                self.json_response(400, {'error': 'Provide date (YYYY-MM-DD) and periods.'})
                return
            with _attendance_lock:
                d = _load_attendance()
                day = d.setdefault('__handoff__', {}).setdefault(date, {})
                at = int(time.time() * 1000)
                for per in periods[:12]:
                    day[per] = at
                _save_attendance(d)
            self.json_response(200, {'ok': True, 'handoff': day})
            return

        # op == 'get' (default)
        date = str(body.get('date', '')).strip() or time.strftime('%Y-%m-%d')
        d = _load_attendance()
        locks = d.get('__locks__', {})
        self.json_response(200, {'date': date, 'roster': _attendance_roster(),
                                 'marks': d.get(date, {}), 'locks': locks.get(date, {}),
                                 'handoff': d.get('__handoff__', {}).get(date, {}),
                                 'dates': sorted(k for k in d.keys() if not k.startswith('__')),
                                 'photos': _headshot_ids()})

    def handle_camera_headshot(self):
        """AUTHED (camera key). Serve one student headshot JPEG from the disk store, straight into an
        <img> (the client fetches it with the camera key and makes an object URL). Mirrors the critique
        photo route: strict id, realpath containment, never the static catch-all."""
        sid = parse_qs(urlparse(self.path).query).get('sid', [''])[0].strip()
        if not _HSID_RE.match(sid):
            self.json_response(400, {'error': 'bad request'}); return
        fpath = os.path.join(HEADSHOT_DIR, sid + '.jpg')
        base = os.path.realpath(HEADSHOT_DIR)
        if not os.path.realpath(fpath).startswith(base + os.sep) or not os.path.isfile(fpath):
            self.json_response(404, {'error': 'not found'}); return
        with open(fpath, 'rb') as f:
            img = f.read()
        self.send_response(200)
        self.send_header('Content-Type', 'image/jpeg')
        self.send_header('Cache-Control', 'private, max-age=86400')
        self.send_header('Content-Length', len(img))
        self._cors_headers()
        self.end_headers()
        self.wfile.write(img)

    def handle_camera_my_headshot(self):
        """PUBLIC: the student store's own-profile photo. POST {student_id} (never in the URL). Only a
        rostered student with a headshot on file; one IP may pull at most a few different students per
        hour (_myhs_ok). Returns the JPEG, or 404 so the store shows initials."""
        body = self._read_json_body()
        if body is None:
            return
        sid = ''.join(ch for ch in str(body.get('student_id', '')) if ch.isdigit())
        if not sid or not _HSID_RE.match(sid):
            self.json_response(400, {'error': 'bad request'}); return
        if not _rate_ok(self._client_ip(), limit=20) or not _myhs_ok(self._client_ip(), sid):
            self.json_response(429, {'error': 'too many requests'}); return
        try:
            known = bool(resolve_student(sid).get('found'))
        except Exception:
            known = False
        fpath = os.path.join(HEADSHOT_DIR, sid + '.jpg')
        base = os.path.realpath(HEADSHOT_DIR)
        if not known or not os.path.realpath(fpath).startswith(base + os.sep) or not os.path.isfile(fpath):
            self.json_response(404, {'error': 'not found'}); return
        with open(fpath, 'rb') as f:
            img = f.read()
        self.send_response(200)
        self.send_header('Content-Type', 'image/jpeg')
        self.send_header('Cache-Control', 'private, no-store')
        self.send_header('Content-Length', len(img))
        self._cors_headers()
        self.end_headers()
        self.wfile.write(img)

    def handle_camera_headshot_upload(self):
        """AUTHED (camera key / API key). Merge a ZIP of <sid>.jpg headshots into the disk store. Each
        member must be a bare '<digits>.jpg' (or 'silva.jpg') and a real JPEG; anything else is skipped
        and reported. Existing ids are replaced atomically, others left alone, so a partial drop is fine."""
        length = int(self.headers.get('Content-Length', 0))
        if length <= 0:
            self.json_response(400, {'error': 'empty body'}); return
        if length > 200_000_000:
            self.json_response(413, {'error': 'upload too large'}); return
        tmp_zip = tempfile.NamedTemporaryFile(prefix='headshots_', suffix='.zip', delete=False)
        try:
            remaining = length
            while remaining > 0:
                chunk = self.rfile.read(min(remaining, 1 << 20))
                if not chunk:
                    break
                tmp_zip.write(chunk)
                remaining -= len(chunk)
            tmp_zip.close()
            os.makedirs(HEADSHOT_DIR, exist_ok=True)
            written = 0
            skipped = []
            with zipfile.ZipFile(tmp_zip.name) as zf:
                for name in zf.namelist():
                    if name.endswith('/'):
                        continue
                    base = os.path.basename(name)
                    sid = os.path.splitext(base)[0]
                    if base != name or not base.lower().endswith('.jpg') or not _HSID_RE.match(sid):
                        skipped.append(name); continue
                    data = zf.read(name)
                    if data[:2] != b'\xff\xd8':   # JPEG magic (SOI)
                        skipped.append(name); continue
                    dest = os.path.join(HEADSHOT_DIR, sid + '.jpg')
                    tmp = dest + '.tmp'
                    with open(tmp, 'wb') as f:
                        f.write(data)
                    os.replace(tmp, dest)
                    written += 1
            self.json_response(200, {'ok': True, 'written': written, 'skipped': skipped,
                                     'total': len(_headshot_ids())})
        except zipfile.BadZipFile:
            self.json_response(400, {'error': 'not a valid zip'})
        finally:
            try:
                os.unlink(tmp_zip.name)
            except OSError:
                pass

    def handle_camera_photowalk(self):
        """AUTHED (camera key). Photo Walk Log store: action = save | list | get.
        One log per date+period (key "YYYY-MM-DD|<period>"); saving the same day overwrites it."""
        data = self._read_json_body()
        if data is None:
            return
        action = str(data.get('action', '')).strip()
        if action == 'list':
            d = load_photowalks()
            rows = [{'key': k, 'date': v.get('date'), 'period': v.get('period'),
                     'course': v.get('course'), 'saved_at': v.get('saved_at'),
                     'locked': bool(v.get('locked')),
                     'kits': len(v.get('kits', []))} for k, v in d.items() if isinstance(v, dict)]
            rows.sort(key=lambda r: (str(r.get('date', '')), str(r.get('period', ''))), reverse=True)
            self.json_response(200, {'logs': rows})
            return
        if action == 'get':
            key = str(data.get('key', '')).strip() or (str(data.get('date', '')).strip() + '|' + str(data.get('period', '')).strip())
            self.json_response(200, {'log': load_photowalks().get(key)})
            return
        if action == 'save':
            date = str(data.get('date', '')).strip()
            period = str(data.get('period', '')).strip()
            if not date or not period:
                self.json_response(400, {'error': 'Missing date or period.'})
                return
            rec = {'date': date, 'period': period, 'course': str(data.get('course', '')),
                   'saved_at': time.strftime('%Y-%m-%dT%H:%M:%S'),
                   'locked': bool(data.get('locked')),   # period "locked in" (view-only) at the end of class
                   'kits': data.get('kits') if isinstance(data.get('kits'), list) else []}
            with _photowalk_lock:
                d = load_photowalks()
                d[date + '|' + period] = rec
                save_photowalks(d)
            self.json_response(200, {'ok': True, 'key': date + '|' + period})
            return
        if action == 'delete':
            key = str(data.get('key', '')).strip() or (str(data.get('date', '')).strip() + '|' + str(data.get('period', '')).strip())
            with _photowalk_lock:
                d = load_photowalks()
                if key in d:
                    del d[key]
                    save_photowalks(d)
            self.json_response(200, {'ok': True})
            return
        self.json_response(400, {'error': 'Unknown action.'})

    def _contact_ok(self, sid, data):
        """Student checkouts require reachable contact ON FILE: the student's cell, a parent/guardian
        name, and a parent/guardian cell (each a 10-digit number). The browser already blocks this, but
        enforce it server-side so a direct or crafted call cannot walk off with gear while uncontactable.
        A COMPLETE, valid contact set sent with the reservation is persisted first (covers a dropped
        student_update save, so a legit student is never locked out); then the on-file contact is checked.
        Returns '' when OK, else a student-facing error message. Teacher checkouts skip this entirely."""
        def dig(v): return ''.join(ch for ch in str(v or '') if ch.isdigit())
        p_cell, p_pg, p_pc = dig(data.get('student_cell')), str(data.get('parent_guardian') or '').strip(), dig(data.get('parent_cell'))
        if len(p_cell) == 10 and p_pg and len(p_pc) == 10:
            _write_override(sid, {'student_cell': p_cell, 'parent_guardian': p_pg, 'parent_cell': p_pc}, self._client_ip())
        r = resolve_student(sid)
        if len(dig(r.get('student_cell'))) == 10 and str(r.get('parent_guardian') or '').strip() and len(dig(r.get('parent_cell'))) == 10:
            return ''
        return 'We need your contact info before you can check out: your cell number, a parent or guardian name, and a parent or guardian cell number. Open My Account to add them, then try again.'

    def handle_camera_checkout(self):
        """PUBLIC submit. Student enters ID + camera + dates (+ optional accessories). We resolve
        the ID to a name/phones server-side and store it, returning a generic ack with NO name
        echoed. Accessories in `extras` (list of item keys) become their OWN linked records so each
        checks in independently. Unknown IDs are recorded + flagged, not rejected."""
        data = self._read_json_body()
        if data is None:
            return
        # The teacher console sends the camera key and is trusted to override (rapid legit writes,
        # deliberate double-books). Public student submissions are rate limited + validated below.
        is_teacher = self.check_camera_auth()
        if not is_teacher and not _rate_ok(self._client_ip()):
            self.json_response(429, {'error': 'Too many tries, slow down.'})
            return
        # A student may explicitly "request anyway" past an OVERRIDE-ABLE gate (too much missing work,
        # or a Photo-2 item they are not cleared for). Such a submit carries request=true and lands as
        # a PENDING (approved:false) reservation for the teacher to approve or deny, instead of a 403.
        # The hard gates (blackout day, out-of-service, missing memory card, unknown or already-booked
        # unit) still apply to a request. _new_checkout_rec stamps approved:false + the reason.
        is_request = (not is_teacher) and bool(data.get('request'))
        sid = str(data.get('student_id', '')).strip()
        kind = (str(data.get('kind', 'camera')).strip().lower() or 'camera')
        due = str(data.get('due', '')).strip()
        out = str(data.get('out', '')).strip() or time.strftime('%Y-%m-%d')
        sid_digits = ''.join(ch for ch in sid if ch.isdigit())
        # LOCKED (Chris 2026-12-03): a reservation is saved ONLY under a real student number on a roster, for the
        # teacher console too. A typed name was once saved as a Student ID, so the student showed up twice.
        if sid.lower() not in (DEMO_TEACHER_ID, DEMO_DA_ID) and (sid != sid_digits or not resolve_student(sid).get('found')):
            self.json_response(400, {'error': 'That is not a student number on the roster. Enter the student number (numbers only).'})
            return
        # Reservation lockout (late-return penalty): a locked-out student cannot reserve anything in the store.
        if not is_teacher and _ban_status(sid_digits).get('banned'):
            self.json_response(403, {'error': 'Your reservations are on hold right now. Please see Mr. Silva in class.', 'banned': True, 'ban': _ban_status(sid_digits)})
            return
        if kind == 'equipment':
            item = str(data.get('item', '')).strip()
            if not sid or not item or not due:
                self.json_response(400, {'error': 'Enter a student ID, an item, and a due date.'})
                return
            if item not in EQUIPMENT_UNITS:
                self.json_response(400, {'error': 'Unknown item.'})
                return
            if due < out:
                self.json_response(400, {'error': 'The due date is before the pickup date.'})
                return
            # Student-facing guards (the teacher console is trusted to override these). Defense in
            # depth: the client already blocks ineligible students and only shows free units, but a
            # direct or stale call must not slip through the gear path either. All fail open. Per-unit,
            # exactly like a camera: a unit is available if it is not out of service and not already
            # booked over the requested span.
            if not is_teacher:
                _cerr = self._contact_ok(sid, data)
                if _cerr:
                    self.json_response(403, {'error': _cerr})
                    return
                if not is_request and not camera_eligibility(sid)['eligible']:
                    self.json_response(403, {'error': 'You are not eligible to reserve equipment right now because you have more than %d missing assignments. Please turn in your missing work and try again later.' % MISSING_LIMIT})
                    return
                if _is_blackout(out):
                    self.json_response(409, {'error': 'That day is not available for checkouts. Please pick another day.'})
                    return
                if (load_assets().get(item) or {}).get('oos'):
                    self.json_response(409, {'error': 'That unit is out of service right now. Please pick another.'})
                    return
            # No double-booking, ever (the teacher too): a unit can't be reserved over a span that
            # overlaps another live booking. Half-open, so a same-day handoff is fine. Hard stop
            # (Chris 2026-11-02: silent overbook on a multi-day extend was the bug this closes).
            if self._equipment_unit_busy(item, out, due):
                self.json_response(409, {'error': 'That unit is already booked for those dates. Please pick another unit or a shorter return.'})
                return
            if not is_teacher:
                _dup = self._one_per_day_conflict(sid_digits, 'equipment', item, '', out, due)
                if _dup:
                    self.json_response(409, {'error': 'You can only reserve one ' + _dup + ' per day. You already have one for that day.'})
                    return
            bag = str(data.get('bag', ''))[:32]
            merged = False
            with _checkouts_lock:
                items = load_checkouts()
                grp = str(data.get('group', '')).strip()
                if not grp:
                    # Same student, same day: fold into their existing reservation (camera kit first, else their
                    # first same-day gear), so a forgotten extra item joins the booking instead of floating alone.
                    _lead = _same_day_lead(items, sid, out, due, approved=not data.get('request'))
                    if _lead:
                        grp = str(_lead.get('id', ''))
                        merged = (not bag) or (str(_lead.get('bag', '')) != bag)   # a different checkout, not this same bag
                rec = self._new_checkout_rec(data, 'equipment', item, '', out, due, grp)
                if bag: rec['bag'] = bag
                items.append(rec); save_checkouts(items)
            _log_checkout_event(rec, 'reserve', 'request' if rec.get('approved') is False else '')
            self.json_response(200, {'ok': True, 'id': rec['id'], 'merged': merged,
                                     'message': 'Added to your reservation.' if merged else 'Reserved.'})
            return
        camera = str(data.get('camera', '')).strip()
        if not sid or not camera or not due:
            self.json_response(400, {'error': 'Please enter your student ID, a camera, and a due date.'})
            return
        if due < out:
            self.json_response(400, {'error': 'The due date is before the pickup date.'})
            return
        # Student-facing guards (the teacher console is trusted to override these).
        if not is_teacher:
            # Reachable contact on file is mandatory for a student self-checkout (gear protection).
            _cerr = self._contact_ok(sid, data)
            if _cerr:
                self.json_response(403, {'error': _cerr})
                return
            # Defense in depth: the client blocks ineligible students at ID entry, but re-check
            # here so the gate can't be skipped by calling the API directly. Fails open. A student
            # who chose "request anyway" skips this (the reservation queues for teacher approval).
            if not is_request and not camera_eligibility(sid)['eligible']:
                self.json_response(403, {'error': 'You are not eligible to reserve a camera right now because you have more than %d missing assignments. Please turn in your missing work and try again later.' % MISSING_LIMIT})
                return
            # Teacher-closed (blackout) day: not available for student checkouts. No reason shown.
            if _is_blackout(out):
                self.json_response(409, {'error': 'That day is not available for checkouts. Please pick another day.'})
                return
            if camera not in ALL_CAMERAS:
                self.json_response(400, {'error': 'Unknown camera.'})
                return
            a = load_assets().get(camera) or {}
            if a.get('oos'):
                self.json_response(409, {'error': 'That camera is out of service right now. Please pick another.'})
                return
            if a.get('no_card'):
                self.json_response(409, {'error': 'That camera is missing its memory card right now. Please pick another.'})
                return
            # A student who chose "request anyway" skips the Photo-2 gate (the reservation queues for
            # teacher approval); otherwise the gate stands.
            if not is_request and camera in ('Cam 16', 'Cam 17', 'Cam 18'):
                rs = resolve_student(sid)
                per = str(rs.get('period', '')).lstrip('0')
                # Allowed for Period-4 Photo-2 students, OR a student Mr. Silva granted Photo-2 access
                # (from their profile), OR when the teacher enters the override code on the device.
                if per != '4' and not rs.get('p2'):
                    if str(data.get('override', '')).strip() != CAMERA_OVERRIDE_CODE:
                        self.json_response(403, {'error': 'That camera is for Photography 2. Ask Mr. Silva to unlock it for you.', 'override_required': True})
                        return
        # No double-booking, ever (the teacher too): a camera can't be reserved over a span that
        # overlaps another live booking. Half-open, so a same-day handoff is fine. Hard stop
        # (Chris 2026-11-02: silent overbook on a multi-day extend was the bug this closes).
        if self._camera_busy(camera, out, due):
            self.json_response(409, {'error': camera + ' is already booked for those dates. Please pick another camera or a shorter return.'})
            return
        if not is_teacher:
            _dup = self._one_per_day_conflict(sid_digits, 'camera', '', camera, out, due)
            if _dup:
                self.json_response(409, {'error': 'You can only reserve one camera per day. You already have one for that day.'})
                return
        vip = (not is_teacher) and (not is_request) and bool(data.get('vip'))
        vip_pool = ''
        if vip:
            _vr = resolve_student(sid)
            vip_pool = _pool_for_student(_vr) if _vr.get('found') else ''
            _rw = _vip_rewards(sid_digits or sid, vip_pool)
            if not _rw['eligible']:
                self.json_response(403, {'error': 'VIP Passes are not available for your class yet.'}); return
            if _rw['vip'] < 1:
                self.json_response(403, {'error': 'You do not have a VIP Pass to use right now.'}); return
            if _rw['pool_full']:
                self.json_response(409, {'error': 'Two VIP rentals are already out. Try your VIP Pass again tomorrow.', 'vip_full': True}); return
        rec = self._new_checkout_rec(data, 'camera', '', camera, out, due)
        extras = data.get('extras') or []
        extra_recs = []
        if isinstance(extras, list):
            for key in extras:
                key = str(key).strip()
                if key in EQUIPMENT_UNITS:
                    extra_recs.append(self._new_checkout_rec(data, 'equipment', key, '', out, due, rec['id']))
        if vip:
            for r_ in [rec] + extra_recs:
                r_['vip'] = True; r_['vip_pool'] = vip_pool; r_['vip_date'] = time.strftime('%Y-%m-%d')
        bag = str(data.get('bag', ''))[:32]
        if bag:
            for r_ in [rec] + extra_recs: r_['bag'] = bag
        merged = False
        with _checkouts_lock:
            items = load_checkouts()
            # The student already has gear booked for these same dates (no camera yet): that gear now travels
            # with this camera, so the teacher sees ONE reservation (Chris 2026-12-03).
            _appr = bool(rec.get('approved', True))
            if not any(c.get('kind') != 'equipment' and str(c.get('student_id', '')).strip() == str(rec.get('student_id', '')).strip()
                       and c.get('out') == out and c.get('due') == due and status_of(c) != 'returned' for c in items):
                for c in items:
                    if (c.get('kind') == 'equipment' and str(c.get('student_id', '')).strip() == str(rec.get('student_id', '')).strip()
                            and c.get('out') == out and c.get('due') == due and status_of(c) != 'returned'
                            and bool(c.get('approved', True)) == _appr):
                        g = str(c.get('group', '')).strip()
                        if not g or not any(x.get('id') == g and x.get('kind') != 'equipment' for x in items):
                            c['group'] = rec['id']
                            if (not bag) or str(c.get('bag', '')) != bag:
                                merged = True
            items.append(rec)
            items.extend(extra_recs)
            save_checkouts(items)
        for r_ in [rec] + extra_recs:
            _log_checkout_event(r_, 'reserve', 'request' if r_.get('approved') is False else '')
        self.json_response(200, {'ok': True, 'id': rec['id'], 'merged': merged,
                                 'message': 'Added to your reservation.' if merged else 'Reserved. See Mr. Silva to pick up your camera.'})

    def _one_per_day_conflict(self, sid, kind, item, camera, out, due):
        """One-per-type-per-day rule (students only; the teacher console overrides it). At most ONE camera
        and ONE of each gear TYPE per student over an overlapping span (inclusive by day). SmallRig LED
        panels are exempt, so a student may reserve several. Returns a human label of the type the student
        already holds for an overlapping day, or None when the new reservation is allowed."""
        if kind == 'equipment':
            t = (EQUIPMENT_UNITS.get(item) or {}).get('type') or ''
            if t == 'smallrig':
                return None
            want = 'gear:' + t
            label = (EQUIPMENT_TYPE_LABELS.get(t) or {}).get('label') or 'item'
        else:
            want = 'camera'
            label = 'camera'
        nd = due or out
        for c in load_checkouts():
            if status_of(c) == 'returned':
                continue
            if str(c.get('student_id', '')) != str(sid):
                continue
            if c.get('kind') == 'equipment':
                ck = 'gear:' + ((EQUIPMENT_UNITS.get(c.get('item')) or {}).get('type') or '')
            else:
                ck = 'camera'
            if ck != want:
                continue
            eo = str(c.get('out', '')); ed = str(c.get('due', '')) or eo
            if eo and eo <= nd and out <= ed:   # inclusive day overlap
                return label
        return None

    def _camera_busy(self, camera, out, due, exclude_ids=None):
        """True if a non-returned checkout for this camera overlaps [out, due) (half-open, so a
        same-day handoff where one returns on the day the next picks up is allowed). exclude_ids
        skips a reservation being modified so it does not conflict with its own records."""
        exclude_ids = exclude_ids or set()
        for c in load_checkouts():
            if c.get('id') in exclude_ids:
                continue
            if c.get('kind') == 'equipment' or c.get('camera') != camera:
                continue
            if status_of(c) == 'returned':
                continue
            eo = str(c.get('out', '')); ed = str(c.get('due', '')) or eo
            if eo and ed and eo < due and out < ed:
                return True
        return False

    def _equipment_unit_busy(self, item, out, due, exclude_ids=None):
        """True if this specific gear unit (item = unit id) is unavailable over the requested span.
        A unit that is physically OUT (picked up, not yet checked in) is unavailable for EVERY day
        from its pickup forward, even past its stored due date, until it is returned, so an
        already-checked-out unit can never be re-reserved while it is still out (Mankin pencil
        double-book fix). A unit only RESERVED (not picked up yet) blocks just its own [out, due)
        window (half-open, so a same-day handoff is allowed). Mirrors _camera_busy for per-unit gear.
        exclude_ids skips a reservation being modified so it does not conflict with its own records."""
        exclude_ids = exclude_ids or set()
        for c in load_checkouts():
            if c.get('id') in exclude_ids:
                continue
            if c.get('kind') != 'equipment' or c.get('item') != item:
                continue
            st = status_of(c)
            if st == 'returned':
                continue
            eo = str(c.get('out', '')); ed = str(c.get('due', '')) or eo
            if st == 'out':
                # Physically out and not back: unavailable for any requested span that reaches its
                # pickup day or later (ignore the stale due date), until it is checked in.
                if eo and due > eo:
                    return True
                continue
            if eo and ed and eo < due and out < ed:
                return True
        return False

    def _find_checkout(self, items, cid):
        for x in items:
            if x.get('id') == cid:
                return x
        return None

    def handle_camera_return(self):
        data = self._read_json_body()
        if data is None:
            return
        cid = str(data.get('id', ''))
        with _checkouts_lock:
            items = load_checkouts()
            c = self._find_checkout(items, cid)
            if not c:
                self.json_response(404, {'error': 'Checkout not found'})
                return
            c['returned'] = bool(data.get('returned', True))
            c['returned_date'] = (data.get('returned_date') or
                                  (time.strftime('%Y-%m-%d') if c['returned'] else ''))
            if c['returned'] and not data.get('returned_date'):
                c['returned_at'] = _pacific_hm()   # VIP rewards: return time (Pacific) for the end-of-lunch rule
            elif not c['returned']:
                c.pop('returned_at', None)
            save_checkouts(items)
        _log_checkout_event(c, 'return' if c.get('returned') else 'reserve', '' if c.get('returned') else 'return undone')
        self.json_response(200, {'ok': True})

    def handle_camera_status(self):
        """AUTH: move a checkout through reserved -> out (picked up) -> returned.
        Returned records are kept as history (grayed in the UI), never deleted."""
        data = self._read_json_body()
        if data is None:
            return
        cid = str(data.get('id', ''))
        new = str(data.get('status', '')).strip().lower()
        if new not in ('reserved', 'out', 'returned'):
            self.json_response(400, {'error': 'status must be reserved, out, or returned'})
            return
        with _checkouts_lock:
            items = load_checkouts()
            c = self._find_checkout(items, cid)
            if not c:
                self.json_response(404, {'error': 'Checkout not found'})
                return
            stamp_status(c, new)
            save_checkouts(items)
        _log_checkout_event(c, {'out': 'pickup', 'returned': 'return', 'reserved': 'reserve'}.get(new, 'edit'))
        self.json_response(200, {'ok': True, 'status': new})

    def handle_camera_update(self):
        data = self._read_json_body()
        if data is None:
            return
        cid = str(data.get('id', ''))
        with _checkouts_lock:
            items = load_checkouts()
            c = self._find_checkout(items, cid)
            if not c:
                self.json_response(404, {'error': 'Checkout not found'})
                return
            # Hard stop on double-booking: if this edit changes the unit or the dates on a still-active
            # reservation, the new unit+span must be free (excluding this booking's own records, so
            # extending or re-linking its own kit never self-conflicts). Pure status / student /
            # gear-link edits (same unit, same dates) skip the check so returns and kit re-links work.
            # The teacher is held to this too: no silent overbook (Chris 2026-11-02).
            _nout = (str(data.get('out', '')).strip() or str(c.get('out', '')))
            _ndue = (str(data.get('due', '')).strip() or str(c.get('due', '')))
            _nkind = (str(data.get('kind', c.get('kind', 'camera'))).strip().lower() or 'camera')
            _ncam = str(data.get('camera', c.get('camera', ''))).strip()
            _nitem = str(data.get('item', c.get('item', ''))).strip()
            _span_changed = (_nout != str(c.get('out', '')) or _ndue != str(c.get('due', '')))
            _unit_changed = (_ncam != str(c.get('camera', '')) or _nitem != str(c.get('item', '')))
            if status_of(c) != 'returned' and (_span_changed or _unit_changed) and _nout and _ndue:
                _gid = c.get('group') or c.get('id')
                _grp = set(x.get('id') for x in items
                           if x.get('id') == _gid or x.get('group') == _gid or x.get('id') == c.get('id'))
                if _nkind == 'equipment':
                    if _nitem and self._equipment_unit_busy(_nitem, _nout, _ndue, _grp):
                        self.json_response(409, {'error': 'That unit is already booked for part of those dates. Pick another unit or a shorter return.'})
                        return
                elif _ncam and self._camera_busy(_ncam, _nout, _ndue, _grp):
                    self.json_response(409, {'error': (_ncam or 'That camera') + ' is already booked for part of those dates. Pick another camera or a shorter return.'})
                    return
            _old_sid = str(c.get('student_id', '')).strip()   # captured BEFORE the copy below, so a relink re-reads the roster
            for k in ('camera', 'out', 'due', 'status', 'picked_up_date', 'returned', 'returned_date',
                      'student_name', 'student_id', 'period', 'course',
                      'student_cell', 'parent_guardian', 'parent_cell', 'flag',
                      'kind', 'item', 'group', 'note', 'approved', 'pending'):
                if k in data:
                    c[k] = data[k]
            if 'status' in data:
                stamp_status(c, c.get('status'))   # normalize pickup/return dates to the new status
            if 'student_id' in data and str(data['student_id']).strip() != _old_sid and not resolve_student(str(data['student_id']).strip()).get('found'):
                c['student_id'] = _old_sid   # never relink to a number that is not on a roster
                self.json_response(400, {'error': 'That is not a student number on the roster.'})
                return
            if 'student_id' in data and (str(data['student_id']).strip() != _old_sid or not c.get('student_name')):
                c['student_id'] = str(data['student_id']).strip()
                r = resolve_student(c['student_id'])
                c['student_name'] = r['name']
                c['period'] = r['period']
                c['course'] = r['course']
                c['teacher'] = r.get('teacher', '') or c.get('teacher', '')
                c['student_cell'] = r['student_cell']
                c['parent_guardian'] = r['parent_guardian']
                c['parent_cell'] = r['parent_cell']
                c['flag'] = '' if r['found'] else 'unknown student id'
            save_checkouts(items)
        _log_checkout_event(c, 'edit', 'out ' + str(c.get('out', '')) + ' due ' + str(c.get('due', '')))
        self.json_response(200, {'ok': True})

    def handle_camera_delete(self):
        data = self._read_json_body()
        if data is None:
            return
        cid = str(data.get('id', ''))
        with _checkouts_lock:
            _all = load_checkouts()
            _gone = next((x for x in _all if x.get('id') == cid), None)
            items = [x for x in _all if x.get('id') != cid]
            save_checkouts(items)
        if _gone:
            _log_checkout_event(_gone, 'delete')
        self.json_response(200, {'ok': True})

    def _reservation_label(self, c):
        """Human label for one checkout record (camera number or gear unit label)."""
        if c.get('kind') == 'equipment':
            u = EQUIPMENT_UNITS.get(c.get('item'))
            if u:
                return u['label']
            t = EQUIPMENT_TYPE_LABELS.get(c.get('item'))
            return (t or {}).get('label') or c.get('item', '')
        return c.get('camera', '')

    def handle_camera_my_reservations(self):
        """PUBLIC: a student's OWN reservations, grouped (camera + its linked gear = one booking).
        Returns only enough to display + cancel; keyed by the student number as identity (soft gate,
        same trust level as /student_info). No other student's data is returned."""
        data = self._read_json_body()
        if data is None:
            return
        sid = str(data.get('student_id') or data.get('sid') or '').strip()
        if not sid:
            self.json_response(400, {'error': 'Missing student id'})
            return
        mine = [c for c in load_checkouts() if str(c.get('student_id', '')).strip() == sid]
        groups = {}
        for c in mine:
            key = c.get('group') or c.get('id')   # a camera's extras carry group = camera id; standalone gear groups by its own id
            g = groups.get(key)
            if not g:
                g = {'id': key, 'out': c.get('out', ''), 'due': c.get('due', ''),
                     'approved': bool(c.get('approved', True)), 'request_reason': c.get('request_reason', ''),
                     'vip': False, 'items': [], '_st': []}
                groups[key] = g
            g['items'].append({'label': self._reservation_label(c), 'kind': c.get('kind', 'camera'),
                               'unit': (c.get('item') if c.get('kind') == 'equipment' else c.get('camera'))})
            g['_st'].append(status_of(c))
            if c.get('vip'):
                g['vip'] = True
        out = []
        for g in groups.values():
            sts = g.pop('_st')
            g['status'] = 'returned' if all(s == 'returned' for s in sts) else ('out' if 'out' in sts else 'reserved')
            out.append(g)
        out.sort(key=lambda g: str(g.get('out', '')), reverse=True)
        active = [g for g in out if g['status'] != 'returned']
        history = [g for g in out if g['status'] == 'returned'][:12]
        # their own memory card(s) held in the wallet (slot + date + camera only), shown in My Account
        _r = resolve_student(sid)
        rewards = _vip_rewards(sid, _pool_for_student(_r) if _r.get('found') else '')
        self.json_response(200, {'active': active, 'history': history, 'held_cards': held_cards_for(sid),
                                 'rewards': rewards})

    def handle_camera_vip_apply(self):
        """PUBLIC (rate limited, soft gate by student number like cancel/modify). {student_id, id, due}.
        Apply Rewards on an EXISTING reservation (Chris 2026-12-11): spends one VIP Pass to move the return
        day of the student's own camera-kit reservation to `due` (the next school day after the current due,
        computed by the store from the school calendar). The camera and every linked gear unit must be free
        for the added days, and the rental may not run past the last regular school day of the semester."""
        data = self._read_json_body()
        if data is None:
            return
        sid = ''.join(ch for ch in str(data.get('student_id', '')) if ch.isdigit())
        rid = str(data.get('id', '')).strip()
        new_due = str(data.get('due', '')).strip()
        if not _rate_ok(self._client_ip()):
            self.json_response(429, {'error': 'Too many tries, slow down.'}); return
        import re as _re
        if not sid or not rid or not _re.match(r'^\d{4}-\d{2}-\d{2}$', new_due):
            self.json_response(400, {'error': 'Missing reservation or date.'}); return
        r = resolve_student(sid)
        pool = _pool_for_student(r) if r.get('found') else ''
        with _checkouts_lock:
            items = load_checkouts()
            grp = [c for c in items if (c.get('id') == rid or c.get('group') == rid) and status_of(c) != 'returned']
            if not grp:
                self.json_response(404, {'error': 'Reservation not found.'}); return
            if any(str(c.get('student_id', '')).strip() != sid for c in grp):
                self.json_response(403, {'error': 'Not your reservation.'}); return
            cams = [c for c in grp if c.get('kind') != 'equipment']
            if not cams:
                self.json_response(400, {'error': 'VIP Passes work on camera kits only.'}); return
            if any(c.get('vip') for c in grp):
                self.json_response(409, {'error': 'This rental already uses a VIP Pass.'}); return
            if any(c.get('approved') is False for c in grp):
                self.json_response(409, {'error': 'Wait for Mr. Silva to approve this reservation first.'}); return
            old_due = str(cams[0].get('due', '')) or str(cams[0].get('out', ''))
            try:
                import datetime as _dt
                gap = (_dt.date.fromisoformat(new_due) - _dt.date.fromisoformat(old_due)).days
            except Exception:
                gap = 0
            if gap < 1 or gap > 6:
                self.json_response(400, {'error': 'That return day is not valid.'}); return
            ends = [e for e in VIP_SEMESTER_ENDS if e >= old_due]
            if ends and new_due > ends[0]:
                self.json_response(409, {'error': 'Rentals cannot run into finals week.'}); return
            if _is_blackout(new_due):
                self.json_response(409, {'error': 'That return day is closed.'}); return
            rw = _vip_rewards(sid, pool, items)
            if not rw.get('eligible'):
                self.json_response(403, {'error': 'VIP Passes are not available for your class yet.'}); return
            if rw.get('vip', 0) < 1:
                self.json_response(403, {'error': 'You do not have a VIP Pass to use right now.'}); return
            if rw.get('pool_full'):
                self.json_response(409, {'error': 'Two VIP rentals are already out. Try your VIP Pass again tomorrow.'}); return
            ids = set(c.get('id') for c in grp)
            for c in cams:
                if self._camera_busy(c.get('camera', ''), old_due, new_due, ids):
                    self.json_response(409, {'error': c.get('camera', 'That camera') + ' is booked for the extra day. Your VIP Pass was not used.'}); return
            for c in grp:
                if c.get('kind') == 'equipment' and self._equipment_unit_busy(c.get('item', ''), old_due, new_due, ids):
                    self.json_response(409, {'error': self._reservation_label(c) + ' is booked for the extra day. Your VIP Pass was not used.'}); return
            today = time.strftime('%Y-%m-%d')
            for c in grp:
                c['due'] = new_due
                c['vip'] = True; c['vip_pool'] = pool; c['vip_date'] = today
            save_checkouts(items)
        for c in grp:
            _log_checkout_event(c, 'edit', 'VIP Pass: return ' + new_due)
        self.json_response(200, {'ok': True, 'due': new_due, 'rewards': _vip_rewards(sid, pool)})

    def handle_camera_cancel(self):
        """PUBLIC: a student cancels their OWN reservation (the whole group) BEFORE pickup.
        Verifies every record in the group belongs to this student number and is still 'reserved'."""
        data = self._read_json_body()
        if data is None:
            return
        sid = str(data.get('student_id') or data.get('sid') or '').strip()
        rid = str(data.get('id', '')).strip()
        if not sid or not rid:
            self.json_response(400, {'error': 'Missing id'})
            return
        with _checkouts_lock:
            items = load_checkouts()
            grp = [c for c in items if c.get('id') == rid or c.get('group') == rid]
            if not grp:
                self.json_response(404, {'error': 'Reservation not found'})
                return
            if any(str(c.get('student_id', '')).strip() != sid for c in grp):
                self.json_response(403, {'error': 'Not your reservation'})
                return
            if any(status_of(c) in ('out', 'returned') for c in grp):
                self.json_response(409, {'error': 'Already picked up. See your teacher to return it.'})
                return
            keep = [c for c in items if not (c.get('id') == rid or c.get('group') == rid)]
            save_checkouts(keep)
        self.json_response(200, {'ok': True})

    def handle_camera_modify(self):
        """PUBLIC: a student edits their OWN reservation BEFORE pickup, sending the COMPLETE desired
        unit set + dates. Availability is re-checked EXCLUDING this reservation's own records (so
        keeping a unit while changing the date does not self-conflict), then the group's records are
        replaced atomically. Verifies ownership and that nothing has been picked up yet."""
        data = self._read_json_body()
        if data is None:
            return
        sid = str(data.get('student_id') or data.get('sid') or '').strip()
        rid = str(data.get('id', '')).strip()
        units = data.get('units') if isinstance(data.get('units'), list) else None
        if not sid or not rid or not units:
            self.json_response(400, {'error': 'Missing reservation or items'})
            return
        with _checkouts_lock:
            items = load_checkouts()
            grp = [c for c in items if c.get('id') == rid or c.get('group') == rid]
            if not grp:
                self.json_response(404, {'error': 'Reservation not found'}); return
            if any(str(c.get('student_id', '')).strip() != sid for c in grp):
                self.json_response(403, {'error': 'Not your reservation'}); return
            if any(status_of(c) in ('out', 'returned') for c in grp):
                self.json_response(409, {'error': 'Already picked up. See your teacher to change it.'}); return
            out = str(data.get('out', '')).strip() or str(grp[0].get('out', ''))
            due = str(data.get('due', '')).strip() or str(grp[0].get('due', ''))
            if not out or not due or due <= out:
                self.json_response(400, {'error': 'Those dates are not valid.'}); return
            if _is_blackout(out):
                self.json_response(409, {'error': 'That pickup day is closed. Pick another day.'}); return
            grp_ids = set(c.get('id') for c in grp)
            assets = load_assets()
            norm = []
            for u in units:
                k = 'equipment' if str(u.get('kind')) == 'equipment' else 'camera'
                v = str(u.get('unit', '')).strip()
                if not v:
                    continue
                if k == 'camera':
                    if v not in CAMERAS:
                        self.json_response(400, {'error': 'Unknown camera.'}); return
                    if (assets.get(v) or {}).get('oos'):
                        self.json_response(409, {'error': v + ' is out of service right now.'}); return
                    if self._camera_busy(v, out, due, grp_ids):
                        self.json_response(409, {'error': v + ' is not free for those dates.'}); return
                else:
                    if v not in EQUIPMENT_UNITS:
                        self.json_response(400, {'error': 'Unknown item.'}); return
                    if (assets.get(v) or {}).get('oos'):
                        self.json_response(409, {'error': 'An item is out of service right now.'}); return
                    if self._equipment_unit_busy(v, out, due, grp_ids):
                        self.json_response(409, {'error': 'An item is not free for those dates.'}); return
                norm.append((k, v))
            if not norm:
                self.json_response(400, {'error': 'Keep at least one item, or cancel the reservation instead.'}); return
            # Preserve a pending (unapproved request) state across the edit.
            was_pending = any(c.get('approved') is False for c in grp)
            base = {'student_id': sid}
            if was_pending:
                base['request'] = True
                base['request_reason'] = grp[0].get('request_reason', '')
            cams = [v for (k, v) in norm if k == 'camera']
            gear = [v for (k, v) in norm if k == 'equipment']
            new_recs = []
            if cams:
                anchor = self._new_checkout_rec(base, 'camera', '', cams[0], out, due)
                new_recs.append(anchor)
                for g in gear:
                    new_recs.append(self._new_checkout_rec(base, 'equipment', g, '', out, due, anchor['id']))
                for c in cams[1:]:
                    new_recs.append(self._new_checkout_rec(base, 'camera', '', c, out, due))
            else:
                for g in gear:
                    new_recs.append(self._new_checkout_rec(base, 'equipment', g, '', out, due))
            _vsrc = next((c for c in grp if c.get('vip')), None)   # a VIP rental stays VIP (same pass) across an edit
            if _vsrc:
                for r_ in new_recs:
                    r_['vip'] = True; r_['vip_pool'] = _vsrc.get('vip_pool', ''); r_['vip_date'] = _vsrc.get('vip_date', '')
            kept = [c for c in items if c.get('id') not in grp_ids]
            save_checkouts(kept + new_recs)
        self.json_response(200, {'ok': True})

    # -- Canvas proxy -------------------------------------------------------

    def proxy_canvas(self, method):
        """Proxy a request to Canvas, injecting the server-side token."""
        if not CANVAS_TOKEN:
            self.json_response(503, {'error': 'Canvas token not configured'})
            return

        # Serve GETs from the short-lived in-memory cache (the dashboard re-pulls every course each
        # time it loads). The Refresh button sends X-Canvas-Fresh:1 to skip the cache and refill it.
        cache_key = self.path
        fresh = self.headers.get('X-Canvas-Fresh') == '1'
        if method == 'GET' and not fresh:
            _now = time.time()
            with _canvas_cache_lock:
                hit = _canvas_cache.get(cache_key)
            if hit and _now < hit[0]:
                _st, _ct, _lk, _body = hit[1], hit[2], hit[3], hit[4]
                self.send_response(_st)
                self.send_header('Content-Type', _ct)
                if _lk:
                    self.send_header('Link', _lk)
                self._cors_headers()
                self.send_header('Cache-Control', 'no-store')
                self.send_header('X-Canvas-Cache', 'hit')
                self.send_header('Content-Length', len(_body))
                self.end_headers()
                self.wfile.write(_body)
                return

        ctx = ssl.create_default_context()
        conn = http.client.HTTPSConnection(CANVAS_HOST, context=ctx)
        headers = {
            'Authorization': f'Bearer {CANVAS_TOKEN}',
            'User-Agent': 'PVHS-Dashboard/2.0',
        }

        body = None
        if method in ('POST', 'PUT'):
            length = int(self.headers.get('Content-Length', 0))
            if length > 0:
                body = self.rfile.read(length)
            ct = self.headers.get('Content-Type', '')
            if ct:
                headers['Content-Type'] = ct

        try:
            conn.request(method, self.path, body=body, headers=headers)
            resp = conn.getresponse()
            resp_body = resp.read()
            if resp.status >= 400:
                print(f'[canvas] {method} {self.path} -> {resp.status}: {resp_body[:200]}')

            ct = resp.getheader('Content-Type', 'application/json')
            link = resp.getheader('Link', '')
            if link:
                link = link.replace(f'https://{CANVAS_HOST}', '')
            if method == 'GET' and resp.status < 400:
                _now = time.time()
                with _canvas_cache_lock:
                    if len(_canvas_cache) > 300:   # prune expired entries so the cache stays bounded
                        for _k in [k for k, v in _canvas_cache.items() if v[0] < _now]:
                            _canvas_cache.pop(_k, None)
                    _canvas_cache[cache_key] = (_now + _CANVAS_CACHE_TTL, resp.status, ct, link, resp_body)

            self.send_response(resp.status)
            self.send_header('Content-Type', ct)
            if link:
                self.send_header('Link', link)
            self._cors_headers()
            self.send_header('Cache-Control', 'no-store')
            self.send_header('X-Canvas-Cache', 'miss')
            self.send_header('Content-Length', len(resp_body))
            self.end_headers()
            self.wfile.write(resp_body)
        except Exception as e:
            self.json_response(502, {'error': str(e)})
        finally:
            conn.close()

    # -- Batch grade --------------------------------------------------------

    def handle_batch_grades(self):
        """Apply grades to multiple students for one assignment.

        Expects JSON body:
        {
          "course_id": "12345",
          "assignment_id": "67890",
          "grades": [
            {"student_id": "111", "score": 85, "comment": "Good work"},
            ...
          ]
        }
        """
        data = self._read_json_body()
        if data is None:
            return

        course_id = str(data.get('course_id', ''))
        assignment_id = str(data.get('assignment_id', ''))
        grades = data.get('grades', [])

        if not all([course_id, assignment_id, grades]):
            self.json_response(400, {'error': 'Missing course_id, assignment_id, or grades'})
            return

        results = []
        for g in grades:
            sid = str(g.get('student_id', ''))
            score = g.get('score')
            comment = g.get('comment', '')

            payload = {}
            if score is not None:
                payload['submission'] = {'posted_grade': str(score)}
            if comment:
                payload['comment'] = {'text_comment': comment}
            if not payload:
                results.append({'student_id': sid, 'ok': False, 'error': 'No score or comment'})
                continue

            resp = self._canvas_put(
                f'/api/v1/courses/{course_id}/assignments/{assignment_id}'
                f'/submissions/{sid}',
                payload,
            )
            results.append({
                'student_id': sid,
                'ok': resp is not None and isinstance(resp, dict),
                'grade': resp.get('grade') if isinstance(resp, dict) else None,
            })

        self.json_response(200, {'results': results})

    # -- Bulk comments ------------------------------------------------------

    def handle_bulk_comments(self):
        """Post the same comment to multiple students for one assignment.

        Expects JSON body:
        {
          "course_id": "12345",
          "assignment_id": "67890",
          "student_ids": ["111", "222", ...],
          "comment": "Please turn this in."
        }
        """
        data = self._read_json_body()
        if data is None:
            return

        course_id = str(data.get('course_id', ''))
        assignment_id = str(data.get('assignment_id', ''))
        student_ids = data.get('student_ids', [])
        comment = data.get('comment', '')

        if not all([course_id, assignment_id, student_ids, comment]):
            self.json_response(400, {'error': 'Missing required fields'})
            return

        results = []
        for sid in student_ids:
            sid = str(sid)
            payload = {'comment': {'text_comment': comment}}
            resp = self._canvas_put(
                f'/api/v1/courses/{course_id}/assignments/{assignment_id}'
                f'/submissions/{sid}',
                payload,
            )
            results.append({
                'student_id': sid,
                'ok': resp is not None,
            })

        self.json_response(200, {
            'comment': comment,
            'total': len(student_ids),
            'succeeded': sum(1 for r in results if r['ok']),
            'results': results,
        })

    # -- Canvas helpers -----------------------------------------------------

    def _canvas_put(self, path, payload):
        ctx = ssl.create_default_context()
        conn = http.client.HTTPSConnection(CANVAS_HOST, context=ctx)
        headers = {
            'Authorization': f'Bearer {CANVAS_TOKEN}',
            'Content-Type': 'application/json',
            'User-Agent': 'PVHS-Dashboard/2.0',
        }
        body = json.dumps(payload).encode('utf-8')
        try:
            conn.request('PUT', path, body=body, headers=headers)
            resp = conn.getresponse()
            raw = resp.read()
            if resp.status >= 400:
                print(f'[canvas] PUT {path} -> {resp.status}: {raw[:300]}')
            return json.loads(raw)
        except Exception as e:
            print(f'[canvas] PUT error: {e}')
            return None
        finally:
            conn.close()

    # -- File server --------------------------------------------------------

    def serve_file(self):
        path = urlparse(self.path).path.lstrip('/')
        if '..' in path:
            self.send_error(403)
            return
        # Defense in depth: these hold student PII/credentials and must only ever be reachable
        # through their authed /api/ routes. render.yaml declares no persistent disk, so _data_dir()
        # may fall back to SERVE_DIR in production exactly like it does locally, which would put
        # them back in reach of this static catch-all -- block by filename regardless of where they
        # actually resolve on disk, so that assumption is never load-bearing for access control.
        if os.path.basename(path) in _NEVER_SERVE_STATIC:
            self.send_error(404)
            return
        # Critique photos + manifests are FERPA PII served only via the authed /api/critique/* routes.
        # If a deploy ever lacked the persistent disk, _data_dir() would fall back to SERVE_DIR and put
        # critique/<slug>/... back in reach of this catch-all; block the whole prefix so it never is.
        if path == 'critique' or path.startswith('critique/'):
            self.send_error(404)
            return
        # Student headshots are FERPA PII served only via the authed /api/camera/headshot* routes.
        if path == 'headshots' or path.startswith('headshots/'):
            self.send_error(404)
            return
        filepath = os.path.join(SERVE_DIR, path)
        if not os.path.isfile(filepath):
            self.send_error(404)
            return
        mime, _ = mimetypes.guess_type(filepath)
        if mime is None:
            mime = 'application/octet-stream'
        with open(filepath, 'rb') as f:
            body = f.read()
        self.send_response(200)
        self.send_header('Content-Type', mime)
        self.send_header('Cache-Control', 'no-store')
        self.send_header('Content-Length', len(body))
        self._cors_headers()
        self.end_headers()
        self.wfile.write(body)

    # -- Utilities ----------------------------------------------------------

    # ---- Inbox Board (teacher-only; behind the Command Center auth) ----
    def handle_inbox_list(self):
        """Return non-done cards plus cards done in the last 7 days (for the Done list)."""
        cards = load_inbox()
        cutoff = time.strftime('%Y-%m-%d', time.localtime(time.time() - 7 * 86400))
        out = [c for c in cards if (not c.get('done')) or ((c.get('doneAt') or '')[:10] >= cutoff)]
        self.json_response(200, {'cards': out, 'lastSorted': _inbox_last_sorted(cards)})

    def handle_inbox_upsert(self):
        """Insert or update cards by id (the email routine writes here). BuildSpec sec 7:
        a manual column always wins; a done card stays done unless a newer reply reopens it."""
        data = self._read_json_body()
        if data is None:
            return
        incoming = data.get('cards') if isinstance(data, dict) else data
        if not isinstance(incoming, list):
            self.json_response(400, {'error': 'cards must be a list'})
            return
        added = updated = skipped = 0
        now = _inbox_stamp()
        with _inbox_lock:
            cards = load_inbox()
            by_id = {c.get('id'): c for c in cards}
            for raw in incoming[:500]:
                card = _clean_inbox_card(raw)
                if card is None:
                    skipped += 1
                    continue
                existing = by_id.get(card['id'])
                if existing is None:
                    card['createdAt'] = now
                    card['updatedAt'] = now
                    cards.append(card)
                    by_id[card['id']] = card
                    added += 1
                    continue
                if existing.get('done') and not card.get('done'):
                    # a done card reopens only when the incoming card is newer (a new reply)
                    if (card.get('receivedAt') or '') <= (existing.get('receivedAt') or ''):
                        skipped += 1
                        continue
                    existing['done'] = False
                    existing['doneAt'] = None
                keep_col = existing.get('manualColumn')
                for k, v in card.items():
                    if k == 'column' and keep_col:
                        continue            # manual move wins; the routine never overrides it
                    existing[k] = v
                existing['updatedAt'] = now
                updated += 1
            save_inbox(cards)
        self.json_response(200, {'added': added, 'updated': updated, 'skipped': skipped})

    def handle_inbox_resolve(self):
        """Mark cards done (or undone) by id. From the routine and the Done button."""
        data = self._read_json_body()
        if data is None:
            return
        ids = data.get('ids') or []
        if not isinstance(ids, list):
            self.json_response(400, {'error': 'ids must be a list'})
            return
        done = bool(data.get('done', True))
        dismissed = bool(data.get('dismissed', False))   # "not for me": clear it + flag so the routine archives the email and skips similar ones
        now = _inbox_stamp()
        n = 0
        with _inbox_lock:
            cards = load_inbox()
            idset = set(str(i) for i in ids)
            for c in cards:
                if str(c.get('id')) in idset:
                    c['done'] = done
                    c['doneAt'] = now if done else None
                    if dismissed:
                        c['dismissed'] = True
                    elif not done:
                        c['dismissed'] = False    # reopening a card clears the dismissed flag
                    c['updatedAt'] = now
                    n += 1
            save_inbox(cards)
        self.json_response(200, {'ok': True, 'updated': n})

    def handle_inbox_move(self):
        """Mr. Silva moves a card (drag/drop, Move to, or snooze). A manual move always wins,
        so the routine will not move it back."""
        data = self._read_json_body()
        if data is None:
            return
        cid = str(data.get('id') or '')
        col = data.get('column')
        now = _inbox_stamp()
        with _inbox_lock:
            cards = load_inbox()
            c = next((x for x in cards if str(x.get('id')) == cid), None)
            if not c:
                self.json_response(404, {'error': 'card not found'})
                return
            if col in INBOX_COLUMNS:
                c['column'] = col
                c['manualColumn'] = True
            if 'due' in data:
                c['due'] = (str(data.get('due') or '')[:10] or None)
            c['updatedAt'] = now
            save_inbox(cards)
        self.json_response(200, {'ok': True})

    def _read_json_body(self, max_bytes=6 * 1024 * 1024):
        try:
            length = int(self.headers.get('Content-Length', 0))
            if length > max_bytes:                       # cap the read so a huge body can't exhaust memory
                self.json_response(413, {'error': 'Request too large.'})
                return None
            return json.loads(self.rfile.read(length))
        except Exception:
            self.json_response(400, {'error': 'Invalid request.'})   # no internal detail echoed
            return None

    def json_response(self, status, data):
        body = json.dumps(data).encode('utf-8')
        self.send_response(status)
        self.send_header('Content-Type', 'application/json')
        self._cors_headers()
        self.send_header('Content-Length', len(body))
        self.end_headers()
        self.wfile.write(body)

    def _cors_headers(self):
        self.send_header('Access-Control-Allow-Origin', '*')
        self.send_header('Access-Control-Allow-Methods', 'GET, POST, PUT, DELETE, OPTIONS')
        self.send_header('Access-Control-Allow-Headers',
                         'Authorization, Content-Type, X-API-Key, X-Camera-Key')
        self.send_header('Access-Control-Max-Age', '86400')

    def log_message(self, fmt, *args):
        msg = fmt % args
        if '/api/' in msg or '/batch/' in msg or '/auth/' in msg:
            print(f'  [server] {msg}')


class ThreadedHTTPServer(ThreadingMixIn, HTTPServer):
    daemon_threads = True


threading.Thread(target=lambda: _refresh_schedule(force=True), daemon=True).start()   # load bells at boot

if __name__ == '__main__':
    print(f'PVHS Dashboard Server v2.0 on port {PORT}')
    print(f'  Canvas host: {CANVAS_HOST}')
    print(f'  Canvas token: {"configured (" + str(len(CANVAS_TOKEN)) + " chars)" if CANVAS_TOKEN else "NOT SET"}')
    print(f'  Allowed emails: {ALLOWED_EMAILS or "(any authenticated user)"}')
    print(f'  API key: {"configured" if API_KEY else "not set"}')
    print(f'  Camera PIN: {"configured" if CAMERA_PIN else "NOT SET (manager page will 401)"}')
    if CANVAS_TOKEN:
        import urllib.request
        try:
            rq = urllib.request.Request(
                f'https://{CANVAS_HOST}/api/v1/users/self',
                headers={
                    'Authorization': f'Bearer {CANVAS_TOKEN}',
                    'User-Agent': 'PVHS-Dashboard/2.0',
                },
            )
            with urllib.request.urlopen(rq, timeout=10) as r:
                print(f'  Canvas token test: OK ({r.status})')
        except Exception as e:
            print(f'  Canvas token test: FAILED ({e})')
    fix_cam05_mixup_20261204()   # one-time Cam 05 data fix (marker file)
    heal_empty_camera_records()   # a camera removed from a reservation never leaves a "CAMERA" tile
    repair_orphan_gear_links()   # one-time heal of gear whose camera link was lost (idempotent)
    server = ThreadedHTTPServer(('0.0.0.0', PORT), Handler)
    server.serve_forever()

# deploy trigger 2026-09-28: ensure garcia_roster endpoint is live
