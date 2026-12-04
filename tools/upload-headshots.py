#!/usr/bin/env python3
"""Sync student headshots to the Attendance Manager roll-taker.

Reads a folder of headshot masters organized per class (one subfolder per period, e.g.
"P01 - Photo 1A", plus an optional loose "silva.jpg" for Mr. Silva's own tile), crops each
to a circle-ready square, resizes to a small thumbnail, and uploads them to the authed backend
as one ZIP. Existing ids are replaced; others are left alone, so dropping a few new photos and
re-running just adds those.

These are student photos (FERPA PII): they go ONLY to the authed backend disk, never to any
repo. Nothing is written back to the source folder.

Usage:
    python3 tools/upload-headshots.py "<headshots dir>" [--dry-run]

    <headshots dir>  the folder holding the "P01 - ..." subfolders (and optional silva.jpg).
    --dry-run        process + report counts, but do not upload.

Auth: reads API_KEY from the environment, or from a .env file beside this repo (gitignored).
Backend: $HEADSHOT_BACKEND, else https://command.creativesilva.com.
Needs Pillow (pip install Pillow).
"""
import os, sys, io, re, zipfile, json, urllib.request, urllib.error
from PIL import Image, ImageOps, ImageFilter

BACKEND = os.environ.get('HEADSHOT_BACKEND', 'https://command.creativesilva.com').rstrip('/')
CROP_FRAC   = 0.10    # fallback top-anchored square crop, used only when no face is detected
FACE_MARGIN = 0.40    # expand the detected face box this much on each side (smaller = tighter on the face)
FACE_UPBIAS = 0.12    # shift the crop up by this fraction of the face height, so the hairline stays in
OUT_PX      = 320     # output side; the tile shows it in a 50px circle, the tap-to-enlarge view fills the popup
JPEG_Q      = 90
_SID_RE     = re.compile(r'^(?:[0-9]{3,12}|silva)$')
_REPO       = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_MODEL      = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'yunet.onnx')  # YuNet face detector


def load_key():
    k = os.environ.get('API_KEY', '').strip()
    if k:
        return k
    envp = os.path.join(_REPO, '.env')
    if os.path.isfile(envp):
        for line in open(envp):
            line = line.strip()
            if line.startswith('API_KEY='):
                return line.split('=', 1)[1].strip().strip('"').strip("'")
    return ''


_det = None
def _face_detector():
    """Build the YuNet face detector once; return None (and fall back) if cv2 or the model is missing."""
    global _det
    if _det is not None:
        return _det if _det is not False else None
    try:
        import cv2
        if not os.path.isfile(_MODEL):
            _det = False; return None
        _det = cv2.FaceDetectorYN_create(_MODEL, '', (320, 320), 0.6, 0.3, 5000)
        return _det
    except Exception:
        _det = False; return None


def _fallback_crop(im):
    """Top-anchored square crop, used only when no face is detected (face is up top in a headshot)."""
    w, h = im.size
    s = min(w, h)
    if h > w:
        top = int((h - s) * CROP_FRAC); return im.crop((0, top, s, top + s))
    if w > h:
        left = int((w - s) / 2); return im.crop((left, 0, left + s, s))
    return im.crop((0, 0, s, s))


def face_crop(im):
    """Tight square centered on the largest detected face, sharpened and resized to OUT_PX. Falls back
    to a top-anchored crop when no face / no detector is available."""
    im = ImageOps.exif_transpose(im).convert('RGB')
    im.thumbnail((1200, 1200), Image.LANCZOS)   # full-size camera files (e.g. 4000x6000) confuse the detector; work at a sane size
    W, H = im.size
    sq = None
    det = _face_detector()
    if det is not None:
        try:
            import cv2, numpy as np
            bgr = cv2.cvtColor(np.array(im), cv2.COLOR_RGB2BGR)
            det.setInputSize((W, H))
            _, faces = det.detect(bgr)
            if faces is not None and len(faces):
                x, y, w, h = max(faces, key=lambda r: r[2] * r[3])[:4]
                cx = x + w / 2.0
                cy = y + h / 2.0 - FACE_UPBIAS * h
                s = min(max(w, h) * (1 + 2 * FACE_MARGIN), min(W, H))
                l = max(0, min(cx - s / 2.0, W - s))
                t = max(0, min(cy - s / 2.0, H - s))
                sq = im.crop((int(l), int(t), int(l + s), int(t + s)))
        except Exception:
            sq = None
    if sq is None:
        sq = _fallback_crop(im)
    sq = sq.resize((OUT_PX, OUT_PX), Image.LANCZOS)
    return sq.filter(ImageFilter.UnsharpMask(radius=1.2, percent=60, threshold=2))


def collect(src):
    """Yield (sid, filepath) from a loose silva.jpg at the root and every <sid>.jpg in a
    "P.. - .." subfolder. The last file wins if an id appears twice."""
    found = {}
    silva = os.path.join(src, 'silva.jpg')
    if os.path.isfile(silva):
        found['silva'] = silva
    for name in sorted(os.listdir(src)):
        sub = os.path.join(src, name)
        if not os.path.isdir(sub) or name.startswith('_'):
            continue
        for f in sorted(os.listdir(sub)):
            if not f.lower().endswith(('.jpg', '.jpeg', '.png')):
                continue
            sid = os.path.splitext(f)[0]
            if _SID_RE.match(sid):
                found[sid] = os.path.join(sub, f)
            else:
                print('  skip (bad id): %s/%s' % (name, f))
    return found


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    dry = '--dry-run' in sys.argv
    if not args:
        print(__doc__)
        sys.exit(2)
    src = args[0]
    if not os.path.isdir(src):
        print('Not a directory: %s' % src); sys.exit(2)

    items = collect(src)
    if not items:
        print('No headshots found under %s' % src); sys.exit(1)

    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_STORED) as z:
        for sid, path in sorted(items.items()):
            jb = io.BytesIO()
            face_crop(Image.open(path)).save(jb, 'JPEG', quality=JPEG_Q, optimize=True)
            z.writestr(sid + '.jpg', jb.getvalue())
    data = buf.getvalue()
    print('Prepared %d headshots (%s), %.0f KB zip.' % (
        len(items), ', '.join(sorted(items)[:6]) + ('...' if len(items) > 6 else ''), len(data) / 1024))

    if dry:
        print('--dry-run: not uploading.'); return

    key = load_key()
    if not key:
        print('No API_KEY (env or .env). Cannot upload.'); sys.exit(1)
    req = urllib.request.Request(BACKEND + '/api/camera/headshot_upload', data=data,
                                 headers={'X-API-Key': key, 'Content-Type': 'application/zip'},
                                 method='POST')
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            res = json.loads(r.read())
        print('Uploaded to %s:' % BACKEND)
        print('  written: %d, total on server: %d' % (res.get('written', 0), res.get('total', 0)))
        if res.get('skipped'):
            print('  skipped: %s' % res['skipped'])
    except urllib.error.HTTPError as e:
        print('Upload failed: HTTP %s %s' % (e.code, e.read().decode('utf-8', 'replace')[:300])); sys.exit(1)


if __name__ == '__main__':
    main()
