"""Fetch only the official file pinned in build.py, preserving any existing copy."""
from pathlib import Path
from urllib.request import Request, urlopen
import hashlib
from build import STYLE_SHA, STYLE_URL, verify_style

def main():
    folder = Path(__file__).resolve().parent
    style = folder / "jmlr2e.sty"
    if style.is_symlink():
        raise SystemExit("Refusing to write to a symbolic link.")
    if not style.exists():
        req = Request(STYLE_URL, headers={"User-Agent": "permutation-composition-preprint"})
        with urlopen(req, timeout=45) as response:
            data = response.read(1 << 20)
        if hashlib.sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Downloaded style failed its SHA-256 check. No file written.")
        with style.open("xb") as stream:
            stream.write(data)
    verify_style(folder)
    print("Verified official jmlr2e.sty", STYLE_SHA)

if __name__ == "__main__":
    main()
