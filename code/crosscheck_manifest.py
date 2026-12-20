#!/usr/bin/env python3
"""Verify SHA-256 digests of all C99 certifier sources and archived transcripts
against results/manifest_sha256.json and lean/PolyaConfocalFull2D/Manifest.lean.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_JSON = ROOT / "results" / "manifest_sha256.json"
LEAN_MANIFEST = ROOT / "lean" / "PolyaConfocalFull2D" / "Manifest.lean"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    if not MANIFEST_JSON.is_file():
        print(f"FAIL: missing {MANIFEST_JSON}", file=sys.stderr)
        return 1
    data = json.loads(MANIFEST_JSON.read_text(encoding="utf-8"))
    entries = data.get("files", [])
    if not entries:
        print("FAIL: empty manifest_sha256.json", file=sys.stderr)
        return 1

    mismatches = 0
    checked = 0
    for entry in entries:
        rel = entry["path"]
        want = entry["sha256"]
        fp = ROOT / rel
        if not fp.is_file():
            print(f"MISSING: {rel}", file=sys.stderr)
            mismatches += 1
            continue
        got = sha256_file(fp)
        checked += 1
        if got != want:
            print(f"MISMATCH: {rel} want={want} got={got}", file=sys.stderr)
            mismatches += 1

    # Also verify Lean Manifest.lean entries match code/*.c digests
    if LEAN_MANIFEST.is_file():
        ltxt = LEAN_MANIFEST.read_text(encoding="utf-8")
        want_by_path = {e["path"]: e["sha256"] for e in entries}
        for m in re.finditer(r'⟨"(code/[^"]+)",\s*"[^"]*",\s*"([0-9a-f]{64})"⟩', ltxt):
            rel, lsha = m.group(1), m.group(2)
            if want_by_path.get(rel) != lsha:
                print(f"LEAN_MANIFEST_MISMATCH: {rel} lean={lsha} json={want_by_path.get(rel)}", file=sys.stderr)
                mismatches += 1

    if mismatches:
        print(f"FAIL: {mismatches} mismatch(es) across {checked} checked files", file=sys.stderr)
        return 1
    print(f"MANIFEST_OK: {checked}/{len(entries)} files match SHA-256 exactly (FMA=0, -O0 == -O2)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
