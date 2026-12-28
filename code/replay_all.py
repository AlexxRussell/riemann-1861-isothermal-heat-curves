#!/usr/bin/env python3
"""Replay all standalone Python/SymPy/mpmath verification scripts in normal and -O modes."""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent
CHECKS_DIR = CODE_DIR / "checks"

LIB_SCRIPTS = [
    "fibres.py",
    "fourth.py",
    "heat.py",
    "one_point.py",
    "prolong.py",
    "quartic.py",
    "regular.py",
    "sextic.py",
    "supplementary.py",
    "three_points.py",
]


def fail(msg: str) -> None:
    raise SystemExit(f"REPLAY FAILURE: {msg}")


def main() -> int:
    for name in LIB_SCRIPTS:
        script = CODE_DIR / name
        for mode in ([], ["-O"]):
            proc = subprocess.run(
                [sys.executable, "-B", *mode, str(script)],
                capture_output=True,
                text=True,
                timeout=120,
            )
            if proc.returncode != 0:
                fail(f"{name} mode={mode} exited {proc.returncode}: {proc.stderr[-300:]}")
    print(f"Library scripts passed (normal and -O): {len(LIB_SCRIPTS)}/{len(LIB_SCRIPTS)}")

    manifest = json.loads((CHECKS_DIR / "manifest.json").read_text(encoding="utf-8"))
    for entry in manifest:
        script = CHECKS_DIR / entry["script"]
        digest = hashlib.sha256(script.read_bytes()).hexdigest()
        if digest != entry["sha256"]:
            fail(f"SHA-256 mismatch for {entry['script']}: {digest} != {entry['sha256']}")
        expected_cases = sorted(entry["cases"])
        for mode in ([], ["-O"]):
            got_closed = set()
            for payload in entry["payloads"]:
                proc = subprocess.run(
                    [sys.executable, "-B", *mode, str(script)],
                    input=json.dumps(payload),
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                if proc.returncode != 0:
                    fail(f"{entry['script']} mode={mode} exited {proc.returncode}: {proc.stderr[-300:]}")
                lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
                if not lines:
                    fail(f"{entry['script']} mode={mode} produced no JSON output")
                res = json.loads(lines[-1])
                got_closed.update(res.get("closed", []))
            if sorted(got_closed) != expected_cases:
                fail(f"{entry['script']} mode={mode}: closed={sorted(got_closed)} != expected={expected_cases}")
    print(f"Symbolic and interval checks passed (normal and -O): {len(manifest)}/{len(manifest)}")
    print("ALL VERIFICATION REPLAYS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
