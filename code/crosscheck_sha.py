#!/usr/bin/env python3
"""Independent crosscheck of the 28 certificate files against the SHA-256 manifest
and the Lean table StripTable.lean.

Uses Python hashlib only (independent of the C99 SHA-256 inside the verifier).
For every results/a100_cert_*.json it recomputes:
  * the file SHA-256 (raw bytes), compared with results/sha256_a100_certs.json
    and with the Lean row whose fileSha it equals;
  * the content SHA-256 (canonical JSON without content_sha256, verifier_ok, verifier_msg), compared
    with the embedded content_sha256 and with that Lean row's contentSha;
  * the rect and cell counts, compared with that Lean row.
Prints one deterministic line per certificate and exits 0 only on ALL MATCH.
Run from the paper directory: python3 code/crosscheck_sha.py
"""
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
RES = os.path.join(PAPER, "results")
LEAN = os.path.join(PAPER, "lean", "Polya3DOblate", "StripTable.lean")

ROW = re.compile(
    r'name := "(?P<name>[^"]+)".*?contentSha := "(?P<content>[0-9a-f]{64})",\s*'
    r'fileSha := "(?P<file>[0-9a-f]{64})",\s*rects := (?P<rects>\d+), cells := (?P<cells>\d+)',
    re.S,
)


def content_sha(cert):
    # body = certificate minus its own hash and the verifier verdict fields
    c = {k: v for k, v in cert.items() if k not in ("content_sha256", "verifier_ok", "verifier_msg")}
    return hashlib.sha256(json.dumps(c, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def count(v):
    return len(v) if isinstance(v, list) else int(v)


def natkey(s):
    return [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", s)]


def main():
    manifest = json.load(open(os.path.join(RES, "sha256_a100_certs.json")))["sha256"]
    lean_rows = {m.group("file"): m.groupdict() for m in ROW.finditer(open(LEAN).read())}
    files = sorted((f for f in os.listdir(RES) if re.fullmatch(r"a100_cert_.*\.json", f)), key=natkey)
    fail = 0
    print(f"certificate files: {len(files)}; manifest entries: {len(manifest)}; Lean rows: {len(lean_rows)}")
    if not (len(files) == len(manifest) == len(lean_rows) == 28):
        print("COUNT MISMATCH (expected 28 each)")
        fail = 1
    for f in files:
        raw = open(os.path.join(RES, f), "rb").read()
        fsha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw)
        csha = content_sha(cert)
        row = lean_rows.get(fsha)
        checks = [
            ("manifest", manifest.get(f) == fsha),
            ("lean_fileSha", row is not None),
            ("embedded_contentSha", cert.get("content_sha256") == csha),
            ("lean_contentSha", row is not None and row["content"] == csha),
            ("lean_rects", row is not None and int(row["rects"]) == count(cert["rects"])),
            ("lean_cells", row is not None and int(row["cells"]) == count(cert["cells"])),
        ]
        bad = [n for n, ok in checks if not ok]
        name = row["name"] if row else "?"
        status = "MATCH" if not bad else "FAIL " + ",".join(bad)
        print(f"{f} lean={name} file_sha={fsha} content_sha={csha} {status}")
        if bad:
            fail = 1
    print("ALL MATCH" if not fail else "CROSSCHECK FAILED")
    return fail


if __name__ == "__main__":
    sys.exit(main())
