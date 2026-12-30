#!/usr/bin/env bash
# lean/verify_all.sh: runs all 4 Lean 4.37.0 verification gates:
#   1. SHA-256 integrity check against SHA256SUMS.txt
#   2. Zero-warning build (`lake build --wfail`)
#   3. Fresh independent kernel replay (`lake env leanchecker --fresh -v Audit`)
#   4. Strict axiom and banned-token check (only [propext, Classical.choice, Quot.sound])
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"

LAKE_BIN="${LAKE:-lake}"
command -v "$LAKE_BIN" >/dev/null 2>&1 || { echo "lake not found on PATH (set LAKE=...)." >&2; exit 1; }

OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

echo "=== [Gate 1/4] SHA-256 checksum verification"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
elif command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS.txt
else
  echo "Neither sha256sum nor shasum found." >&2
  exit 1
fi

echo "=== [Gate 2/4] Zero-warning Lean 4.37.0 build (lake build --wfail)"
"$LAKE_BIN" build --wfail 2>&1 | tee "$OUT/build.log"

echo "=== [Gate 3/4] Independent fresh kernel replay (lake env leanchecker --fresh -v Audit)"
"$LAKE_BIN" env leanchecker --fresh -v Audit 2>&1 | tee "$OUT/checker.log"

echo "=== [Gate 4/4] Strict axiom and banned-token audit"
python3 -B - "$DIR" "$OUT/build.log" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
build_log = pathlib.Path(sys.argv[2]).read_text()

lean_files = ["RealizabilityUniformAndFPS.lean", "HammingBallAndCayley.lean", "Audit.lean"]
banned = re.compile(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b", re.M)

for fname in lean_files:
    text = (root / fname).read_text()
    first = text.splitlines()[0].strip()
    assert first == "module", f"{fname}: line 1 must be 'module', got {first!r}"
    # Strip block comments /- ... -/ and line comments -- ... before banned-token check
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stripped = re.sub(r"--.*", "", stripped)
    m = banned.search(stripped)
    assert m is None, f"{fname}: banned token found: {m.group(0)!r}"

# Parse all `#print axioms` outputs from Audit (either from build log or via lake env lean)
lines = []
cur = ""
for ln in build_log.splitlines():
    if "depends on axioms:" in ln:
        if cur:
            lines.append(cur)
        cur = ln
        if "]" in ln:
            lines.append(cur)
            cur = ""
    elif cur:
        cur += " " + ln.strip()
        if "]" in ln:
            lines.append(cur)
            cur = ""
if cur:
    lines.append(cur)

if len(lines) == 0:
    # Audit was cached; re-run Audit check directly
    import subprocess, os
    proc = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "Audit.lean"],
        cwd=root, capture_output=True, text=True, check=True
    )
    cur = ""
    for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
        if "depends on axioms:" in ln:
            if cur:
                lines.append(cur)
            cur = ln
            if "]" in ln:
                lines.append(cur)
                cur = ""
        elif cur:
            cur += " " + ln.strip()
            if "]" in ln:
                lines.append(cur)
                cur = ""
    if cur:
        lines.append(cur)

allowed = {"propext", "Classical.choice", "Quot.sound"}
for ln in lines:
    m = re.search(r"depends on axioms:\s*\[(.*?)\]", ln)
    assert m, f"Could not parse axiom line: {ln}"
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    assert axs.issubset(allowed), f"Disallowed axiom in {ln}: {axs - allowed}"

assert len(lines) == 61, f"Expected 61 audited theorem axiom lines, got {len(lines)}"
print(f"  PASS: 61/61 public theorems audited; axioms subset of {sorted(allowed)}; 0 banned tokens.")
PY

echo "ALL 4 LEAN VERIFICATION GATES PASSED."
