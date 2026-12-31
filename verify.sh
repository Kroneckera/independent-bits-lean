#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if [ ! -d ".lake/packages/mathlib" ]; then
  lake exe cache get
fi

lake build

echo "Checking src/ for disallowed keywords and attributes..."
python3 -I - <<'PY'
import pathlib, re, sys

def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if text[i:i+2] == "/-":
                depth += 1
                i += 2
            elif text[i:i+2] == "-/":
                depth -= 1
                i += 2
            elif text[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue
        if text[i:i+2] == "/-":
            depth = 1
            i += 2
        elif text[i:i+2] == "--":
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

patterns = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("set_option", re.compile(r"\bset_option\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
]

hits = []
for p in sorted(pathlib.Path("src").rglob("*.lean")):
    code = strip_lean_comments(p.read_text(encoding="utf-8"))
    for lineno, line in enumerate(code.splitlines(), 1):
        # Ignore string literals containing prose mentions
        line_no_str = re.sub(r'"(?:[^"\\]|\\.)*"', '""', line)
        for label, rx in patterns:
            if rx.search(line_no_str):
                hits.append(f"{p}:{lineno}: [{label}] {line.strip()[:80]}")

if hits:
    print("ERROR: disallowed keyword found in src/:", file=sys.stderr)
    for h in hits[:40]:
        print(" ", h, file=sys.stderr)
    sys.exit(1)
print("OK: src/ passed comment-aware keyword scan.")
PY

check_axioms() {
  local file="$1"
  local tmp
  tmp="$(mktemp)"
  if ! lake env lean "$file" >"$tmp" 2>&1; then
    echo "ERROR: lake env lean $file failed:" >&2
    head -n 40 "$tmp" >&2
    rm -f "$tmp"
    exit 1
  fi
  local rc=0
  python3 -I - "$file" "$tmp" <<'PY' || rc=$?
import re, sys
fname, path = sys.argv[1], sys.argv[2]
text = open(path, encoding="utf-8").read()
for tok in ("error:", "warning:", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
    if tok in text:
        print(f"ERROR: unexpected {tok!r} in {fname}", file=sys.stderr)
        sys.exit(1)
pat_dep = re.compile(r"^'.+?' depends on axioms: \[([^\]]*)\]\s*$", re.M | re.S)
pat_none = re.compile(r"^'.+?' does not depend on any axioms\s*$", re.M)
matches = list(pat_dep.finditer(text))
none_matches = list(pat_none.finditer(text))
total = len(matches) + len(none_matches)
if total == 0:
    print(f"ERROR: no axiom output from {fname}", file=sys.stderr)
    sys.exit(1)
leftover = pat_none.sub("", pat_dep.sub("", text)).strip()
if leftover:
    print(f"ERROR: unexpected output from {fname}:\n{leftover[:500]}", file=sys.stderr)
    sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for m in matches:
    used = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = used - allowed
    if extra:
        bad.append(sorted(extra))
if bad:
    print(f"ERROR: non-standard axioms in {fname}: {bad[:5]}", file=sys.stderr)
    sys.exit(1)
print(f"OK: {fname} ({total} declarations, only standard axioms)")
PY
  rm -f "$tmp"
  if [ "$rc" -ne 0 ]; then
    exit "$rc"
  fi
}

check_axioms scripts/PrintAxioms.lean
check_axioms scripts/CheckBook.lean
echo "All verification checks passed."
