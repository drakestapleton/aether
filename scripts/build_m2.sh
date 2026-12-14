#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
OUT_DIR="${1:-$ROOT/build}"
mkdir -p "$OUT_DIR"

UNAME_S="$(uname -s)"
UNIT="$OUT_DIR/aether_m2_unit.om"
RAW="$OUT_DIR/aether_m2_raw.om"

: > "$RAW"
cat "$ROOT/src/aether_bigrat.om" >> "$RAW"
cat "$ROOT/src/aether_dag.om" >> "$RAW"
cat "$ROOT/src/aether_einstein_trace.om" >> "$RAW"
cat "$ROOT/src/aether_m2_driver.om" >> "$RAW"

: > "$UNIT"
if [ "$UNAME_S" = "Darwin" ]; then
  printf 'target a64macos\n' >> "$UNIT"
fi
printf 'om2\n' >> "$UNIT"
grep -E '^(const|global|text) ' "$RAW" >> "$UNIT"
grep -v -E '^(const|global|text) |^(om2|target a64macos)$' "$RAW" >> "$UNIT"

OMC_BIN="${OMC_BIN:-}"
if [ -z "$OMC_BIN" ]; then
  if [ "$UNAME_S" = "Darwin" ]; then
    OMC_BIN="$HOME/.local/bin/omc"
  else
    OMC_BIN="$HOME/omega-mv/seed/out/omc"
  fi
fi

BIN="$OUT_DIR/aether_m2"
"$OMC_BIN" < "$UNIT" > "$BIN"
chmod +x "$BIN"

if [ "$UNAME_S" = "Darwin" ]; then
  codesign -s - -f "$BIN" >/dev/null 2>&1
fi

"$BIN"
