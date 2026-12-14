#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Replaying Milestones 1 through 5 (Mac + Spark Parity) ==="
sh scripts/verify_m1.sh
sh scripts/verify_m2.sh
sh scripts/verify_m3.sh
sh scripts/verify_m4.sh
sh scripts/verify_m5.sh

echo "=== 2. Checking 8-Class Master Ledger & Lean Proof Hygiene ==="
LEDGER="evidence/AETHER_MASTER_LEDGER.tsv"
test -f "$LEDGER"
for cid in 1 2 3 4 5 6 7 8; do
  cnt="$(awk -F '\t' -v c="$cid" '!/^#/ && NR>1 && $4==c {n++} END {print n+0}' "$LEDGER")"
  test "$cnt" -gt 0 || { echo "FAIL missing class_id=$cid in $LEDGER"; exit 1; }
done
echo "PASS all_8_taxonomy_classes_populated"

# Verify zero sorry / native_decide in non-comment Lean code across proofs/*.lean
for f in proofs/*.lean; do
  if grep -v '^[[:space:]]*--' "$f" | grep -nE '\bsorry\b|\bnative_decide\b'; then
    echo "FAIL sorry or native_decide found in $f"
    exit 1
  fi
done
echo "PASS zero_sorry_zero_native_decide"

# Verify every non-OPEN_EMPIRICAL theorem & neg_ctrl in AETHER_MASTER_LEDGER.tsv exists verbatim
awk -F '\t' '!/^#/ && $1 != "MASTER_ID" && $7 != "NONE" { print $7 "\t" $8 "\t" $9 }' "$LEDGER" | while IFS="$(printf '\t')" read -r lfile thm nctrl; do
  grep -qE "^theorem ${thm}\b" "$lfile" || { echo "FAIL missing theorem $thm in $lfile"; exit 1; }
  grep -qE "^theorem ${nctrl}\b" "$lfile" || { echo "FAIL missing neg_ctrl $nctrl in $lfile"; exit 1; }
done
echo "PASS master_ledger_theorem_and_control_cross_check"

echo "=== 3. Verifying Combined Paper Lean, OMSC01 Capsule & Trailing-Byte Controls ==="
lean -DwarningAsError=true paper/AetherLightSpeedDecomposition.lean >/dev/null
omega-inspector scan --strict paper/omsci_aether_light_speed_decomposition.om >/dev/null
omega-inspector scan --strict paper/omsci_aether_light_speed_decomposition_publish.om >/dev/null
omega-inspector verify-capsule paper/aether_light_speed_decomposition.omp >/dev/null
if [ "$(uname -s)" = "Darwin" ]; then
  { printf 'target a64macos\n'; cat paper/omsci_aether_light_speed_decomposition.om; } | "$HOME/.local/bin/omc" > build/aether_m6_wit
  codesign -s - -f build/aether_m6_wit >/dev/null 2>&1
  { printf 'target a64macos\n'; cat paper/omsci_aether_light_speed_decomposition_publish.om; } | "$HOME/.local/bin/omc" > build/aether_m6_pub
  codesign -s - -f build/aether_m6_pub >/dev/null 2>&1
else
  "$HOME/omega-mv/seed/out/omc" < paper/omsci_aether_light_speed_decomposition.om > build/aether_m6_wit
  "$HOME/omega-mv/seed/out/omc" < paper/omsci_aether_light_speed_decomposition_publish.om > build/aether_m6_pub
fi
chmod +x build/aether_m6_wit build/aether_m6_pub
build/aether_m6_wit </dev/null >/dev/null
{ printf "VERI"; cat paper/aether_light_speed_decomposition.omp; } | build/aether_m6_wit >/dev/null
if { printf "VERI"; cat paper/aether_light_speed_decomposition.omp; printf "X"; } | build/aether_m6_wit >/dev/null 2>&1; then
  echo "FAIL witness accepted trailing byte"
  exit 1
fi
{ printf "TEX1"; cat paper/aether_light_speed_decomposition.omp; } | build/aether_m6_pub >/dev/null
if { printf "TEX1"; cat paper/aether_light_speed_decomposition.omp; printf "X"; } | build/aether_m6_pub >/dev/null 2>&1; then
  echo "FAIL publisher accepted trailing byte"
  exit 1
fi
echo "PASS combined_paper_and_omsc01_trailing_byte_controls"

echo "=== 4. Verifying SHA256SUMS & Receipt Linter ==="
shasum -a 256 -c docs/evidence/SHA256SUMS.txt
node "$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js" \
  README.md docs/evidence/m1_receipt.md docs/evidence/m2_receipt.md \
  docs/evidence/m3_receipt.md docs/evidence/m4_receipt.md \
  docs/evidence/m5_receipt.md docs/evidence/m6_receipt.md

echo "AETHER_VERIFY_ALL_PASS"
