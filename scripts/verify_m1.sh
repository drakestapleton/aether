#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Pin & License Check ==="
MAC_OMC_PIN="$(sed -n 's/^omc-macos-sha256 //p' PIN)"
SPARK_OMC_PIN="$(sed -n 's/^omc-spark-sha256 //p' PIN)"
LIC_PIN="$(sed -n 's/^license-sha256 //p' PIN)"

MAC_OMC_ACT="$(shasum -a 256 "$HOME/.local/bin/omc" | awk '{print $1}')"
LIC_ACT="$(shasum -a 256 LICENSE | awk '{print $1}')"
test "$MAC_OMC_ACT" = "$MAC_OMC_PIN"
test "$LIC_ACT" = "$LIC_PIN"
echo "PASS pins_mac_and_license"

echo "=== 2. Mac Pure-OM-2 Build, Run & Inspector ==="
sh scripts/build_m1.sh "$ROOT/build" > docs/evidence/m1_mac_output.txt
cat docs/evidence/m1_mac_output.txt
grep -q "AETHER_M1_PASS" docs/evidence/m1_mac_output.txt
omega-inspector scan --strict build/aether_m1_unit.om > docs/evidence/m1_inspector.json
cat docs/evidence/m1_inspector.json

echo "=== 3. Mac Lean 4.36.0 & Broken Control ==="
lean --version
lean proofs/AetherUnitGauge.lean > docs/evidence/m1_lean_axioms.txt
cat docs/evidence/m1_lean_axioms.txt
if lean --stdin < proofs/NegativeCompileCheck.lean.in >/dev/null 2>&1; then
  echo "FAIL negative compile check unexpectedly succeeded"
  exit 1
fi
echo "PASS negative_compile_control_rejected"

echo "=== 4. Spark AArch64 Static ELF & Lean 4.36.0 Parity ==="
ssh spark "mkdir -p ~/work/aether-m1-verify"
rsync -az --delete src proofs scripts specs lean-toolchain PIN spark:~/work/aether-m1-verify/
ssh spark 'set -eu
export PATH="$HOME/.elan/bin:$PATH"
cd ~/work/aether-m1-verify
SPARK_OMC_ACT="$(sha256sum ~/omega-mv/seed/out/omc | awk "{print \$1}")"
SPARK_OMC_PIN="$(sed -n "s/^omc-spark-sha256 //p" PIN)"
test "$SPARK_OMC_ACT" = "$SPARK_OMC_PIN"
sh scripts/build_m1.sh "$PWD/build" > "$PWD/m1_spark_output.txt"
file "$PWD/build/aether_m1" | grep -q "statically linked"
lean --version
lean proofs/AetherUnitGauge.lean > "$PWD/m1_spark_lean.txt"
'
scp -q spark:~/work/aether-m1-verify/m1_spark_output.txt docs/evidence/m1_spark_output.txt
scp -q spark:~/work/aether-m1-verify/m1_spark_lean.txt docs/evidence/m1_spark_lean.txt

cmp -s docs/evidence/m1_mac_output.txt docs/evidence/m1_spark_output.txt
cmp -s docs/evidence/m1_lean_axioms.txt docs/evidence/m1_spark_lean.txt
echo "PASS mac_spark_bit_exact_parity"
