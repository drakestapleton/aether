#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Mac Pure-OM-2 M3 Build, Run & Inspector ==="
sh scripts/build_m3.sh "$ROOT/build" > docs/evidence/m3_mac_output.txt
cat docs/evidence/m3_mac_output.txt
grep -q "AETHER_M3_PASS" docs/evidence/m3_mac_output.txt
omega-inspector scan --strict build/aether_m3_unit.om > docs/evidence/m3_inspector.json
cat docs/evidence/m3_inspector.json

echo "=== 2. Mac Lean 4.36.0 M3 & Broken Control ==="
lean --version
lean proofs/AetherAtemporal.lean > docs/evidence/m3_lean_axioms.txt
cat docs/evidence/m3_lean_axioms.txt
if lean --stdin < proofs/NegativeCompileCheckM3.lean.in >/dev/null 2>&1; then
  echo "FAIL negative compile check M3 unexpectedly succeeded"
  exit 1
fi
echo "PASS negative_compile_control_m3_rejected"

echo "=== 3. Spark AArch64 Static ELF & Lean 4.36.0 M3 Parity ==="
ssh spark "mkdir -p ~/work/aether-m3-verify"
rsync -az --delete src proofs scripts specs lean-toolchain PIN spark:~/work/aether-m3-verify/
ssh spark 'set -eu
export PATH="$HOME/.elan/bin:$PATH"
cd ~/work/aether-m3-verify
SPARK_OMC_ACT="$(sha256sum ~/omega-mv/seed/out/omc | awk "{print \$1}")"
SPARK_OMC_PIN="$(sed -n "s/^omc-spark-sha256 //p" PIN)"
test "$SPARK_OMC_ACT" = "$SPARK_OMC_PIN"
sh scripts/build_m3.sh "$PWD/build" > "$PWD/m3_spark_output.txt"
file "$PWD/build/aether_m3" | grep -q "statically linked"
lean --version
lean proofs/AetherAtemporal.lean > "$PWD/m3_spark_lean.txt"
'
scp -q spark:~/work/aether-m3-verify/m3_spark_output.txt docs/evidence/m3_spark_output.txt
scp -q spark:~/work/aether-m3-verify/m3_spark_lean.txt docs/evidence/m3_spark_lean.txt

cmp -s docs/evidence/m3_mac_output.txt docs/evidence/m3_spark_output.txt
cmp -s docs/evidence/m3_lean_axioms.txt docs/evidence/m3_spark_lean.txt
echo "PASS mac_spark_m3_bit_exact_parity"
