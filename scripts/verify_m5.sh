#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Mac Pure-OM-2 M5 Build, Run & Inspector ==="
sh scripts/build_m5.sh "$ROOT/build" > docs/evidence/m5_mac_output.txt
cat docs/evidence/m5_mac_output.txt
grep -q "AETHER_M5_PASS" docs/evidence/m5_mac_output.txt
omega-inspector scan --strict build/aether_m5_unit.om > docs/evidence/m5_inspector.json
cat docs/evidence/m5_inspector.json
bash "$HOME/workspace/omega-harness/scripts/check-omega-inspector.sh" build/aether_m5_unit.om

echo "=== 2. Mac Lean 4.36.0 M5 & Broken Control ==="
lean --version
lean -DwarningAsError=true proofs/AetherReconstructionLaw.lean > docs/evidence/m5_lean_axioms.txt
cat docs/evidence/m5_lean_axioms.txt
if lean --stdin < proofs/NegativeCompileCheckM5.lean.in >/dev/null 2>&1; then
  echo "FAIL negative compile check M5 unexpectedly succeeded"
  exit 1
fi
echo "PASS negative_compile_control_m5_rejected"

echo "=== 3. Cryptographic Blind Reconstruction Verification (Pure-OM-2) ==="
shasum -a 256 -c docs/evidence/m5_blind_commit.sha256
for k in eta_1 eta_2 eta_GW eta_kappa eta_Q; do
  test "$(grep -c -E "^${k}=" docs/evidence/m5_blind_unsealed.txt)" = "1"
  test "$(grep -c -E "^${k}=[0-9]+/[1-9][0-9]*$" docs/evidence/m5_blind_unsealed.txt)" = "1"
  test "$(tail -n 6 docs/evidence/m5_blind_solution.txt | grep -c -E "^${k}=")" = "1"
  test "$(tail -n 6 docs/evidence/m5_blind_solution.txt | grep -c -E "^${k}=[0-9]+/[1-9][0-9]*$")" = "1"
done
for k in O_1 O_2 O_3 O_4 O_5 O_6; do
  test "$(grep -c -E "^${k}=" docs/evidence/m5_blind_challenge.txt)" = "1"
  test "$(grep -c -E "^${k}=-?[0-9]+/[1-9][0-9]*$" docs/evidence/m5_blind_challenge.txt)" = "1"
done
tail -n 1 docs/evidence/m5_blind_solution.txt | grep -q "^O_6_check=MATCH$"

BV_RAW="$ROOT/build/aether_m5_bv_raw.om"
BV_UNIT="$ROOT/build/aether_m5_bv_unit.om"
BV_BIN="$ROOT/build/aether_m5_blind_verify"
: > "$BV_RAW"
cat "$ROOT/src/aether_bigrat.om" "$ROOT/src/aether_dag.om" "$ROOT/src/aether_experiments.om" "$ROOT/src/aether_m5_blind_verify.om" >> "$BV_RAW"
: > "$BV_UNIT"
if [ "$(uname -s)" = "Darwin" ]; then
  printf 'target a64macos\n' >> "$BV_UNIT"
fi
printf 'om2\n' >> "$BV_UNIT"
grep -E '^(const|global|text) ' "$BV_RAW" >> "$BV_UNIT"
grep -v -E '^(const|global|text) |^(om2|target a64macos)$' "$BV_RAW" >> "$BV_UNIT"
if [ "$(uname -s)" = "Darwin" ]; then
  "$HOME/.local/bin/omc" < "$BV_UNIT" > "$BV_BIN"
  codesign -s - -f "$BV_BIN" >/dev/null 2>&1
else
  "$HOME/omega-mv/seed/out/omc" < "$BV_UNIT" > "$BV_BIN"
fi
chmod +x "$BV_BIN"
omega-inspector scan --strict "$BV_UNIT" > /dev/null
bash "$HOME/workspace/omega-harness/scripts/check-omega-inspector.sh" "$BV_UNIT"

{
  for k in eta_1 eta_2 eta_GW eta_kappa eta_Q; do
    grep "^${k}=" docs/evidence/m5_blind_unsealed.txt | head -n 1 | sed "s/^${k}=//" | tr '/' '\n'
  done
  for k in eta_1 eta_2 eta_GW eta_kappa eta_Q; do
    tail -n 6 docs/evidence/m5_blind_solution.txt | grep "^${k}=" | sed "s/^${k}=//" | tr '/' '\n'
  done
  for k in O_1 O_2 O_3 O_4 O_5 O_6; do
    grep "^${k}=" docs/evidence/m5_blind_challenge.txt | head -n 1 | sed "s/^${k}=//" | tr '/' '\n'
  done
} | "$BV_BIN"

echo "=== 4. Spark AArch64 Static ELF & Lean 4.36.0 M5 Parity ==="
ssh spark "mkdir -p ~/work/aether-m5-verify"
rsync -az --delete src proofs scripts specs lean-toolchain PIN spark:~/work/aether-m5-verify/
ssh spark 'set -eu
export PATH="$HOME/.elan/bin:$PATH"
cd ~/work/aether-m5-verify
SPARK_OMC_ACT="$(sha256sum ~/omega-mv/seed/out/omc | awk "{print \$1}")"
SPARK_OMC_PIN="$(sed -n "s/^omc-spark-sha256 //p" PIN)"
test "$SPARK_OMC_ACT" = "$SPARK_OMC_PIN"
sh scripts/build_m5.sh "$PWD/build" > "$PWD/m5_spark_output.txt"
file "$PWD/build/aether_m5" | grep -q "statically linked"
lean --version
lean -DwarningAsError=true proofs/AetherReconstructionLaw.lean > "$PWD/m5_spark_lean.txt"
'
scp -q spark:~/work/aether-m5-verify/m5_spark_output.txt docs/evidence/m5_spark_output.txt
scp -q spark:~/work/aether-m5-verify/m5_spark_lean.txt docs/evidence/m5_spark_lean.txt

cmp -s docs/evidence/m5_mac_output.txt docs/evidence/m5_spark_output.txt
cmp -s docs/evidence/m5_lean_axioms.txt docs/evidence/m5_spark_lean.txt
echo "PASS mac_spark_m5_bit_exact_parity"
