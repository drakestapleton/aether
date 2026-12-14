# Project AETHER Milestone 1 Verification Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: NOT_RUN`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_single_sector_variation_not_gauge, neg_ctrl_gravitational_split_observable, neg_ctrl_unscaled_dim_breaks_invariance, neg_ctrl_zero_factor_cancel_unsound, neg_ctrl_inverted_interval_refuted, neg_ctrl_mass_dim_not_unit_invariant, neg_ctrl_unrelated_factor_cancel_rejected]`

**Author:** M. Drake Stapleton
**Milestone:** M1 (Provenance-Preserving Symbolic Engine, Bounded 480-Bit Arithmetic & Unit-Gauge Theorem)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `M2-M6 PLANNED`)
**Canonical Digest:** `AETHER_M1_DIGEST=0x55a5fb8297af40e3`

## Toolchain, Inspector & Astra 6.3 Audit

| Component | Pin / Verdict |
|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (Mac `arm64-apple-darwin24.6.0` & Spark `aarch64-unknown-linux-gnu`) |
| `omc` (Mac `a64macos`) | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| `omc` (Spark `aarch64` static ELF) | `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` |
| `LICENSE` (`Apache-2.0 WITH LLVM-exception`) | `c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2` |
| `omega-inspector --strict` | `rc=0 CLEAN` (`functions=96`, `param_over6=0`, `decl_after_fn=0`, `reg_over=0`, `err16_syntax=0`, `unbounded_while=0`) |
| `Astra 6.3` (`gpt-6.3-astra`) | `PASS` (session `01a27500-c405-74e1-a5e9-cedcc70b91b0`) |
| Mac == Spark Canonical Output | `cmp -s` bit-exact (`docs/evidence/m1_mac_output.txt == docs/evidence/m1_spark_output.txt`) |
| Mac == Spark Lean Axioms | `cmp -s` bit-exact (`docs/evidence/m1_lean_axioms.txt == docs/evidence/m1_spark_lean.txt`) |

## Lean 4 Proof & Broken-Model Controls (`proofs/AetherUnitGauge.lean`)

- **Core Theorems (`11/11` verified):** `speed_rescale_eta_invariant`, `eta_complete_invariant_iff`, `eta3_algebraic_dependence`, `dimless_observable_invariant_under_unit_gauge`, `sqrt_interval_sound`, `bisectStep_preserves_bracket`, `bisectStep_halves_width`, `sqrtLower_le_sqrtUpper`, `sqrt_bracket_canonical_cut`, `sqrt_3_4_bracket_certified`, `cancel_requires_nonzero_and_match`.
- **Broken-Model Negative Controls (`7/7` refuted + `1/1` compile rejection):** `neg_ctrl_single_sector_variation_not_gauge`, `neg_ctrl_gravitational_split_observable`, `neg_ctrl_unscaled_dim_breaks_invariance`, `neg_ctrl_zero_factor_cancel_unsound`, `neg_ctrl_inverted_interval_refuted`, `neg_ctrl_mass_dim_not_unit_invariant`, `neg_ctrl_unrelated_factor_cancel_rejected`, plus `proofs/NegativeCompileCheck.lean.in` rejected by `lean --stdin` (`exit 1`).

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "NOT_RUN",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "neg_ctrl_single_sector_variation_not_gauge", "refuted": true},
    {"name": "neg_ctrl_gravitational_split_observable", "refuted": true},
    {"name": "neg_ctrl_unscaled_dim_breaks_invariance", "refuted": true},
    {"name": "neg_ctrl_zero_factor_cancel_unsound", "refuted": true},
    {"name": "neg_ctrl_inverted_interval_refuted", "refuted": true},
    {"name": "neg_ctrl_mass_dim_not_unit_invariant", "refuted": true},
    {"name": "neg_ctrl_unrelated_factor_cancel_rejected", "refuted": true}
  ]
}
```
