# Project AETHER Milestone 4 Verification Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: NOT_RUN`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_common_scale_ambiguity, neg_ctrl_single_ratio_underdetermined, neg_ctrl_finite_order_masks_residual, neg_ctrl_higher_order_separates_at_nonzero, neg_ctrl_singular_paired_projection, neg_ctrl_sum_diff_individual_blind, neg_ctrl_five_sector_perturbation_detected, neg_ctrl_redundant_eta3_drops_rank, neg_ctrl_singular_kernel_shift]`

**Author:** M. Drake Stapleton
**Milestone:** M4 (Joint Observability & Paired-Projection Rank Audit)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `M5-M6 PLANNED`)
**Canonical Digest:** `AETHER_M4_DIGEST=0x2897759759c513c8`

## Toolchain, Inspector & Astra 6.3 Audit

| Component | Pin / Verdict |
|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (Mac `arm64-apple-darwin24.6.0` & Spark `aarch64-unknown-linux-gnu`) |
| `omega-inspector --strict` | `rc=0 CLEAN` (`functions=99`, `param_over6=0`, `decl_after_fn=0`, `reg_over=0`, `err16_syntax=0`, `unbounded_while=0`) |
| `check-omega-inspector.sh` | `scanned=1 clean=1 advisory=0 blocked=0` |
| `Astra 6.3` (`gpt-6.3-astra`) | **PASS** (session `01a27500-c405-74e1-a5e9-cedcc70b91b0`: verified fail-closed elimination, loop bounds, polynomial alignment, matrix-to-det linkage, and overflow `err=103` control) |
| Mac == Spark Canonical Output | `cmp -s` bit-exact (`docs/evidence/m4_mac_output.txt == docs/evidence/m4_spark_output.txt`) |
| Mac == Spark Lean Axioms | `cmp -s` bit-exact (`docs/evidence/m4_lean_axioms.txt == docs/evidence/m4_spark_lean.txt`) |

## Lean 4 Proof & Broken-Model Controls (`proofs/AetherJointObs.lean`)

- **Core Theorems (`12/12` verified):** `partial_closure_scale_invariant`, `joint_two_ratios_determine_triple`, `finite_order_truncation_hides_higher_term`, `exact_eval_separates_truncation`, `paired_projection_injective_of_det_ne_zero`, `paired_projection_rational_cramer`, `sum_diff_pair_identifies_both`, `five_sector_jacobian_bijective_det_one`, `five_sector_jacobian_injective`, `redundant_eta3_exact_kernel_char`, `redundant_eta3_kernel_nontrivial`, `singular_projection_has_nonzero_kernel`.
- **Broken-Model Negative Controls (`9/9` refuted 1-to-1 with `M4_01..M4_09` + `1/1` compile rejection):** `neg_ctrl_common_scale_ambiguity`, `neg_ctrl_single_ratio_underdetermined`, `neg_ctrl_finite_order_masks_residual`, `neg_ctrl_higher_order_separates_at_nonzero`, `neg_ctrl_singular_paired_projection`, `neg_ctrl_sum_diff_individual_blind`, `neg_ctrl_five_sector_perturbation_detected`, `neg_ctrl_redundant_eta3_drops_rank`, `neg_ctrl_singular_kernel_shift`, plus `proofs/NegativeCompileCheckM4.lean.in` rejected by `lean --stdin` (`exit 1`).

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
    {"name": "neg_ctrl_common_scale_ambiguity", "refuted": true},
    {"name": "neg_ctrl_single_ratio_underdetermined", "refuted": true},
    {"name": "neg_ctrl_finite_order_masks_residual", "refuted": true},
    {"name": "neg_ctrl_higher_order_separates_at_nonzero", "refuted": true},
    {"name": "neg_ctrl_singular_paired_projection", "refuted": true},
    {"name": "neg_ctrl_sum_diff_individual_blind", "refuted": true},
    {"name": "neg_ctrl_five_sector_perturbation_detected", "refuted": true},
    {"name": "neg_ctrl_redundant_eta3_drops_rank", "refuted": true},
    {"name": "neg_ctrl_singular_kernel_shift", "refuted": true}
  ]
}
```
