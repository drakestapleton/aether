# Project AETHER Milestone 3 Verification Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: NOT_RUN`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_same_sector_clocks_indistinguishable_pair, neg_ctrl_cross_sector_clocks_distinguish_eta1, neg_ctrl_compensating_baseline_masks_eta1, neg_ctrl_one_way_speed_convention_degenerate, neg_ctrl_phase_aliasing_pair, neg_ctrl_doubled_sampling_breaks_aliasing, neg_ctrl_zero_ref_clock_invalid]`

**Author:** M. Drake Stapleton
**Milestone:** M3 (Atemporal / Clock-Free Reformulation)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `M4-M6 PLANNED`)
**Canonical Digest:** `AETHER_M3_DIGEST=0xd8cdddb6788a84eb`

## Toolchain, Inspector & Astra 6.3 Audit

| Component | Pin / Verdict |
|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (Mac `arm64-apple-darwin24.6.0` & Spark `aarch64-unknown-linux-gnu`) |
| `omega-inspector --strict` | `rc=0 CLEAN` (`functions=94`, `param_over6=0`, `decl_after_fn=0`, `reg_over=0`, `err16_syntax=0`, `unbounded_while=0`) |
| `Astra 6.3` (`gpt-6.3-astra`) | Audited session `01a27500-c405-74e1-a5e9-cedcc70b91b0`; final `eps=0/1` endpoint fix verified by Mac+Spark parity gate |
| Mac == Spark Canonical Output | `cmp -s` bit-exact (`docs/evidence/m3_mac_output.txt == docs/evidence/m3_spark_output.txt`) |
| Mac == Spark Lean Axioms | `cmp -s` bit-exact (`docs/evidence/m3_lean_axioms.txt == docs/evidence/m3_spark_lean.txt`) |

## Lean 4 Proof & Broken-Model Controls (`proofs/AetherAtemporal.lean`)

- **Core Theorems (`9/9` verified):** `reparam_phase_ratio_invariant`, `zero_ref_clock_unidentifiable`, `em_clock_self_ratio_blind_to_cEM`, `cross_sector_clock_recovers_eta1`, `cross_sector_gw_em_recovers_ratio`, `reichenbach_roundtrip_invariant`, `finite_tick_ratio_bracket_sound`, `phase_aliasing_indistinguishable`, `doubled_sampling_separates_odd_ticks`.
- **Broken-Model Negative Controls (`7/7` refuted + `1/1` compile rejection):** `neg_ctrl_same_sector_clocks_indistinguishable_pair`, `neg_ctrl_cross_sector_clocks_distinguish_eta1`, `neg_ctrl_compensating_baseline_masks_eta1`, `neg_ctrl_one_way_speed_convention_degenerate`, `neg_ctrl_phase_aliasing_pair`, `neg_ctrl_doubled_sampling_breaks_aliasing`, `neg_ctrl_zero_ref_clock_invalid`, plus `proofs/NegativeCompileCheckM3.lean.in` rejected by `lean --stdin` (`exit 1`).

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
    {"name": "neg_ctrl_same_sector_clocks_indistinguishable_pair", "refuted": true},
    {"name": "neg_ctrl_cross_sector_clocks_distinguish_eta1", "refuted": true},
    {"name": "neg_ctrl_compensating_baseline_masks_eta1", "refuted": true},
    {"name": "neg_ctrl_one_way_speed_convention_degenerate", "refuted": true},
    {"name": "neg_ctrl_phase_aliasing_pair", "refuted": true},
    {"name": "neg_ctrl_doubled_sampling_breaks_aliasing", "refuted": true},
    {"name": "neg_ctrl_zero_ref_clock_invalid", "refuted": true}
  ]
}
```
