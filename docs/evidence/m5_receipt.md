# Project AETHER Milestone 5 Verification Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: BLOCKED_HARDWARE`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_truncation_collapses_small_eps, neg_ctrl_true_singular_unsolvable, neg_ctrl_cavity_excludes_eta1_shift, neg_ctrl_rainville_alone_allows_compensating_shift, neg_ctrl_gw170817_alone_allows_common_em_gw_shift, neg_ctrl_gr_coupling_alone_allows_eta2_kappa_tradeoff, neg_ctrl_quantum_recoil_excludes_etaQ_shift, neg_ctrl_uhecr_detects_inconsistent_em_e_split, neg_ctrl_five_channel_separates_perturbed_model, neg_ctrl_missing_gw_channel_blind]`

**Author:** M. Drake Stapleton
**Milestone:** M5 (Dual-Pathway Exact vs `f64`, 6 Experimental Forward Models, 1,000-Point Sweep & Blind Reconstruction)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `M6 PLANNED`)
**GPU Hardware Status:** `BLOCKED_HARDWARE` (`XID_DELTA: N/A`). Live Spark GB10 (`000f:01:00.0`, `10de:2e12`) is bound to `vfio-pci` and held by root daemon PID `198589` (`omega-vfio-compute-32g-v6 36 --reflex`) under an active `~/handoffs/BOARD.md` VFIO quarantine (`no VFIO submissions or GPU probe during quarantine`), so the 1,000-point exact rational sweep ran on MacBook Apple Silicon ARM64 + Spark Grace 20-core ARMv9 CPU with bit-exact parity.
**Canonical Digest:** `AETHER_M5_DIGEST=0x4f8d269d102e2cc8`

## Toolchain, Inspector, Blind Verification & Astra 6.3 Audit

| Component | Pin / Verdict |
|---|---|
| Lean 4 | `leanprover/lean4:v4.36.0` (`-DwarningAsError=true`, Mac `arm64-apple-darwin24.6.0` & Spark `aarch64-unknown-linux-gnu`) |
| `omega-inspector --strict` | `rc=0 CLEAN` (`aether_m5_unit.om` `functions=104`, `aether_m5_bv_unit.om` `functions=105`, `unbounded_while=0`, `decl_after_fn=0`) |
| `check-omega-inspector.sh` | `scanned=1 clean=1 advisory=0 blocked=0` on both M5 units |
| 1,000-Point 5D Sweep | `SWEEP_1000 total=1000 admissible=18 excluded=982 blind_cross_caught=164` |
| Blind Reconstruction (`Astra 6.3` isolated) | **PASS** (`pure_om2_blind_replay_and_match 5/5 6/6`; local pre-disclosure SHA-256 `6a1dd8d49bcc03ecc97a28a4732244f745eb23d7f6d0581cab909aaecae8c087` recorded locally before unsealing, no external timestamping authority) |
| `Astra 6.3` Audit (`gpt-6.3-astra`) | **PASS** (session `01a27500-c405-74e1-a5e9-cedcc70b91b0`: verified endpoint-propagated `RatInterval` containment, strict unique-key & `tot < 4095` Pure-`OM-2` blind verifier, and Mac+Spark parity) |
| Mac == Spark Canonical Output | `cmp -s` bit-exact (`docs/evidence/m5_mac_output.txt == docs/evidence/m5_spark_output.txt`) |
| Mac == Spark Lean Axioms | `cmp -s` bit-exact (`docs/evidence/m5_lean_axioms.txt == docs/evidence/m5_spark_lean.txt`) |

## Lean 4 Proof & Broken-Model Controls (`proofs/AetherReconstructionLaw.lean`)

- **Core Theorems (`10/10` verified):** `exact_rational_separates_small_perturbation`, `nonsingular_small_det_unique_solution`, `cavity_bound_pins_eta1_sq`, `rainville_joint_with_cavity_pins_eta2`, `gw170817_joint_with_cavity_pins_etaGW`, `gr_coupling_joint_with_eta2_pins_etaKappa`, `quantum_recoil_joint_with_cavity_pins_etaQ`, `uhecr_consistency_identity`, `five_channel_exact_reconstruction_unique`, `missing_single_channel_unidentifiable`.
- **Broken-Model Negative Controls (`10/10` refuted 1-to-1 with `M5_01..M5_10` + `1/1` compile rejection):** `neg_ctrl_truncation_collapses_small_eps`, `neg_ctrl_true_singular_unsolvable`, `neg_ctrl_cavity_excludes_eta1_shift`, `neg_ctrl_rainville_alone_allows_compensating_shift`, `neg_ctrl_gw170817_alone_allows_common_em_gw_shift`, `neg_ctrl_gr_coupling_alone_allows_eta2_kappa_tradeoff`, `neg_ctrl_quantum_recoil_excludes_etaQ_shift`, `neg_ctrl_uhecr_detects_inconsistent_em_e_split`, `neg_ctrl_five_channel_separates_perturbed_model`, `neg_ctrl_missing_gw_channel_blind`, plus `proofs/NegativeCompileCheckM5.lean.in` rejected by `lean --stdin` (`exit 1`).

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "BLOCKED_HARDWARE",
  "gpu_verdict": "BLOCKED_HARDWARE",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "neg_ctrl_truncation_collapses_small_eps", "refuted": true},
    {"name": "neg_ctrl_true_singular_unsolvable", "refuted": true},
    {"name": "neg_ctrl_cavity_excludes_eta1_shift", "refuted": true},
    {"name": "neg_ctrl_rainville_alone_allows_compensating_shift", "refuted": true},
    {"name": "neg_ctrl_gw170817_alone_allows_common_em_gw_shift", "refuted": true},
    {"name": "neg_ctrl_gr_coupling_alone_allows_eta2_kappa_tradeoff", "refuted": true},
    {"name": "neg_ctrl_quantum_recoil_excludes_etaQ_shift", "refuted": true},
    {"name": "neg_ctrl_uhecr_detects_inconsistent_em_e_split", "refuted": true},
    {"name": "neg_ctrl_five_channel_separates_perturbed_model", "refuted": true},
    {"name": "neg_ctrl_missing_gw_channel_blind", "refuted": true}
  ]
}
```
