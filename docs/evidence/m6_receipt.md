# Project AETHER Milestone 6 Verification & Closeout Receipt

Defaults: `scope: CPU_ONLY`, `gpu_verdict: BLOCKED_HARDWARE`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_single_sector_variation_not_gauge, neg_ctrl_branchA_allows_eta1_ne_one, neg_ctrl_same_sector_clocks_indistinguishable_pair, neg_ctrl_singular_paired_projection, neg_ctrl_missing_gw_channel_blind]`

**Author:** M. Drake Stapleton
**Milestone:** M6 (8-Class Master Ledger, OMSC01 Preprint & Live Zenodo Publication)
**CPU Scope & Verdict:** `CPU_ONLY` (`cpu_verdict: PASS`, `100% (6 of 6)` milestones complete)
**GPU Hardware Status:** `BLOCKED_HARDWARE` (`XID_DELTA: N/A`, Spark GB10 `000f:01:00.0` `10de:2e12` held by `vfio-pci` PID `198589` under active `BOARD.md` VFIO quarantine).
**Pi 5 Status:** `NOT_RUN` (`ssh pi5` unreachable: `Temporary failure in name resolution`).
**Live Zenodo DOI:** [https://doi.org/10.5281/zenodo.25201706](https://doi.org/10.5281/zenodo.25201706) (`https://zenodo.org/records/25201706`, `v1.0.1`, `concept=25201213`, HTTP `200`)
**Discovery Board ID:** `DISC-20261214-010` (`PUBLISHED`)
**OMSC01 Capsule:** `paper/aether_light_speed_decomposition.omp` (`672` bytes, `omh08_x0=0xebd3c4a290f1cd52`, `root_digest=0x9ddedbc436c21cda`)

## Master Ledger & End-to-End Verification

| Component | Verdict |
|---|---|
| `evidence/AETHER_MASTER_LEDGER.tsv` | `46/46` claims across all `8` classes (`1:12, 2:4, 3:1, 4:8, 5:6, 6:8, 7:5, 8:2`) |
| `paper/AetherLightSpeedDecomposition.lean` | `112` theorems (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`, standard core axioms only) |
| `OMSC01` Witness & Publisher | `7/7 gates, 6/6 negative controls (rc=61..66)`, `omega-inspector --strict CLEAN`, `unbounded_while=0` |
| Layout & PDF | `PRINCIPIA_LAYOUT_PASS`, `tectonic` `OVERFULL_HBOX=0` |
| End-to-End Replay (`sh scripts/verify_all.sh`) | Mac + Spark bit-exact parity across M1 through M5, `SHA256SUMS.txt` `OK`, `receipt-lint` `0` errors |

## Combined Lean 4 Proof & Broken-Model Controls (`paper/AetherLightSpeedDecomposition.lean`)

- **Core Theorems (`112` total across M1-M5):** `0 sorry`, `0 native_decide`, `-DwarningAsError=true`, standard core axioms `[propext, Classical.choice, Quot.sound]` only.
- **Broken-Model Negative Controls (`44` refuted + `5` compile rejections):** Representative broken-model negative controls `neg_ctrl_single_sector_variation_not_gauge`, `neg_ctrl_branchA_allows_eta1_ne_one`, `neg_ctrl_same_sector_clocks_indistinguishable_pair`, `neg_ctrl_singular_paired_projection`, and `neg_ctrl_missing_gw_channel_blind`, plus all 5 `NegativeCompileCheck*.lean.in` controls rejected by `lean --stdin` (`exit 1`).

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
    {"name": "neg_ctrl_single_sector_variation_not_gauge", "refuted": true},
    {"name": "neg_ctrl_branchA_allows_eta1_ne_one", "refuted": true},
    {"name": "neg_ctrl_same_sector_clocks_indistinguishable_pair", "refuted": true},
    {"name": "neg_ctrl_singular_paired_projection", "refuted": true},
    {"name": "neg_ctrl_missing_gw_channel_blind", "refuted": true}
  ]
}
```
