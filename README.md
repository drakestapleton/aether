# Project AETHER: Reverse Engineering the Speed of Light

Defaults: `scope: CPU_ONLY`, `gpu_verdict: BLOCKED_HARDWARE`, `xid_delta: N/A`, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: [neg_ctrl_single_sector_variation_not_gauge, neg_ctrl_gravitational_split_observable, neg_ctrl_unscaled_dim_breaks_invariance, neg_ctrl_zero_factor_cancel_unsound, neg_ctrl_inverted_interval_refuted, neg_ctrl_mass_dim_not_unit_invariant, neg_ctrl_unrelated_factor_cancel_rejected]`

**What this unlocks:** Instead of assuming every appearance of the speed of light `c` across electromagnetism, relativity, quantum mechanics, and gravity represents the same physical mechanism, Project AETHER keeps every speed role distinct until forced equal by explicit postulates or real experimental bounds. Even if all sectors ultimately coincide, the result is a machine-checked map showing exactly which assumptions force equality, which experiments constrain it, and which variations are unobservable unit conventions.

**Current Status:** All 6 milestones (**M1 through M6**) are **COMPLETE** (`Effect: 100% (6 of 6)` on CPU MacBook ARM64 and DGX Spark Grace ARMv9; M5 live Spark GB10 `gpu_verdict: BLOCKED_HARDWARE` under `vfio-pci` quarantine, `XID_DELTA: N/A`; Pi 5 `NOT_RUN`). Published live on Zenodo at [10.5281/zenodo.25201706](https://doi.org/10.5281/zenodo.25201706) (`v1.0.1`, concept `25201213`, `DISC-20261214-010`).

## 6-Speed Decomposition & Dimensionless Invariants

We separate `c` into six internal sector roles and five independent dimensionless ratios relative to `c_SR` (plus dependent `eta_3 = c_E / c_EM = 1 / (eta_1 * eta_2)`):

| Symbol | Sector / Definition | Independent Ratio |
|---|---|---|
| `c_EM` | Electromagnetic propagation `1 / sqrt(mu_0 * eps_0)` | `eta_1 = c_EM / c_SR` |
| `c_SR` | Spacetime causal cone `ds^2 = -c_SR^2 dt^2 + dl^2` | Reference scale |
| `c_E` | Mass-energy equivalence `E_0 = m c_E^2` | `eta_2 = c_SR / c_E` |
| `c_GW` | Gravitational-wave propagation speed | `eta_GW = c_GW / c_SR` |
| `c_kappa` | Einstein coupling normalization `kappa = 8 pi G / c_kappa^4` | `eta_kappa = c_kappa / c_SR` |
| `c_Q` | Quantum dispersion & coupling sector | `eta_Q = c_Q / c_SR` |

## Milestone 1 Verified Results (Pure Seeded `OM-2` + Lean `4.36.0`)

1. **Pure-`OM-2` Bounded 480-Bit Arithmetic & Interval Engine ([src/aether_bigrat.om](src/aether_bigrat.om)):**
   - 16 x 30-bit limb exact reduced rationals with strictly disjoint storage regions (`0..95` public `BigRat`, `96..159` owned `RatInterval` endpoints, `160..175` interval scratch, `176..191` frozen DAG rationals, `384..431` `BigInt` scratch + 32-limb `mul_tmp`).
   - Fail-closed overflow detection (`2^480 - 1` boundary passes; `(2^480 - 1)^2`, `+1`, `shl1` reject without corrupting destination), self-copy / aliasing safety, `INT64_MIN` handling, uninitialized `0/0` rejection, and certified rational `sqrt` interval bisection.
2. **Provenance-Preserving Symbolic DAG ([src/aether_dag.om](src/aether_dag.om)):**
   - Generation-encoded handles (`(epoch << 16) | idx`) rejecting stale handles even after `dag_reset` + slot reallocation.
   - Strict No-Silent-Cancellation gate (`dag_cancel`) bound directly to `NK_DIV` source `arg0`/`arg1`, rejecting cross-speed cancellation without an explicit `POSTULATE` node and rejecting zero frozen rational denominators even under `GUARD_NONZERO`.
3. **Lean `4.36.0` Unit-Gauge & Interval Soundness ([proofs/AetherUnitGauge.lean](proofs/AetherUnitGauge.lean)):**
   - `11` core theorems + `9` constructive broken-model negative controls (`0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`), plus a deliberately broken compile control ([proofs/NegativeCompileCheck.lean.in](proofs/NegativeCompileCheck.lean.in)).
   - Proves both directions of `eta_complete_invariant_iff` (`eta(s1) = eta(s2) <-> exists k > 0, s2 = k * s1`), 4-parameter `(L, T, M, Q)` dimensional invariance, `bisectStep_preserves_bracket`, `bisectStep_halves_width`, canonical Dedekind-cut separation (`sqrtLower_le_sqrtUpper`), and `sqrt_3_4_bracket_certified`.
4. **Cross-Node Parity & Receipt ([docs/evidence/m1_receipt.md](docs/evidence/m1_receipt.md)):**
   - Bit-exact canonical output (`AETHER_M1_DIGEST=0x55a5fb8297af40e3`) across Apple Silicon ARM64 Mach-O and DGX Spark AArch64 static ELF.

## Milestone 2 Verified Results (Reverse-Engineering Einstein, Maxwell, Dirac & GR)

1. **Pure-`OM-2` Provenance & Algebraic Audit ([src/aether_einstein_trace.om](src/aether_einstein_trace.om), [specs/m2_assumptions.tsv](specs/m2_assumptions.tsv)):**
   - Replays Einstein 1905 Branch A (`c_EM` cancels identically, forcing `eta_2 = 1` only), Branch B (`eta_1 * eta_2 = 1`), 4-momentum consistency (`eta_1 = 1` iff direct `c_SR` boost matches `E'/c_EM`), Maxwell vs Lorentz cone invariance (including the single-wave squared-cone branch switch at `v = 4/5`), Dirac kinetic/rest separation + tagged `alpha_EM`, and GR Bianchi conservation + weak-field `G_eff/G = (c_SR^2 c_E^2)/c_kappa^4` independent of `c_GW`.
2. **Lean `4.36.0` Split-Speed Proofs ([proofs/AetherEinsteinAudit.lean](proofs/AetherEinsteinAudit.lean)):**
   - `12` core theorems + `8` signed-`Int` broken-model negative controls (`0 sorry`, `0 native_decide`, standard core axioms only), plus [proofs/NegativeCompileCheckM2.lean.in](proofs/NegativeCompileCheckM2.lean.in) failing `lean --stdin` (`exit 1`).
3. **Cross-Node Parity & Receipt ([docs/evidence/m2_receipt.md](docs/evidence/m2_receipt.md)):**
   - Bit-exact canonical output (`AETHER_M2_DIGEST=0x40decedf00346840`) across Apple Silicon ARM64 Mach-O and DGX Spark AArch64 static ELF.

## Milestone 3 Verified Results (Atemporal / Clock-Free Reformulation)

1. **Pure-`OM-2` Relational Clock Engine ([src/aether_atemporal.om](src/aether_atemporal.om), [specs/m3_assumptions.tsv](specs/m3_assumptions.tsv)):**
   - Verifies monotonic clock-rate reparameterization invariance (`f > 0, w_j != 0`), same-sector EM cavity cancellation vs cross-sector (`EM/SR` and `GW/EM`) identifiability, Reichenbach one-way synchronization (`eps=0, 1` endpoints rejected), computed finite-tick `RatInterval` containment, and phase-wrapping aliasing vs doubled-sampling odd-tick separation.
2. **Lean `4.36.0` Atemporal Proofs ([proofs/AetherAtemporal.lean](proofs/AetherAtemporal.lean)):**
   - `9` core theorems + `8` signed-`Int` broken-model negative controls (`0 sorry`, `0 native_decide`, standard core axioms only), plus [proofs/NegativeCompileCheckM3.lean.in](proofs/NegativeCompileCheckM3.lean.in) failing `lean --stdin` (`exit 1`).
3. **Cross-Node Parity & Receipt ([docs/evidence/m3_receipt.md](docs/evidence/m3_receipt.md)):**
   - Bit-exact canonical output (`AETHER_M3_DIGEST=0xd8cdddb6788a84eb`) across Apple Silicon ARM64 Mach-O and DGX Spark AArch64 static ELF.

## Milestone 4 Verified Results (Joint Observability & Paired-Projection Rank Audit)

1. **Pure-`OM-2` Exact Rational Rank & Cramer Engine ([src/aether_joint_obs.om](src/aether_joint_obs.om), [specs/m4_rank_audit.tsv](specs/m4_rank_audit.tsv)):**
   - Fail-closed 5x5 `BigRat` Gaussian elimination (`M4_RANK_ERR = 6` on arithmetic error or 480-bit `BigInt` overflow `aether_err = 103`, explicit `bound` on all loops with `unbounded_while = 0`).
   - Verifies partial-closure scale invariance vs two-ratio pinning, aligned polynomial truncation (`polyExact` vs `polyLin`) + geometric-series residual, rational Cramer recovery and sum/difference shadow unlock, full 5-sector Jacobian (`rank = 5`, `det = 1`), redundant `eta_3` rank collapse (`rank = 4`, `det = 0`), and edge controls (odd row swap, non-unit rational pivots, zero matrix, skipped leading column, forced overflow).
2. **Lean `4.36.0` Joint-Observability Proofs ([proofs/AetherJointObs.lean](proofs/AetherJointObs.lean)):**
   - `12` core theorems (including `five_sector_jacobian_bijective_det_one` with recursive Laplace `detMat` and `paired_projection_rational_cramer`) + `9` signed-`Int` broken-model negative controls (`0 sorry`, `0 native_decide`, standard core axioms only), plus [proofs/NegativeCompileCheckM4.lean.in](proofs/NegativeCompileCheckM4.lean.in) failing `lean --stdin` (`exit 1`).
3. **Cross-Node Parity & Receipt ([docs/evidence/m4_receipt.md](docs/evidence/m4_receipt.md)):**
   - Bit-exact canonical output (`AETHER_M4_DIGEST=0x2897759759c513c8`) across Apple Silicon ARM64 Mach-O and DGX Spark AArch64 static ELF, audited `PASS` by `Astra 6.3`.

## Milestone 5 Verified Results (Dual-Pathway Exact vs `f64`, 6 Experimental Models & Blind Reconstruction)

1. **Pure-`OM-2` Dual-Pathway & 1,000-Point 5D Sweep ([src/aether_experiments.om](src/aether_experiments.om), [specs/m5_experiments.tsv](specs/m5_experiments.tsv)):**
   - Demonstrates native IEEE-754 `f64` cancellation (`1 + 2^-54 - 1 = 0.0`, false singular `det = 0.0`) versus exact 480-bit `BigRat` separation (`2^-54 != 0`, exact `(x=-2, y=5)`).
   - Evaluates 6 forward observables (`O_1..O_6` with `O_6 = -(1+O_1)*O_2`) across a 1,000-point 5D exact rational grid (`total=1000 admissible=18 excluded=982 blind_cross_caught=164`), verifies compensating Rainville (`O_2=O_6=0, mask=29`) and GW170817 (`O_3=0, mask=33`) degeneracies, and performs observable-only reconstruction with certified `RatInterval` containment.
2. **Cryptographic Blind Reconstruction ([src/aether_m5_blind_verify.om](src/aether_m5_blind_verify.om), [docs/evidence/m5_blind_commit.sha256](docs/evidence/m5_blind_commit.sha256)):**
   - An isolated `Astra 6.3` worker blindly recovered all 5 exact reduced rationals (`eta_1=999/1000`, `eta_2=1000/997`, `eta_GW=991/1000`, `eta_kappa=1003/1000`, `eta_Q=499/500`, `O_6_check=MATCH`), verified 5/5 and 6/6 in Pure-`OM-2`.
3. **Lean `4.36.0` Reconstruction Proofs ([proofs/AetherReconstructionLaw.lean](proofs/AetherReconstructionLaw.lean)):**
   - `10` core theorems + `10` signed-`Int` broken-model negative controls (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`, standard core axioms only), plus [proofs/NegativeCompileCheckM5.lean.in](proofs/NegativeCompileCheckM5.lean.in) failing `lean --stdin` (`exit 1`).
4. **Cross-Node Parity & Receipt ([docs/evidence/m5_receipt.md](docs/evidence/m5_receipt.md)):**
   - Bit-exact canonical output (`AETHER_M5_DIGEST=0x4f8d269d102e2cc8`) across Apple Silicon ARM64 Mach-O and DGX Spark AArch64 static ELF, audited `PASS` by `Astra 6.3`.

## Milestone 6 Verified Results (8-Class Master Ledger, OMSC01 Preprint & Live Zenodo Deposit)

1. **8-Class Master Epistemological Ledger ([evidence/AETHER_MASTER_LEDGER.tsv](evidence/AETHER_MASTER_LEDGER.tsv)):**
   - Consolidates `46` claims across all `8` classes (`1` Exact Identity: `12`, `2` Measurement Convention: `4`, `3` Numerical Artifact: `1`, `4` Observational Degeneracy: `8`, `5` Experimentally Constrained: `6`, `6` Distinguishable Deviation: `8`, `7` Formally Proved Impossibility: `5`, `8` Unresolved Hypothesis: `2`).
2. **Self-Contained `OMSC01` Capsule & Live Zenodo Preprint ([paper/aether_light_speed_decomposition.pdf](paper/aether_light_speed_decomposition.pdf)):**
   - Combined `112`-theorem standalone Lean `4.36.0` proof ([paper/AetherLightSpeedDecomposition.lean](paper/AetherLightSpeedDecomposition.lean), `0 sorry`, `0 native_decide`, `44` signed broken-model controls), Pure-`OM-2` 672-byte `OMSC01` capsule (`omh08_x0=0xebd3c4a290f1cd52`, `root_digest=0x9ddedbc436c21cda`, `7/7` gates, `6/6` negative controls `rc=61..66`), Antigravity two-column layout (`PRINCIPIA_LAYOUT_PASS`, `OVERFULL_HBOX=0`), and live Zenodo DOI [10.5281/zenodo.25201706](https://doi.org/10.5281/zenodo.25201706) (`DISC-20261214-010`, HTTP `200`).
3. **End-to-End Verification ([scripts/verify_all.sh](scripts/verify_all.sh), [docs/evidence/m6_receipt.md](docs/evidence/m6_receipt.md)):**
   - Replays M1 through M5 bit-exactly across Mac and Spark, cross-checks all `44` theorem-backed ledger rows against `proofs/*.lean` (plus `2` `OPEN_EMPIRICAL` Class 8 rows), verifies `SHA256SUMS.txt`, and passes `receipt-lint` with `0` errors.

## Reproducing All Milestones (M1 through M6)

```sh
sh scripts/verify_all.sh
```

## License & Trade Names

Licensed under [Apache-2.0 WITH LLVM-exception](LICENSE). See [NOTICE](NOTICE) for trade-name reservations.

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
    {"name": "neg_ctrl_gravitational_split_observable", "refuted": true},
    {"name": "neg_ctrl_unscaled_dim_breaks_invariance", "refuted": true},
    {"name": "neg_ctrl_zero_factor_cancel_unsound", "refuted": true},
    {"name": "neg_ctrl_inverted_interval_refuted", "refuted": true},
    {"name": "neg_ctrl_mass_dim_not_unit_invariant", "refuted": true},
    {"name": "neg_ctrl_unrelated_factor_cancel_rejected", "refuted": true}
  ]
}
```
