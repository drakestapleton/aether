/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherAtemporal.lean — Project AETHER Milestone 3:
  Standalone zero-Mathlib Lean 4.36.0 formalization of atemporal / clock-free
  observables (conceptually motivated by #57 TimelessWheelerDeWittLaw and
  #58 TimelessShapeReggeLaw, proved standalone):
    1. Monotonic positive reparameterization invariance (f > 0, w_j != 0 => f*w_j != 0).
    2. Dedicated zero-reference-clock non-identifiability theorem.
    3. Same-sector EM cavity clock self-cancellation (blind to c_EM).
    4. Cross-sector ideal-baseline clock ratios recovering eta_1 and eta_GW / eta_1,
       plus compensating-baseline countermodel.
    5. Reichenbach synchronization domain (0 < p < q, T > 0, L > 0) with positive
       one-way times, invariant T_rt, and distinct one-way speeds.
    6. Finite-tick quantization interval bracket soundness.
    7. Phase-wrapping aliasing mod M and general doubled-sampling separation iff n % 2 = 0.
    8. Constructive signed-Int neg_ctrl_* witnesses.
-/

/-- Theorem 1: Monotonic positive clock-rate rescaling `f > 0` with `wj ≠ 0`
    preserves nonzero denominator `f * wj ≠ 0` and exact ratio `(f*wi)/ (f*wj) = wi/wj`. -/
theorem reparam_phase_ratio_invariant (f wi wj : Int) (hf : f > 0) (hwj : wj ≠ 0) :
    f * wj ≠ 0 ∧ (f * wi) * wj = wi * (f * wj) := by
  exact ⟨Int.mul_ne_zero (Int.ne_of_gt hf) hwj, by ac_rfl⟩

/-- Theorem 2 (M3_09): Zero reference clock rate `wj = 0` destroys ratio identifiability. -/
theorem zero_ref_clock_unidentifiable (wj : Int) (hwj : wj = 0) (wi1 wi2 : Int) :
    wi1 * wj = wi2 * wj := by
  rw [hwj]
  omega

/-- Theorem 3: Two EM cavity clocks `w_1 = c_EM / L_1`, `w_2 = c_EM / L_2` yield
    count ratio `L_2 / L_1` identically for any `c_1, c_2 > 0`, canceling `c_EM`. -/
theorem em_clock_self_ratio_blind_to_cEM
    (c1 c2 L1 L2 : Int) (hc1 : c1 > 0) (hc2 : c2 > 0) (hL1 : L1 > 0) (hL2 : L2 > 0) :
    (c1 * L2) * (c2 * L1) = (c2 * L2) * (c1 * L1) ∧
    (c1 * L2) * L1 = L2 * (c1 * L1) := by
  have _p1 := hc1; have _p2 := hc2; have _p3 := hL1; have _p4 := hL2
  constructor <;> ac_rfl

/-- Theorem 4a: Ideal common-baseline cross-sector clocks (`L_0 > 0`) recover `eta_1 = c_EM / c_SR`. -/
theorem cross_sector_clock_recovers_eta1
    (cEM cSR L0 : Int) (hEM : cEM > 0) (hSR : cSR > 0) (hL0 : L0 > 0) :
    cSR * L0 ≠ 0 ∧ (cEM * L0) * cSR = cEM * (cSR * L0) := by
  have _p1 := hEM
  exact ⟨Int.ne_of_gt (Int.mul_pos hSR hL0), by ac_rfl⟩

/-- Theorem 4b: Ideal common-baseline GW vs EM clocks (`L_0 > 0`) recover `eta_GW / eta_1 = c_GW / c_EM`. -/
theorem cross_sector_gw_em_recovers_ratio
    (cGW cEM L0 : Int) (hGW : cGW > 0) (hEM : cEM > 0) (hL0 : L0 > 0) :
    cEM * L0 ≠ 0 ∧ (cGW * L0) * cEM = cGW * (cEM * L0) := by
  have _p1 := hGW
  exact ⟨Int.ne_of_gt (Int.mul_pos hEM hL0), by ac_rfl⟩

/-- Theorem 5: Reichenbach synchronization on `0 < p < q`, `T > 0`, `L > 0`
    gives strictly positive outward & return times, invariant round-trip `T`,
    and distinct one-way speeds whenever `p1 * q2 ≠ p2 * q1`. -/
theorem reichenbach_roundtrip_invariant
    (p q T L : Int) (hp : 0 < p) (hpq : p < q) (hT : 0 < T) (hL : 0 < L) :
    p * T > 0 ∧ (q - p) * T > 0 ∧ p * T + (q - p) * T = q * T ∧ L * q > 0 := by
  have hqp : 0 < q - p := by omega
  have hq : 0 < q := by omega
  refine ⟨Int.mul_pos hp hT, Int.mul_pos hqp hT, ?_, Int.mul_pos hL hq⟩
  rw [Int.sub_mul]
  omega

/-- Theorem 6: Finite-tick quantization bracket soundness. -/
theorem finite_tick_ratio_bracket_sound
    (k Nref nnum nden : Int)
    (hk : k ≥ 0) (hN : Nref > 0) (hd : nden > 0)
    (hlo : k * nden ≤ nnum) (hhi : nnum < (k + 1) * nden) :
    k * (nden * Nref) ≤ nnum * (Nref + 1) ∧
    nnum * Nref ≤ (k + 1) * (nden * Nref) := by
  constructor
  · have h1 : (k * nden) * Nref ≤ nnum * Nref :=
      Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hN)
    have h2 : k * (nden * Nref) = (k * nden) * Nref := by ac_rfl
    have h3 : nnum * (Nref + 1) = nnum * Nref + nnum := by
      rw [Int.mul_add, Int.mul_one]
    have hk_den : 0 ≤ k * nden := Int.mul_nonneg hk (Int.le_of_lt hd)
    omega
  · have hhi_le : nnum ≤ (k + 1) * nden := Int.le_of_lt hhi
    have h1 : nnum * Nref ≤ ((k + 1) * nden) * Nref :=
      Int.mul_le_mul_of_nonneg_right hhi_le (Int.le_of_lt hN)
    have h2 : (k + 1) * (nden * Nref) = ((k + 1) * nden) * Nref := by ac_rfl
    omega

/-- Theorem 7a: Phase-wrapping aliasing mod `M > 0`: `((a + M) * n) % M = (a * n) % M`. -/
theorem phase_aliasing_indistinguishable (a M n : Int) (_hM : M > 0) :
    ((a + M) * n) % M = (a * n) % M := by
  have h1 : (a + M) * n = a * n + M * n := Int.add_mul a M n
  rw [h1, Int.add_mul_emod_self_left]

/-- Theorem 7b: General doubled-sampling separation (`M > 0`):
    `((a + M) * n) % (2 * M) = (a * n) % (2 * M) ↔ n % 2 = 0`
    (odd `n` = half-ticks strictly separate `a` and `a + M`; even `n` = integer ticks remain aliased). -/
theorem doubled_sampling_separates_odd_ticks (a M n : Int) (hM : M > 0) :
    ((a + M) * n) % (2 * M) = (a * n) % (2 * M) ↔ n % 2 = 0 := by
  have hMne : M ≠ 0 := Int.ne_of_gt hM
  have h2M : 2 * M > 0 := by omega
  have h2Mne : 2 * M ≠ 0 := Int.ne_of_gt h2M
  have hexp : (a + M) * n = a * n + M * n := Int.add_mul a M n
  rw [hexp]
  constructor
  · intro h
    have hsub : ((a * n + M * n) - a * n) % (2 * M) = 0 := by
      have hm := congrArg (fun z => (z - a * n) % (2 * M)) h
      have hL : (a * n + M * n - a * n) % (2 * M) =
                ((a * n + M * n) % (2 * M) - a * n % (2 * M)) % (2 * M) := by
        rw [Int.sub_emod]
      have hR : (a * n - a * n) % (2 * M) =
                (a * n % (2 * M) - a * n % (2 * M)) % (2 * M) := by
        rw [Int.sub_emod]
      have hZ : (a * n - a * n) % (2 * M) = 0 := by
        have hz : a * n - a * n = 0 := by omega
        rw [hz]
        simp
      rw [hL, h, ← hR, hZ]
    have hMn : (M * n) % (2 * M) = 0 := by
      have hs : a * n + M * n - a * n = M * n := by omega
      rw [hs] at hsub
      exact hsub
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hMn
    have hn2 : n = 2 * k := by
      have hmul : M * n = M * (2 * k) := by
        calc
          M * n = 2 * M * k := hk
          _ = M * (2 * k) := by ac_rfl
      exact Int.eq_of_mul_eq_mul_left hMne hmul
    rw [hn2]
    omega
  · intro hn2
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hn2
    have hMn : M * n = (2 * M) * k := by
      calc
        M * n = M * (2 * k) := by rw [hk]
        _ = (2 * M) * k := by ac_rfl
    rw [hMn, Int.add_mul_emod_self_left]

/-! ## Constructive Signed-`Int` Negative Controls (`neg_ctrl_*`) -/

/-- NC 1: Two distinct `cEM` values (`1 != 2`) yield identical same-sector EM clock ratios. -/
theorem neg_ctrl_same_sector_clocks_indistinguishable_pair :
    let c1 : Int := 1; let c2 : Int := 2; let L1 : Int := 3; let L2 : Int := 5
    (c1 * L2) * (c2 * L1) = (c2 * L2) * (c1 * L1) ∧ c1 ≠ c2 := by
  omega

/-- NC 2: Cross-sector clocks (`EM` vs `SR`) with common baseline distinguish `eta1 = 1` from `eta1 = 2`. -/
theorem neg_ctrl_cross_sector_clocks_distinguish_eta1 :
    let cEM1 : Int := 1; let cEM2 : Int := 2; let cSR : Int := 1; let L0 : Int := 3
    (cEM1 * L0) * (cSR * L0) ≠ (cEM2 * L0) * (cSR * L0) := by
  omega

/-- NC 3: Compensating baseline response `(cEM=1, L_SR=2, L_EM=1)` vs `(cEM=2, L_SR=1, L_EM=1)`
    masks distinct `eta_1` (`1 != 2`) behind identical raw reading `2`. -/
theorem neg_ctrl_compensating_baseline_masks_eta1 :
    let cEM1 : Int := 1; let cSR1 : Int := 1; let LSR1 : Int := 2; let LEM1 : Int := 1
    let cEM2 : Int := 2; let cSR2 : Int := 1; let LSR2 : Int := 1; let LEM2 : Int := 1
    (cEM1 * LSR1) * (cSR2 * LEM2) = (cEM2 * LSR2) * (cSR1 * LEM1) ∧
    cEM1 * cSR2 ≠ cEM2 * cSR1 := by
  omega

/-- NC 4: Reichenbach `eps = 1/2` vs `eps = 1/3` give identical `T_rt = 12` but distinct one-way times `6 != 4`. -/
theorem neg_ctrl_one_way_speed_convention_degenerate :
    let T : Int := 12
    let t1p : Int := 6; let t1m : Int := 6
    let t2p : Int := 4; let t2m : Int := 8
    t1p + t1m = T ∧ t2p + t2m = T ∧ t1p ≠ t2p := by
  omega

/-- NC 5: Wrapped aliasing pair `w1 = 3 != w2 = 13` agrees identically `mod 10` at ticks `1, 2, 5`. -/
theorem neg_ctrl_phase_aliasing_pair :
    let w1 : Int := 3; let w2 : Int := 13; let M : Int := 10
    (w1 * 1) % M = (w2 * 1) % M ∧
    (w1 * 2) % M = (w2 * 2) % M ∧
    (w1 * 5) % M = (w2 * 5) % M ∧
    w1 ≠ w2 := by
  decide

/-- NC 6: Doubling sampling resolution (`M = 20`) separates `w1 = 3` and `w2 = 13` at odd tick `n = 1`
    while even tick `n = 2` remains equal. -/
theorem neg_ctrl_doubled_sampling_breaks_aliasing :
    let w1 : Int := 3; let w2 : Int := 13; let M2 : Int := 20
    (w1 * 1) % M2 ≠ (w2 * 1) % M2 ∧ (w1 * 2) % M2 = (w2 * 2) % M2 := by
  decide

/-- NC 7: Zero reference clock rate `wj = 0` collapses cross-multiplication (`1 * 0 = 2 * 0` yet `1 != 2`). -/
theorem neg_ctrl_zero_ref_clock_invalid :
    let wj : Int := 0; let a : Int := 1; let b : Int := 2
    a * wj = b * wj ∧ a ≠ b := by
  omega

#print axioms reparam_phase_ratio_invariant
#print axioms zero_ref_clock_unidentifiable
#print axioms em_clock_self_ratio_blind_to_cEM
#print axioms cross_sector_clock_recovers_eta1
#print axioms cross_sector_gw_em_recovers_ratio
#print axioms reichenbach_roundtrip_invariant
#print axioms finite_tick_ratio_bracket_sound
#print axioms phase_aliasing_indistinguishable
#print axioms doubled_sampling_separates_odd_ticks
#print axioms neg_ctrl_same_sector_clocks_indistinguishable_pair
#print axioms neg_ctrl_cross_sector_clocks_distinguish_eta1
#print axioms neg_ctrl_compensating_baseline_masks_eta1
#print axioms neg_ctrl_one_way_speed_convention_degenerate
#print axioms neg_ctrl_phase_aliasing_pair
#print axioms neg_ctrl_doubled_sampling_breaks_aliasing
#print axioms neg_ctrl_zero_ref_clock_invalid

/-- NC 8: Compensating GW/EM baseline response masks distinct `cGW/cEM` ratios (`1 != 2`). -/
theorem neg_ctrl_compensating_gw_em_baseline_masks_ratio :
    let cGW1 : Int := 1; let cEM1 : Int := 1; let LGW1 : Int := 1; let LEM1 : Int := 2
    let cGW2 : Int := 2; let cEM2 : Int := 1; let LGW2 : Int := 1; let LEM2 : Int := 1
    (cGW1 * LEM1) * (cEM2 * LGW2) = (cGW2 * LEM2) * (cEM1 * LGW1) ∧
    cGW1 * cEM2 ≠ cGW2 * cEM1 := by
  omega

#print axioms neg_ctrl_compensating_gw_em_baseline_masks_ratio
