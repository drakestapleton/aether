-- Project AETHER Milestone 4: Joint Observability & Paired-Projection Rank Audit
-- Zero-Mathlib Lean 4.36.0 standalone proofs (0 sorry, 0 native_decide).
-- Conceptually motivated by omega-principia Yang-Mills loop shadows (#606-#608).

namespace AetherJointObs

def polyExact (c0 c1 delta x : Int) : Int := c0 + c1 * x + delta * x * x
def polyLin (c0 c1 x : Int) : Int := c0 + c1 * x

def fiveSectorObs (u1 u2 uGW uK uQ : Int) : Int × Int × Int × Int × Int :=
  (u1, u2, uGW - u1, uK, uQ)

def fiveSectorInv (y1 y2 y3 y4 y5 : Int) : Int × Int × Int × Int × Int :=
  (y1, y2, y3 + y1, y4, y5)

def fiveSectorMat (i j : Fin 5) : Int :=
  if i == 0 && j == 0 then 1
  else if i == 1 && j == 1 then 1
  else if i == 2 && j == 0 then -1
  else if i == 2 && j == 2 then 1
  else if i == 3 && j == 3 then 1
  else if i == 4 && j == 4 then 1
  else 0

def matVec5 (M : Fin 5 → Fin 5 → Int) (u1 u2 uGW uK uQ : Int) :
    Int × Int × Int × Int × Int :=
  let row (i : Fin 5) : Int :=
    M i 0 * u1 + M i 1 * u2 + M i 2 * uGW + M i 3 * uK + M i 4 * uQ
  (row 0, row 1, row 2, row 3, row 4)

def skipFin {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  ⟨if k.val < j.val then k.val else k.val + 1, by
    have hk : k.val < n := k.isLt
    have hj : j.val < n + 1 := j.isLt
    by_cases h : k.val < j.val
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega⟩

def detMat : {n : Nat} → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    (List.ofFn (fun j : Fin (n + 1) =>
      let sgn : Int := if j.val % 2 = 0 then 1 else -1
      sgn * M 0 j * detMat (fun i k => M i.succ (skipFin j k)))).foldl (· + ·) 0

def fiveSectorDet : Int := detMat fiveSectorMat

def redundantEta3Obs (u1 u2 _uGW uK uQ : Int) : Int × Int × Int × Int × Int :=
  (u1, u2, -u1 - u2, uK, uQ)

-- M4_01: Simultaneous positive scaling preserves positive sector speeds and cross-multiplied ratios
theorem partial_closure_scale_invariant
    (c1 c2 k : Int) (hc1 : 0 < c1) (hc2 : 0 < c2) (hk : 0 < k) :
    (0 < k * c1 ∧ 0 < k * c2) ∧ (k * c1) * c2 = c1 * (k * c2) := by
  refine ⟨⟨Int.mul_pos hk hc1, Int.mul_pos hk hc2⟩, ?_⟩
  ac_rfl

-- M4_02: Jointly observing valid nonzero eta_1 and eta_3 uniquely pins eta_2 via eta1*eta2*eta3 = 1
theorem joint_two_ratios_determine_triple
    (e1n e1d e3n e3d e2n e2d e2n' e2d' : Int)
    (he1n : e1n ≠ 0) (_he1d : e1d ≠ 0)
    (he3n : e3n ≠ 0) (_he3d : e3d ≠ 0)
    (_he2d : e2d ≠ 0) (_he2d' : e2d' ≠ 0)
    (h1 : e1n * e2n * e3n = e1d * e2d * e3d)
    (h2 : e1n * e2n' * e3n = e1d * e2d' * e3d) :
    e2n * e2d' = e2n' * e2d := by
  have hprod : (e1n * e3n) * (e2n * e2d' - e2n' * e2d) = 0 := by
    calc
      (e1n * e3n) * (e2n * e2d' - e2n' * e2d)
          = (e1n * e2n * e3n) * e2d' - (e1n * e2n' * e3n) * e2d := by
            rw [Int.mul_sub]
            ac_rfl
      _ = (e1d * e2d * e3d) * e2d' - (e1d * e2d' * e3d) * e2d := by
            rw [h1, h2]
      _ = 0 := by
            have hz : (e1d * e2d * e3d) * e2d' = (e1d * e2d' * e3d) * e2d := by ac_rfl
            rw [hz, Int.sub_self]
  have he13 : e1n * e3n ≠ 0 := Int.mul_ne_zero he1n he3n
  rcases Int.mul_eq_zero.mp hprod with hzero | hdiff
  · exact absurd hzero he13
  · omega

-- M4_03: Order-1 truncation matches constant and linear terms, isolating quadratic delta*x^2 as first separating order
theorem finite_order_truncation_hides_higher_term
    (c0 c1 delta : Int) :
    polyExact c0 c1 delta 0 = polyLin c0 c1 0 ∧
    (∀ x : Int, polyExact c0 c1 delta x - polyLin c0 c1 x = delta * x * x) := by
  refine ⟨?_, ?_⟩
  · unfold polyExact polyLin
    omega
  · intro x
    unfold polyExact polyLin
    omega

-- M4_04: Evaluating at x != 0 with delta != 0 exposes nonzero quadratic residual and separates exact from linear truncation
theorem exact_eval_separates_truncation
    (c0 c1 delta x : Int) (hx : x ≠ 0) (hd : delta ≠ 0) :
    polyExact c0 c1 delta x - polyLin c0 c1 x = delta * x * x ∧
    polyLin c0 c1 x ≠ polyExact c0 c1 delta x := by
  refine ⟨?_, ?_⟩
  · unfold polyExact polyLin
    omega
  · intro heq
    unfold polyExact polyLin at heq
    have hzero : delta * x * x = 0 := by omega
    have hdx : delta * x ≠ 0 := Int.mul_ne_zero hd hx
    have hdxx : (delta * x) * x ≠ 0 := Int.mul_ne_zero hdx hx
    exact hdxx hzero

-- M4_05a: Paired linear projections with nonzero determinant are injective over Int
theorem paired_projection_injective_of_det_ne_zero
    (a1 b1 a2 b2 x1 y1 x2 y2 : Int)
    (hdet : a1 * b2 - a2 * b1 ≠ 0)
    (hL1 : a1 * x1 + b1 * y1 = a1 * x2 + b1 * y2)
    (hL2 : a2 * x1 + b2 * y1 = a2 * x2 + b2 * y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hd1 : a1 * (x1 - x2) + b1 * (y1 - y2) = 0 := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hd2 : a2 * (x1 - x2) + b2 * (y1 - y2) = 0 := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hx_prod : (a1 * b2 - a2 * b1) * (x1 - x2) = 0 := by
    calc
      (a1 * b2 - a2 * b1) * (x1 - x2)
          = b2 * (a1 * (x1 - x2) + b1 * (y1 - y2))
            - b1 * (a2 * (x1 - x2) + b2 * (y1 - y2)) := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add]
            have hcancel : b2 * (b1 * (y1 - y2)) = b1 * (b2 * (y1 - y2)) := by ac_rfl
            have h1 : b2 * (a1 * (x1 - x2)) = a1 * b2 * (x1 - x2) := by ac_rfl
            have h2 : b1 * (a2 * (x1 - x2)) = a2 * b1 * (x1 - x2) := by ac_rfl
            rw [h1, h2, hcancel]
            omega
      _ = b2 * 0 - b1 * 0 := by rw [hd1, hd2]
      _ = 0 := by omega
  have hy_prod : (a1 * b2 - a2 * b1) * (y1 - y2) = 0 := by
    calc
      (a1 * b2 - a2 * b1) * (y1 - y2)
          = a1 * (a2 * (x1 - x2) + b2 * (y1 - y2))
            - a2 * (a1 * (x1 - x2) + b1 * (y1 - y2)) := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add]
            have hcancel : a1 * (a2 * (x1 - x2)) = a2 * (a1 * (x1 - x2)) := by ac_rfl
            have h1 : a1 * (b2 * (y1 - y2)) = a1 * b2 * (y1 - y2) := by ac_rfl
            have h2 : a2 * (b1 * (y1 - y2)) = a2 * b1 * (y1 - y2) := by ac_rfl
            rw [h1, h2, hcancel]
            omega
      _ = a1 * 0 - a2 * 0 := by rw [hd2, hd1]
      _ = 0 := by omega
  have hx : x1 = x2 := by
    rcases Int.mul_eq_zero.mp hx_prod with hz | hdx
    · exact absurd hz hdet
    · omega
  have hy : y1 = y2 := by
    rcases Int.mul_eq_zero.mp hy_prod with hz | hdy
    · exact absurd hz hdet
    · omega
  exact ⟨hx, hy⟩

-- M4_05b: Cleared-denominator rational Cramer reconstruction and uniqueness
theorem paired_projection_rational_cramer
    (a1 b1 a2 b2 L1 L2 p q r s : Int)
    (_hdet : a1 * b2 - a2 * b1 ≠ 0)
    (hq : q ≠ 0) (hs : s ≠ 0)
    (h1 : a1 * p * s + b1 * r * q = L1 * q * s)
    (h2 : a2 * p * s + b2 * r * q = L2 * q * s) :
    let d : Int := a1 * b2 - a2 * b1
    let x_num : Int := b2 * L1 - b1 * L2
    let y_num : Int := a1 * L2 - a2 * L1
    (a1 * x_num + b1 * y_num = d * L1) ∧
    (a2 * x_num + b2 * y_num = d * L2) ∧
    (p * d = x_num * q) ∧
    (r * d = y_num * s) := by
  intro d x_num y_num
  have hc1 : a1 * x_num + b1 * y_num = d * L1 := by
    dsimp [d, x_num, y_num]
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
    have h1a : a1 * (b2 * L1) = a1 * b2 * L1 := by ac_rfl
    have h1b : a1 * (b1 * L2) = b1 * (a1 * L2) := by ac_rfl
    have h1c : b1 * (a2 * L1) = a2 * b1 * L1 := by ac_rfl
    rw [h1a, h1b, h1c]
    omega
  have hc2 : a2 * x_num + b2 * y_num = d * L2 := by
    dsimp [d, x_num, y_num]
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
    have h2a : a2 * (b2 * L1) = b2 * (a2 * L1) := by ac_rfl
    have h2b : a2 * (b1 * L2) = a2 * b1 * L2 := by ac_rfl
    have h2c : b2 * (a1 * L2) = a1 * b2 * L2 := by ac_rfl
    rw [h2a, h2b, h2c]
    omega
  have hqs : q * s ≠ 0 := Int.mul_ne_zero hq hs
  have hp_qs : (q * s) * (p * d - x_num * q) = 0 := by
    have hs1 : s * (p * d - x_num * q) = s * p * d - s * (x_num * q) := by
      rw [Int.mul_sub]
      ac_rfl
    have hpd_exp : p * s * d = b2 * (a1 * p * s + b1 * r * q) - b1 * (a2 * p * s + b2 * r * q) := by
      dsimp [d]
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have ha : b2 * (a1 * p * s) = p * s * (a1 * b2) := by ac_rfl
      have hb : b2 * (b1 * r * q) = b1 * (b2 * r * q) := by ac_rfl
      have hc : b1 * (a2 * p * s) = p * s * (a2 * b1) := by ac_rfl
      rw [ha, hb, hc]
      omega
    have hpd_L : p * s * d = (b2 * L1 - b1 * L2) * q * s := by
      rw [hpd_exp, h1, h2]
      rw [Int.sub_mul, Int.sub_mul]
      have hl1 : b2 * (L1 * q * s) = b2 * L1 * q * s := by ac_rfl
      have hl2 : b1 * (L2 * q * s) = b1 * L2 * q * s := by ac_rfl
      rw [hl1, hl2]
    have hps_eq : p * s * d = x_num * q * s := by
      dsimp [x_num]
      exact hpd_L
    have hfull : (q * s) * (p * d - x_num * q) = q * (p * s * d - x_num * q * s) := by
      have ha1 : q * s * (p * d) = q * (p * s * d) := by ac_rfl
      have ha2 : q * s * (x_num * q) = q * (x_num * q * s) := by ac_rfl
      rw [Int.mul_sub, ha1, ha2, ← Int.mul_sub]
    rw [hfull, hps_eq, Int.sub_self, Int.mul_zero]
  have hr_qs : (q * s) * (r * d - y_num * s) = 0 := by
    have hrd_exp : r * q * d = a1 * (a2 * p * s + b2 * r * q) - a2 * (a1 * p * s + b1 * r * q) := by
      dsimp [d]
      rw [Int.mul_sub, Int.mul_add, Int.mul_add]
      have ha : a1 * (a2 * p * s) = a2 * (a1 * p * s) := by ac_rfl
      have hb : a1 * (b2 * r * q) = r * q * (a1 * b2) := by ac_rfl
      have hc : a2 * (b1 * r * q) = r * q * (a2 * b1) := by ac_rfl
      rw [ha, hb, hc]
      omega
    have hrd_L : r * q * d = (a1 * L2 - a2 * L1) * q * s := by
      rw [hrd_exp, h2, h1]
      rw [Int.sub_mul, Int.sub_mul]
      have hl1 : a1 * (L2 * q * s) = a1 * L2 * q * s := by ac_rfl
      have hl2 : a2 * (L1 * q * s) = a2 * L1 * q * s := by ac_rfl
      rw [hl1, hl2]
    have hrq_eq : r * q * d = y_num * s * q := by
      have hc : y_num * q * s = y_num * s * q := by ac_rfl
      dsimp [y_num]
      rw [← hc]
      exact hrd_L
    have hfull : (q * s) * (r * d - y_num * s) = s * (r * q * d - y_num * s * q) := by
      have ha1 : q * s * (r * d) = s * (r * q * d) := by ac_rfl
      have ha2 : q * s * (y_num * s) = s * (y_num * s * q) := by ac_rfl
      rw [Int.mul_sub, ha1, ha2, ← Int.mul_sub]
    rw [hfull, hrq_eq, Int.sub_self, Int.mul_zero]
  have hp_eq : p * d = x_num * q := by
    rcases Int.mul_eq_zero.mp hp_qs with hqz | hdiff
    · exact absurd hqz hqs
    · omega
  have hr_eq : r * d = y_num * s := by
    rcases Int.mul_eq_zero.mp hr_qs with hqz | hdiff
    · exact absurd hqz hqs
    · omega
  exact ⟨hc1, hc2, hp_eq, hr_eq⟩

-- M4_06: Sum/difference shadow pair uniquely identifies (x, y)
theorem sum_diff_pair_identifies_both
    (x1 y1 x2 y2 : Int)
    (hs : x1 + y1 = x2 + y2)
    (hd : x1 - y1 = x2 - y2) :
    x1 = x2 ∧ y1 = y2 := by
  constructor <;> omega

-- M4_07: Full 5-sector log-sensitivity map equals matVec5 fiveSectorMat, is bijective, and has detMat fiveSectorMat = 1
theorem five_sector_jacobian_bijective_det_one :
    (detMat fiveSectorMat = 1) ∧
    (∀ u1 u2 uGW uK uQ : Int,
      matVec5 fiveSectorMat u1 u2 uGW uK uQ = fiveSectorObs u1 u2 uGW uK uQ) ∧
    (∀ u1 u2 uGW uK uQ : Int,
      let y := fiveSectorObs u1 u2 uGW uK uQ
      fiveSectorInv y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 = (u1, u2, uGW, uK, uQ)) ∧
    (∀ y1 y2 y3 y4 y5 : Int,
      let u := fiveSectorInv y1 y2 y3 y4 y5
      fiveSectorObs u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 = (y1, y2, y3, y4, y5)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro u1 u2 uGW uK uQ
    change (1 * u1 + 0 * u2 + 0 * uGW + 0 * uK + 0 * uQ,
            0 * u1 + 1 * u2 + 0 * uGW + 0 * uK + 0 * uQ,
            (-1) * u1 + 0 * u2 + 1 * uGW + 0 * uK + 0 * uQ,
            0 * u1 + 0 * u2 + 0 * uGW + 1 * uK + 0 * uQ,
            0 * u1 + 0 * u2 + 0 * uGW + 0 * uK + 1 * uQ) = (u1, u2, uGW - u1, uK, uQ)
    refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))))
  · intro u1 u2 uGW uK uQ
    dsimp [fiveSectorObs, fiveSectorInv]
    have hgw : uGW - u1 + u1 = uGW := by omega
    rw [hgw]
  · intro y1 y2 y3 y4 y5
    dsimp [fiveSectorObs, fiveSectorInv]
    have hgw : y3 + y1 - y1 = y3 := by omega
    rw [hgw]

theorem five_sector_jacobian_injective
    (u1 u2 uGW uK uQ v1 v2 vGW vK vQ : Int)
    (h : fiveSectorObs u1 u2 uGW uK uQ = fiveSectorObs v1 v2 vGW vK vQ) :
    u1 = v1 ∧ u2 = v2 ∧ uGW = vGW ∧ uK = vK ∧ uQ = vQ := by
  injection h with h1 hrest1
  injection hrest1 with h2 hrest2
  injection hrest2 with h3 hrest3
  injection hrest3 with h4 h5
  refine ⟨h1, h2, ?_, h4, h5⟩
  omega

-- M4_08: Exact kernel characterization of redundant eta_3 map (rank 4, free uGW coordinate)
theorem redundant_eta3_exact_kernel_char
    (u1 u2 uGW uK uQ v1 v2 vGW vK vQ : Int) :
    redundantEta3Obs u1 u2 uGW uK uQ = redundantEta3Obs v1 v2 vGW vK vQ ↔
    (u1 = v1 ∧ u2 = v2 ∧ uK = vK ∧ uQ = vQ) := by
  constructor
  · intro h
    unfold redundantEta3Obs at h
    injection h with h1 hrest1
    injection hrest1 with h2 hrest2
    injection hrest2 with _h3 hrest3
    injection hrest3 with h4 h5
    exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩
    unfold redundantEta3Obs
    subst h1; subst h2; subst h4; subst h5
    rfl

theorem redundant_eta3_kernel_nontrivial :
    ∃ uGW vGW : Int, uGW ≠ vGW ∧
      redundantEta3Obs 0 0 uGW 0 0 = redundantEta3Obs 0 0 vGW 0 0 := by
  refine ⟨0, 1, by omega, rfl⟩

-- M4_09: Singular 2x2 projection yields explicit nonzero kernel vector (b1, -a1)
theorem singular_projection_has_nonzero_kernel
    (a1 b1 a2 b2 : Int)
    (hdet : a1 * b2 - a2 * b1 = 0)
    (hnz : a1 ≠ 0 ∨ b1 ≠ 0) :
    (b1 ≠ 0 ∨ -a1 ≠ 0) ∧
    (a1 * b1 + b1 * (-a1) = 0) ∧
    (a2 * b1 + b2 * (-a1) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hnz with ha | hb
    · right; omega
    · left; exact hb
  · have h : b1 * (-a1) = -(a1 * b1) := by
      rw [Int.mul_neg]
      ac_rfl
    omega
  · have heq : a1 * b2 = a2 * b1 := by omega
    have h2 : a2 * b1 + b2 * (-a1) = a2 * b1 - a1 * b2 := by
      rw [Int.mul_neg]
      have hc : b2 * a1 = a1 * b2 := by ac_rfl
      rw [hc]
      omega
    omega

-- =====================================================================
-- 9 Dedicated Negative Controls (1-to-1 with M4_01..M4_09, all signed Int)
-- =====================================================================

-- NC1 (M4_01): Common positive scale ambiguity preserves all ratios across distinct speed triples
theorem neg_ctrl_common_scale_ambiguity :
    let cEM1 : Int := 3
    let cSR1 : Int := 2
    let cE1 : Int := 5
    let cEM2 : Int := 6
    let cSR2 : Int := 4
    let cE2 : Int := 10
    (cEM1 ≠ cEM2) ∧
    (cEM1 * cSR2 = cEM2 * cSR1) ∧
    (cSR1 * cE2 = cSR2 * cE1) ∧
    (cE1 * cEM2 = cE2 * cEM1) := by
  decide

-- NC2 (M4_02): Single ratio eta_3 = 1/(eta_1*eta_2) cannot distinguish distinct (eta_1, eta_2) pairs
theorem neg_ctrl_single_ratio_underdetermined :
    let e1a_n : Int := 3
    let e1a_d : Int := 2
    let e2a_n : Int := 5
    let e2a_d : Int := 9
    let e1b_n : Int := 5
    let e1b_d : Int := 4
    let e2b_n : Int := 2
    let e2b_d : Int := 3
    (e1a_n * e2a_n) * (e1b_d * e2b_d) = (e1b_n * e2b_n) * (e1a_d * e2a_d) ∧
    e1a_n * e1b_d ≠ e1b_n * e1a_d := by
  decide

-- NC3 (M4_03): Linear truncation hides quadratic residual at x = 0 even when delta != 0
theorem neg_ctrl_finite_order_masks_residual :
    let c0 : Int := 1
    let c1 : Int := 2
    let delta : Int := 5
    (delta ≠ 0) ∧ (polyExact c0 c1 delta 0 = polyLin c0 c1 0) := by
  decide

-- NC4 (M4_04): Evaluating at nonzero x = 2 exposes quadratic residual 20 != 0
theorem neg_ctrl_higher_order_separates_at_nonzero :
    let c0 : Int := 1
    let c1 : Int := 2
    let delta : Int := 5
    let x : Int := 2
    (polyExact c0 c1 delta x - polyLin c0 c1 x = 20) ∧
    (polyLin c0 c1 x ≠ polyExact c0 c1 delta x) := by
  decide

-- NC5 (M4_05): Singular paired projection (det = 0) conflates distinct (x, y) states
theorem neg_ctrl_singular_paired_projection :
    let a1 : Int := 2
    let b1 : Int := 4
    let a2 : Int := 3
    let b2 : Int := 6
    let x1 : Int := 1
    let y1 : Int := 1
    let x2 : Int := 5
    let y2 : Int := -1
    (a1 * b2 - a2 * b1 = 0) ∧
    (a1 * x1 + b1 * y1 = a1 * x2 + b1 * y2) ∧
    (a2 * x1 + b2 * y1 = a2 * x2 + b2 * y2) ∧
    (x1 ≠ x2) := by
  decide

-- NC6 (M4_06): Individual sum and individual diff channels are each blind, while paired (sum, diff) separates
theorem neg_ctrl_sum_diff_individual_blind :
    let x1 : Int := 2
    let y1 : Int := 5
    let x2 : Int := 4
    let y2 : Int := 3
    let x3 : Int := 4
    let y3 : Int := 7
    (x1 + y1 = x2 + y2) ∧ (x1 - y1 ≠ x2 - y2) ∧
    (x1 - y1 = x3 - y3) ∧ (x1 + y1 ≠ x3 + y3) := by
  decide

-- NC7 (M4_07): Full 5-sector Jacobian detects uGW perturbation (no blind direction)
theorem neg_ctrl_five_sector_perturbation_detected :
    let u1 : Int := 1
    let u2 : Int := 2
    let uGW1 : Int := 0
    let uGW2 : Int := 7
    let uK : Int := 3
    let uQ : Int := 4
    fiveSectorObs u1 u2 uGW1 uK uQ ≠ fiveSectorObs u1 u2 uGW2 uK uQ := by
  decide

-- NC8 (M4_08): Redundant eta_3 observable conflates distinct uGW values (rank drops to 4)
theorem neg_ctrl_redundant_eta3_drops_rank :
    let u1 : Int := 1
    let u2 : Int := 2
    let uGW1 : Int := 0
    let uGW2 : Int := 7
    let uK : Int := 3
    let uQ : Int := 4
    redundantEta3Obs u1 u2 uGW1 uK uQ = redundantEta3Obs u1 u2 uGW2 uK uQ ∧
    uGW1 ≠ uGW2 := by
  decide

-- NC9 (M4_09): Explicit nonzero kernel shift (4, -2) leaves singular projections unchanged
theorem neg_ctrl_singular_kernel_shift :
    let a1 : Int := 2
    let b1 : Int := 4
    let a2 : Int := 3
    let b2 : Int := 6
    let dx : Int := b1
    let dy : Int := -a1
    (dx ≠ 0) ∧
    (a1 * dx + b1 * dy = 0) ∧
    (a2 * dx + b2 * dy = 0) := by
  decide

end AetherJointObs

#print axioms AetherJointObs.partial_closure_scale_invariant
#print axioms AetherJointObs.joint_two_ratios_determine_triple
#print axioms AetherJointObs.finite_order_truncation_hides_higher_term
#print axioms AetherJointObs.exact_eval_separates_truncation
#print axioms AetherJointObs.paired_projection_injective_of_det_ne_zero
#print axioms AetherJointObs.paired_projection_rational_cramer
#print axioms AetherJointObs.sum_diff_pair_identifies_both
#print axioms AetherJointObs.five_sector_jacobian_bijective_det_one
#print axioms AetherJointObs.five_sector_jacobian_injective
#print axioms AetherJointObs.redundant_eta3_exact_kernel_char
#print axioms AetherJointObs.redundant_eta3_kernel_nontrivial
#print axioms AetherJointObs.singular_projection_has_nonzero_kernel
#print axioms AetherJointObs.neg_ctrl_common_scale_ambiguity
#print axioms AetherJointObs.neg_ctrl_single_ratio_underdetermined
#print axioms AetherJointObs.neg_ctrl_finite_order_masks_residual
#print axioms AetherJointObs.neg_ctrl_higher_order_separates_at_nonzero
#print axioms AetherJointObs.neg_ctrl_singular_paired_projection
#print axioms AetherJointObs.neg_ctrl_sum_diff_individual_blind
#print axioms AetherJointObs.neg_ctrl_five_sector_perturbation_detected
#print axioms AetherJointObs.neg_ctrl_redundant_eta3_drops_rank
#print axioms AetherJointObs.neg_ctrl_singular_kernel_shift
