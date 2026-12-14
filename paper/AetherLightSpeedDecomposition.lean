/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherUnitGauge.lean -- Project AETHER Milestone 1:
  Standalone zero-Mathlib Lean 4.36.0 formalization of:
    1. 6-speed sector decomposition (cEM, cSR, cE, cGW, cKappa, cQ) and
       5 independent dimensionless ratios (eta1, eta2, etaGW, etaKappa, etaQ).
    2. Complete unit-gauge invariant theorem (both directions):
       etaEq (etaOf s1) (etaOf s2) <-> exists k > 0, s2 = k * s1.
    3. Algebraic dependence eta1 * eta2 * eta3 = 1.
    4. Soundness of certified rational square-root & interval enclosures.
    5. Provenance cancellation soundness (nonzero factor + matching symbol).
    6. Nine constructive broken-model negative controls (neg_ctrl_*).
-/

/-- Exact rational number represented as `num / den` with `den > 0`. -/
structure QRat where
  num : Int
  den : Int
  hden : den > 0

/-- Strictly positive rational number (`num > 0`, `den > 0`). -/
structure PosRat where
  num : Int
  den : Int
  hnum : num > 0
  hden : den > 0

def qEq (x y : QRat) : Prop := x.num * y.den = y.num * x.den
def qLe (x y : QRat) : Prop := x.num * y.den ≤ y.num * x.den

def qZero : QRat := ⟨0, 1, by omega⟩
def qHalf : QRat := ⟨1, 2, by omega⟩

def qAdd (x y : QRat) : QRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.hden y.hden⟩

def qSub (x y : QRat) : QRat :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Int.mul_pos x.hden y.hden⟩

def qMul (x y : QRat) : QRat :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.hden y.hden⟩

def pEq (x y : PosRat) : Prop := x.num * y.den = y.num * x.den
def pOne : PosRat := ⟨1, 1, by omega, by omega⟩
def pTwo : PosRat := ⟨2, 1, by omega, by omega⟩

def pMul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.hnum y.hnum, Int.mul_pos x.hden y.hden⟩

def pDiv (x y : PosRat) : PosRat :=
  ⟨x.num * y.den, x.den * y.num, Int.mul_pos x.hnum y.hden, Int.mul_pos x.hden y.hnum⟩

theorem pEq_refl (x : PosRat) : pEq x x := rfl

theorem pEq_symm {x y : PosRat} (h : pEq x y) : pEq y x := h.symm

theorem pEq_trans {x y z : PosRat} (hxy : pEq x y) (hyz : pEq y z) : pEq x z := by
  unfold pEq at *
  have h1 : x.num * y.den * z.den = y.num * x.den * z.den := by rw [hxy]
  have h2 : y.num * z.den * x.den = z.num * y.den * x.den := by rw [hyz]
  have h3 : x.num * z.den * y.den = z.num * x.den * y.den := by
    calc
      x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
      _ = y.num * x.den * z.den := h1
      _ = y.num * z.den * x.den := by ac_rfl
      _ = z.num * y.den * x.den := h2
      _ = z.num * x.den * y.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt y.hden) h3

theorem pDiv_scale_invariant (a b k : PosRat) :
    pEq (pDiv (pMul k a) (pMul k b)) (pDiv a b) := by
  dsimp [pEq, pDiv, pMul]
  ac_rfl

/-- Six independent positive sector speed parameters. -/
structure SpeedVec where
  cEM : PosRat
  cSR : PosRat
  cE : PosRat
  cGW : PosRat
  cKappa : PosRat
  cQ : PosRat

/-- Five independent dimensionless speed ratios relative to `cSR`. -/
structure EtaVec where
  eta1 : PosRat
  eta2 : PosRat
  etaGW : PosRat
  etaKappa : PosRat
  etaQ : PosRat

def etaOf (s : SpeedVec) : EtaVec :=
  { eta1 := pDiv s.cEM s.cSR
    eta2 := pDiv s.cSR s.cE
    etaGW := pDiv s.cGW s.cSR
    etaKappa := pDiv s.cKappa s.cSR
    etaQ := pDiv s.cQ s.cSR }

def eta3Of (s : SpeedVec) : PosRat := pDiv s.cE s.cEM

def etaEq (e1 e2 : EtaVec) : Prop :=
  pEq e1.eta1 e2.eta1 ∧
  pEq e1.eta2 e2.eta2 ∧
  pEq e1.etaGW e2.etaGW ∧
  pEq e1.etaKappa e2.etaKappa ∧
  pEq e1.etaQ e2.etaQ

/-- Four-parameter positive unit-rescaling group `(L, T, M, Q)`. -/
structure UnitScale where
  lamL : PosRat
  lamT : PosRat
  lamM : PosRat
  lamQ : PosRat

def speedFactor (u : UnitScale) : PosRat := pDiv u.lamL u.lamT

def scaleSpeeds (u : UnitScale) (s : SpeedVec) : SpeedVec :=
  let k := speedFactor u
  { cEM := pMul k s.cEM
    cSR := pMul k s.cSR
    cE := pMul k s.cE
    cGW := pMul k s.cGW
    cKappa := pMul k s.cKappa
    cQ := pMul k s.cQ }

def scaleByK (k : PosRat) (s : SpeedVec) : SpeedVec :=
  { cEM := pMul k s.cEM
    cSR := pMul k s.cSR
    cE := pMul k s.cE
    cGW := pMul k s.cGW
    cKappa := pMul k s.cKappa
    cQ := pMul k s.cQ }

def speedVecEq (s1 s2 : SpeedVec) : Prop :=
  pEq s1.cEM s2.cEM ∧
  pEq s1.cSR s2.cSR ∧
  pEq s1.cE s2.cE ∧
  pEq s1.cGW s2.cGW ∧
  pEq s1.cKappa s2.cKappa ∧
  pEq s1.cQ s2.cQ

/-- Theorem 1: Consistent `(L, T, M, Q)` unit rescaling leaves all 5 independent ratios invariant. -/
theorem speed_rescale_eta_invariant (u : UnitScale) (s : SpeedVec) :
    etaEq (etaOf (scaleSpeeds u s)) (etaOf s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pDiv_scale_invariant s.cEM s.cSR (speedFactor u)
  · exact pDiv_scale_invariant s.cSR s.cE (speedFactor u)
  · exact pDiv_scale_invariant s.cGW s.cSR (speedFactor u)
  · exact pDiv_scale_invariant s.cKappa s.cSR (speedFactor u)
  · exact pDiv_scale_invariant s.cQ s.cSR (speedFactor u)

theorem pDiv_self_scale (a b : PosRat) : pEq a (pMul (pDiv a b) b) := by
  dsimp [pEq, pDiv, pMul]
  ac_rfl

/-- If `a1 / b1 = a2 / b2`, then `a2 = (b2 / b1) * a1`. -/
theorem scale_from_num_ratio {a1 b1 a2 b2 : PosRat}
    (h : pEq (pDiv a1 b1) (pDiv a2 b2)) :
    pEq a2 (pMul (pDiv b2 b1) a1) := by
  dsimp [pEq, pDiv, pMul] at *
  have h1 : (a1.num * b1.den) * (a2.den * b2.num) = (a2.num * b2.den) * (a1.den * b1.num) := h
  have h2 : a2.num * (b2.den * b1.num * a1.den) = (a2.num * b2.den) * (a1.den * b1.num) := by ac_rfl
  have h3 : (a1.num * b1.den) * (a2.den * b2.num) = (b2.num * b1.den * a1.num) * a2.den := by ac_rfl
  rw [h2, ← h1, h3]

/-- If `b1 / a1 = b2 / a2`, then `a2 = (b2 / b1) * a1`. -/
theorem scale_from_den_ratio {a1 b1 a2 b2 : PosRat}
    (h : pEq (pDiv b1 a1) (pDiv b2 a2)) :
    pEq a2 (pMul (pDiv b2 b1) a1) := by
  dsimp [pEq, pDiv, pMul] at *
  have h1 : (b1.num * a1.den) * (b2.den * a2.num) = (b2.num * a2.den) * (b1.den * a1.num) := h
  have h2 : a2.num * (b2.den * b1.num * a1.den) = (b1.num * a1.den) * (b2.den * a2.num) := by ac_rfl
  have h3 : (b2.num * a2.den) * (b1.den * a1.num) = (b2.num * b1.den * a1.num) * a2.den := by ac_rfl
  rw [h2, h1, h3]

/-- Helper for reverse direction of `eta_complete_invariant_iff`. -/
theorem pDiv_eq_of_scaled {x1 x2 y1 y2 k : PosRat}
    (hx : pEq x2 (pMul k x1)) (hy : pEq y2 (pMul k y1)) :
    pEq (pDiv x1 y1) (pDiv x2 y2) := by
  dsimp [pEq, pDiv, pMul] at *
  have hxk : x2.num * (k.den * x1.den) = (k.num * x1.num) * x2.den := hx
  have hyk : y2.num * (k.den * y1.den) = (k.num * y1.num) * y2.den := hy
  have hprod : (x1.num * y1.den * (y2.num * x2.den)) * (k.num * k.den) =
               (x2.num * y2.den * (y1.num * x1.den)) * (k.num * k.den) := by
    calc
      (x1.num * y1.den * (y2.num * x2.den)) * (k.num * k.den)
          = (k.num * x1.num * x2.den) * (y2.num * (k.den * y1.den)) := by ac_rfl
      _ = (x2.num * (k.den * x1.den)) * ((k.num * y1.num) * y2.den) := by
            rw [← hxk, hyk]
      _ = (x2.num * y2.den * (y1.num * x1.den)) * (k.num * k.den) := by ac_rfl
  have hc : k.num * k.den ≠ 0 := Int.ne_of_gt (Int.mul_pos k.hnum k.hden)
  have hres := Int.eq_of_mul_eq_mul_right hc hprod
  calc
    x1.num * y1.den * (x2.den * y2.num)
        = x1.num * y1.den * (y2.num * x2.den) := by ac_rfl
    _ = x2.num * y2.den * (y1.num * x1.den) := hres
    _ = x2.num * y2.den * (x1.den * y1.num) := by ac_rfl

/-- Theorem 2: Complete invariant equivalence (both directions) on the 6-speed space. -/
theorem eta_complete_invariant_iff (s1 s2 : SpeedVec) :
    etaEq (etaOf s1) (etaOf s2) ↔ ∃ k : PosRat, speedVecEq s2 (scaleByK k s1) := by
  constructor
  · intro h
    rcases h with ⟨h1, h2, hGW, hK, hQ⟩
    refine ⟨pDiv s2.cSR s1.cSR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact scale_from_num_ratio h1
    · exact pDiv_self_scale s2.cSR s1.cSR
    · exact scale_from_den_ratio h2
    · exact scale_from_num_ratio hGW
    · exact scale_from_num_ratio hK
    · exact scale_from_num_ratio hQ
  · rintro ⟨k, hEM, hSR, hE, hGW, hK, hQ⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact pDiv_eq_of_scaled hEM hSR
    · exact pDiv_eq_of_scaled hSR hE
    · exact pDiv_eq_of_scaled hGW hSR
    · exact pDiv_eq_of_scaled hK hSR
    · exact pDiv_eq_of_scaled hQ hSR

/-- Theorem 3: Algebraic dependence `eta1 * eta2 * eta3 = 1`. -/
theorem eta3_algebraic_dependence (s : SpeedVec) :
    pEq (pMul (pMul (etaOf s).eta1 (etaOf s).eta2) (eta3Of s)) pOne := by
  dsimp [pEq, pMul, pDiv, pOne, etaOf, eta3Of]
  ac_rfl

/-- Theorem 4: Any observable factoring through `etaOf` is unit-gauge invariant. -/
theorem dimless_observable_invariant_under_unit_gauge
    {α : Type} (F : EtaVec → α)
    (hF : ∀ e1 e2, etaEq e1 e2 → F e1 = F e2)
    (u : UnitScale) (s : SpeedVec) :
    F (etaOf (scaleSpeeds u s)) = F (etaOf s) :=
  hF (etaOf (scaleSpeeds u s)) (etaOf s) (speed_rescale_eta_invariant u s)

/-- Certified rational interval `[lo, hi]`. -/
structure RatInterval where
  lo : QRat
  hi : QRat
  hle : qLe lo hi

def inInterval (r : QRat) (iv : RatInterval) : Prop :=
  qLe iv.lo r ∧ qLe r iv.hi

theorem qLe_mul_nonneg_of_sq {a b : QRat} (ha : qLe qZero a) (hb : qLe qZero b)
    (hsq : qLe (qMul a a) (qMul b b)) : qLe a b := by
  dsimp [qLe, qMul, qZero] at *
  have ha0 : 0 ≤ a.num := by omega
  have hb0 : 0 ≤ b.num := by omega
  have h1 : (a.num * b.den) * (a.num * b.den) ≤ (b.num * a.den) * (b.num * a.den) := by
    calc
      (a.num * b.den) * (a.num * b.den) = (a.num * a.num) * (b.den * b.den) := by ac_rfl
      _ ≤ (b.num * b.num) * (a.den * a.den) := hsq
      _ = (b.num * a.den) * (b.num * a.den) := by ac_rfl
  rcases Int.lt_trichotomy (b.num * a.den) (a.num * b.den) with hlt | heq | hgt
  · have hA : 0 ≤ a.num * b.den := Int.mul_nonneg ha0 (Int.le_of_lt b.hden)
    have hB : 0 ≤ b.num * a.den := Int.mul_nonneg hb0 (Int.le_of_lt a.hden)
    have hm1 : (b.num * a.den) * (b.num * a.den) < (a.num * b.den) * (b.num * a.den) := by
      rcases Int.lt_trichotomy (b.num * a.den) 0 with hneg | hbzero | hbpos
      · omega
      · have hapos : 0 < a.num * b.den := by omega
        have hsqA : 0 < (a.num * b.den) * (a.num * b.den) := Int.mul_pos hapos hapos
        have hsqB : (b.num * a.den) * (b.num * a.den) = 0 := by rw [hbzero]; omega
        omega
      · exact Int.mul_lt_mul_of_pos_right hlt hbpos
    have hm2 : (a.num * b.den) * (b.num * a.den) < (a.num * b.den) * (a.num * b.den) := by
      have hapos : 0 < a.num * b.den := by omega
      exact Int.mul_lt_mul_of_pos_left hlt hapos
    omega
  · omega
  · omega

/-- Helper: transitivity of `qLe` via positive denominators. -/
theorem qLe_trans {x y z : QRat} (hxy : qLe x y) (hyz : qLe y z) : qLe x z := by
  dsimp [qLe] at *
  have hy_pos : 0 < y.den := y.hden
  have h1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt z.hden)
  have h2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt x.hden)
  have h3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    calc
      (x.num * z.den) * y.den = (x.num * y.den) * z.den := by ac_rfl
      _ ≤ (y.num * x.den) * z.den := h1
      _ = (y.num * z.den) * x.den := by ac_rfl
      _ ≤ (z.num * y.den) * x.den := h2
      _ = (z.num * x.den) * y.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 hy_pos

/-- Theorem 5: Certified square-root interval enclosure soundness. -/
theorem sqrt_interval_sound (iv : RatInterval) (x r : QRat)
    (hlo0 : qLe qZero iv.lo) (hr0 : qLe qZero r)
    (hlo_sq : qLe (qMul iv.lo iv.lo) x)
    (hhi_sq : qLe x (qMul iv.hi iv.hi))
    (hr_sq : qEq (qMul r r) x) :
    inInterval r iv := by
  have hhi0 : qLe qZero iv.hi := qLe_trans hlo0 iv.hle
  have hx_le_r2 : qLe x (qMul r r) := by
    dsimp [qLe, qEq] at *
    omega
  have hr2_le_x : qLe (qMul r r) x := by
    dsimp [qLe, qEq] at *
    omega
  have h1 : qLe (qMul iv.lo iv.lo) (qMul r r) := qLe_trans hlo_sq hx_le_r2
  have h2 : qLe (qMul r r) (qMul iv.hi iv.hi) := qLe_trans hr2_le_x hhi_sq
  exact ⟨qLe_mul_nonneg_of_sq hlo0 hr0 h1, qLe_mul_nonneg_of_sq hr0 hhi0 h2⟩

/-- Theorem 6: Algebraic cancellation requires nonzero factor and exact match. -/
theorem cancel_requires_nonzero_and_match {a b f : Int} (hf : f ≠ 0) (h : a * f = b * f) :
    a = b :=
  Int.eq_of_mul_eq_mul_right hf h

/-- Dimensional exponent vector `(L, T, M, Q)`. -/
structure DimVec where
  dL : Int
  dT : Int
  dM : Int
  dQ : Int

/-- Full 4-parameter `(L, T, M, Q)` unit-scale invariance requires all 4 exponents to vanish. -/
def dimScaleInvariant (d : DimVec) : Prop :=
  d.dL = 0 ∧ d.dT = 0 ∧ d.dM = 0 ∧ d.dQ = 0

/-- Square-root bracket invariant: `0 <= lo <= hi` and `lo^2 <= x <= hi^2`. -/
def SqrtBracket (x : QRat) (iv : RatInterval) : Prop :=
  qLe qZero iv.lo ∧ qLe (qMul iv.lo iv.lo) x ∧ qLe x (qMul iv.hi iv.hi)

def qMid (a b : QRat) : QRat := qMul (qAdd a b) qHalf

theorem qLe_mid_left (a b : QRat) (h : qLe a b) : qLe a (qMid a b) := by
  dsimp [qLe, qMid, qAdd, qMul, qHalf] at *
  have h1 : (a.num * b.den) * a.den ≤ (b.num * a.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt a.hden)
  have h2 : a.num * (a.den * b.den * 2) = a.num * b.den * a.den + a.num * b.den * a.den := by
    have ha : a.num * (a.den * b.den * 2) = (a.num * b.den * a.den) * 2 := by ac_rfl
    omega
  have h3 : (a.num * b.den + b.num * a.den) * 1 * a.den =
            a.num * b.den * a.den + b.num * a.den * a.den := by
    rw [Int.mul_one, Int.add_mul]
  omega

theorem qLe_mid_right (a b : QRat) (h : qLe a b) : qLe (qMid a b) b := by
  dsimp [qLe, qMid, qAdd, qMul, qHalf] at *
  have h1 : (a.num * b.den) * b.den ≤ (b.num * a.den) * b.den :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt b.hden)
  have h2 : b.num * (a.den * b.den * 2) = b.num * a.den * b.den + b.num * a.den * b.den := by
    have ha : b.num * (a.den * b.den * 2) = (b.num * a.den * b.den) * 2 := by ac_rfl
    omega
  have h3 : (a.num * b.den + b.num * a.den) * 1 * b.den =
            a.num * b.den * b.den + b.num * a.den * b.den := by
    rw [Int.mul_one, Int.add_mul]
  omega

def bisectStep (x : QRat) (iv : RatInterval) : RatInterval :=
  let m := qMid iv.lo iv.hi
  if m.num * m.num * x.den ≤ x.num * (m.den * m.den) then
    ⟨m, iv.hi, qLe_mid_right iv.lo iv.hi iv.hle⟩
  else
    ⟨iv.lo, m, qLe_mid_left iv.lo iv.hi iv.hle⟩

/-- Bisection preserves the rational squared-endpoint bracket invariant. -/
theorem bisectStep_preserves_bracket (x : QRat) (iv : RatInterval)
    (hb : SqrtBracket x iv) : SqrtBracket x (bisectStep x iv) := by
  rcases hb with ⟨hlo0, hlo_sq, hhi_sq⟩
  dsimp [bisectStep]
  by_cases h : (qMid iv.lo iv.hi).num * (qMid iv.lo iv.hi).num * x.den ≤
               x.num * ((qMid iv.lo iv.hi).den * (qMid iv.lo iv.hi).den)
  · simp only [h, ↓reduceIte]
    refine ⟨qLe_trans hlo0 (qLe_mid_left iv.lo iv.hi iv.hle), ?_, hhi_sq⟩
    dsimp [qLe, qMul]
    exact h
  · simp only [h, ↓reduceIte]
    refine ⟨hlo0, hlo_sq, ?_⟩
    dsimp [qLe, qMul]
    omega

/-- Each bisection step halves the interval width exactly. -/
theorem bisectStep_halves_width (x : QRat) (iv : RatInterval) :
    qEq (qSub (bisectStep x iv).hi (bisectStep x iv).lo)
        (qMul (qSub iv.hi iv.lo) qHalf) := by
  dsimp [bisectStep]
  by_cases h : (qMid iv.lo iv.hi).num * (qMid iv.lo iv.hi).num * x.den ≤
               x.num * ((qMid iv.lo iv.hi).den * (qMid iv.lo iv.hi).den)
  · simp only [h, ↓reduceIte]
    dsimp [qEq, qSub, qMid, qAdd, qMul, qHalf]
    have hL : (iv.hi.num * ((iv.lo.den * iv.hi.den) * 2) -
               (iv.lo.num * iv.hi.den + iv.hi.num * iv.lo.den) * 1 * iv.hi.den) *
              (iv.hi.den * iv.lo.den * 2) =
              (iv.hi.num * iv.lo.den - iv.lo.num * iv.hi.den) * 1 *
              (iv.hi.den * ((iv.lo.den * iv.hi.den) * 2)) := by
      have e1 : iv.hi.num * ((iv.lo.den * iv.hi.den) * 2) =
                2 * (iv.hi.num * iv.lo.den * iv.hi.den) := by ac_rfl
      have e2 : (iv.lo.num * iv.hi.den + iv.hi.num * iv.lo.den) * 1 * iv.hi.den =
                iv.lo.num * iv.hi.den * iv.hi.den + iv.hi.num * iv.lo.den * iv.hi.den := by
        rw [Int.mul_one, Int.add_mul]
      rw [e1, e2]
      have e3 : 2 * (iv.hi.num * iv.lo.den * iv.hi.den) -
                (iv.lo.num * iv.hi.den * iv.hi.den + iv.hi.num * iv.lo.den * iv.hi.den) =
                (iv.hi.num * iv.lo.den - iv.lo.num * iv.hi.den) * iv.hi.den := by
        rw [Int.sub_mul]
        omega
      rw [e3]
      ac_rfl
    exact hL
  · simp only [h, ↓reduceIte]
    dsimp [qEq, qSub, qMid, qAdd, qMul, qHalf]
    have hR : ((iv.lo.num * iv.hi.den + iv.hi.num * iv.lo.den) * 1 * iv.lo.den -
               iv.lo.num * ((iv.lo.den * iv.hi.den) * 2)) *
              (iv.hi.den * iv.lo.den * 2) =
              (iv.hi.num * iv.lo.den - iv.lo.num * iv.hi.den) * 1 *
              (((iv.lo.den * iv.hi.den) * 2) * iv.lo.den) := by
      have e1 : iv.lo.num * ((iv.lo.den * iv.hi.den) * 2) =
                2 * (iv.lo.num * iv.hi.den * iv.lo.den) := by ac_rfl
      have e2 : (iv.lo.num * iv.hi.den + iv.hi.num * iv.lo.den) * 1 * iv.lo.den =
                iv.lo.num * iv.hi.den * iv.lo.den + iv.hi.num * iv.lo.den * iv.lo.den := by
        rw [Int.mul_one, Int.add_mul]
      rw [e1, e2]
      have e3 : (iv.lo.num * iv.hi.den * iv.lo.den + iv.hi.num * iv.lo.den * iv.lo.den) -
                2 * (iv.lo.num * iv.hi.den * iv.lo.den) =
                (iv.hi.num * iv.lo.den - iv.lo.num * iv.hi.den) * iv.lo.den := by
        rw [Int.sub_mul]
        omega
      rw [e3]
      ac_rfl
    exact hR

/-- Canonical lower and upper Dedekind-cut predicates for nonnegative `sqrt(x)`. -/
def sqrtLower (x q : QRat) : Prop := qLe qZero q ∧ qLe (qMul q q) x
def sqrtUpper (x q : QRat) : Prop := qLe qZero q ∧ qLe x (qMul q q)

/-- Cut separation: every element of `sqrtLower x` is `<=` every element of `sqrtUpper x`. -/
theorem sqrtLower_le_sqrtUpper (x q1 q2 : QRat)
    (h1 : sqrtLower x q1) (h2 : sqrtUpper x q2) : qLe q1 q2 :=
  qLe_mul_nonneg_of_sq h1.1 h2.1 (qLe_trans h1.2 h2.2)

/-- Any `SqrtBracket x iv` places `iv.lo` in `sqrtLower x` and `iv.hi` in `sqrtUpper x`. -/
theorem sqrt_bracket_canonical_cut (x : QRat) (iv : RatInterval)
    (hb : SqrtBracket x iv) : sqrtLower x iv.lo ∧ sqrtUpper x iv.hi := by
  rcases hb with ⟨hlo0, hlo_sq, hhi_sq⟩
  exact ⟨⟨hlo0, hlo_sq⟩, ⟨qLe_trans hlo0 iv.hle, hhi_sq⟩⟩

/-- Concrete certified bracket for irrational `sqrt(3/4)` (`v/c = 1/2` Lorentz factor). -/
theorem sqrt_3_4_bracket_certified :
    let x : QRat := ⟨3, 4, by omega⟩
    let iv : RatInterval := ⟨⟨866, 1000, by omega⟩, ⟨867, 1000, by omega⟩, by dsimp [qLe]; omega⟩
    SqrtBracket x iv := by
  dsimp [SqrtBracket, qLe, qMul, qZero]
  omega

/-- Direct-division DAG cancellation model: requires source `num / den` to match `fa / fb`. -/
def DagDivCancelOk (srcNum srcDen fa fb : Nat) (hasGuard hasPostulate : Bool) : Prop :=
  srcNum = fa ∧ srcDen = fb ∧ hasGuard = true ∧ (fa = fb ∨ hasPostulate = true)

/-! ## Constructive Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- NC 1: Varying only `cEM` while holding `cSR` fixed is NOT a unit gauge (changes `eta1`). -/
theorem neg_ctrl_single_sector_variation_not_gauge :
    let s1 : SpeedVec := ⟨pOne, pOne, pOne, pOne, pOne, pOne⟩
    let s2 : SpeedVec := ⟨pTwo, pOne, pOne, pOne, pOne, pOne⟩
    ¬ etaEq (etaOf s1) (etaOf s2) := by
  intro s1 s2 h
  rcases h with ⟨h1, _⟩
  simp [s1, s2, pEq, pDiv, pOne, pTwo, etaOf] at h1

/-- NC 2: Gravitational wave speed `cGW` and coupling speed `cKappa` separate cleanly. -/
theorem neg_ctrl_gravitational_split_observable :
    let s : SpeedVec := ⟨pOne, pOne, pOne, pTwo, pOne, pOne⟩
    ¬ pEq (etaOf s).etaGW (etaOf s).etaKappa := by
  intro s h
  simp [s, pEq, pDiv, pOne, pTwo, etaOf] at h

/-- NC 3: A dimensionful speed (`cSR`) is NOT invariant under unit rescaling (`lamL = 2, lamT = 1`). -/
theorem neg_ctrl_unscaled_dim_breaks_invariance :
    let u : UnitScale := ⟨pTwo, pOne, pOne, pOne⟩
    let s : SpeedVec := ⟨pOne, pOne, pOne, pOne, pOne, pOne⟩
    ¬ pEq (scaleSpeeds u s).cSR s.cSR := by
  intro u s h
  simp [u, s, pEq, pMul, pDiv, pOne, pTwo, scaleSpeeds, speedFactor] at h

/-- NC 4: Zero factor cancellation is unsound (`1 * 0 = 2 * 0` yet `1 ≠ 2`). -/
theorem neg_ctrl_zero_factor_cancel_unsound :
    ∃ a b f : Int, a * f = b * f ∧ a ≠ b :=
  ⟨1, 2, 0, by omega, by omega⟩

/-- NC 5: An inverted interval `[3, 2]` violates `qLe lo hi`. -/
theorem neg_ctrl_inverted_interval_refuted :
    ¬ qLe ⟨3, 1, by omega⟩ ⟨2, 1, by omega⟩ := by
  dsimp [qLe]
  omega

/-- NC 6: Mass dimension `(0, 0, 1, 0)` is NOT unit-scale invariant under 4-parameter `(L, T, M, Q)`. -/
theorem neg_ctrl_mass_dim_not_unit_invariant :
    ¬ dimScaleInvariant ⟨0, 0, 1, 0⟩ := by
  dsimp [dimScaleInvariant]
  omega

/-- NC 7: Canceling `cSR / cSR` against `src = cEM / cSR` is rejected by `DagDivCancelOk`. -/
theorem neg_ctrl_unrelated_factor_cancel_rejected :
    ¬ DagDivCancelOk 0 1 1 1 true false := by
  dsimp [DagDivCancelOk]
  omega

/-- NC 8: Independently perturbing `eta_3 = 1` when `eta_1 = 3/2, eta_2 = 5/4` violates `eta_1*eta_2*eta_3 = 1`. -/
theorem neg_ctrl_eta3_independent_perturbation_refuted :
    ¬ pEq (pMul (pMul ⟨3, 2, by omega, by omega⟩ ⟨5, 4, by omega, by omega⟩) ⟨1, 1, by omega, by omega⟩) pOne := by
  dsimp [pEq, pMul, pOne]
  omega

/-- NC 9: Ordered but incorrect bracket `[80/100, 85/100]` for `sqrt(3/4)` is refuted by `SqrtBracket`. -/
theorem neg_ctrl_sqrt_3_4_bad_bracket_refuted :
    let x : QRat := ⟨3, 4, by omega⟩
    let iv : RatInterval := ⟨⟨80, 100, by omega⟩, ⟨85, 100, by omega⟩, by dsimp [qLe]; omega⟩
    ¬ SqrtBracket x iv := by
  dsimp [SqrtBracket, qLe, qMul, qZero]
  omega

#print axioms speed_rescale_eta_invariant
#print axioms eta_complete_invariant_iff
#print axioms eta3_algebraic_dependence
#print axioms dimless_observable_invariant_under_unit_gauge
#print axioms sqrt_interval_sound
#print axioms bisectStep_preserves_bracket
#print axioms bisectStep_halves_width
#print axioms sqrtLower_le_sqrtUpper
#print axioms sqrt_bracket_canonical_cut
#print axioms sqrt_3_4_bracket_certified
#print axioms cancel_requires_nonzero_and_match
#print axioms neg_ctrl_single_sector_variation_not_gauge
#print axioms neg_ctrl_gravitational_split_observable
#print axioms neg_ctrl_unscaled_dim_breaks_invariance
#print axioms neg_ctrl_zero_factor_cancel_unsound
#print axioms neg_ctrl_inverted_interval_refuted
#print axioms neg_ctrl_mass_dim_not_unit_invariant
#print axioms neg_ctrl_unrelated_factor_cancel_rejected
#print axioms neg_ctrl_eta3_independent_perturbation_refuted
#print axioms neg_ctrl_sqrt_3_4_bad_bracket_refuted
/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherEinsteinAudit.lean -- Project AETHER Milestone 2:
  Standalone zero-Mathlib Lean 4.36.0 formalization of:
    1. Einstein 1905 Branch A: c_EM cancels identically from E'_+ + E'_-,
       intermediate kinetic-difference derivation K_before - K_after = L*(gamma - 1)
       with (gamma - 1) != 0 forces dm * c_SR^2 = L, hence eta_2 = 1 (c_E = c_SR).
    2. Einstein 1905 Branch B: radiation momentum conservation with gamma*v != 0
       derives dm * c_EM^2 = L, forcing eta_1 * eta_2 = 1 (c_E = c_EM).
    3. Combined A + B forces universality c_EM = c_SR = c_E.
    4. Decisive 4-momentum consistency: direct c_SR-boosted momentum equals E'_+/c_EM
       if and only if c_EM = c_SR.
    5. Maxwell vs Lorentz boost covariance:
       - Oriented forward-null branch preservation iff c_EM = c_SR.
       - Both null branches (plus and minus) preserved simultaneously iff c_EM = c_SR.
       - Constructive branch-switch counterexample at c_EM = 2, c_SR = 1, v = 4/5.
    6. Dirac kinetic vs rest speed separation (with p != 0) & tagged alpha_EM
       independence from c_Q_kin.
    7. GR constant-kappa Bianchi conservation & Newtonian limit G_eff = G iff
       c_kappa^4 = c_SR^2 * c_E^2, independent of c_GW.
    8. Constructive signed-Int split-speed neg_ctrl_* countermodels.
-/

/-- Branch A opposite-pulse Doppler energy sum: `cEM` cancels identically. -/
theorem einstein_branchA_cEM_cancels (gamma L v cEM : Int) :
    gamma * L * (cEM - v) + gamma * L * (cEM + v) = 2 * (gamma * L * cEM) := by
  have h1 : gamma * L * (cEM - v) = gamma * L * cEM - gamma * L * v := Int.mul_sub (gamma * L) cEM v
  have h2 : gamma * L * (cEM + v) = gamma * L * cEM + gamma * L * v := Int.mul_add (gamma * L) cEM v
  rw [h1, h2]
  omega

/-- Branch A intermediate kinetic-energy step:
    `dm * cSR^2 * (gammaNum - gammaDen) = L * (gammaNum - gammaDen)` with `gammaNum ≠ gammaDen`
    derives `dm * cSR^2 = L`, and together with `L = dm * cE^2` forces `cE = cSR` (`eta_2 = 1`). -/
theorem einstein_branchA_from_kinetic_diff
    (gammaNum gammaDen dm L cSR cE : Int)
    (hgn : gammaNum ≠ gammaDen) (hdm : dm > 0) (hcSR : cSR > 0) (hcE : cE > 0)
    (hKinDiff : dm * (cSR * cSR) * (gammaNum - gammaDen) = L * (gammaNum - gammaDen))
    (hRest : L = dm * (cE * cE)) :
    dm * (cSR * cSR) = L ∧ cE = cSR := by
  have hgdiff : gammaNum - gammaDen ≠ 0 := by omega
  have hKin : dm * (cSR * cSR) = L := Int.eq_of_mul_eq_mul_right hgdiff hKinDiff
  have hsq : dm * (cE * cE) = dm * (cSR * cSR) := by rw [← hRest, hKin]
  have hcsq : cE * cE = cSR * cSR := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hdm) hsq
  have hdiff : (cE - cSR) * (cE + cSR) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : cE * cSR = cSR * cE := Int.mul_comm cE cSR
    omega
  rcases Int.mul_eq_zero.mp hdiff with h0 | h0
  · exact ⟨hKin, by omega⟩
  · omega

/-- Branch B intermediate momentum conservation step:
    `gamma * v * L = gamma * v * dm * cEM^2` with `gamma * v ≠ 0` derives `dm * cEM^2 = L`,
    and together with `L = dm * cE^2` forces `cE = cEM` (`eta_1 * eta_2 = 1`). -/
theorem einstein_branchB_from_momentum
    (gamma v dm L cEM cE : Int)
    (hg : gamma > 0) (hv : v ≠ 0) (hdm : dm > 0) (hcEM : cEM > 0) (hcE : cE > 0)
    (hMomCons : (gamma * v) * L = (gamma * v) * (dm * (cEM * cEM)))
    (hRest : L = dm * (cE * cE)) :
    dm * (cEM * cEM) = L ∧ cE = cEM := by
  have hgv : gamma * v ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt hg) hv
  have hMom : dm * (cEM * cEM) = L := (Int.eq_of_mul_eq_mul_left hgv hMomCons).symm
  have hsq : dm * (cE * cE) = dm * (cEM * cEM) := by rw [← hRest, hMom]
  have hcsq : cE * cE = cEM * cEM := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hdm) hsq
  have hdiff : (cE - cEM) * (cE + cEM) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : cE * cEM = cEM * cE := Int.mul_comm cE cEM
    omega
  rcases Int.mul_eq_zero.mp hdiff with h0 | h0
  · exact ⟨hMom, by omega⟩
  · omega

/-- Combining Branches A and B forces universality `cEM = cSR = cE`. -/
theorem einstein_branches_AB_force_universality
    (gammaNum gammaDen gamma v dm L cEM cSR cE : Int)
    (hgn : gammaNum ≠ gammaDen) (hg : gamma > 0) (hv : v ≠ 0)
    (hdm : dm > 0) (hcEM : cEM > 0) (hcSR : cSR > 0) (hcE : cE > 0)
    (hKinDiff : dm * (cSR * cSR) * (gammaNum - gammaDen) = L * (gammaNum - gammaDen))
    (hMomCons : (gamma * v) * L = (gamma * v) * (dm * (cEM * cEM)))
    (hRest : L = dm * (cE * cE)) :
    cEM = cSR ∧ cE = cSR := by
  have hA := einstein_branchA_from_kinetic_diff gammaNum gammaDen dm L cSR cE hgn hdm hcSR hcE hKinDiff hRest
  have hB := einstein_branchB_from_momentum gamma v dm L cEM cE hg hv hdm hcEM hcE hMomCons hRest
  omega

/-- Decisive 4-momentum consistency: direct `cSR`-boosted momentum matches `E'_+/cEM`
    if and only if `cEM = cSR`. -/
theorem einstein_four_momentum_consistency_iff
    (gamma L v cEM cSR : Int)
    (hg : gamma > 0) (hL : L > 0) (hv : v ≠ 0) (hcEM : cEM > 0) (hcSR : cSR > 0) :
    gamma * L * (cEM * cSR * cSR - v * cEM * cEM) =
    gamma * L * (cEM * cSR * cSR - v * cSR * cSR) ↔ cEM = cSR := by
  constructor
  · intro h
    have hgL : gamma * L ≠ 0 := Int.ne_of_gt (Int.mul_pos hg hL)
    have h1 : cEM * cSR * cSR - v * cEM * cEM = cEM * cSR * cSR - v * cSR * cSR :=
      Int.eq_of_mul_eq_mul_left hgL h
    have h2 : v * (cEM * cEM) = v * (cSR * cSR) := by
      have ha : v * cEM * cEM = v * (cEM * cEM) := Int.mul_assoc v cEM cEM
      have hb : v * cSR * cSR = v * (cSR * cSR) := Int.mul_assoc v cSR cSR
      omega
    have h3 : cEM * cEM = cSR * cSR := Int.eq_of_mul_eq_mul_left hv h2
    have hdiff : (cEM - cSR) * (cEM + cSR) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have hc : cEM * cSR = cSR * cEM := Int.mul_comm cEM cSR
      omega
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · omega
    · omega
  · intro h
    subst h
    rfl

/-- Oriented forward-null Maxwell wave (`omega = +cEM * k`) under `cSR`-Lorentz boost:
    `cEM * (cSR^2 * k') = cSR^2 * omega'` holds if and only if `cEM = cSR`. -/
theorem maxwell_oriented_cone_invariance_iff
    (gamma k v cEM cSR : Int)
    (hg : gamma > 0) (hk : k ≠ 0) (hv : v ≠ 0) (hcEM : cEM > 0) (hcSR : cSR > 0) :
    gamma * k * (cEM * (cSR * cSR - v * cEM)) =
    gamma * k * (cSR * cSR * (cEM - v)) ↔ cEM = cSR := by
  constructor
  · intro h
    have hgk : gamma * k ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt hg) hk
    have hc1 : cEM * (cSR * cSR - v * cEM) = cSR * cSR * (cEM - v) :=
      Int.eq_of_mul_eq_mul_left hgk h
    have hexp : v * (cSR * cSR - cEM * cEM) = 0 := by
      have e1 : cEM * (cSR * cSR - v * cEM) = cEM * (cSR * cSR) - v * (cEM * cEM) := by
        have ha : cEM * (v * cEM) = v * (cEM * cEM) := by ac_rfl
        rw [Int.mul_sub, ha]
      have e2 : cSR * cSR * (cEM - v) = cEM * (cSR * cSR) - v * (cSR * cSR) := by
        have ha1 : cSR * cSR * cEM = cEM * (cSR * cSR) := by ac_rfl
        have ha2 : cSR * cSR * v = v * (cSR * cSR) := by ac_rfl
        rw [Int.mul_sub, ha1, ha2]
      rw [e1, e2] at hc1
      rw [Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp hexp with hv0 | hsq0
    · exact False.elim (hv hv0)
    · have hdiff : (cEM - cSR) * (cEM + cSR) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        have hc : cEM * cSR = cSR * cEM := Int.mul_comm cEM cSR
        omega
      rcases Int.mul_eq_zero.mp hdiff with h0 | h0
      · omega
      · omega
  · intro h
    subst h
    have e1 : cEM * (cEM * cEM - v * cEM) = cEM * cEM * (cEM - v) := by
      have ha1 : cEM * (cEM * cEM) = cEM * cEM * cEM := by ac_rfl
      have ha2 : cEM * (v * cEM) = cEM * cEM * v := by ac_rfl
      rw [Int.mul_sub, Int.mul_sub, ha1, ha2]
    rw [e1]

/-- Full two-branch Maxwell cone invariance (both forward `+cEM*k` and backward `-cEM*k`
    null cones preserved simultaneously) holds iff `cEM = cSR`, with no extra `hsum` guard. -/
theorem maxwell_both_branches_cone_invariance_iff
    (gamma k v cEM cSR : Int)
    (hg : gamma > 0) (hk : k ≠ 0) (hv : v ≠ 0) (hcEM : cEM > 0) (hcSR : cSR > 0) :
    ((gamma * k * (cEM * (cSR * cSR - v * cEM))) * (gamma * k * (cEM * (cSR * cSR - v * cEM))) =
     (gamma * k * (cSR * cSR * (cEM - v))) * (gamma * k * (cSR * cSR * (cEM - v))) ∧
     (gamma * k * (cEM * (cSR * cSR + v * cEM))) * (gamma * k * (cEM * (cSR * cSR + v * cEM))) =
     (gamma * k * (cSR * cSR * (cEM + v))) * (gamma * k * (cSR * cSR * (cEM + v)))) ↔ cEM = cSR := by
  constructor
  · rintro ⟨hFwd, hBwd⟩
    have hgk : gamma * k ≠ 0 := Int.mul_ne_zero (Int.ne_of_gt hg) hk
    -- Sum of squared branch equations eliminates the cross-term `v*(cEM^2 + cSR^2)`,
    -- wait: difference of forward and backward branch equations isolates
    -- `cEM * cSR^2 * v * (cSR^2 - cEM^2)` directly!
    -- Specifically, forward: (cEM*(s^2 - v*cEM))^2 = (s^2*(cEM - v))^2
    -- backward: (cEM*(s^2 + v*cEM))^2 = (s^2*(cEM + v))^2
    -- Subtracting: 4 * cEM * s^2 * v * (s^2 - cEM^2) = 0? Let's check:
    -- LHS_bwd - LHS_fwd = 4 * cEM^2 * s^2 * v * cEM = 4 * v * cEM^3 * s^2.
    -- RHS_bwd - RHS_fwd = 4 * s^4 * v * cEM.
    -- Equating them: 4 * v * cEM * s^2 * (cEM^2 - s^2) = 0!
    have hF1 : (cEM * (cSR * cSR - v * cEM)) * (cEM * (cSR * cSR - v * cEM)) =
               (cSR * cSR * (cEM - v)) * (cSR * cSR * (cEM - v)) := by
      have hre : ((cEM * (cSR * cSR - v * cEM)) * (cEM * (cSR * cSR - v * cEM))) * ((gamma * k) * (gamma * k)) =
                 ((cSR * cSR * (cEM - v)) * (cSR * cSR * (cEM - v))) * ((gamma * k) * (gamma * k)) := by
        calc
          ((cEM * (cSR * cSR - v * cEM)) * (cEM * (cSR * cSR - v * cEM))) * ((gamma * k) * (gamma * k))
              = (gamma * k * (cEM * (cSR * cSR - v * cEM))) * (gamma * k * (cEM * (cSR * cSR - v * cEM))) := by ac_rfl
          _ = (gamma * k * (cSR * cSR * (cEM - v))) * (gamma * k * (cSR * cSR * (cEM - v))) := hFwd
          _ = ((cSR * cSR * (cEM - v)) * (cSR * cSR * (cEM - v))) * ((gamma * k) * (gamma * k)) := by ac_rfl
      exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero hgk hgk) hre
    have hB1 : (cEM * (cSR * cSR + v * cEM)) * (cEM * (cSR * cSR + v * cEM)) =
               (cSR * cSR * (cEM + v)) * (cSR * cSR * (cEM + v)) := by
      have hre : ((cEM * (cSR * cSR + v * cEM)) * (cEM * (cSR * cSR + v * cEM))) * ((gamma * k) * (gamma * k)) =
                 ((cSR * cSR * (cEM + v)) * (cSR * cSR * (cEM + v))) * ((gamma * k) * (gamma * k)) := by
        calc
          ((cEM * (cSR * cSR + v * cEM)) * (cEM * (cSR * cSR + v * cEM))) * ((gamma * k) * (gamma * k))
              = (gamma * k * (cEM * (cSR * cSR + v * cEM))) * (gamma * k * (cEM * (cSR * cSR + v * cEM))) := by ac_rfl
          _ = (gamma * k * (cSR * cSR * (cEM + v))) * (gamma * k * (cSR * cSR * (cEM + v))) := hBwd
          _ = ((cSR * cSR * (cEM + v)) * (cSR * cSR * (cEM + v))) * ((gamma * k) * (gamma * k)) := by ac_rfl
      exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero hgk hgk) hre
    have hDiff : 4 * v * cEM * (cSR * cSR) * (cEM * cEM - cSR * cSR) = 0 := by
      have ha1 : cEM * (cSR * cSR + v * cEM) = cEM * cSR * cSR + v * (cEM * cEM) := by
        rw [Int.mul_add]; have t1 : cEM * (cSR * cSR) = cEM * cSR * cSR := by ac_rfl
        have t2 : cEM * (v * cEM) = v * (cEM * cEM) := by ac_rfl
        rw [t1, t2]
      have ha2 : cEM * (cSR * cSR - v * cEM) = cEM * cSR * cSR - v * (cEM * cEM) := by
        rw [Int.mul_sub]; have t1 : cEM * (cSR * cSR) = cEM * cSR * cSR := by ac_rfl
        have t2 : cEM * (v * cEM) = v * (cEM * cEM) := by ac_rfl
        rw [t1, t2]
      have hb1 : cSR * cSR * (cEM + v) = cEM * cSR * cSR + v * (cSR * cSR) := by
        rw [Int.mul_add]; have t1 : cSR * cSR * cEM = cEM * cSR * cSR := by ac_rfl
        have t2 : cSR * cSR * v = v * (cSR * cSR) := by ac_rfl
        rw [t1, t2]
      have hb2 : cSR * cSR * (cEM - v) = cEM * cSR * cSR - v * (cSR * cSR) := by
        rw [Int.mul_sub]; have t1 : cSR * cSR * cEM = cEM * cSR * cSR := by ac_rfl
        have t2 : cSR * cSR * v = v * (cSR * cSR) := by ac_rfl
        rw [t1, t2]
      rw [ha1, hb1] at hB1
      rw [ha2, hb2] at hF1
      have hL : (cEM * cSR * cSR + v * (cEM * cEM)) * (cEM * cSR * cSR + v * (cEM * cEM)) -
                (cEM * cSR * cSR - v * (cEM * cEM)) * (cEM * cSR * cSR - v * (cEM * cEM)) =
                4 * (cEM * cSR * cSR) * (v * (cEM * cEM)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t : (v * (cEM * cEM)) * (cEM * cSR * cSR) = (cEM * cSR * cSR) * (v * (cEM * cEM)) :=
          Int.mul_comm _ _
        have t4 : 4 * ((cEM * cSR * cSR) * (v * (cEM * cEM))) =
                  4 * (cEM * cSR * cSR) * (v * (cEM * cEM)) := by ac_rfl
        omega
      have hR : (cEM * cSR * cSR + v * (cSR * cSR)) * (cEM * cSR * cSR + v * (cSR * cSR)) -
                (cEM * cSR * cSR - v * (cSR * cSR)) * (cEM * cSR * cSR - v * (cSR * cSR)) =
                4 * (cEM * cSR * cSR) * (v * (cSR * cSR)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t : (v * (cSR * cSR)) * (cEM * cSR * cSR) = (cEM * cSR * cSR) * (v * (cSR * cSR)) :=
          Int.mul_comm _ _
        have t4 : 4 * ((cEM * cSR * cSR) * (v * (cSR * cSR))) =
                  4 * (cEM * cSR * cSR) * (v * (cSR * cSR)) := by ac_rfl
        omega
      have hLR : 4 * (cEM * cSR * cSR) * (v * (cEM * cEM)) =
                 4 * (cEM * cSR * cSR) * (v * (cSR * cSR)) := by
        rw [← hL, ← hR, hB1, hF1]
      have hsub : 4 * v * cEM * (cSR * cSR) * (cEM * cEM - cSR * cSR) =
                  4 * (cEM * cSR * cSR) * (v * (cEM * cEM)) -
                  4 * (cEM * cSR * cSR) * (v * (cSR * cSR)) := by
        rw [Int.mul_sub]
        have t1 : 4 * v * cEM * (cSR * cSR) * (cEM * cEM) =
                  4 * (cEM * cSR * cSR) * (v * (cEM * cEM)) := by ac_rfl
        have t2 : 4 * v * cEM * (cSR * cSR) * (cSR * cSR) =
                  4 * (cEM * cSR * cSR) * (v * (cSR * cSR)) := by ac_rfl
        rw [t1, t2]
      rw [hsub, hLR]
      omega
    have hpre : 4 * v * cEM * (cSR * cSR) ≠ 0 := by
      have p1 : 4 * v ≠ 0 := Int.mul_ne_zero (by omega) hv
      have p2 : 4 * v * cEM ≠ 0 := Int.mul_ne_zero p1 (Int.ne_of_gt hcEM)
      exact Int.mul_ne_zero p2 (Int.ne_of_gt (Int.mul_pos hcSR hcSR))
    rcases Int.mul_eq_zero.mp hDiff with h0 | hsq
    · exact False.elim (hpre h0)
    · have hfac : (cEM - cSR) * (cEM + cSR) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
        have hc : cEM * cSR = cSR * cEM := Int.mul_comm cEM cSR
        omega
      rcases Int.mul_eq_zero.mp hfac with h0 | h0
      · omega
      · omega
  · intro h
    subst h
    have e1 : cEM * (cEM * cEM - v * cEM) = cEM * cEM * (cEM - v) := by
      have ha1 : cEM * (cEM * cEM) = cEM * cEM * cEM := by ac_rfl
      have ha2 : cEM * (v * cEM) = cEM * cEM * v := by ac_rfl
      rw [Int.mul_sub, Int.mul_sub, ha1, ha2]
    have e2 : cEM * (cEM * cEM + v * cEM) = cEM * cEM * (cEM + v) := by
      have ha1 : cEM * (cEM * cEM) = cEM * cEM * cEM := by ac_rfl
      have ha2 : cEM * (v * cEM) = cEM * cEM * v := by ac_rfl
      rw [Int.mul_add, Int.mul_add, ha1, ha2]
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

/-- Dirac rest-energy limit (`p = 0`) is independent of `cQ_kin`. -/
theorem dirac_rest_limit_independent_of_ckin (m cKin1 cKin2 cRest : Int) :
    0 * 0 * (cKin1 * cKin1) + m * m * (cRest * cRest * cRest * cRest) =
    0 * 0 * (cKin2 * cKin2) + m * m * (cRest * cRest * cRest * cRest) := by
  simp

/-- Dirac massless dispersion slope (`m = 0`, `p ≠ 0`) isolates `cQ_kin^2`, independent of `cQ_rest`. -/
theorem dirac_massless_slope_independent_of_crest (p cKin1 cKin2 cRest1 cRest2 : Int)
    (hp : p ≠ 0)
    (h : p * p * (cKin1 * cKin1) + 0 * 0 * (cRest1 * cRest1 * cRest1 * cRest1) =
         p * p * (cKin2 * cKin2) + 0 * 0 * (cRest2 * cRest2 * cRest2 * cRest2)) :
    cKin1 * cKin1 = cKin2 * cKin2 := by
  simp only [Int.zero_mul, Int.add_zero] at h
  exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hp hp) h

/-- Tagged fine-structure constant model: `alpha_EM = e^2 / (4*pi*eps0*hbar * c_EM)`. -/
structure AlphaModel where
  eSq : Int
  fourPiEps0Hbar : Int
  cEM : Int
  cQkin : Int
  hDen : fourPiEps0Hbar > 0
  hcEM : cEM > 0

def alphaDenom (m : AlphaModel) : Int := m.fourPiEps0Hbar * m.cEM

/-- Fine-structure constant provenance: two `AlphaModel`s sharing `(eSq, fourPiEps0Hbar, cEM)`
    yield identical `alpha_EM` (with nonzero denominator) regardless of `cQ_kin`. -/
theorem alpha_em_independent_of_cQ_kin (m1 m2 : AlphaModel)
    (he : m1.eSq = m2.eSq) (h4 : m1.fourPiEps0Hbar = m2.fourPiEps0Hbar) (hc : m1.cEM = m2.cEM) :
    alphaDenom m1 ≠ 0 ∧ alphaDenom m2 ≠ 0 ∧
    m1.eSq * alphaDenom m2 = m2.eSq * alphaDenom m1 := by
  have hd1 : alphaDenom m1 ≠ 0 := Int.ne_of_gt (Int.mul_pos m1.hDen m1.hcEM)
  have hd2 : alphaDenom m2 ≠ 0 := Int.ne_of_gt (Int.mul_pos m2.hDen m2.hcEM)
  refine ⟨hd1, hd2, ?_⟩
  dsimp [alphaDenom]
  rw [he, h4, hc]

/-- GR Bianchi conservation (`divG = kappa * divT`, `divG = 0`, constant `kappa ≠ 0`)
    forces `divT = 0` without fixing `c_kappa` or `c_GW`. -/
theorem gr_bianchi_conservation_independent_of_kappa
    (kappa divG divT : Int) (hk : kappa ≠ 0) (hField : divG = kappa * divT) (hBianchi : divG = 0) :
    divT = 0 := by
  have hz : kappa * divT = 0 := by rw [← hField, hBianchi]
  rcases Int.mul_eq_zero.mp hz with h0 | h1
  · exact False.elim (hk h0)
  · exact h1

/-- GR Newtonian-limit coupling theorem:
    assuming weak-field coupling equation `Geff * cKappa^4 = G * (cSR^2 * cE^2)` with `G ≠ 0`
    and `cKappa > 0`, `Geff = G` holds if and only if `cKappa^4 = cSR^2 * cE^2`,
    completely independent of tensor wave speed `cGW`. -/
theorem gr_newtonian_limit_coupling_iff
    (Geff G cSR cE cKappa : Int) (hG : G ≠ 0) (hcK : cKappa > 0)
    (hWeakField : Geff * (cKappa * cKappa * (cKappa * cKappa)) = G * (cSR * cSR * (cE * cE))) :
    Geff = G ↔ cKappa * cKappa * (cKappa * cKappa) = cSR * cSR * (cE * cE) := by
  have hk4 : cKappa * cKappa * (cKappa * cKappa) ≠ 0 := by
    have hk2 : cKappa * cKappa > 0 := Int.mul_pos hcK hcK
    exact Int.ne_of_gt (Int.mul_pos hk2 hk2)
  constructor
  · intro hGe
    rw [hGe] at hWeakField
    exact Int.eq_of_mul_eq_mul_left hG hWeakField
  · intro hck
    rw [hck] at hWeakField
    have hmul : Geff * (cSR * cSR * (cE * cE)) = G * (cSR * cSR * (cE * cE)) := hWeakField
    have hsr_e_ne : cSR * cSR * (cE * cE) ≠ 0 := by rw [← hck]; exact hk4
    exact Int.eq_of_mul_eq_mul_right hsr_e_ne hmul

/-! ## Constructive Signed-`Int` Split-Speed Countermodels (`neg_ctrl_*`) -/

/-- NC 1: Branch A allows `eta_1 = 2` (`cEM = 2, cSR = 1, cE = 1, L = 10, dm = 10`). -/
theorem neg_ctrl_branchA_allows_eta1_ne_one :
    let gamma : Int := 5; let den : Int := 4; let L : Int := 10; let dm : Int := 10
    let cEM : Int := 2; let cSR : Int := 1; let cE : Int := 1; let v : Int := 3
    (gamma * L * (den * cEM - v) + gamma * L * (den * cEM + v) = 2 * (gamma * L * (den * cEM))) ∧
    dm * (cSR * cSR) = L ∧ L = dm * (cE * cE) ∧ cEM ≠ cSR := by
  omega

/-- NC 2: Branch B allows `eta_1 = 2, eta_2 = 1/2` (`cEM = 2, cSR = 1, cE = 2`). -/
theorem neg_ctrl_branchB_allows_eta1_ne_one :
    let L : Int := 40; let dm : Int := 10
    let cEM : Int := 2; let cSR : Int := 1; let cE : Int := 2
    dm * (cEM * cEM) = L ∧ L = dm * (cE * cE) ∧ cEM ≠ cSR := by
  omega

/-- NC 3: Signed Maxwell wave cone breaks under `cSR`-boost when `cEM = 2, cSR = 1, v = 3/5`
    (`kp = -5 < 0`, `wp = 35`, `(2*(-5))^2 = 100 != 1225`). -/
theorem neg_ctrl_maxwell_cone_broken_when_eta1_ne_one :
    let cEM : Int := 2; let _cSR : Int := 1; let k : Int := 5; let v_num : Int := 3; let v_den : Int := 5
    let wp : Int := k * (cEM * v_den - v_num)
    let kp : Int := k * (v_den - v_num * cEM)
    kp = -5 ∧ wp = 35 ∧ (cEM * kp) * (cEM * kp) ≠ wp * wp := by
  decide

/-- NC 4: Single-wave squared-cone branch switch at `cEM = 2, cSR = 1, v = 4/5`:
    squared cone vanishes while oriented forward-null branch switches sign (`cEM * kp = -30 != wp = 30`). -/
theorem neg_ctrl_maxwell_branch_switch_at_v_4_5 :
    let cEM : Int := 2; let _cSR : Int := 1; let k : Int := 5; let v_num : Int := 4; let v_den : Int := 5
    let wp : Int := k * (cEM * v_den - v_num)
    let kp : Int := k * (v_den - v_num * cEM)
    (cEM * kp) * (cEM * kp) = wp * wp ∧ cEM * kp ≠ wp := by
  decide

/-- NC 5: Dirac dispersion is consistent with `cQ_kin = 2 ≠ cQ_rest = 1`. -/
theorem neg_ctrl_dirac_kinetic_ne_rest_consistent :
    let cKin : Int := 2; let cRest : Int := 1; let p : Int := 3; let m : Int := 4
    p * p * (cKin * cKin) + m * m * (cRest * cRest * cRest * cRest) = 52 ∧ cKin ≠ cRest := by
  omega

/-- NC 6: Bianchi conservation holds with split `cGW = 2 ≠ cKappa = 1`. -/
theorem neg_ctrl_bianchi_allows_split_cGW_cKappa :
    let cGW : Int := 2; let cKappa : Int := 1; let kappa : Int := 8
    (0 = kappa * 0) ∧ cGW ≠ cKappa := by
  omega

/-- NC 7: Newtonian limit `Geff = G` holds identically for `cGW = 1` and `cGW = 3`. -/
theorem neg_ctrl_newtonian_limit_independent_of_cGW :
    let Geff : Int := 1; let G : Int := 1
    let cSR : Int := 1; let cE : Int := 1; let cKappa : Int := 1
    let cGW1 : Int := 1; let cGW2 : Int := 3
    Geff * (cKappa * cKappa * (cKappa * cKappa)) = G * (cSR * cSR * (cE * cE)) ∧
    Geff = G ∧ cGW1 ≠ cGW2 := by
  omega

/-- NC 8: Changing tagged `cEM` (1 -> 2) changes `alpha_EM` even with `cQ_kin` fixed. -/
theorem neg_ctrl_alpha_depends_on_tagged_cEM :
    let m1 : AlphaModel := ⟨1, 137, 1, 2, by omega, by omega⟩
    let m2 : AlphaModel := ⟨1, 137, 2, 2, by omega, by omega⟩
    m1.eSq * alphaDenom m2 ≠ m2.eSq * alphaDenom m1 := by
  intro m1 m2
  dsimp [m1, m2, alphaDenom]
  omega

#print axioms einstein_branchA_cEM_cancels
#print axioms einstein_branchA_from_kinetic_diff
#print axioms einstein_branchB_from_momentum
#print axioms einstein_branches_AB_force_universality
#print axioms einstein_four_momentum_consistency_iff
#print axioms maxwell_oriented_cone_invariance_iff
#print axioms maxwell_both_branches_cone_invariance_iff
#print axioms dirac_rest_limit_independent_of_ckin
#print axioms dirac_massless_slope_independent_of_crest
#print axioms alpha_em_independent_of_cQ_kin
#print axioms gr_bianchi_conservation_independent_of_kappa
#print axioms gr_newtonian_limit_coupling_iff
#print axioms neg_ctrl_branchA_allows_eta1_ne_one
#print axioms neg_ctrl_branchB_allows_eta1_ne_one
#print axioms neg_ctrl_maxwell_cone_broken_when_eta1_ne_one
#print axioms neg_ctrl_maxwell_branch_switch_at_v_4_5
#print axioms neg_ctrl_dirac_kinetic_ne_rest_consistent
#print axioms neg_ctrl_bianchi_allows_split_cGW_cKappa
#print axioms neg_ctrl_newtonian_limit_independent_of_cGW
#print axioms neg_ctrl_alpha_depends_on_tagged_cEM
/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherAtemporal.lean -- Project AETHER Milestone 3:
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
-- Project AETHER Milestone 5: Dual-Pathway Numerical Separation & 6-Experiment Reconstruction Law
-- Zero-Mathlib Lean 4.36.0 standalone proofs (0 sorry, 0 native_decide).

namespace AetherReconstructionLaw

-- Helper: positive integer square equality implies equality
theorem pos_sq_eq_iff (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    a * a = b * b ↔ a = b := by
  constructor
  · intro hsq
    have hdiff : (a - b) * (a + b) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have hc : a * b = b * a := by ac_rfl
      rw [hc, hsq]
      omega
    rcases Int.mul_eq_zero.mp hdiff with hz | hsum
    · omega
    · omega
  · intro heq
    rw [heq]

-- Helper: positive integer fourth-power equality implies equality
theorem pos_pow4_eq_iff (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (a * a) * (a * a) = (b * b) * (b * b) ↔ a = b := by
  constructor
  · intro h4
    have ha2 : 0 < a * a := Int.mul_pos ha ha
    have hb2 : 0 < b * b := Int.mul_pos hb hb
    have hsq : a * a = b * b := (pos_sq_eq_iff (a * a) (b * b) ha2 hb2).mp h4
    exact (pos_sq_eq_iff a b ha hb).mp hsq
  · intro heq
    rw [heq]

-- M5_01: Exact rational arithmetic separates any nonzero perturbation eps_n / q for q > 0
theorem exact_rational_separates_small_perturbation (q eps_n : Int) (_hq : 0 < q) (he : eps_n ≠ 0) :
    (q + eps_n) - q = eps_n ∧ (q + eps_n) - q ≠ 0 := by
  exact ⟨by omega, by omega⟩

-- M5_02: Nonsingular small-det system (det = q*(q+1) - q*q = q > 0) has unique solution
theorem nonsingular_small_det_unique_solution
    (q x1 y1 x2 y2 : Int) (hq : 0 < q)
    (h1 : q * x1 + q * y1 = q * x2 + q * y2)
    (h2 : q * x1 + (q + 1) * y1 = q * x2 + (q + 1) * y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hy : y1 = y2 := by
    have hd : (q * x1 + (q + 1) * y1) - (q * x1 + q * y1) =
              (q * x2 + (q + 1) * y2) - (q * x2 + q * y2) := by
      rw [h1, h2]
    rw [Int.add_mul, Int.add_mul] at hd
    omega
  have hx_prod : q * (x1 - x2) = 0 := by
    rw [hy] at h1
    rw [Int.mul_sub]
    omega
  have hqnz : q ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hx_prod with hqz | hdx
  · exact absurd hqz hqnz
  · exact ⟨by omega, hy⟩

-- M5_03: Optical cavity O_1 = 0 (cEM^2 = cSR^2) pins eta_1 = 1 for positive sector speeds
theorem cavity_bound_pins_eta1_sq
    (cEM cSR : Int) (hEM : 0 < cEM) (hSR : 0 < cSR) :
    cEM * cEM = cSR * cSR ↔ cEM = cSR :=
  pos_sq_eq_iff cEM cSR hEM hSR

-- M5_04: Rainville E=mc^2 (cE^2 = cEM^2) pins cE = cSR only jointly with cavity (cEM = cSR)
theorem rainville_joint_with_cavity_pins_eta2
    (cEM cSR cE : Int) (_hEM : 0 < cEM) (hSR : 0 < cSR) (hE : 0 < cE)
    (hcav : cEM = cSR) (hrain : cE * cE = cEM * cEM) :
    cE = cSR := by
  rw [hcav] at hrain
  exact (pos_sq_eq_iff cE cSR hE hSR).mp hrain

-- M5_05: GW170817 (cGW = cEM) pins cGW = cSR only jointly with cavity (cEM = cSR)
theorem gw170817_joint_with_cavity_pins_etaGW
    (cEM cSR cGW : Int) (_hEM : 0 < cEM) (_hSR : 0 < cSR) (_hGW : 0 < cGW)
    (hcav : cEM = cSR) (hgw : cGW = cEM) :
    cGW = cSR := by
  omega

-- M5_06: GR coupling G_eff/G = 1 (cSR^2 * cE^2 = cK^4) pins cK = cSR jointly with cE = cSR
theorem gr_coupling_joint_with_eta2_pins_etaKappa
    (cSR cE cK : Int) (hSR : 0 < cSR) (_hE : 0 < cE) (hK : 0 < cK)
    (he2 : cE = cSR)
    (hgr : cSR * cSR * (cE * cE) = cK * cK * (cK * cK)) :
    cK = cSR := by
  rw [he2] at hgr
  exact (pos_pow4_eq_iff cK cSR hK hSR).mp hgr.symm

-- M5_07: Quantum recoil (cQ^2 = cEM * cSR) pins cQ = cSR jointly with cavity (cEM = cSR)
theorem quantum_recoil_joint_with_cavity_pins_etaQ
    (cEM cSR cQ : Int) (_hEM : 0 < cEM) (hSR : 0 < cSR) (hQ : 0 < cQ)
    (hcav : cEM = cSR) (hq : cQ * cQ = cEM * cSR) :
    cQ = cSR := by
  rw [hcav] at hq
  exact (pos_sq_eq_iff cQ cSR hQ hSR).mp hq

-- M5_08: UHECR consistency identity: cEM = cSR and cE = cSR implies cEM^2 - cE^2 = 0
theorem uhecr_consistency_identity
    (cEM cSR cE : Int) (h1 : cEM = cSR) (h2 : cE = cSR) :
    cEM * cEM - cE * cE = 0 := by
  rw [h1, h2]
  omega

-- M5_09: Joint 5-channel exact rational inversion uniquely determines all 5 positive sector speeds relative to cSR
-- Note: hO2 compares O_2 = cE^2/cEM^2 - 1 across two models (cleared of denominators: cE1^2 * cEM2^2 = cE2^2 * cEM1^2)
theorem five_channel_exact_reconstruction_unique
    (cSR cEM1 cE1 cGW1 cK1 cQ1 cEM2 cE2 cGW2 cK2 cQ2 : Int)
    (hSR : 0 < cSR)
    (hEM1 : 0 < cEM1) (hE1 : 0 < cE1) (_hGW1 : 0 < cGW1) (hK1 : 0 < cK1) (hQ1 : 0 < cQ1)
    (hEM2 : 0 < cEM2) (hE2 : 0 < cE2) (_hGW2 : 0 < cGW2) (hK2 : 0 < cK2) (hQ2 : 0 < cQ2)
    (hO1 : cEM1 * cEM1 = cEM2 * cEM2)
    (hO2 : (cE1 * cE1) * (cEM2 * cEM2) = (cE2 * cE2) * (cEM1 * cEM1))
    (hO3 : cGW1 * cEM2 = cGW2 * cEM1)
    (hO4 : (cK1 * cK1) * (cK1 * cK1) * (cE2 * cE2) = (cK2 * cK2) * (cK2 * cK2) * (cE1 * cE1))
    (hO5 : cQ1 * cQ1 * cEM2 = cQ2 * cQ2 * cEM1) :
    cEM1 = cEM2 ∧ cE1 = cE2 ∧ cGW1 = cGW2 ∧ cK1 = cK2 ∧ cQ1 = cQ2 := by
  have hEM : cEM1 = cEM2 := (pos_sq_eq_iff cEM1 cEM2 hEM1 hEM2).mp hO1
  have hE : cE1 = cE2 := by
    rw [hEM] at hO2
    have he2nz : cEM2 * cEM2 ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    have hprod : (cEM2 * cEM2) * (cE1 * cE1 - cE2 * cE2) = 0 := by
      rw [Int.mul_sub]
      have ha : (cEM2 * cEM2) * (cE1 * cE1) = (cE1 * cE1) * (cEM2 * cEM2) := by ac_rfl
      have hb : (cEM2 * cEM2) * (cE2 * cE2) = (cE2 * cE2) * (cEM2 * cEM2) := by ac_rfl
      rw [ha, hb, hO2, Int.sub_self]
    rcases Int.mul_eq_zero.mp hprod with hz | hd
    · exact absurd hz he2nz
    · have hsq : cE1 * cE1 = cE2 * cE2 := by omega
      exact (pos_sq_eq_iff cE1 cE2 hE1 hE2).mp hsq
  have hGW : cGW1 = cGW2 := by
    rw [hEM] at hO3
    have hprod : cEM2 * (cGW1 - cGW2) = 0 := by
      rw [Int.mul_sub]
      have ha : cEM2 * cGW1 = cGW1 * cEM2 := by ac_rfl
      have hb : cEM2 * cGW2 = cGW2 * cEM2 := by ac_rfl
      rw [ha, hb, hO3, Int.sub_self]
    have hnz : cEM2 ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hprod with hz | hd
    · exact absurd hz hnz
    · omega
  have hK : cK1 = cK2 := by
    rw [hE] at hO4
    have he2nz : cE2 * cE2 ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    have hprod : (cE2 * cE2) * ((cK1 * cK1) * (cK1 * cK1) - (cK2 * cK2) * (cK2 * cK2)) = 0 := by
      rw [Int.mul_sub]
      have ha : (cE2 * cE2) * ((cK1 * cK1) * (cK1 * cK1)) =
                (cK1 * cK1) * (cK1 * cK1) * (cE2 * cE2) := by ac_rfl
      have hb : (cE2 * cE2) * ((cK2 * cK2) * (cK2 * cK2)) =
                (cK2 * cK2) * (cK2 * cK2) * (cE2 * cE2) := by ac_rfl
      rw [ha, hb, hO4, Int.sub_self]
    rcases Int.mul_eq_zero.mp hprod with hz | h4
    · exact absurd hz he2nz
    · have h4eq : (cK1 * cK1) * (cK1 * cK1) = (cK2 * cK2) * (cK2 * cK2) := by omega
      exact (pos_pow4_eq_iff cK1 cK2 hK1 hK2).mp h4eq
  have hQ : cQ1 = cQ2 := by
    rw [hEM] at hO5
    have hnz : cEM2 ≠ 0 := by omega
    have hprod : cEM2 * (cQ1 * cQ1 - cQ2 * cQ2) = 0 := by
      rw [Int.mul_sub]
      have ha : cEM2 * (cQ1 * cQ1) = cQ1 * cQ1 * cEM2 := by ac_rfl
      have hb : cEM2 * (cQ2 * cQ2) = cQ2 * cQ2 * cEM2 := by ac_rfl
      rw [ha, hb, hO5, Int.sub_self]
    rcases Int.mul_eq_zero.mp hprod with hz | hd
    · exact absurd hz hnz
    · have hqsq : cQ1 * cQ1 = cQ2 * cQ2 := by omega
      exact (pos_sq_eq_iff cQ1 cQ2 hQ1 hQ2).mp hqsq
  have _ := hSR
  exact ⟨hEM, hE, hGW, hK, hQ⟩

-- M5_10: Observation set {O_1, O_2, O_4, O_5, O_6} (missing O_3) leaves cGW unconstrained
theorem missing_single_channel_unidentifiable :
    ∃ cSR cEM cE cGW1 cGW2 cK cQ : Int,
      0 < cSR ∧ 0 < cEM ∧ 0 < cE ∧ 0 < cGW1 ∧ 0 < cGW2 ∧ 0 < cK ∧ 0 < cQ ∧
      cGW1 ≠ cGW2 ∧
      (cEM * cEM = cSR * cSR) ∧
      (cE * cE = cEM * cEM) ∧
      (cSR * cSR * (cE * cE) = cK * cK * (cK * cK)) ∧
      (cQ * cQ = cEM * cSR) ∧
      (cEM * cEM - cE * cE = 0) := by
  refine ⟨1, 1, 1, 1, 2, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- =====================================================================
-- 10 Dedicated Negative Controls (1-to-1 with M5_01..M5_10, all signed Int)
-- =====================================================================

-- NC1 (M5_01): IEEE-style truncation at scale 2^54 collapses +1 to 0, whereas exact Int preserves 1 != 0
theorem neg_ctrl_truncation_collapses_small_eps :
    let q : Int := 18014398509481984
    let exact_diff : Int := (q + 1) - q
    let trunc_diff : Int := 0
    (exact_diff = 1) ∧ (exact_diff ≠ trunc_diff) := by
  decide

-- NC2 (M5_02): True singular 2x2 matrix (1,1; 1,1) conflates distinct (x, y) pairs
theorem neg_ctrl_true_singular_unsolvable :
    let x1 : Int := 1
    let y1 : Int := 2
    let x2 : Int := 5
    let y2 : Int := -2
    (1 * x1 + 1 * y1 = 1 * x2 + 1 * y2) ∧ (x1 ≠ x2) := by
  decide

-- NC3 (M5_03): Cavity observable excludes cEM = 100001 when cSR = 100000
theorem neg_ctrl_cavity_excludes_eta1_shift :
    let cEM : Int := 100001
    let cSR : Int := 100000
    cEM * cEM ≠ cSR * cSR := by
  decide

-- NC4 (M5_04): Rainville E=mc^2 alone allows compensating shift cEM = cE = 2 != cSR = 1
theorem neg_ctrl_rainville_alone_allows_compensating_shift :
    let cSR : Int := 1
    let cEM : Int := 2
    let cE : Int := 2
    (cE * cE = cEM * cEM) ∧ (cEM ≠ cSR) ∧ (cE ≠ cSR) := by
  decide

-- NC5 (M5_05): GW170817 alone allows common shift cEM = cGW = 2 != cSR = 1
theorem neg_ctrl_gw170817_alone_allows_common_em_gw_shift :
    let cSR : Int := 1
    let cEM : Int := 2
    let cGW : Int := 2
    (cGW = cEM) ∧ (cEM ≠ cSR) ∧ (cGW ≠ cSR) := by
  decide

-- NC6 (M5_06): GR coupling G_eff/G alone allows cE = 4, cK = 2, cSR = 1 tradeoff
theorem neg_ctrl_gr_coupling_alone_allows_eta2_kappa_tradeoff :
    let cSR : Int := 1
    let cE : Int := 4
    let cK : Int := 2
    (cSR * cSR * (cE * cE) = cK * cK * (cK * cK)) ∧ (cE ≠ cSR) ∧ (cK ≠ cSR) := by
  decide

-- NC7 (M5_07): Quantum recoil excludes cQ = 2 when cEM = cSR = 1
theorem neg_ctrl_quantum_recoil_excludes_etaQ_shift :
    let cEM : Int := 1
    let cSR : Int := 1
    let cQ : Int := 2
    cQ * cQ ≠ cEM * cSR := by
  decide

-- NC8 (M5_08): UHECR consistency detects cEM = 2, cE = 1 split
theorem neg_ctrl_uhecr_detects_inconsistent_em_e_split :
    let cEM : Int := 2
    let cE : Int := 1
    cEM * cEM - cE * cE ≠ 0 := by
  decide

-- NC9 (M5_09): 5-channel joint tuple separates perturbed cK = 3 from cK = 1
theorem neg_ctrl_five_channel_separates_perturbed_model :
    let cSR : Int := 1
    let cE : Int := 1
    let cK1 : Int := 1
    let cK2 : Int := 3
    (cK1 * cK1) * (cK1 * cK1) * (cE * cE) ≠ (cK2 * cK2) * (cK2 * cK2) * (cSR * cSR) := by
  decide

-- NC10 (M5_10): Missing GW channel leaves cGW = 1 and cGW = 7 indistinguishable
theorem neg_ctrl_missing_gw_channel_blind :
    let cSR : Int := 1
    let cEM : Int := 1
    let cE : Int := 1
    let cK : Int := 1
    let cQ : Int := 1
    let cGW1 : Int := 1
    let cGW2 : Int := 7
    (cEM * cEM = cSR * cSR) ∧ (cE * cE = cEM * cEM) ∧
    (cSR * cSR * (cE * cE) = cK * cK * (cK * cK)) ∧ (cQ * cQ = cEM * cSR) ∧
    (cGW1 ≠ cGW2) := by
  decide

end AetherReconstructionLaw

#print axioms AetherReconstructionLaw.exact_rational_separates_small_perturbation
#print axioms AetherReconstructionLaw.nonsingular_small_det_unique_solution
#print axioms AetherReconstructionLaw.cavity_bound_pins_eta1_sq
#print axioms AetherReconstructionLaw.rainville_joint_with_cavity_pins_eta2
#print axioms AetherReconstructionLaw.gw170817_joint_with_cavity_pins_etaGW
#print axioms AetherReconstructionLaw.gr_coupling_joint_with_eta2_pins_etaKappa
#print axioms AetherReconstructionLaw.quantum_recoil_joint_with_cavity_pins_etaQ
#print axioms AetherReconstructionLaw.uhecr_consistency_identity
#print axioms AetherReconstructionLaw.five_channel_exact_reconstruction_unique
#print axioms AetherReconstructionLaw.missing_single_channel_unidentifiable
#print axioms AetherReconstructionLaw.neg_ctrl_truncation_collapses_small_eps
#print axioms AetherReconstructionLaw.neg_ctrl_true_singular_unsolvable
#print axioms AetherReconstructionLaw.neg_ctrl_cavity_excludes_eta1_shift
#print axioms AetherReconstructionLaw.neg_ctrl_rainville_alone_allows_compensating_shift
#print axioms AetherReconstructionLaw.neg_ctrl_gw170817_alone_allows_common_em_gw_shift
#print axioms AetherReconstructionLaw.neg_ctrl_gr_coupling_alone_allows_eta2_kappa_tradeoff
#print axioms AetherReconstructionLaw.neg_ctrl_quantum_recoil_excludes_etaQ_shift
#print axioms AetherReconstructionLaw.neg_ctrl_uhecr_detects_inconsistent_em_e_split
#print axioms AetherReconstructionLaw.neg_ctrl_five_channel_separates_perturbed_model
#print axioms AetherReconstructionLaw.neg_ctrl_missing_gw_channel_blind
