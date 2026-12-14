/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherUnitGauge.lean — Project AETHER Milestone 1:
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
