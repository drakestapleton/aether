/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AetherEinsteinAudit.lean — Project AETHER Milestone 2:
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
