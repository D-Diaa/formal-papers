module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Law of Sines, Second Law of Cosines, Angular Defect, and AAA Rigidity

This module establishes the sine-amplitude identity, the hyperbolic law of sines (product and
ratio forms), the second hyperbolic law of cosines, strict interior angle-sum inequalities, sharp
positivity of hyperbolic angular defect, and angle-angle-angle (AAA) congruence rigidity across
arbitrary real inner product spaces on `TauCeti.hyperboloid`.

## Main declarations

- `TauCeti.Hyperboloid.sinh_sq_mul_sin_sq_hyperboloidAngle`,
  `TauCeti.Hyperboloid.hyperboloidAmplitude_nonneg`,
  `TauCeti.Hyperboloid.sinh_mul_sinh_mul_sin_hyperboloidAngle`,
  `TauCeti.Hyperboloid.sin_hyperboloidAngle_pos_of_isNoncollinearTriple`,
  `TauCeti.Hyperboloid.hyperboloidAmplitude_pos_of_isNoncollinearTriple`: sine-amplitude identity
  and strict positivity on noncollinear triples.
- `TauCeti.Hyperboloid.sinh_mul_sin_hyperboloidAngle_eq`,
  `TauCeti.Hyperboloid.sinh_div_sin_hyperboloidAngle_eq_left`,
  `TauCeti.Hyperboloid.sinh_div_sin_hyperboloidAngle_eq_right`: hyperbolic law of sines.
- `TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_second_law_of_cosines`: second hyperbolic law of
  cosines.
- `TauCeti.Hyperboloid.hyperboloidAngle_add_lt_pi`,
  `TauCeti.Hyperboloid.hyperboloidAngle_sum_lt_pi`,
  `TauCeti.Hyperboloid.hyperboloidTriangleDefect_pos`,
  `TauCeti.Hyperboloid.hyperboloidTriangleDefect_eq_zero_of_not_isNoncollinearTriple`,
  `TauCeti.Hyperboloid.hyperboloidTriangleDefect_nonneg`,
  `TauCeti.Hyperboloid.hyperboloidTriangleDefect_pos_iff`: strict angle-sum inequality and sharp
  angular defect positivity.
- `TauCeti.Hyperboloid.hyperboloidDist_eq_of_hyperboloidAngle_eq`: AAA congruence rigidity across
  arbitrary real inner product spaces `E` and `F`.
-/

public section

open Set

namespace TauCeti.Hyperboloid

/-! ### Law of sines, second law of cosines, strict angular defect, and AAA rigidity -/

section SecondLawAndDefect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sinh_hyperboloidDist_pos {p q : hyperboloid E} (hq : q ≠ p) :
    0 < Real.sinh (hyperboloidDist p q) :=
  Real.sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr hq.symm)

private lemma sinh_hyperboloidDist_ne_zero {p q : hyperboloid E} (hq : q ≠ p) :
    Real.sinh (hyperboloidDist p q) ≠ 0 :=
  (sinh_hyperboloidDist_pos hq).ne'

/-- **Sine-amplitude identity**: for all `p, q, r : hyperboloid E`,
`sinh² d(p, q) * sinh² d(p, r) * sin² ∠_p(q, r) = hyperboloidAmplitude p q r`. -/
theorem sinh_sq_mul_sin_sq_hyperboloidAngle (p q r : hyperboloid E) :
    Real.sinh (hyperboloidDist p q) ^ 2 * Real.sinh (hyperboloidDist p r) ^ 2 *
        Real.sin (hyperboloidAngle p q r) ^ 2 =
      hyperboloidAmplitude p q r := by
  rcases eq_or_ne q p with rfl | hq
  · rw [hyperboloidAmplitude_def, hyperboloidDist_self, hyperboloidDist_comm q r]
    simp only [Real.sinh_zero, Real.cosh_zero, zero_pow two_ne_zero, zero_mul]; ring
  rcases eq_or_ne r p with rfl | hr
  · rw [hyperboloidAmplitude_def, hyperboloidDist_self, hyperboloidDist_comm q r]
    simp only [Real.sinh_zero, Real.cosh_zero, zero_pow two_ne_zero, mul_zero, zero_mul]; ring
  have hpq := sinh_hyperboloidDist_ne_zero hq
  have hpr := sinh_hyperboloidDist_ne_zero hr
  have hsin_sq : Real.sin (hyperboloidAngle p q r) ^ 2 =
      1 - Real.cos (hyperboloidAngle p q r) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (hyperboloidAngle p q r)]
  rw [hsin_sq, cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh, hyperboloidAmplitude_def]
  have hstep :
      Real.sinh (hyperboloidDist p q) ^ 2 * Real.sinh (hyperboloidDist p r) ^ 2 *
          (1 - ((Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
              Real.cosh (hyperboloidDist q r)) /
            (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r))) ^ 2) =
        Real.sinh (hyperboloidDist p q) ^ 2 * Real.sinh (hyperboloidDist p r) ^ 2 -
          (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
            Real.cosh (hyperboloidDist q r)) ^ 2 := by
    field_simp [hpq, hpr]
  rw [hstep, Real.sinh_sq (hyperboloidDist p q), Real.sinh_sq (hyperboloidDist p r)]
  ring

/-- Nonnegativity of the three-point hyperbolic amplitude `hyperboloidAmplitude p q r`. -/
theorem hyperboloidAmplitude_nonneg (p q r : hyperboloid E) :
    0 ≤ hyperboloidAmplitude p q r := by
  rw [← sinh_sq_mul_sin_sq_hyperboloidAngle]
  positivity

/-- Nonnegative square-root form of the sine-amplitude identity:
`sinh d(p, q) * sinh d(p, r) * sin ∠_p(q, r) = √(hyperboloidAmplitude p q r)`. -/
theorem sinh_mul_sinh_mul_sin_hyperboloidAngle (p q r : hyperboloid E) :
    Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r) *
        Real.sin (hyperboloidAngle p q r) =
      Real.sqrt (hyperboloidAmplitude p q r) := by
  have hnonneg := mul_nonneg
    (mul_nonneg (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg p q))
      (Real.sinh_nonneg_iff.mpr (hyperboloidDist_nonneg p r)))
    (sin_hyperboloidAngle_nonneg p q r)
  rw [← Real.sqrt_sq hnonneg, mul_pow, mul_pow, sinh_sq_mul_sin_sq_hyperboloidAngle]

/-- In a noncollinear hyperbolic triangle, `sin (hyperboloidAngle p q r) > 0`. -/
theorem sin_hyperboloidAngle_pos_of_isNoncollinearTriple {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : 0 < Real.sin (hyperboloidAngle p q r) := by
  obtain ⟨_, _, hpos, hlt⟩ := (isNoncollinearTriple_iff_angle_mem_Ioo p q r).mp h
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- Strict positivity of `hyperboloidAmplitude p q r` for noncollinear triples. -/
theorem hyperboloidAmplitude_pos_of_isNoncollinearTriple {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) : 0 < hyperboloidAmplitude p q r := by
  rw [← sinh_sq_mul_sin_sq_hyperboloidAngle]
  have hpq := sinh_hyperboloidDist_pos (ne_of_isNoncollinearTriple_qp h)
  have hpr := sinh_hyperboloidDist_pos (ne_of_isNoncollinearTriple_rp h)
  have hsin := sin_hyperboloidAngle_pos_of_isNoncollinearTriple h
  positivity

/-- **Hyperbolic law of sines** (unconditional product form): for all `p, q, r : hyperboloid E`,
`sinh d(p, r) * sin ∠_p(q, r) = sinh d(q, r) * sin ∠_q(p, r)`. -/
theorem sinh_mul_sin_hyperboloidAngle_eq (p q r : hyperboloid E) :
    Real.sinh (hyperboloidDist p r) * Real.sin (hyperboloidAngle p q r) =
      Real.sinh (hyperboloidDist q r) * Real.sin (hyperboloidAngle q p r) := by
  rcases eq_or_ne q p with rfl | hqp
  · rfl
  have h1 := sinh_mul_sinh_mul_sin_hyperboloidAngle p q r
  have h2 := sinh_mul_sinh_mul_sin_hyperboloidAngle q p r
  rw [hyperboloidDist_comm q p, hyperboloidAmplitude_comm_left q p r] at h2
  exact mul_left_cancel₀ (sinh_hyperboloidDist_ne_zero hqp) (by linarith)

/-- **Hyperbolic law of sines** (symmetric ratio form, first pair) for noncollinear `(p, q, r)`:
`sinh d(q, r) / sin ∠_p(q, r) = sinh d(p, r) / sin ∠_q(r, p)`. -/
theorem sinh_div_sin_hyperboloidAngle_eq_left {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) :
    Real.sinh (hyperboloidDist q r) / Real.sin (hyperboloidAngle p q r) =
      Real.sinh (hyperboloidDist p r) / Real.sin (hyperboloidAngle q r p) := by
  have hprod := sinh_mul_sin_hyperboloidAngle_eq p q r
  rw [hyperboloidAngle_comm q p r] at hprod
  rw [div_eq_div_iff (sin_hyperboloidAngle_pos_of_isNoncollinearTriple h).ne'
    (sin_hyperboloidAngle_pos_of_isNoncollinearTriple h.rot).ne']
  linarith

/-- **Hyperbolic law of sines** (symmetric ratio form, second pair) for noncollinear `(p, q, r)`:
`sinh d(p, r) / sin ∠_q(r, p) = sinh d(p, q) / sin ∠_r(p, q)`. -/
theorem sinh_div_sin_hyperboloidAngle_eq_right {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) :
    Real.sinh (hyperboloidDist p r) / Real.sin (hyperboloidAngle q r p) =
      Real.sinh (hyperboloidDist p q) / Real.sin (hyperboloidAngle r p q) := by
  simpa [hyperboloidDist_comm r p, hyperboloidDist_comm q p] using
    sinh_div_sin_hyperboloidAngle_eq_left h.rot

/-- **Second hyperbolic law of cosines**: for any noncollinear `(p, q, r)` on `hyperboloid E`,
`cosh d(q, r) = (cos ∠_q(r, p) * cos ∠_r(p, q) + cos ∠_p(q, r)) /
  (sin ∠_q(r, p) * sin ∠_r(p, q))`. -/
theorem cosh_hyperboloidDist_eq_second_law_of_cosines {p q r : hyperboloid E}
    (h : IsNoncollinearTriple p q r) :
    Real.cosh (hyperboloidDist q r) =
      (Real.cos (hyperboloidAngle q r p) * Real.cos (hyperboloidAngle r p q) +
          Real.cos (hyperboloidAngle p q r)) /
        (Real.sin (hyperboloidAngle q r p) * Real.sin (hyperboloidAngle r p q)) := by
  have ha_pos := sinh_hyperboloidDist_pos (ne_of_isNoncollinearTriple_rq h)
  have hb_pos := sinh_hyperboloidDist_pos (ne_of_isNoncollinearTriple_rp h)
  have hc_pos := sinh_hyperboloidDist_pos (ne_of_isNoncollinearTriple_qp h)
  have hsin_q := sin_hyperboloidAngle_pos_of_isNoncollinearTriple h.rot
  have hsin_r := sin_hyperboloidAngle_pos_of_isNoncollinearTriple h.rot.rot
  have hβ := sinh_mul_sinh_mul_sin_hyperboloidAngle q r p
  rw [hyperboloidDist_comm q p, hyperboloidAmplitude_rot p q r] at hβ
  have hγ := sinh_mul_sinh_mul_sin_hyperboloidAngle r p q
  rw [hyperboloidDist_comm r p, hyperboloidDist_comm r q, hyperboloidAmplitude_rot q r p,
    hyperboloidAmplitude_rot p q r] at hγ
  have hprod_sin :
      Real.sinh (hyperboloidDist q r) ^ 2 * Real.sinh (hyperboloidDist p r) *
          Real.sinh (hyperboloidDist p q) *
          (Real.sin (hyperboloidAngle q r p) * Real.sin (hyperboloidAngle r p q)) =
        hyperboloidAmplitude p q r := by
    have hm := congrArg₂ (· * ·) hβ hγ
    rw [Real.mul_self_sqrt (hyperboloidAmplitude_nonneg p q r)] at hm
    linarith
  have hnum :
      Real.sinh (hyperboloidDist q r) ^ 2 * Real.sinh (hyperboloidDist p r) *
          Real.sinh (hyperboloidDist p q) *
          (Real.cos (hyperboloidAngle q r p) * Real.cos (hyperboloidAngle r p q) +
            Real.cos (hyperboloidAngle p q r)) =
        Real.cosh (hyperboloidDist q r) * hyperboloidAmplitude p q r := by
    rw [cos_hyperboloidAngle, cos_hyperboloidAngle, cos_hyperboloidAngle,
      hyperboloidCosAngle_eq_cosh, hyperboloidCosAngle_eq_cosh, hyperboloidCosAngle_eq_cosh,
      hyperboloidDist_comm q p, hyperboloidDist_comm r p, hyperboloidDist_comm r q]
    have ha := ha_pos.ne'; have hb := hb_pos.ne'; have hc := hc_pos.ne'
    have hstep :
        Real.sinh (hyperboloidDist q r) ^ 2 * Real.sinh (hyperboloidDist p r) *
            Real.sinh (hyperboloidDist p q) *
            ((Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p q) -
                Real.cosh (hyperboloidDist p r)) /
              (Real.sinh (hyperboloidDist q r) * Real.sinh (hyperboloidDist p q)) *
              ((Real.cosh (hyperboloidDist p r) * Real.cosh (hyperboloidDist q r) -
                  Real.cosh (hyperboloidDist p q)) /
                (Real.sinh (hyperboloidDist p r) * Real.sinh (hyperboloidDist q r))) +
              (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
                  Real.cosh (hyperboloidDist q r)) /
                (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r))) =
          (Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p q) -
              Real.cosh (hyperboloidDist p r)) *
            (Real.cosh (hyperboloidDist p r) * Real.cosh (hyperboloidDist q r) -
              Real.cosh (hyperboloidDist p q)) +
            (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
                Real.cosh (hyperboloidDist q r)) *
              Real.sinh (hyperboloidDist q r) ^ 2 := by
      field_simp [ha, hb, hc]
    rw [hstep, Real.sinh_sq (hyperboloidDist q r), hyperboloidAmplitude_def]; ring
  rw [eq_div_iff (mul_pos hsin_q hsin_r).ne']
  have hden : 0 < Real.sinh (hyperboloidDist q r) ^ 2 * Real.sinh (hyperboloidDist p r) *
      Real.sinh (hyperboloidDist p q) := by positivity
  apply mul_left_cancel₀ hden.ne'
  linear_combination Real.cosh (hyperboloidDist q r) * hprod_sin - hnum

/-- For any noncollinear triple `(p, q, r)` on `hyperboloid E`, the sum of any two interior vertex
angles is strictly less than `π`: `hyperboloidAngle p q r + hyperboloidAngle q r p < π`. -/
theorem hyperboloidAngle_add_lt_pi {p q r : hyperboloid E} (h : IsNoncollinearTriple p q r) :
    hyperboloidAngle p q r + hyperboloidAngle q r p < Real.pi := by
  have ha_pos : 0 < hyperboloidDist q r :=
    (hyperboloidDist_pos_iff q r).mpr (ne_of_isNoncollinearTriple_qr h)
  have hb_pos : 0 < hyperboloidDist p r :=
    (hyperboloidDist_pos_iff p r).mpr (ne_of_isNoncollinearTriple_pr h)
  have hc_pos : 0 < hyperboloidDist p q :=
    (hyperboloidDist_pos_iff p q).mpr (ne_of_isNoncollinearTriple_pq h)
  have hsa := Real.sinh_pos_iff.mpr ha_pos
  have hsb := Real.sinh_pos_iff.mpr hb_pos
  have hsc := Real.sinh_pos_iff.mpr hc_pos
  rcases (isNoncollinearTriple_iff.mp h) with ⟨_, h2, h3⟩
  have hcosh_lt : Real.cosh (hyperboloidDist q r - hyperboloidDist p r) <
      Real.cosh (hyperboloidDist p q) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg hc_pos.le]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hid :
      Real.sinh (hyperboloidDist q r) *
          (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
            Real.cosh (hyperboloidDist q r)) +
        Real.sinh (hyperboloidDist p r) *
          (Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p q) -
            Real.cosh (hyperboloidDist p r)) =
        Real.sinh (hyperboloidDist q r + hyperboloidDist p r) *
          (Real.cosh (hyperboloidDist p q) -
            Real.cosh (hyperboloidDist q r - hyperboloidDist p r)) := by
    rw [Real.sinh_add, Real.cosh_sub]
    linear_combination
      Real.sinh (hyperboloidDist q r) * Real.cosh (hyperboloidDist q r) *
          Real.cosh_sq_sub_sinh_sq (hyperboloidDist p r) +
        Real.sinh (hyperboloidDist p r) * Real.cosh (hyperboloidDist p r) *
          Real.cosh_sq_sub_sinh_sq (hyperboloidDist q r)
  have hsum_cos_pos :
      0 < Real.cos (hyperboloidAngle p q r) + Real.cos (hyperboloidAngle q r p) := by
    rw [cos_hyperboloidAngle, cos_hyperboloidAngle, hyperboloidCosAngle_eq_cosh,
      hyperboloidCosAngle_eq_cosh, hyperboloidDist_comm q p, hyperboloidDist_comm r p]
    have hcomb :
        (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
            Real.cosh (hyperboloidDist q r)) /
          (Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r)) +
        (Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p q) -
            Real.cosh (hyperboloidDist p r)) /
          (Real.sinh (hyperboloidDist q r) * Real.sinh (hyperboloidDist p q)) =
        (Real.sinh (hyperboloidDist q r) *
            (Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
              Real.cosh (hyperboloidDist q r)) +
          Real.sinh (hyperboloidDist p r) *
            (Real.cosh (hyperboloidDist q r) * Real.cosh (hyperboloidDist p q) -
              Real.cosh (hyperboloidDist p r))) /
          (Real.sinh (hyperboloidDist q r) * Real.sinh (hyperboloidDist p r) *
            Real.sinh (hyperboloidDist p q)) := by
      field_simp [hsa.ne', hsb.ne', hsc.ne']
    rw [hcomb, hid]
    exact div_pos (mul_pos (Real.sinh_pos_iff.mpr (add_pos ha_pos hb_pos)) (sub_pos.mpr hcosh_lt))
      (mul_pos (mul_pos hsa hsb) hsc)
  have hα := hyperboloidAngle_mem_Icc p q r
  have hpi_sub : Real.pi - hyperboloidAngle p q r ∈ Icc 0 Real.pi :=
    ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcos_lt :
      Real.cos (Real.pi - hyperboloidAngle p q r) < Real.cos (hyperboloidAngle q r p) := by
    rw [Real.cos_pi_sub]; linarith
  by_contra hge
  have hcos_le := Real.strictAntiOn_cos.antitoneOn hpi_sub (hyperboloidAngle_mem_Icc q r p)
    (by linarith)
  linarith

/-- **Strict angle-sum inequality**: for any noncollinear triple `(p, q, r)` on `hyperboloid E`,
`hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q < π`. -/
theorem hyperboloidAngle_sum_lt_pi {p q r : hyperboloid E} (h : IsNoncollinearTriple p q r) :
    hyperboloidAngle p q r + hyperboloidAngle q r p + hyperboloidAngle r p q < Real.pi := by
  have hc_pos : 0 < hyperboloidDist p q :=
    (hyperboloidDist_pos_iff p q).mpr (ne_of_isNoncollinearTriple_pq h)
  have h1_lt : 1 < Real.cosh (hyperboloidDist p q) := Real.one_lt_cosh.mpr hc_pos.ne'
  have hsin_p := sin_hyperboloidAngle_pos_of_isNoncollinearTriple h
  have hsin_q := sin_hyperboloidAngle_pos_of_isNoncollinearTriple h.rot
  rw [cosh_hyperboloidDist_eq_second_law_of_cosines h.rot.rot,
    one_lt_div (mul_pos hsin_p hsin_q)] at h1_lt
  have hcos_gt :
      Real.cos (Real.pi - (hyperboloidAngle p q r + hyperboloidAngle q r p)) <
        Real.cos (hyperboloidAngle r p q) := by
    rw [Real.cos_pi_sub, Real.cos_add]; linarith
  have hα := ((isNoncollinearTriple_iff_angle_mem_Ioo p q r).mp h).2.2.1
  have hβ := ((isNoncollinearTriple_iff_angle_mem_Ioo q r p).mp h.rot).2.2.1
  have hsum_lt := hyperboloidAngle_add_lt_pi h
  have hpi_sub :
      Real.pi - (hyperboloidAngle p q r + hyperboloidAngle q r p) ∈ Icc 0 Real.pi :=
    ⟨by linarith, by linarith⟩
  by_contra hge
  have hcos_le := Real.strictAntiOn_cos.antitoneOn hpi_sub (hyperboloidAngle_mem_Icc r p q)
    (by linarith)
  linarith

/-- Strict positivity of `hyperboloidTriangleDefect` for noncollinear triples. -/
theorem hyperboloidTriangleDefect_pos {p q r : hyperboloid E} (h : IsNoncollinearTriple p q r) :
    0 < hyperboloidTriangleDefect p q r := by
  rw [hyperboloidTriangleDefect_def]
  linarith [hyperboloidAngle_sum_lt_pi h]

private lemma hyperboloidTriangleDefect_eq_zero_of_dist_eq_add {p q r : hyperboloid E}
    (hq : q ≠ p) (hr : r ≠ p) (hqr : q ≠ r)
    (hsum : hyperboloidDist q r = hyperboloidDist p q + hyperboloidDist p r) :
    hyperboloidTriangleDefect p q r = 0 := by
  have hα := (hyperboloidAngle_eq_pi_iff hq hr).mpr hsum
  have hβ : hyperboloidAngle q r p = 0 := by
    apply (hyperboloidAngle_eq_zero_iff hqr.symm hq.symm).mpr
    rw [hyperboloidDist_comm r p, hyperboloidDist_comm q p, hsum, add_sub_cancel_left,
      abs_of_nonneg (hyperboloidDist_nonneg p r)]
  have hγ : hyperboloidAngle r p q = 0 := by
    apply (hyperboloidAngle_eq_zero_iff hr.symm hqr).mpr
    rw [hyperboloidDist_comm r p, hyperboloidDist_comm r q, hsum,
      show hyperboloidDist p r - (hyperboloidDist p q + hyperboloidDist p r) =
        -hyperboloidDist p q by ring, abs_neg, abs_of_nonneg (hyperboloidDist_nonneg p q)]
  rw [hyperboloidTriangleDefect_def, hα, hβ, hγ]; ring

/-- For any pairwise distinct points `p, q, r : hyperboloid E` that are collinear
(`¬ IsNoncollinearTriple p q r`), the hyperbolic angular defect vanishes. -/
theorem hyperboloidTriangleDefect_eq_zero_of_not_isNoncollinearTriple {p q r : hyperboloid E}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) (hnc : ¬ IsNoncollinearTriple p q r) :
    hyperboloidTriangleDefect p q r = 0 := by
  have htri_qr : hyperboloidDist q r ≤ hyperboloidDist p q + hyperboloidDist p r := by
    simpa [hyperboloidDist_comm q p] using hyperboloidDist_triangle q p r
  have htri_pq : hyperboloidDist p q ≤ hyperboloidDist p r + hyperboloidDist q r := by
    simpa [hyperboloidDist_comm r q] using hyperboloidDist_triangle p r q
  by_cases h1 : hyperboloidDist q r = hyperboloidDist p q + hyperboloidDist p r
  · exact hyperboloidTriangleDefect_eq_zero_of_dist_eq_add hpq.symm hrp hqr h1
  by_cases h2 : hyperboloidDist p r = hyperboloidDist p q + hyperboloidDist q r
  · rw [← hyperboloidTriangleDefect_rot]
    apply hyperboloidTriangleDefect_eq_zero_of_dist_eq_add hqr.symm hpq hrp
    rw [hyperboloidDist_comm r p, hyperboloidDist_comm q p]; linarith
  by_cases h3 : hyperboloidDist p q = hyperboloidDist p r + hyperboloidDist q r
  · rw [← hyperboloidTriangleDefect_rot, ← hyperboloidTriangleDefect_rot]
    apply hyperboloidTriangleDefect_eq_zero_of_dist_eq_add hrp.symm hqr hpq
    rw [hyperboloidDist_comm r p, hyperboloidDist_comm r q]; linarith
  exact absurd (isNoncollinearTriple_iff.mpr
    ⟨lt_of_le_of_ne htri_qr h1, lt_of_le_of_ne (hyperboloidDist_triangle p q r) h2,
      lt_of_le_of_ne htri_pq h3⟩) hnc

/-- For any pairwise distinct points `p, q, r : hyperboloid E`, the hyperbolic angular defect is
nonnegative. -/
theorem hyperboloidTriangleDefect_nonneg {p q r : hyperboloid E}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 ≤ hyperboloidTriangleDefect p q r := by
  by_cases h : IsNoncollinearTriple p q r
  · exact (hyperboloidTriangleDefect_pos h).le
  · rw [hyperboloidTriangleDefect_eq_zero_of_not_isNoncollinearTriple hpq hqr hrp h]

/-- **Sharp positivity characterization of hyperbolic angular defect**: for pairwise distinct
points `p, q, r : hyperboloid E`, `0 < hyperboloidTriangleDefect p q r` if and only if
`(p, q, r)` is noncollinear. -/
theorem hyperboloidTriangleDefect_pos_iff {p q r : hyperboloid E}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    0 < hyperboloidTriangleDefect p q r ↔ IsNoncollinearTriple p q r := by
  refine ⟨fun hpos ↦ ?_, hyperboloidTriangleDefect_pos⟩
  by_contra hnc
  rw [hyperboloidTriangleDefect_eq_zero_of_not_isNoncollinearTriple hpq hqr hrp hnc] at hpos
  exact lt_irrefl _ hpos

end SecondLawAndDefect

section AAARigidity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma hyperboloidDist_opposite_eq_of_angle_eq {p q r : hyperboloid E}
    {p' q' r' : hyperboloid F}
    (h : IsNoncollinearTriple p q r) (h' : IsNoncollinearTriple p' q' r')
    (hα : hyperboloidAngle p q r = hyperboloidAngle p' q' r')
    (hβ : hyperboloidAngle q r p = hyperboloidAngle q' r' p')
    (hγ : hyperboloidAngle r p q = hyperboloidAngle r' p' q') :
    hyperboloidDist q r = hyperboloidDist q' r' := by
  apply Real.cosh_injOn (hyperboloidDist_nonneg q r) (hyperboloidDist_nonneg q' r')
  rw [cosh_hyperboloidDist_eq_second_law_of_cosines h,
    cosh_hyperboloidDist_eq_second_law_of_cosines h', hα, hβ, hγ]

/-- **Angle-angle-angle (AAA) congruence rigidity**: if noncollinear hyperbolic triangles
`(p, q, r)` in `hyperboloid E` and `(p', q', r')` in `hyperboloid F` have equal corresponding
interior vertex angles, then all three corresponding side lengths are equal. -/
theorem hyperboloidDist_eq_of_hyperboloidAngle_eq {p q r : hyperboloid E}
    {p' q' r' : hyperboloid F}
    (h : IsNoncollinearTriple p q r) (h' : IsNoncollinearTriple p' q' r')
    (hα : hyperboloidAngle p q r = hyperboloidAngle p' q' r')
    (hβ : hyperboloidAngle q r p = hyperboloidAngle q' r' p')
    (hγ : hyperboloidAngle r p q = hyperboloidAngle r' p' q') :
    hyperboloidDist q r = hyperboloidDist q' r' ∧
      hyperboloidDist p r = hyperboloidDist p' r' ∧
      hyperboloidDist p q = hyperboloidDist p' q' :=
  ⟨hyperboloidDist_opposite_eq_of_angle_eq h h' hα hβ hγ,
    by simpa only [hyperboloidDist_comm r p, hyperboloidDist_comm r' p'] using
      hyperboloidDist_opposite_eq_of_angle_eq h.rot h'.rot hβ hγ hα,
    hyperboloidDist_opposite_eq_of_angle_eq h.rot.rot h'.rot.rot hγ hα hβ⟩

end AAARigidity

end TauCeti.Hyperboloid
