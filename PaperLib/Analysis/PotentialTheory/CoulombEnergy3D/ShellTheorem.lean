module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# 3D Spherical Projection Averages and Newton's Shell Theorem

Three-dimensional Euclidean spherical projection identities, Newton's shell theorem for the
Coulomb kernel `‖x - y‖⁻¹` on `EuclideanSpace ℝ (Fin 3)`, radial Coulomb interaction bounds, and
exact singular ball integrals.

Every spherical average is taken with respect to the canonical normalized surface measure
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` on the unit sphere `S²`,
and every volume integral is taken with respect to canonical Lebesgue `volume` on
`EuclideanSpace ℝ (Fin 3)`.

## Main results

* 3D spherical projection averages:
  - `PaperLib.PotentialTheory.integral_uniformSphereMeasure_inner_fin3`
  - `PaperLib.PotentialTheory.integral_abs_inner_uniformSphereMeasure_fin3`
  - `PaperLib.PotentialTheory.integral_posPart_inner_uniformSphereMeasure_fin3`
* Newton's shell theorem on spheres and `ℝ³`:
  - `PaperLib.PotentialTheory.integral_inv_norm_sub_smul_uniformSphereMeasure_fin3`
  - `PaperLib.PotentialTheory.lintegral_radial_div_norm_sub_eq`
  - `PaperLib.PotentialTheory.integrable_radial_div_norm_sub_iff`
  - `PaperLib.PotentialTheory.integrable_radial_div_norm_sub_of_ne_zero`
  - `PaperLib.PotentialTheory.integrable_radial_div_norm_sub_of_div_norm`
  - `PaperLib.PotentialTheory.integral_radial_div_norm_sub_eq`
  - `PaperLib.PotentialTheory.integral_radial_div_norm_sub_le`
  - `PaperLib.PotentialTheory.integral_radial_div_norm_sub_le_integral_div_norm`
  - `PaperLib.PotentialTheory.integral_radial_div_norm_sub_eq_of_support_subset_closedBall`
  - `PaperLib.PotentialTheory.lintegral_mul_radial_div_norm_sub_le`
  - `PaperLib.PotentialTheory.integrable_prod_mul_radial_div_norm_sub`
  - `PaperLib.PotentialTheory.integrable_mul_radial_div_norm_sub`
  - `PaperLib.PotentialTheory.integral_mul_radial_div_norm_sub_le`
* Exact 3D ball integrals:
  - `PaperLib.PotentialTheory.volume_ball_fin3`
  - `PaperLib.PotentialTheory.integrableOn_inv_norm_sq_ball_fin3`
  - `PaperLib.PotentialTheory.integral_inv_norm_sq_ball_fin3`
  - `PaperLib.PotentialTheory.integrableOn_inv_norm_ball_fin3`
  - `PaperLib.PotentialTheory.integral_inv_norm_ball_fin3`

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972.
  DOI: `10.1007/978-3-642-65183-0`.
* Elliott Lieb and Michael Loss, *Analysis*, Graduate Studies in Mathematics, Vol. 14,
  American Mathematical Society, 2001. DOI: `10.1090/gsm/014`.
* Sylvia Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2015. DOI: `10.4171/152`.
* B. C. Carlson and G. S. Rushbrooke, *On the expansion of a Coulomb potential in spherical
  harmonics*, Math. Proc. Cambridge Philos. Soc. 46(4) (1950), 626–633.
  DOI: `10.1017/s0305004100026190`.
* Etienne Sandier and Sylvia Serfaty, *2D Coulomb gases and the renormalized energy*,
  Ann. Probab. 43(4) (2015), 2026–2083. DOI: `10.1214/14-aop927`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace

namespace PaperLib.PotentialTheory

/-! ### 3D spherical projection averages -/

/-- **Archimedes projection reduction on `S²`**: for any vector `x ∈ ℝ³` and measurable
`f : ℝ → ℝ`, the average of `f ⟪x, u⟫_ℝ` over the unit sphere `S²` with respect to the uniform
probability measure equals the one-dimensional integral `∫ s in 0..1, f (‖x‖ * (-1 + 2 * s))`. -/
theorem integral_uniformSphereMeasure_inner_fin3 (x : EuclideanSpace ℝ (Fin 3))
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ∫ s in (0 : ℝ)..(1 : ℝ), f (‖x‖ * (-1 + 2 * s)) := by
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin 3)) (by rw [finrank_euclideanSpace_fin]; norm_num) x
  rw [finrank_euclideanSpace_fin, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    div_self two_ne_zero] at hmap
  have h1 := (integral_map (φ := fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
    (continuous_const.inner continuous_subtype_val).measurable.aemeasurable
    hf.aestronglyMeasurable).symm
  rw [hmap] at h1
  rw [h1, integral_map (μ := ProbabilityTheory.betaMeasure 1 1)
    (by fun_prop : Continuous fun s : ℝ ↦ ‖x‖ * (-1 + 2 * s)).aemeasurable
    hf.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one zero_lt_one]
  have hbeta11 : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Gamma_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two,
      div_one]
  simp only [hbeta11, div_one, sub_self, rpow_zero, mul_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The spherical average of `|⟪x, u⟫_ℝ|` over the unit sphere `S²` in `ℝ³` equals `‖x‖ / 2`. -/
theorem integral_abs_inner_uniformSphereMeasure_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ‖x‖ / 2 := by
  rw [integral_uniformSphereMeasure_inner_fin3 x continuous_abs.measurable]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg x), intervalIntegral.integral_const_mul]
  have hcont : Continuous fun s : ℝ ↦ |-1 + 2 * s| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (0 : ℝ) (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hleft : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), |-1 + 2 * s| = 1 / 4 := by
    have hcongr : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), |-1 + 2 * s| =
        ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        rw [abs_of_nonpos (by linarith [hs.2])]; ring
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * s) s :=
      fun s _ ↦ ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hright : ∫ s in (1 / 2 : ℝ)..(1 : ℝ), |-1 + 2 * s| = 1 / 4 := by
    have hcongr : ∫ s in (1 / 2 : ℝ)..(1 : ℝ), |-1 + 2 * s| =
        ∫ s in (1 / 2 : ℝ)..(1 : ℝ), (-1 + 2 * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        exact abs_of_nonneg (by linarith [hs.1])
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) (1 : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (-1 + 2 * s) s :=
      fun s _ ↦ ((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [hleft, hright]; ring

/-- The spherical average of the positive part `max ⟪x, u⟫_ℝ 0` over the unit sphere `S²` in `ℝ³`
equals `‖x‖ / 4`. -/
theorem integral_posPart_inner_uniformSphereMeasure_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        max ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ‖x‖ / 4 := by
  have hsplit : ∀ a : ℝ, max a 0 = (a + |a|) / 2 := fun a ↦ by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, abs_of_nonpos ha]; ring
    · rw [max_eq_left ha, abs_of_nonneg ha]; ring
  simp_rw [hsplit]
  have hlin : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    refine Integrable.of_bound (continuous_const.inner continuous_subtype_val).aestronglyMeasurable
      ‖x‖ (Eventually.of_forall fun u ↦ ?_)
    simpa [mem_sphere_zero_iff_norm.mp u.2] using
      abs_real_inner_le_norm x (u : EuclideanSpace ℝ (Fin 3))
  have hlin_zero : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h := integral_uniformSphereMeasure_inner_fin3 x (f := id) measurable_id
    dsimp only [id_eq] at h
    rw [h, intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (-1 + 2 * s) s :=
      fun s _ ↦ ((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [integral_div, integral_add hlin hlin.abs, hlin_zero, zero_add,
    integral_abs_inner_uniformSphereMeasure_fin3]
  ring

/-! ### Newton's shell theorem on spheres and `ℝ³` -/

private lemma norm_sub_smul_sphere_fin3 (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ =
      sqrt (‖x‖ ^ 2 + t ^ 2 - 2 * t * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
  have hsq : ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ‖x‖ ^ 2 + t ^ 2 - 2 * t * ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.mp u.2,
      mul_one, inner_smul_right]
    ring
  rw [← hsq, sqrt_sq (norm_nonneg _)]

/-- **Newton's shell theorem on `S²`**: for any vector `x ∈ ℝ³` and radius `t ≥ 0` with `‖x‖ ≠ t`,
the uniform spherical average of the Coulomb kernel `‖x - t • u‖⁻¹` equals `(max ‖x‖ t)⁻¹`. -/
theorem integral_inv_norm_sub_smul_uniformSphereMeasure_fin3
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t) (hne : ‖x‖ ≠ t) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (max ‖x‖ t)⁻¹ := by
  by_cases hx0 : ‖x‖ = 0
  · have hxeq : x = 0 := norm_eq_zero.mp hx0
    simp only [hxeq, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht, norm_zero,
      max_eq_right ht]
    simp_rw [fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ mem_sphere_zero_iff_norm.mp u.2,
      mul_one]
    rw [integral_const, probReal_univ, one_smul]
  · by_cases ht0 : t = 0
    · simp only [ht0, zero_smul, sub_zero, max_eq_left (norm_nonneg x)]
      rw [integral_const, probReal_univ, one_smul]
    · set r : ℝ := ‖x‖ with hr
      have hrp : 0 < r := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      simp_rw [norm_sub_smul_sphere_fin3 x ht]
      let f : ℝ → ℝ := fun y ↦ (sqrt (r ^ 2 + t ^ 2 - 2 * t * y))⁻¹
      have hfmeas : Measurable f :=
        (continuous_sqrt.measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id))).inv
      rw [integral_uniformSphereMeasure_inner_fin3 x hfmeas, ← hr]
      simp_rw [f, show ∀ s : ℝ, r ^ 2 + t ^ 2 - 2 * t * (r * (-1 + 2 * s)) =
        (r + t) ^ 2 - 4 * r * t * s from fun s ↦ by ring]
      have hpos_on : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (r + t) ^ 2 - 4 * r * t * s := fun s hs ↦ by
        have h1 : 0 < (r - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have h2 : 0 ≤ 4 * r * t * (1 - s) := mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
        nlinarith
      let F : ℝ → ℝ := fun s ↦ -sqrt ((r + t) ^ 2 - 4 * r * t * s) / (2 * r * t)
      have hFderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F ((sqrt ((r + t) ^ 2 - 4 * r * t * s))⁻¹) s := fun s hs ↦ by
        have hpos := hpos_on s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)
        have hlin : HasDerivAt (fun u : ℝ ↦ (r + t) ^ 2 - 4 * r * t * u) (-(4 * r * t)) s :=
          ((hasDerivAt_const s ((r + t) ^ 2)).sub
            ((hasDerivAt_id' s).const_mul (4 * r * t))).congr_deriv (by ring)
        have hsq : HasDerivAt (fun u : ℝ ↦ sqrt ((r + t) ^ 2 - 4 * r * t * u))
            (-(2 * r * t) / sqrt ((r + t) ^ 2 - 4 * r * t * s)) s := by
          refine (hlin.sqrt hpos.ne').congr_deriv ?_
          field_simp [(sqrt_pos.mpr hpos).ne']
          ring
        refine (hsq.neg.div_const (2 * r * t)).congr_deriv ?_
        field_simp [(sqrt_pos.mpr hpos).ne', hrp.ne', htp.ne']
      have hintF : IntervalIntegrable (fun s ↦ (sqrt ((r + t) ^ 2 - 4 * r * t * s))⁻¹) volume 0 1 :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le zero_le_one]
          exact ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ (sqrt_pos.mpr (hpos_on s hs)).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hintF]
      have h0 : sqrt ((r + t) ^ 2 - 4 * r * t * 0) = r + t := by
        rw [mul_zero, sub_zero, sqrt_sq (by linarith)]
      have h1 : sqrt ((r + t) ^ 2 - 4 * r * t * 1) = |r - t| := by
        rw [show (r + t) ^ 2 - 4 * r * t * 1 = (r - t) ^ 2 by ring, sqrt_sq_eq_abs]
      simp only [F, h0, h1]
      rcases le_total r t with hrt | htr
      · rw [abs_of_nonpos (sub_nonpos.mpr hrt), max_eq_right hrt]
        field_simp [hrp.ne', htp.ne']
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr htr), max_eq_left htr]
        field_simp [hrp.ne', htp.ne']
        ring

private lemma lintegral_inv_enorm_sub_smul_toSphere_fin3
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t) (hne : ‖x‖ ≠ t) :
    ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ₑ)⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
        (ENNReal.ofReal (max ‖x‖ t))⁻¹ := by
  have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hStop : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ ≠ ⊤ :=
    measure_ne_top _ _
  have htri : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |‖x‖ - t| ≤ ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ := fun u ↦ by
    have hnt : ‖t • (u : EuclideanSpace ℝ (Fin 3))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simpa [hnt] using abs_norm_sub_norm_le x (t • (u : EuclideanSpace ℝ (Fin 3)))
  have hgap : 0 < |‖x‖ - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpos_dist : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ := fun u ↦ lt_of_lt_of_le hgap (htri u)
  have hmax_pos : 0 < max ‖x‖ t := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (norm_nonneg x) (lt_of_lt_of_le h (le_max_right _ _))
    · exact lt_of_le_of_lt ht (lt_of_lt_of_le h (le_max_left _ _))
  have hcont_norm : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ := by fun_prop
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹ :=
    hcont_norm.inv₀ fun u ↦ (hpos_dist u).ne'
  have hint : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable |‖x‖ - t|⁻¹
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_anti₀ hgap (htri u)
  have heq_ofReal : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ₑ)⁻¹) =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ENNReal.ofReal (‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹) := by
    funext u
    rw [ENNReal.ofReal_inv_of_pos (hpos_dist u), ofReal_norm]
  have hunif :
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (‖x - t • (u : EuclideanSpace ℝ (Fin 3))‖ₑ)⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (ENNReal.ofReal (max ‖x‖ t))⁻¹ := by
    rw [heq_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun u ↦ inv_nonneg.mpr (norm_nonneg _)),
      integral_inv_norm_sub_smul_uniformSphereMeasure_fin3 x ht hne,
      ENNReal.ofReal_inv_of_pos hmax_pos]
  rw [TauCeti.Probability.uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul] at hunif
  have hmul := congrArg ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ * ·) hunif
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hS0 hStop, one_mul] using hmul

private lemma lintegral_eq_lintegral_Ioi_lintegral_toSphere_fin3
    {h : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), h y ∂volume =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          h (r • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hh, finrank_euclideanSpace_fin]
  have hm : AEMeasurable
      (Function.uncurry fun (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ) ↦
        ENNReal.ofReal (r ^ (3 - 1)) * h (r • (u : EuclideanSpace ℝ (Fin 3))))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod (volume.restrict (Ioi 0))) := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      (hh.comp (measurable_snd.smul
        (continuous_subtype_val.measurable.comp measurable_fst)))).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hmeas : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      h (r • (u : EuclideanSpace ℝ (Fin 3))) :=
    hh.comp (by fun_prop : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      r • (u : EuclideanSpace ℝ (Fin 3))).measurable
  exact lintegral_const_mul (ENNReal.ofReal (r ^ 2)) hmeas

/-- **Newton's shell theorem in `ℝ³` (Lebesgue integral form)**: for every measurable radial
profile `g : ℝ → ℝ≥0∞` and every evaluation point `x ∈ ℝ³`,
`∫⁻ y, g ‖y‖ / ‖x - y‖ₑ = ∫⁻ y, g ‖y‖ / ENNReal.ofReal (max ‖x‖ ‖y‖)`. -/
theorem lintegral_radial_div_norm_sub_eq
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ₑ ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ENNReal.ofReal (max ‖x‖ ‖y‖) ∂volume := by
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖ₑ :=
    (hg.comp measurable_norm).div
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ₑ).measurable
  have h2 : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ENNReal.ofReal (max ‖x‖ ‖y‖) :=
    (hg.comp measurable_norm).div
      (ENNReal.measurable_ofReal.comp (measurable_const.max measurable_norm))
  rw [lintegral_eq_lintegral_Ioi_lintegral_toSphere_fin3 h1,
    lintegral_eq_lintegral_Ioi_lintegral_toSphere_fin3 h2]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ r : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖x‖ ≠ r :=
    ae_restrict_of_ae (by
      filter_upwards [(volume : Measure ℝ).ae_ne ‖x‖] with r hr
      exact hr.symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with r hr hxr
  have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ = r := fun u ↦ by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), mem_sphere_zero_iff_norm.mp u.2, mul_one]
  congr 1
  simp_rw [hnorm, div_eq_mul_inv]
  have hmeas_inv : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (‖x - r • (u : EuclideanSpace ℝ (Fin 3))‖ₑ)⁻¹ :=
    (by fun_prop : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖x - r • (u : EuclideanSpace ℝ (Fin 3))‖ₑ).measurable.inv
  rw [lintegral_const_mul (g r) hmeas_inv,
    lintegral_inv_enorm_sub_smul_toSphere_fin3 x (le_of_lt hr) hxr,
    lintegral_const]
  ring

private lemma lintegral_enorm_radial_div_norm_sub_eq
    {g : ℝ → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖ / ‖x - y‖‖ₑ ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖ / max ‖x‖ ‖y‖‖ₑ ∂volume := by
  have h1 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖ / ‖x - y‖‖ₑ ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖‖ₑ / ‖x - y‖ₑ ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne x] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
      ENNReal.ofReal_div_of_pos hpos, ofReal_norm, ← Real.norm_eq_abs, ofReal_norm]
  have h2 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖ / max ‖x‖ ‖y‖‖ₑ ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖g ‖y‖‖ₑ / ENNReal.ofReal (max ‖x‖ ‖y‖) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with y hy
    have hpos : 0 < max ‖x‖ ‖y‖ := lt_of_lt_of_le (norm_pos_iff.mpr hy) (le_max_right _ _)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
      ENNReal.ofReal_div_of_pos hpos, ← Real.norm_eq_abs, ofReal_norm]
  rw [h1, h2]
  exact lintegral_radial_div_norm_sub_eq hg.eNorm x

/-- Exact integrability equivalence for Newton's shell theorem: for any measurable radial profile
`g : ℝ → ℝ` and any `x ∈ ℝ³`, `y ↦ g ‖y‖ / ‖x - y‖` is integrable if and only if
`y ↦ g ‖y‖ / max ‖x‖ ‖y‖` is integrable. -/
theorem integrable_radial_div_norm_sub_iff
    {g : ℝ → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / max ‖x‖ ‖y‖) volume := by
  have hm1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume :=
    ((hg.comp measurable_norm).div
      (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / max ‖x‖ ‖y‖)
      volume :=
    ((hg.comp measurable_norm).div (measurable_const.max measurable_norm)).aestronglyMeasurable
  simp only [Integrable, hm1, hm2, true_and, HasFiniteIntegral,
    lintegral_enorm_radial_div_norm_sub_eq hg x]

/-- If `g ‖·‖ ∈ L¹(ℝ³)` for a measurable `g : ℝ → ℝ` and `x ≠ 0`, then the radial Coulomb
potential integrand `y ↦ g ‖y‖ / ‖x - y‖` is integrable on `ℝ³`. -/
theorem integrable_radial_div_norm_sub_of_ne_zero
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume := by
  rw [integrable_radial_div_norm_sub_iff hg x]
  refine (hint.div_const ‖x‖).mono
    ((hg.comp measurable_norm).div (measurable_const.max measurable_norm)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmax : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hxpos,
    abs_of_pos (lt_of_lt_of_le hxpos hmax)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hxpos hmax

/-- If `y ↦ g ‖y‖ / ‖y‖` is integrable on `ℝ³` for a measurable `g : ℝ → ℝ`, then
`y ↦ g ‖y‖ / ‖x - y‖` is integrable on `ℝ³` for every `x ∈ ℝ³` (including `x = 0`). -/
theorem integrable_radial_div_norm_sub_of_div_norm
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖y‖) volume)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume := by
  rw [integrable_radial_div_norm_sub_iff hg x]
  refine hint.mono
    ((hg.comp measurable_norm).div (measurable_const.max measurable_norm)).aestronglyMeasurable ?_
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with y hy
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax : ‖y‖ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hypos,
    abs_of_pos (lt_of_lt_of_le hypos hmax)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hypos hmax

private lemma integral_radial_div_norm_sub_eq_of_nonneg
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (x : EuclideanSpace ℝ (Fin 3))
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / max ‖x‖ ‖y‖) volume) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / max ‖x‖ ‖y‖ ∂volume := by
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume :=
    (integrable_radial_div_norm_sub_iff hg x).mpr hint
  have hnn1 : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ g ‖y‖ / ‖x - y‖ := fun y ↦
    div_nonneg (hg0 _ (norm_nonneg y)) (norm_nonneg _)
  have hnn2 : ∀ y : EuclideanSpace ℝ (Fin 3), 0 ≤ g ‖y‖ / max ‖x‖ ‖y‖ := fun y ↦
    div_nonneg (hg0 _ (norm_nonneg y)) (le_trans (norm_nonneg y) (le_max_right _ _))
  have hl1 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖y‖ / ‖x - y‖) ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖y‖) / ‖x - y‖ₑ ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne x] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    rw [ENNReal.ofReal_div_of_pos hpos, ofReal_norm]
  have hl2 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖y‖ / max ‖x‖ ‖y‖) ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖y‖) / ENNReal.ofReal (max ‖x‖ ‖y‖)
        ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with y hy
    have hpos : 0 < max ‖x‖ ‖y‖ := lt_of_lt_of_le (norm_pos_iff.mpr hy) (le_max_right _ _)
    rw [ENNReal.ofReal_div_of_pos hpos]
  have heq : ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume) =
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / max ‖x‖ ‖y‖ ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall hnn1),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn2),
      hl1, hl2]
    exact lintegral_radial_div_norm_sub_eq (ENNReal.measurable_ofReal.comp hg) x
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn1) (integral_nonneg hnn2)).mp heq

/-- **Newton's shell theorem in `ℝ³` (Bochner integral form)**: for any measurable radial profile
`g : ℝ → ℝ` and any `x ∈ ℝ³`,
`∫ y, g ‖y‖ / ‖x - y‖ = ∫ y, g ‖y‖ / max ‖x‖ ‖y‖`. -/
theorem integral_radial_div_norm_sub_eq
    {g : ℝ → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / max ‖x‖ ‖y‖ ∂volume := by
  by_cases hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / max ‖x‖ ‖y‖) volume
  · let gp : ℝ → ℝ := fun r ↦ max (g r) 0
    let gm : ℝ → ℝ := fun r ↦ max (-g r) 0
    have hgp_meas : Measurable gp := hg.max measurable_const
    have hgm_meas : Measurable gm := hg.neg.max measurable_const
    have hgp_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ gp ‖y‖ / max ‖x‖ ‖y‖) volume := by
      refine hint.mono
        ((hgp_meas.comp measurable_norm).div
          (measurable_const.max measurable_norm)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (le_max_right (g ‖y‖) 0)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hgm_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ gm ‖y‖ / max ‖x‖ ‖y‖) volume := by
      refine hint.mono
        ((hgm_meas.comp measurable_norm).div
          (measurable_const.max measurable_norm)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (le_max_right (-g ‖y‖) 0)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hdecomp : ∀ a : ℝ, a = max a 0 - max (-a) 0 := fun a ↦ by
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha)]; ring
      · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]; ring
    have hsub1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) =
        fun y ↦ gp ‖y‖ / ‖x - y‖ - gm ‖y‖ / ‖x - y‖ := by
      funext y; dsimp [gp, gm]; rw [← sub_div, ← hdecomp]
    have hsub2 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / max ‖x‖ ‖y‖) =
        fun y ↦ gp ‖y‖ / max ‖x‖ ‖y‖ - gm ‖y‖ / max ‖x‖ ‖y‖ := by
      funext y; dsimp [gp, gm]; rw [← sub_div, ← hdecomp]
    rw [hsub1, hsub2,
      integral_sub ((integrable_radial_div_norm_sub_iff hgp_meas x).mpr hgp_int)
        ((integrable_radial_div_norm_sub_iff hgm_meas x).mpr hgm_int),
      integral_sub hgp_int hgm_int,
      integral_radial_div_norm_sub_eq_of_nonneg hgp_meas (fun _ _ ↦ le_max_right _ _) x hgp_int,
      integral_radial_div_norm_sub_eq_of_nonneg hgm_meas (fun _ _ ↦ le_max_right _ _) x hgm_int]
  · have hint1 : ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖x - y‖) volume := by
      rwa [integrable_radial_div_norm_sub_iff hg x]
    rw [integral_undef hint1, integral_undef hint]

/-- **Newton point-mass upper bound**: the Coulomb potential of a nonnegative integrable radial
density `g ‖·‖` at any nonzero point `x ∈ ℝ³` is bounded above by the point-mass potential
`(∫ y, g ‖y‖) / ‖x‖`. -/
theorem integral_radial_div_norm_sub_le
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume ≤
      (∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ ∂volume) / ‖x‖ := by
  rw [integral_radial_div_norm_sub_eq hg x, ← integral_div]
  refine integral_mono
    ((integrable_radial_div_norm_sub_iff hg x).mp
      (integrable_radial_div_norm_sub_of_ne_zero hg hint hx))
    (hint.div_const ‖x‖) fun y ↦ ?_
  exact div_le_div_of_nonneg_left (hg0 _ (norm_nonneg y)) (norm_pos_iff.mpr hx) (le_max_left _ _)

/-- **Newton origin-maximum bound**: the Coulomb potential of a nonnegative radial density `g ‖·‖`
with `g ‖·‖ / ‖·‖ ∈ L¹(ℝ³)` attains its global maximum at the origin:
`∫ y, g ‖y‖ / ‖x - y‖ ≤ ∫ y, g ‖y‖ / ‖y‖` for every `x ∈ ℝ³`. -/
theorem integral_radial_div_norm_sub_le_integral_div_norm
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖ / ‖y‖) volume)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume ≤
      ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖y‖ ∂volume := by
  rw [integral_radial_div_norm_sub_eq hg x]
  refine integral_mono_ae
    ((integrable_radial_div_norm_sub_iff hg x).mp
      (integrable_radial_div_norm_sub_of_div_norm hg hint x))
    hint ?_
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with y hy
  exact div_le_div_of_nonneg_left (hg0 _ (norm_nonneg y)) (norm_pos_iff.mpr hy) (le_max_right _ _)

/-- **Newton exterior point-mass identity**: if a measurable radial density `y ↦ g ‖y‖` has
support contained in `Metric.closedBall 0 R`, then at every `x ∈ ℝ³` with `R ≤ ‖x‖` its Coulomb
potential equals `(∫ y, g ‖y‖) / ‖x‖`. -/
theorem integral_radial_div_norm_sub_eq_of_support_subset_closedBall
    {g : ℝ → ℝ} (hg : Measurable g) {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) ⊆
      Metric.closedBall 0 R)
    (hR : R ≤ ‖x‖) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ / ‖x - y‖ ∂volume =
      (∫ y : EuclideanSpace ℝ (Fin 3), g ‖y‖ ∂volume) / ‖x‖ := by
  rw [integral_radial_div_norm_sub_eq hg x, ← integral_div]
  congr 1
  funext y
  by_cases hy : y ∈ Function.support (fun z : EuclideanSpace ℝ (Fin 3) ↦ g ‖z‖)
  · have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hsupp hy
    rw [max_eq_left (hyR.trans hR)]
  · have hgy : g ‖y‖ = 0 := Function.notMem_support.mp hy
    rw [hgy, zero_div, zero_div]

/-- **Radial Coulomb interaction bound (`ℝ≥0∞` form)**: for any measurable `f : ℝ³ → ℝ≥0∞` and
measurable radial profile `g : ℝ → ℝ≥0∞`,
`∫⁻ x, (∫⁻ y, f y / ‖x - y‖ₑ) * g ‖x‖ ≤ (∫⁻ y, f y) * (∫⁻ x, g ‖x‖ / ‖x‖ₑ)`. -/
theorem lintegral_mul_radial_div_norm_sub_le
    {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        (∫⁻ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ₑ ∂volume) * g ‖x‖ ∂volume ≤
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), f y ∂volume) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖x‖ₑ ∂volume) := by
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ₑ ∂volume) * g ‖x‖ =
        ∫⁻ y : EuclideanSpace ℝ (Fin 3), (f y / ‖x - y‖ₑ) * g ‖x‖ ∂volume := fun x ↦
    (lintegral_mul_const _ (hf.div (continuous_const.sub continuous_id).eNorm.measurable)).symm
  simp_rw [hinner]
  have hprod_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ (f y / ‖x - y‖ₑ) * g ‖x‖)
      (volume.prod volume) :=
    (((hf.comp measurable_snd).div (continuous_fst.sub continuous_snd).eNorm.measurable).mul
      (hg.comp (measurable_norm.comp measurable_fst))).aemeasurable
  rw [lintegral_lintegral_swap hprod_meas]
  have hrew : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), (f y / ‖x - y‖ₑ) * g ‖x‖ ∂volume =
        f y * ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖y - x‖ₑ ∂volume := fun y ↦ by
    have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ / ‖y - x‖ₑ :=
      (hg.comp measurable_norm).div (continuous_const.sub continuous_id).eNorm.measurable
    rw [← lintegral_const_mul (f y) hmeas]
    refine lintegral_congr fun x ↦ ?_
    have hsym : ‖x - y‖ₑ = ‖y - x‖ₑ := by rw [← eNorm_neg, neg_sub]
    rw [hsym, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hrew, lintegral_radial_div_norm_sub_eq hg]
  calc
    ∫⁻ y : EuclideanSpace ℝ (Fin 3),
        f y * ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ENNReal.ofReal (max ‖y‖ ‖x‖) ∂volume
        ∂volume
      ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 3),
          f y * ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖x‖ₑ ∂volume ∂volume := by
        refine lintegral_mono fun y ↦ mul_le_mul_right (lintegral_mono fun x ↦ ?_) (f y)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        refine mul_le_mul_right (ENNReal.inv_le_inv.mpr ?_) (g ‖x‖)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_max_right ‖y‖ ‖x‖)
    _ = (∫⁻ y : EuclideanSpace ℝ (Fin 3), f y ∂volume) *
          (∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖x‖ₑ ∂volume) :=
        lintegral_mul_const _ hf

private lemma radial_mul_potential_lintegral_le
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal ((∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖)
        ∂volume ≤
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f y) ∂volume) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖) / ‖x‖ₑ ∂volume) := by
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal ((∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖)
        ∂volume
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 3),
          (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f y) / ‖x - y‖ₑ ∂volume) *
            ENNReal.ofReal (g ‖x‖) ∂volume := by
        refine lintegral_mono fun x ↦ ?_
        have hI_nonneg : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume :=
          integral_nonneg fun y ↦ div_nonneg (hf0 y) (norm_nonneg _)
        rw [ENNReal.ofReal_mul hI_nonneg]
        refine mul_le_mul_left ?_ (ENNReal.ofReal (g ‖x‖))
        by_cases hix : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ f y / ‖x - y‖) volume
        · rw [ofReal_integral_eq_lintegral_ofReal hix
            (Eventually.of_forall fun y ↦ div_nonneg (hf0 y) (norm_nonneg _))]
          refine le_of_eq (lintegral_congr_ae ?_)
          filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne x] with y hy
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
          rw [ENNReal.ofReal_div_of_pos hpos, ofReal_norm]
        · rw [integral_undef hix, ENNReal.ofReal_zero]
          exact zero_le
    _ ≤ (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f y) ∂volume) *
          (∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖) / ‖x‖ₑ ∂volume) :=
        lintegral_mul_radial_div_norm_sub_le (ENNReal.measurable_ofReal.comp hf_meas)
          (ENNReal.measurable_ofReal.comp hg)

private lemma exists_measurable_nonneg_ae_eq
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y) :
    ∃ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ,
      Measurable f₀ ∧ (∀ y, 0 ≤ f₀ y) ∧ f =ᵐ[volume] f₀ ∧ Integrable f₀ volume := by
  let f₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ max (hf_int.aestronglyMeasurable.mk f y) 0
  have hf₀_meas : Measurable f₀ :=
    hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf₀_nonneg : ∀ y, 0 ≤ f₀ y := fun y ↦ le_max_right _ _
  have hf₀_ae : f =ᵐ[volume] f₀ := by
    filter_upwards [hf_int.aestronglyMeasurable.ae_eq_mk, hf0] with y hmk hy0
    dsimp [f₀]
    rw [← hmk, max_eq_left hy0]
  exact ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_ae, hf_int.congr hf₀_ae⟩

private lemma lintegral_ofReal_radial_div_norm_lt_top
    {g : ℝ → ℝ} (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_div : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ / ‖x‖) volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖) / ‖x‖ₑ ∂volume < ⊤ := by
  have heq : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖) / ‖x‖ₑ ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖ / ‖x‖) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [ENNReal.ofReal_div_of_pos hpos, ofReal_norm]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hg_div
    (Eventually.of_forall fun x ↦ div_nonneg (hg0 _ (norm_nonneg x)) (norm_nonneg x))]
  exact ENNReal.ofReal_lt_top

/-- Product integrability of the radial Coulomb interaction `(x, y) ↦ f y * g ‖x‖ / ‖x - y‖`
on `ℝ³ × ℝ³` when `f ∈ L¹(ℝ³)` is a.e. nonnegative and `g : ℝ → ℝ` is measurable, nonnegative on
`[0, ∞)`, with `x ↦ g ‖x‖ / ‖x‖` integrable on `ℝ³`. -/
theorem integrable_prod_mul_radial_div_norm_sub
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_div : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ / ‖x‖) volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.2 * g ‖p.1‖ / ‖p.1 - p.2‖) (volume.prod volume) := by
  obtain ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_ae, hf₀_int⟩ := exists_measurable_nonneg_ae_eq hf_int hf0
  have hcongr_ae : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.2 * g ‖p.1‖ / ‖p.1 - p.2‖) =ᵐ[volume.prod volume]
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        f₀ p.2 * g ‖p.1‖ / ‖p.1 - p.2‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hf₀_ae] with p hp
    dsimp only [Function.comp_apply] at hp
    rw [hp]
  rw [integrable_congr hcongr_ae]
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f₀ p.2 * g ‖p.1‖ / ‖p.1 - p.2‖) :=
    ((hf₀_meas.comp measurable_snd).mul (hg.comp (measurable_norm.comp measurable_fst))).div
      (continuous_fst.sub continuous_snd).norm.measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae_ne : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ∂volume.prod volume,
      p.1 ≠ p.2 := by
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.1 ≠ p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    refine Eventually.of_forall fun x ↦ ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne x] with y hy
    exact hy.symm
  have heq_lint :
      ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ‖f₀ p.2 * g ‖p.1‖ / ‖p.1 - p.2‖‖ₑ ∂volume.prod volume =
      ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (ENNReal.ofReal (f₀ p.2) / ‖p.1 - p.2‖ₑ) * ENNReal.ofReal (g ‖p.1‖)
        ∂volume.prod volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with p hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hnn_num : 0 ≤ f₀ p.2 * g ‖p.1‖ :=
      mul_nonneg (hf₀_nonneg p.2) (hg0 _ (norm_nonneg p.1))
    rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg hnn_num hpos.le),
      ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (hf₀_nonneg p.2), ofReal_norm,
      div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  have hprod_meas : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (ENNReal.ofReal (f₀ p.2) / ‖p.1 - p.2‖ₑ) * ENNReal.ofReal (g ‖p.1‖))
      (volume.prod volume) :=
    (((ENNReal.measurable_ofReal.comp (hf₀_meas.comp measurable_snd)).div
      (continuous_fst.sub continuous_snd).eNorm.measurable).mul
      (ENNReal.measurable_ofReal.comp
        (hg.comp (measurable_norm.comp measurable_fst)))).aemeasurable
  rw [heq_lint, lintegral_prod _ hprod_meas]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫⁻ y : EuclideanSpace ℝ (Fin 3),
        (ENNReal.ofReal (f₀ y) / ‖x - y‖ₑ) * ENNReal.ofReal (g ‖x‖) ∂volume =
      (∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f₀ y) / ‖x - y‖ₑ ∂volume) *
        ENNReal.ofReal (g ‖x‖) := fun x ↦
    lintegral_mul_const _
      ((ENNReal.measurable_ofReal.comp hf₀_meas).div
        (continuous_const.sub continuous_id).eNorm.measurable)
  simp_rw [hinner]
  have hfin1 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f₀ y) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₀_int (Eventually.of_forall hf₀_nonneg)]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt
    (lintegral_mul_radial_div_norm_sub_le (ENNReal.measurable_ofReal.comp hf₀_meas)
      (ENNReal.measurable_ofReal.comp hg))
    (ENNReal.mul_lt_top hfin1 (lintegral_ofReal_radial_div_norm_lt_top hg0 hg_div))

/-- Integrability of the radial Coulomb interaction `(∫ y, f y / ‖x - y‖) * g ‖x‖` when
`f ∈ L¹(ℝ³)` is a.e. nonnegative and `g : ℝ → ℝ` is measurable, nonnegative on `[0, ∞)`, with
`x ↦ g ‖x‖ / ‖x‖` integrable on `ℝ³`. -/
theorem integrable_mul_radial_div_norm_sub
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_div : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ / ‖x‖) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖) volume := by
  obtain ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_ae, hf₀_int⟩ := exists_measurable_nonneg_ae_eq hf_int hf0
  have hcongr_int : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖) =
      fun x ↦ (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖ := by
    funext x
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with y hy
    rw [hy]
  rw [hcongr_int]
  have hprod_sm : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f₀ p.2 / ‖p.1 - p.2‖) :=
    ((hf₀_meas.comp measurable_snd).div
      (continuous_fst.sub continuous_snd).norm.measurable).stronglyMeasurable
  have hsm : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖) :=
    hprod_sm.integral_prod_right'.mul (hg.comp measurable_norm).stronglyMeasurable
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖(∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖‖ₑ =
        ENNReal.ofReal ((∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖) := by
    intro x
    have hnn : 0 ≤ (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖ :=
      mul_nonneg (integral_nonneg fun y ↦ div_nonneg (hf₀_nonneg y) (norm_nonneg _))
        (hg0 _ (norm_nonneg x))
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
  simp_rw [henorm]
  have hfin1 : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f₀ y) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf₀_int (Eventually.of_forall hf₀_nonneg)]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (radial_mul_potential_lintegral_le hf₀_meas hf₀_nonneg hg)
    (ENNReal.mul_lt_top hfin1 (lintegral_ofReal_radial_div_norm_lt_top hg0 hg_div))

/-- **Radial Coulomb interaction bound (Bochner integral form)**: for a.e. nonnegative
`f ∈ L¹(ℝ³)` and measurable `g : ℝ → ℝ` nonnegative on `[0, ∞)` with `g ‖·‖ / ‖·‖ ∈ L¹(ℝ³)`,
`∫ x, (∫ y, f y / ‖x - y‖) * g ‖x‖ ≤ (∫ y, f y) * (∫ x, g ‖x‖ / ‖x‖)`. -/
theorem integral_mul_radial_div_norm_sub_le
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_div : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ / ‖x‖) volume) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        (∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖ ∂volume ≤
      (∫ y : EuclideanSpace ℝ (Fin 3), f y ∂volume) *
        (∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖x‖ ∂volume) := by
  obtain ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_ae, hf₀_int⟩ := exists_measurable_nonneg_ae_eq hf_int hf0
  have hcongr_lhs :
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (∫ y : EuclideanSpace ℝ (Fin 3), f y / ‖x - y‖ ∂volume) * g ‖x‖ ∂volume =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖ ∂volume := by
    congr 1
    funext x
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with y hy
    rw [hy]
  rw [hcongr_lhs, integral_congr_ae hf₀_ae]
  have hlhs_int := integrable_mul_radial_div_norm_sub hf₀_int (Eventually.of_forall hf₀_nonneg)
    hg hg0 hg_div
  have hlhs_nn : ∀ x : EuclideanSpace ℝ (Fin 3),
      0 ≤ (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y / ‖x - y‖ ∂volume) * g ‖x‖ := fun x ↦
    mul_nonneg (integral_nonneg fun y ↦ div_nonneg (hf₀_nonneg y) (norm_nonneg _))
      (hg0 _ (norm_nonneg x))
  have hrhs_nn : 0 ≤ (∫ y : EuclideanSpace ℝ (Fin 3), f₀ y ∂volume) *
      (∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ / ‖x‖ ∂volume) :=
    mul_nonneg (integral_nonneg hf₀_nonneg)
      (integral_nonneg fun x ↦ div_nonneg (hg0 _ (norm_nonneg x)) (norm_nonneg x))
  refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall hlhs_nn),
    ENNReal.ofReal_mul (integral_nonneg hf₀_nonneg),
    ofReal_integral_eq_lintegral_ofReal hf₀_int (Eventually.of_forall hf₀_nonneg),
    ofReal_integral_eq_lintegral_ofReal hg_div
      (Eventually.of_forall fun x ↦ div_nonneg (hg0 _ (norm_nonneg x)) (norm_nonneg x))]
  have hdiv : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖ / ‖x‖) ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (g ‖x‖) / ‖x‖ₑ ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 3))).ae_ne 0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [ENNReal.ofReal_div_of_pos hpos, ofReal_norm]
  rw [hdiv]
  exact radial_mul_potential_lintegral_le hf₀_meas hf₀_nonneg hg

/-! ### Exact 3D ball integrals -/

/-- Exact volume of the centered ball of radius `R ≥ 0` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem volume_ball_fin3 {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      4 * Real.pi / 3 * R ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The inverse-square kernel `x ↦ (‖x‖ ^ 2)⁻¹` is integrable on every centered ball in `ℝ³`. -/
theorem integrableOn_inv_norm_sq_ball_fin3 (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 2)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
  have h := TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := (-2 : ℝ)) (by rw [finrank_euclideanSpace_fin]; norm_num) (R := R)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_ball
  dsimp only
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]

/-- Exact integral of `(‖x‖ ^ 2)⁻¹` over the centered ball of radius `R ≥ 0` in `ℝ³`:
`∫ x in ball 0 R, (‖x‖ ^ 2)⁻¹ = 4 * π * R`. -/
theorem integral_inv_norm_sq_ball_fin3 {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, (‖x‖ ^ 2)⁻¹ ∂volume =
      4 * Real.pi * R := by
  have h := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := (-2 : ℝ)) (by rw [finrank_euclideanSpace_fin]; norm_num) hR
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-2 : ℝ)) =
      fun x ↦ (‖x‖ ^ 2)⁻¹ := by
    funext x
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  rw [hfun, finrank_euclideanSpace_fin, volume_ball_fin3 zero_le_one,
    show ((3 : ℕ) : ℝ) + (-2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  rw [h]
  ring

/-- The Coulomb kernel `x ↦ ‖x‖⁻¹` is integrable on every centered ball in `ℝ³`. -/
theorem integrableOn_inv_norm_ball_fin3 (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
  have h := TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := (-1 : ℝ)) (by rw [finrank_euclideanSpace_fin]; norm_num) (R := R)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_ball
  dsimp only
  rw [Real.rpow_neg_one]

/-- Exact integral of the Coulomb kernel `‖x‖⁻¹` over the centered ball of radius `R ≥ 0` in `ℝ³`:
`∫ x in ball 0 R, ‖x‖⁻¹ = 2 * π * R ^ 2`. -/
theorem integral_inv_norm_ball_fin3 {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x‖⁻¹ ∂volume =
      2 * Real.pi * R ^ 2 := by
  have h := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := (-1 : ℝ)) (by rw [finrank_euclideanSpace_fin]; norm_num) hR
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-1 : ℝ)) = fun x ↦ ‖x‖⁻¹ := by
    funext x
    rw [Real.rpow_neg_one]
  rw [hfun, finrank_euclideanSpace_fin, volume_ball_fin3 zero_le_one,
    show ((3 : ℕ) : ℝ) + (-1 : ℝ) = 2 by norm_num, Real.rpow_two] at h
  rw [h]
  ring

/-! ### Non-vacuity witnesses -/

-- Concrete spherical projection witness: along the first standard basis vector `e₀ ∈ ℝ³`, the
-- uniform spherical average of `|⟪e₀, u⟫_ℝ|` equals `1 / 2`.
example :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      1 / 2 := by
  rw [integral_abs_inner_uniformSphereMeasure_fin3, PiLp.norm_single, norm_one]

-- Concrete shell-theorem witness on the unit sphere (`t = 1`): averaging `‖x - u‖⁻¹` over `S²`
-- gives `1 / 2` at the exterior point `2 e₀` and `1` at the interior point `(1 / 2) e₀`.
example :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ) -
          (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 2) ∧
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ) -
          (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1) := by
  have h2 : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hhalf : ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [integral_inv_norm_sub_smul_uniformSphereMeasure_fin3 _ zero_le_one
      (by rw [h2]; norm_num), h2]
    norm_num
  · rw [integral_inv_norm_sub_smul_uniformSphereMeasure_fin3 _ zero_le_one
      (by rw [hhalf]; norm_num), hhalf]
    norm_num

-- Concrete 3D exterior Coulomb potential witness: the uniform density `1_{B(0, 1)}` on the unit
-- ball produces potential `2 * π / 3` at the exterior point `2 e₀`.
example :
    ∫ y : EuclideanSpace ℝ (Fin 3),
        (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ‖y‖ /
          ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ) - y‖ ∂volume =
      2 * Real.pi / 3 := by
  let g : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Iio
  have h2 : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) ⊆
      Metric.closedBall 0 1 := by
    intro y hy
    have hlt : ‖y‖ < 1 := by
      by_contra hnot
      exact hy (Set.indicator_of_notMem hnot _)
    exact mem_closedBall_zero_iff.mpr hlt.le
  rw [integral_radial_div_norm_sub_eq_of_support_subset_closedBall hg hsupp (by rw [h2]; norm_num),
    h2]
  have hind : (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    funext y
    by_cases hy : ‖y‖ < 1
    · simp [g, hy]
    · simp [g, hy]
  rw [hind, integral_indicator_one measurableSet_ball, volume_ball_fin3 zero_le_one]
  ring

end PaperLib.PotentialTheory
