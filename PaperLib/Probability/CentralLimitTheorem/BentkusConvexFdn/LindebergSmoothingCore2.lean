module

public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore2
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic
public import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothingCore1

/-!
# Multivariate Lindeberg Replacement and Smooth Convex-Set Approximation

This module develops the Gaussian-mollification and multivariate Lindeberg replacement
machinery for convex sets in `ℝ^d`:

1. **Gaussian-mollified indicators** `gaussianSmooth A σ` and their directional derivatives
   up to order three via orthogonal Gaussian splitting (`orthSplit`), yielding an explicit
   cubic Taylor remainder bound `gaussianSmooth_taylor_bound`.
2. **Multivariate Lindeberg telescoping replacement** (`lindeberg_replacement_bound`) for
   sums of independent `ℝ^d`-valued random vectors with matching first and second moments
   and finite third moments.
3. **Smooth convex-set approximation** (`convex_lindeberg_approximation`), combining the
   Gaussian mollification sandwich with the Gaussian outer and inner shell bounds for
   convex sets to bound `|P(∑ X_i ∈ A) - γ(A)|`.
-/

@[expose] public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

/-! ### Section 1: One-Dimensional Standard Gaussian Moments and Hermite Derivatives -/

private lemma integral_orthSlice_poly {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (_hσ : 0 < σ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) (a : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hint : Integrable (fun v : ℝ => g v * gaussianPDFReal 0 1 v) volume) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * g ⟪z, u⟫_ℝ
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
    ∫ p : ℝ × (ℝ ∙ u)ᗮ,
      A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _))) *
        (g (p.1 - a) * gaussianPDFReal 0 1 (p.1 - a))
      ∂(volume.prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
  let F₁ : ℝ × (ℝ ∙ u)ᗮ → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) (x + σ • ((p.1 + a) • u + (p.2 : _))) * g p.1
  let F₂ : ℝ × (ℝ ∙ u)ᗮ → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _))) *
      (g (p.1 - a) * gaussianPDFReal 0 1 (p.1 - a))
  have hF₁_meas : Measurable F₁ := by
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => x + σ • ((p.1 + a) • u + (p.2 : _))) := by
      fun_prop
    exact (measurable_const.indicator hA).comp hmap |>.mul (hg.comp measurable_fst)
  have hF₂_meas : Measurable F₂ := by
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => x + σ • (p.1 • u + (p.2 : _))) := by
      fun_prop
    exact (measurable_const.indicator hA).comp hmap |>.mul
      ((hg.comp (measurable_fst.sub measurable_const)).mul
        ((measurable_gaussianPDFReal 0 1).comp (measurable_fst.sub measurable_const)))
  have hmp := measurePreserving_orthSplit hu
  have hcomp : ∀ z : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * g ⟪z, u⟫_ℝ =
        F₁ (orthSplit u z) := by
    intro z
    simp only [F₁, orthSplit]
    congr 2
    have hz := eq_inner_smul_add_orthProj hu z
    calc x + (a * σ) • u + σ • z
        = x + (a * σ) • u + σ • (⟪z, u⟫_ℝ • u + ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto z : _)) := by
          rw [← hz]
      _ = x + σ • ((⟪z, u⟫_ℝ + a) • u + ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto z : _)) := by
          simp only [smul_add, add_smul, smul_smul, mul_comm a σ]
          abel
  have hstep1 :
      ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * g ⟪z, u⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ p : ℝ × (ℝ ∙ u)ᗮ, F₁ p ∂((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    simp_rw [hcomp]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF₁_meas.aestronglyMeasurable]
  have hint_g1 : Integrable (fun v : ℝ => |g v|) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using hint.norm
  have hF₁_int : Integrable F₁ ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    refine (hint_g1.comp_fst (stdGaussian (ℝ ∙ u)ᗮ)).mono' hF₁_meas.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hind := abs_indicator_one_le A (x + σ • ((p.1 + a) • u + (p.2 : _)))
    calc |A.indicator (fun _ => (1 : ℝ)) (x + σ • ((p.1 + a) • u + (p.2 : _)))| * |g p.1|
        ≤ 1 * |g p.1| := by gcongr
      _ = |g p.1| := one_mul _
  have hF₂_int : Integrable F₂ (volume.prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    have hdom : Integrable (fun v : ℝ => |g (v - a) * gaussianPDFReal 0 1 (v - a)|) volume :=
      hint.norm.comp_sub_right a
    refine (hdom.comp_fst (stdGaussian (ℝ ∙ u)ᗮ)).mono' hF₂_meas.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hind := abs_indicator_one_le A (x + σ • (p.1 • u + (p.2 : _)))
    calc |A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _)))| *
          |g (p.1 - a) * gaussianPDFReal 0 1 (p.1 - a)|
        ≤ 1 * |g (p.1 - a) * gaussianPDFReal 0 1 (p.1 - a)| := by gcongr
      _ = |g (p.1 - a) * gaussianPDFReal 0 1 (p.1 - a)| := one_mul _
  rw [hstep1, integral_prod_symm _ hF₁_int, integral_prod_symm _ hF₂_int]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [← integral_sub_right_eq_self (fun v : ℝ => gaussianPDFReal 0 1 v • F₁ (v, y)) a]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [F₁, F₂, smul_eq_mul, sub_add_cancel]
  ring

/-- Third directional derivative of `gaussianSmooth A σ` along `s ↦ x + s • h`. -/
lemma hasDerivAt_gaussianSmooth_third {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ)
    (x h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt
      (fun t => σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + t • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (σ⁻¹ ^ 3 * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + s • h + σ • z) *
          (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) s := by
  by_cases hh : h = 0
  · subst hh
    simpa using hasDerivAt_const s (0 : ℝ)
  set r : ℝ := ‖h‖
  have hr : 0 < r := norm_pos_iff.mpr hh
  set u : EuclideanSpace ℝ (Fin d) := r⁻¹ • h
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, r, hr.ne']
  have hru : r • u = h := by
    simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
  have hinner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, h⟫_ℝ = r * ⟪z, u⟫_ℝ := by
    intro z
    rw [← hru, inner_smul_right]
  let g₂ : ℝ → ℝ := fun v => v ^ 2 - 1
  let g₃ : ℝ → ℝ := fun v => v ^ 3 - 3 * v
  have hg₂_int : Integrable (fun v : ℝ => g₂ v * gaussianPDFReal 0 1 v) volume := by
    refine integrable_poly_mul_gaussianPDFReal g₂ (by fun_prop) 2 fun v => ?_
    have hv2 : v ^ 2 ≤ 1 + v ^ 4 := by nlinarith [sq_nonneg (v ^ 2 - 1)]
    calc |v ^ 2 - 1| ≤ |v ^ 2| + |1| := abs_sub _ _
      _ = v ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg v), abs_one]
      _ ≤ 2 * (1 + v ^ 4) := by nlinarith [sq_nonneg (v ^ 2)]
  have hg₃_int : Integrable (fun v : ℝ => g₃ v * gaussianPDFReal 0 1 v) volume :=
    integrable_poly_mul_gaussianPDFReal g₃ (by fun_prop) 4 abs_hermite3_le
  let μ : Measure (ℝ × (ℝ ∙ u)ᗮ) := volume.prod (stdGaussian (ℝ ∙ u)ᗮ)
  let F : ℝ → ℝ × (ℝ ∙ u)ᗮ → ℝ := fun a p =>
    A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _))) *
      (((p.1 - a) ^ 2 - 1) * gaussianPDFReal 0 1 (p.1 - a))
  let F' : ℝ → ℝ × (ℝ ∙ u)ᗮ → ℝ := fun a p =>
    A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _))) *
      (((p.1 - a) ^ 3 - 3 * (p.1 - a)) * gaussianPDFReal 0 1 (p.1 - a))
  set a₀ : ℝ := s * r / σ
  have hF_meas : ∀ a : ℝ, Measurable (F a) := by
    intro a
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => x + σ • (p.1 • u + (p.2 : _))) := by fun_prop
    exact ((measurable_const.indicator hA).comp hmap).mul
      ((((measurable_fst.sub measurable_const).pow_const 2).sub measurable_const).mul
        ((measurable_gaussianPDFReal 0 1).comp (measurable_fst.sub measurable_const)))
  have hF'_meas : Measurable (F' a₀) := by
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => x + σ • (p.1 • u + (p.2 : _))) := by fun_prop
    exact ((measurable_const.indicator hA).comp hmap).mul
      (((((measurable_fst.sub measurable_const).pow_const 3).sub
          (measurable_const.mul (measurable_fst.sub measurable_const)))).mul
        ((measurable_gaussianPDFReal 0 1).comp (measurable_fst.sub measurable_const)))
  have hF_int : Integrable (F a₀) μ := by
    have hdom : Integrable (fun v : ℝ => |g₂ (v - a₀) * gaussianPDFReal 0 1 (v - a₀)|) volume :=
      hg₂_int.norm.comp_sub_right a₀
    refine (hdom.comp_fst (stdGaussian (ℝ ∙ u)ᗮ)).mono' (hF_meas a₀).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hind := abs_indicator_one_le A (x + σ • (p.1 • u + (p.2 : _)))
    calc |A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _)))| *
          |g₂ (p.1 - a₀) * gaussianPDFReal 0 1 (p.1 - a₀)|
        ≤ 1 * |g₂ (p.1 - a₀) * gaussianPDFReal 0 1 (p.1 - a₀)| := by gcongr
      _ = |g₂ (p.1 - a₀) * gaussianPDFReal 0 1 (p.1 - a₀)| := one_mul _
  let bound : ℝ × (ℝ ∙ u)ᗮ → ℝ := fun p =>
    (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4) * Real.exp (-(1 / 8) * (p.1 - a₀) ^ 2)
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (fun w : ℝ =>
        (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4) * Real.exp (-(1 / 8) * (w - a₀) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _).comp_sub_right a₀
    exact h1.comp_fst (stdGaussian (ℝ ∙ u)ᗮ)
  have hderiv_a : HasDerivAt (fun a => ∫ p, F a p ∂μ) (∫ p, F' a₀ p ∂μ) a₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (s := Metric.ball a₀ 1)
      (Metric.ball_mem_nhds a₀ zero_lt_one)
      (Eventually.of_forall fun a => (hF_meas a).aestronglyMeasurable)
      hF_int
      hF'_meas.aestronglyMeasurable
      (ae_of_all _ fun p a ha => ?_)
      hbound_int
      (ae_of_all _ fun p a _ => ?_)).2
    · simp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul]
      have hind := abs_indicator_one_le A (x + σ • (p.1 • u + (p.2 : _)))
      calc |A.indicator (fun _ => (1 : ℝ)) (x + σ • (p.1 • u + (p.2 : _)))| *
            |((p.1 - a) ^ 3 - 3 * (p.1 - a)) * gaussianPDFReal 0 1 (p.1 - a)|
          ≤ 1 * ‖((p.1 - a) ^ 3 - 3 * (p.1 - a)) * gaussianPDFReal 0 1 (p.1 - a)‖ := by
            rw [Real.norm_eq_abs]; gcongr
        _ = ‖((p.1 - a) ^ 3 - 3 * (p.1 - a)) * gaussianPDFReal 0 1 (p.1 - a)‖ := one_mul _
        _ ≤ (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4) * Real.exp (-(1 / 8) * (p.1 - a₀) ^ 2) :=
            hermite3_gaussianPDFReal_bound a₀ p.1 a ha
    · exact (hasDerivAt_gaussianPDFReal_shift p.1 a).2.2.const_mul _
  have hlin : HasDerivAt (fun t : ℝ => t * r / σ) (r / σ) s := by
    simpa [mul_div_assoc] using ((hasDerivAt_id s).mul_const (r / σ))
  have hcomp : HasDerivAt (fun t : ℝ => (σ⁻¹ ^ 2 * r ^ 2) * ∫ p, F (t * r / σ) p ∂μ)
      ((σ⁻¹ ^ 2 * r ^ 2) * ((∫ p, F' a₀ p ∂μ) * (r / σ))) s :=
    (hderiv_a.comp s hlin).const_mul (σ⁻¹ ^ 2 * r ^ 2)
  have hfun_eq : (fun t : ℝ => (σ⁻¹ ^ 2 * r ^ 2) * ∫ p, F (t * r / σ) p ∂μ) =
      (fun t => σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    ext t
    have hslice := integral_orthSlice_poly hA hσ hu x (t * r / σ) g₂ (by fun_prop) hg₂_int
    have hta : t * r / σ * σ = t * r := div_mul_cancel₀ (t * r) hσ.ne'
    have harg : ∀ z : EuclideanSpace ℝ (Fin d),
        x + (t * r / σ * σ) • u + σ • z = x + t • h + σ • z := by
      intro z; rw [hta, mul_smul, hru]
    have hval : ∀ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2) =
        r ^ 2 * (A.indicator (fun _ => (1 : ℝ)) (x + (t * r / σ * σ) • u + σ • z) *
          g₂ ⟪z, u⟫_ℝ) := by
      intro z
      rw [harg z, hinner z]
      simp only [g₂, r]
      ring
    simp_rw [hval, integral_const_mul]
    rw [hslice]
    ring
  have hder_eq : (σ⁻¹ ^ 2 * r ^ 2) * ((∫ p, F' a₀ p ∂μ) * (r / σ)) =
      σ⁻¹ ^ 3 * ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + s • h + σ • z) *
          (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hslice := integral_orthSlice_poly hA hσ hu x a₀ g₃ (by fun_prop) hg₃_int
    have hsa : a₀ * σ = s * r := div_mul_cancel₀ (s * r) hσ.ne'
    have harg : ∀ z : EuclideanSpace ℝ (Fin d),
        x + (a₀ * σ) • u + σ • z = x + s • h + σ • z := by
      intro z; rw [hsa, mul_smul, hru]
    have hval : ∀ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + s • h + σ • z) *
          (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ) =
        r ^ 3 * (A.indicator (fun _ => (1 : ℝ)) (x + (a₀ * σ) • u + σ • z) *
          g₃ ⟪z, u⟫_ℝ) := by
      intro z
      rw [harg z, hinner z]
      simp only [g₃, r]
      ring
    simp_rw [hval, integral_const_mul]
    rw [hslice]
    simp only [div_eq_mul_inv]
    ring
  rw [hfun_eq, hder_eq] at hcomp
  exact hcomp

/-- Uniform bound on the third directional derivative of `gaussianSmooth A σ`. -/
lemma abs_gaussianSmooth_third_deriv_le {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    {σ : ℝ} (hσ : 0 < σ) (x h : EuclideanSpace ℝ (Fin d)) :
    |σ⁻¹ ^ 3 * ∫ z : EuclideanSpace ℝ (Fin d),
      Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) *
        (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ 5 * σ⁻¹ ^ 3 * ‖h‖ ^ 3 := by
  by_cases hh : h = 0
  · subst hh
    simp
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  set u : EuclideanSpace ℝ (Fin d) := ‖h‖⁻¹ • h
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
  have h_inner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, h⟫_ℝ = ‖h‖ * ⟪z, u⟫_ℝ := by
    intro z
    simp [u, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hnorm.ne']
  have hfactor : ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ = ‖h‖ ^ 3 * (⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ) := by
    intro z
    rw [h_inner z]
    ring
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ) 3)]
  have hgoal :
      |∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) *
          (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ 5 * ‖h‖ ^ 3 := by
    by_cases hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) *
          (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin d)))
    · have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) => ⟪z, u⟫_ℝ)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) := by
        simpa [Function.comp_def, orthSplit] using
          MeasurePreserving.comp measurePreserving_fst (measurePreserving_orthSplit hu)
      have hint_real : Integrable (fun t : ℝ => |t ^ 3 - 3 * t|) (gaussianReal 0 1) := by
        have h3 : Integrable (fun t : ℝ => ‖t‖ ^ 3) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 3).integrable_norm_pow (by norm_num)
        have h1 : Integrable (fun t : ℝ => ‖t‖) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal 1).integrable le_rfl).norm
        refine (h3.add (h1.const_mul 3)).mono'
          (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
        calc |t ^ 3 - 3 * t| ≤ |t ^ 3| + |3 * t| := abs_sub _ _
          _ = |t| ^ 3 + 3 * |t| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        hmp.integrable_comp_of_integrable hint_real
      have hint_dom : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          ‖h‖ ^ 3 * |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        hint_z.const_mul _
      calc
        |∫ z : EuclideanSpace ℝ (Fin d),
            Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) *
              (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))|
            ≤ ∫ z : EuclideanSpace ℝ (Fin d),
                ‖Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) *
                  (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)‖
                ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
              rw [← Real.norm_eq_abs]
              exact norm_integral_le_integral_norm _
        _ ≤ ∫ z : EuclideanSpace ℝ (Fin d),
              ‖h‖ ^ 3 * |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
              refine integral_mono hint.norm hint_dom fun z => ?_
              rw [hfactor z, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hnorm 3)]
              have hind : |Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z)| ≤ 1 := by
                by_cases hz : x + σ • z ∈ A <;> simp [hz]
              calc
                |Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z)| *
                    (‖h‖ ^ 3 * |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|)
                    ≤ 1 * (‖h‖ ^ 3 * |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|) := by gcongr
                _ = ‖h‖ ^ 3 * |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ| := one_mul _
        _ = ‖h‖ ^ 3 * ∫ z : EuclideanSpace ℝ (Fin d),
              |⟪z, u⟫_ℝ ^ 3 - 3 * ⟪z, u⟫_ℝ|
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := integral_const_mul _ _
        _ = ‖h‖ ^ 3 * ∫ t : ℝ, |t ^ 3 - 3 * t| ∂(gaussianReal 0 1) := by
              congr 1
              rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
        _ ≤ ‖h‖ ^ 3 * 5 := by
              gcongr
              exact integral_abs_hermite3_gaussianReal_le
        _ = 5 * ‖h‖ ^ 3 := mul_comm _ _
    · rw [integral_undef hint, abs_zero]
      positivity
  have hmul := mul_le_mul_of_nonneg_left hgoal (pow_nonneg (inv_nonneg.mpr hσ.le) 3)
  linarith

/-- Cubic Taylor remainder bound for the Gaussian-mollified indicator `gaussianSmooth A σ`. -/
theorem gaussianSmooth_taylor_bound {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ) (x h : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth A σ (x + h) - gaussianSmooth A σ x
      - ⟪gaussianSmoothGrad A σ x, h⟫_ℝ
      - (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          gaussianSmoothHess A σ x j k * h j * h k| ≤
      (5 / 6 : ℝ) * σ⁻¹ ^ 3 * ‖h‖ ^ 3 := by
  let f : ℝ → ℝ := fun t => gaussianSmooth A σ (x + t • h)
  let f1 : ℝ → ℝ := fun t =>
    σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
      Set.indicator A (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, h⟫_ℝ
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  let f2 : ℝ → ℝ := fun t =>
    σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
      Set.indicator A (fun _ => (1 : ℝ)) (x + t • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  let f3 : ℝ → ℝ := fun t =>
    σ⁻¹ ^ 3 * ∫ z : EuclideanSpace ℝ (Fin d),
      Set.indicator A (fun _ => (1 : ℝ)) (x + t • h + σ • z) *
        (⟪z, h⟫_ℝ ^ 3 - 3 * ‖h‖ ^ 2 * ⟪z, h⟫_ℝ)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  let M : ℝ := 5 * σ⁻¹ ^ 3 * ‖h‖ ^ 3
  have hf1 : ∀ s, HasDerivAt f (f1 s) s :=
    fun s => hasDerivAt_gaussianSmooth_first hA hσ x h s
  have hf2 : ∀ s, HasDerivAt f1 (f2 s) s :=
    fun s => hasDerivAt_gaussianSmooth_second hA hσ x h s
  have hf3 : ∀ s, HasDerivAt f2 (f3 s) s :=
    fun s => hasDerivAt_gaussianSmooth_third hA hσ x h s
  have hf3_le : ∀ s, |f3 s| ≤ M :=
    fun s => abs_gaussianSmooth_third_deriv_le A hσ (x + s • h) h
  let R : ℝ → ℝ := fun t =>
    f 1 - f t - (1 - t) * f1 t - (1 / 2 : ℝ) * (1 - t) ^ 2 * f2 t
  have h1m : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    intro t
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hR : ∀ t : ℝ, HasDerivAt R (-(1 / 2 : ℝ) * (1 - t) ^ 2 * f3 t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) * f1 s)
        ((-1) * f1 t + (1 - t) * f2 t) t := (h1m t).mul (hf2 t)
    have h3 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (1 - s) ^ 2 * f2 s)
        ((1 / 2 : ℝ) * ((2 : ℕ) * (1 - t) ^ (2 - 1) * (-1)) * f2 t +
          (1 / 2 : ℝ) * (1 - t) ^ 2 * f3 t) t :=
      (((h1m t).pow 2).const_mul (1 / 2 : ℝ)).mul (hf3 t)
    convert (((hasDerivAt_const t (f 1)).sub (hf1 t)).sub h2).sub h3 using 1
    push_cast
    ring
  have hR_lower : -(M / 6) ≤ R 0 := by
    let u : ℝ → ℝ := fun t => R t + (M / 6) * (1 - t) ^ 3
    have hu : ∀ t : ℝ, HasDerivAt u (-(1 / 2 : ℝ) * (1 - t) ^ 2 * (f3 t + M)) t := by
      intro t
      convert (hR t).add (((h1m t).pow 3).const_mul (M / 6)) using 1
      push_cast
      ring
    have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope u _ zero_lt_one hu_cont (fun t _ => hu t)
    have hfc : -M ≤ f3 c := (abs_le.mp (hf3_le c)).1
    have hsq : 0 ≤ (1 - c) ^ 2 := sq_nonneg (1 - c)
    have hslope : -(1 / 2 : ℝ) * (1 - c) ^ 2 * (f3 c + M) ≤ 0 := by nlinarith
    have hu1 : u 1 = 0 := by simp [u, R]
    have hu0 : u 0 = R 0 + M / 6 := by simp [u]
    rw [hu1, hu0] at hc
    linarith
  have hR_upper : R 0 ≤ M / 6 := by
    let v : ℝ → ℝ := fun t => R t - (M / 6) * (1 - t) ^ 3
    have hv : ∀ t : ℝ, HasDerivAt v ((1 / 2 : ℝ) * (1 - t) ^ 2 * (M - f3 t)) t := by
      intro t
      convert (hR t).sub (((h1m t).pow 3).const_mul (M / 6)) using 1
      push_cast
      ring
    have hv_cont : ContinuousOn v (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope v _ zero_lt_one hv_cont (fun t _ => hv t)
    have hfc : f3 c ≤ M := (abs_le.mp (hf3_le c)).2
    have hsq : 0 ≤ (1 - c) ^ 2 := sq_nonneg (1 - c)
    have hslope : 0 ≤ (1 / 2 : ℝ) * (1 - c) ^ 2 * (M - f3 c) := by nlinarith
    have hv1 : v 1 = 0 := by simp [v, R]
    have hv0 : v 0 = R 0 - M / 6 := by simp [v]
    rw [hv1, hv0] at hc
    linarith
  have hR0 : R 0 = gaussianSmooth A σ (x + h) - gaussianSmooth A σ x
      - ⟪gaussianSmoothGrad A σ x, h⟫_ℝ
      - (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          gaussianSmoothHess A σ x j k * h j * h k := by
    rw [inner_gaussianSmoothGrad_eq hA σ x h, sum_gaussianSmoothHess_eq hA σ x h]
    simp [R, f, f1, f2]
  rw [← hR0]
  have hM : M / 6 = (5 / 6 : ℝ) * σ⁻¹ ^ 3 * ‖h‖ ^ 3 := by
    dsimp [M]
    ring
  rw [← hM]
  exact abs_le.mpr ⟨hR_lower, hR_upper⟩

/-! ### Section 3: Multivariate Lindeberg Telescoping Replacement -/

/-- Pointwise single-step Lindeberg comparison at a deterministic base point `w` for
random vectors `X` and `Y` with matching first and second moments. -/
lemma lindeberg_pointwise_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {M B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (htaylor : ∀ x h,
      |f (x + h) - f x - ⟪g x, h⟫_ℝ
        - (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H x j k * h j * h k| ≤ M * ‖h‖ ^ 3)
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable (fun ω => ‖X ω‖ ^ 3) μ)
    (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) μ)
    (hmean : ∀ j : Fin d, ∫ ω, X ω j ∂μ = ∫ ω, Y ω j ∂μ)
    (hcov : ∀ j k : Fin d, ∫ ω, X ω j * X ω k ∂μ = ∫ ω, Y ω j * Y ω k ∂μ)
    (w : EuclideanSpace ℝ (Fin d)) :
    |∫ ω, f (w + X ω) ∂μ - ∫ ω, f (w + Y ω) ∂μ| ≤
      M * (∫ ω, ‖X ω‖ ^ 3 ∂μ + ∫ ω, ‖Y ω‖ ^ 3 ∂μ) := by
  have hsum_int : ∀ (s : Finset (Fin d)) (F : Fin d → Ω → ℝ),
      (∀ i ∈ s, Integrable (F i) μ) → Integrable (fun ω => ∑ i ∈ s, F i ω) μ := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hsum_integral : ∀ (s : Finset (Fin d)) (F : Fin d → Ω → ℝ),
      (∀ i ∈ s, Integrable (F i) μ) →
      ∫ ω, ∑ i ∈ s, F i ω ∂μ = ∑ i ∈ s, ∫ ω, F i ω ∂μ := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int : Integrable (fun ω => F a ω) μ := hF a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω => ∑ i ∈ s, F i ω) μ :=
        hsum_int s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
      rw [integral_add ha_int hs_int, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
  have hcoord_int : ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Z →
      Integrable (fun ω => ‖Z ω‖ ^ 3) μ →
      (∀ j : Fin d, Integrable (fun ω => Z ω j) μ) ∧
      (∀ j k : Fin d, Integrable (fun ω => Z ω j * Z ω k) μ) := by
    intro Z hZ_meas hZ_int
    have h1 : Integrable (fun ω => (1 : ℝ) + ‖Z ω‖ ^ 3) μ := (integrable_const 1).add hZ_int
    have hZ_j_meas : ∀ j : Fin d, Measurable (fun ω => Z ω j) := fun j =>
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable.comp hZ_meas
    refine ⟨fun j => h1.mono' (hZ_j_meas j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_),
      fun j k => h1.mono' ((hZ_j_meas j).mul (hZ_j_meas k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)⟩
    · have hle : ‖Z ω j‖ ≤ ‖Z ω‖ := PiLp.norm_apply_le (Z ω) j
      have h0 : 0 ≤ ‖Z ω‖ := norm_nonneg _
      rcases le_total ‖Z ω‖ 1 with h | h
      · linarith [pow_nonneg h0 3]
      · nlinarith [sq_nonneg ‖Z ω‖]
    · have hle1 : ‖Z ω j‖ ≤ ‖Z ω‖ := PiLp.norm_apply_le (Z ω) j
      have hle2 : ‖Z ω k‖ ≤ ‖Z ω‖ := PiLp.norm_apply_le (Z ω) k
      have h0 : 0 ≤ ‖Z ω‖ := norm_nonneg _
      have hmul : ‖Z ω j * Z ω k‖ ≤ ‖Z ω‖ ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul hle1 hle2 (norm_nonneg _) h0
      rcases le_total ‖Z ω‖ 1 with h | h
      · nlinarith [pow_nonneg h0 3]
      · nlinarith [sq_nonneg ‖Z ω‖]
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun h =>
    f w + ⟪g w, h⟫_ℝ + (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H w j k * h j * h k
  have hP_int_eq : ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Z →
      Integrable (fun ω => ‖Z ω‖ ^ 3) μ →
      Integrable (fun ω => P (Z ω)) μ ∧
      ∫ ω, P (Z ω) ∂μ = f w + ∑ j : Fin d, (∫ ω, Z ω j ∂μ) * g w j +
        (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H w j k * ∫ ω, Z ω j * Z ω k ∂μ := by
    intro Z hZ_meas hZ_int
    obtain ⟨hZ1, hZ2⟩ := hcoord_int hZ_meas hZ_int
    have hlin_eq : (fun ω => ⟪g w, Z ω⟫_ℝ) = fun ω => ∑ j : Fin d, Z ω j * g w j := by
      funext ω
      simp [PiLp.inner_apply, RCLike.inner_apply]
    have hlin_int : Integrable (fun ω => ⟪g w, Z ω⟫_ℝ) μ := by
      rw [hlin_eq]
      exact hsum_int Finset.univ (fun j ω => Z ω j * g w j) fun j _ => (hZ1 j).mul_const (g w j)
    have hquad_inner_int : ∀ j : Fin d,
        Integrable (fun ω => ∑ k : Fin d, H w j k * Z ω j * Z ω k) μ := fun j =>
      hsum_int Finset.univ (fun k ω => H w j k * Z ω j * Z ω k) fun k _ => by
        simpa [mul_assoc] using (hZ2 j k).const_mul (H w j k)
    have hquad_int : Integrable
        (fun ω => (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H w j k * Z ω j * Z ω k) μ :=
      (hsum_int Finset.univ (fun j ω => ∑ k : Fin d, H w j k * Z ω j * Z ω k)
        fun j _ => hquad_inner_int j).const_mul (1 / 2 : ℝ)
    have h1_int : Integrable (fun ω => f w + ⟪g w, Z ω⟫_ℝ) μ :=
      (integrable_const (f w)).add hlin_int
    have hP_int : Integrable (fun ω => P (Z ω)) μ := h1_int.add hquad_int
    refine ⟨hP_int, ?_⟩
    change ∫ ω, (f w + ⟪g w, Z ω⟫_ℝ +
      (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H w j k * Z ω j * Z ω k) ∂μ = _
    rw [integral_add h1_int hquad_int,
      integral_add (integrable_const (f w)) hlin_int, integral_const, probReal_univ, one_smul]
    congr 1
    · congr 1
      rw [hlin_eq, hsum_integral Finset.univ (fun j ω => Z ω j * g w j)
        fun j _ => (hZ1 j).mul_const (g w j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_mul_const (g w j) (fun ω => Z ω j)
    · rw [integral_const_mul,
        hsum_integral Finset.univ (fun j ω => ∑ k : Fin d, H w j k * Z ω j * Z ω k)
          fun j _ => hquad_inner_int j]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsum_integral Finset.univ (fun k ω => H w j k * Z ω j * Z ω k) fun k _ => by
        simpa [mul_assoc] using (hZ2 j k).const_mul (H w j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa [mul_assoc] using integral_const_mul (H w j k) (fun ω => Z ω j * Z ω k)
  have hrem_le : ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Z →
      Integrable (fun ω => ‖Z ω‖ ^ 3) μ →
      |∫ ω, f (w + Z ω) ∂μ - ∫ ω, P (Z ω) ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    intro Z hZ_meas hZ_int
    have hfZ_int : Integrable (fun ω => f (w + Z ω)) μ :=
      (integrable_const B).mono'
        (hf_meas.comp (measurable_const.add hZ_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hf_bdd (w + Z ω))
    have hPZ_int : Integrable (fun ω => P (Z ω)) μ := (hP_int_eq hZ_meas hZ_int).1
    rw [← integral_sub hfZ_int hPZ_int]
    calc
      |∫ ω, (f (w + Z ω) - P (Z ω)) ∂μ|
          ≤ ∫ ω, |f (w + Z ω) - P (Z ω)| ∂μ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω => f (w + Z ω) - P (Z ω))
      _ ≤ ∫ ω, M * ‖Z ω‖ ^ 3 ∂μ := by
            refine integral_mono ((hfZ_int.sub hPZ_int).norm) (hZ_int.const_mul M) fun ω => ?_
            have h := htaylor w (Z ω)
            have heq : f (w + Z ω) - P (Z ω) =
                f (w + Z ω) - f w - ⟪g w, Z ω⟫_ℝ -
                  (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H w j k * Z ω j * Z ω k := by
              dsimp [P]
              ring
            rwa [heq]
      _ = M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := integral_const_mul M _
  have hPX_eq_PY : ∫ ω, P (X ω) ∂μ = ∫ ω, P (Y ω) ∂μ := by
    rw [(hP_int_eq hX_meas hX_int).2, (hP_int_eq hY_meas hY_int).2]
    simp_rw [hmean, hcov]
  have hX_le := hrem_le hX_meas hX_int
  have hY_le := hrem_le hY_meas hY_int
  have hsplit : ∫ ω, f (w + X ω) ∂μ - ∫ ω, f (w + Y ω) ∂μ =
      (∫ ω, f (w + X ω) ∂μ - ∫ ω, P (X ω) ∂μ) -
      (∫ ω, f (w + Y ω) ∂μ - ∫ ω, P (Y ω) ∂μ) := by
    rw [hPX_eq_PY]
    ring
  rw [hsplit]
  calc
    |(∫ ω, f (w + X ω) ∂μ - ∫ ω, P (X ω) ∂μ) -
        (∫ ω, f (w + Y ω) ∂μ - ∫ ω, P (Y ω) ∂μ)|
        ≤ |∫ ω, f (w + X ω) ∂μ - ∫ ω, P (X ω) ∂μ| +
          |∫ ω, f (w + Y ω) ∂μ - ∫ ω, P (Y ω) ∂μ| := abs_sub _ _
    _ ≤ M * ∫ ω, ‖X ω‖ ^ 3 ∂μ + M * ∫ ω, ‖Y ω‖ ^ 3 ∂μ := add_le_add hX_le hY_le
    _ = M * (∫ ω, ‖X ω‖ ^ 3 ∂μ + ∫ ω, ‖Y ω‖ ^ 3 ∂μ) := by ring

/-- Disintegration of `∫ f (W + X) dμ` for independent `W` and `X` and bounded measurable `f`. -/
lemma integral_add_eq_double_integral_of_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    {W X : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : Measurable W) (hX_meas : Measurable X) (hind : IndepFun W X μ) :
    ∫ ω, f (W ω + X ω) ∂μ = ∫ w, (∫ ω, f (w + X ω) ∂μ) ∂(μ.map W) := by
  have : IsProbabilityMeasure (μ.map W) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hg_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (p.1 + p.2)) := hf_meas.comp measurable_add
  have hmap : μ.map (fun ω => (W ω, X ω)) = (μ.map W).prod (μ.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable hX_meas.aemeasurable).mp hind
  have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (p.1 + p.2)) ((μ.map W).prod (μ.map X)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hf_bdd (p.1 + p.2))
  calc
    ∫ ω, f (W ω + X ω) ∂μ
        = ∫ p, f (p.1 + p.2) ∂(μ.map (fun ω => (W ω, X ω))) :=
          (integral_map (hW_meas.prodMk hX_meas).aemeasurable hg_meas.aestronglyMeasurable).symm
    _ = ∫ p, f (p.1 + p.2) ∂((μ.map W).prod (μ.map X)) := by rw [hmap]
    _ = ∫ w, (∫ x, f (w + x) ∂(μ.map X)) ∂(μ.map W) := integral_prod _ hg_int
    _ = ∫ w, (∫ ω, f (w + X ω) ∂μ) ∂(μ.map W) := by
          congr 1
          ext w
          exact integral_map hX_meas.aemeasurable
            (hf_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable

/-- Single-step Lindeberg replacement when `W` is independent of `X` and of `Y`. -/
lemma lindeberg_single_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {M B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (htaylor : ∀ x h,
      |f (x + h) - f x - ⟪g x, h⟫_ℝ
        - (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H x j k * h j * h k| ≤ M * ‖h‖ ^ 3)
    {W X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : Measurable W) (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hWX : IndepFun W X μ) (hWY : IndepFun W Y μ)
    (hX_int : Integrable (fun ω => ‖X ω‖ ^ 3) μ)
    (hY_int : Integrable (fun ω => ‖Y ω‖ ^ 3) μ)
    (hmean : ∀ j : Fin d, ∫ ω, X ω j ∂μ = ∫ ω, Y ω j ∂μ)
    (hcov : ∀ j k : Fin d, ∫ ω, X ω j * X ω k ∂μ = ∫ ω, Y ω j * Y ω k ∂μ) :
    |∫ ω, f (W ω + X ω) ∂μ - ∫ ω, f (W ω + Y ω) ∂μ| ≤
      M * (∫ ω, ‖X ω‖ ^ 3 ∂μ + ∫ ω, ‖Y ω‖ ^ 3 ∂μ) := by
  have : IsProbabilityMeasure (μ.map W) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h_int : ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Z →
      Integrable (fun w => ∫ ω, f (w + Z ω) ∂μ) (μ.map W) := fun {Z} hZ => by
    refine Integrable.of_bound ?_ B (Eventually.of_forall fun w => ?_)
    · exact ((hf_meas.comp (measurable_fst.add (hZ.comp measurable_snd))).stronglyMeasurable
        |>.integral_prod_right').aestronglyMeasurable
    · calc
        ‖∫ ω, f (w + Z ω) ∂μ‖
            ≤ ∫ ω, ‖f (w + Z ω)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, B ∂μ := by
            refine integral_mono ?_ (integrable_const B) fun ω => ?_
            · have h_int_w : Integrable (fun ω => f (w + Z ω)) μ :=
                Integrable.of_bound
                  (hf_meas.comp (measurable_const.add hZ)).aestronglyMeasurable B
                  (Eventually.of_forall fun ω => by
                    simpa only [Real.norm_eq_abs] using hf_bdd (w + Z ω))
              exact h_int_w.norm
            · simpa only [Real.norm_eq_abs] using hf_bdd (w + Z ω)
        _ = B := by simp
  have hFX_int := h_int hX_meas
  have hFY_int := h_int hY_meas
  calc
    |∫ ω, f (W ω + X ω) ∂μ - ∫ ω, f (W ω + Y ω) ∂μ|
        = |∫ w, ((∫ ω, f (w + X ω) ∂μ) - ∫ ω, f (w + Y ω) ∂μ) ∂(μ.map W)| := by
          rw [integral_add_eq_double_integral_of_indepFun hf_meas hf_bdd hW_meas hX_meas hWX,
              integral_add_eq_double_integral_of_indepFun hf_meas hf_bdd hW_meas hY_meas hWY,
              ← integral_sub hFX_int hFY_int]
    _ ≤ ∫ w, |∫ ω, f (w + X ω) ∂μ - ∫ ω, f (w + Y ω) ∂μ| ∂(μ.map W) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d),
          M * (∫ ω, ‖X ω‖ ^ 3 ∂μ + ∫ ω, ‖Y ω‖ ^ 3 ∂μ) ∂(μ.map W) := by
          refine integral_mono (hFX_int.sub hFY_int).abs (integrable_const _) fun w => ?_
          exact lindeberg_pointwise_step hf_meas hf_bdd htaylor hX_meas hY_meas
            hX_int hY_int hmean hcov w
    _ = M * (∫ ω, ‖X ω‖ ^ 3 ∂μ + ∫ ω, ‖Y ω‖ ^ 3 ∂μ) := by simp

/-- Independence of the `i`-th leave-one-out hybrid sum from `X i` and `Y i`. -/
lemma indepFun_hybridSum_of_iIndepFun {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hind : iIndepFun (Sum.elim X Y) μ) (i : Fin n) :
    IndepFun
      (fun ω => ∑ j : Fin n, if j.1 < i.1 then Y j ω else if i.1 < j.1 then X j ω else 0)
      (X i) μ ∧
    IndepFun
      (fun ω => ∑ j : Fin n, if j.1 < i.1 then Y j ω else if i.1 < j.1 then X j ω else 0)
      (Y i) μ := by
  let s : Finset (Fin n ⊕ Fin n) :=
    (Finset.univ.filter fun j : Fin n => j.1 < i.1).image Sum.inr ∪
    (Finset.univ.filter fun j : Fin n => i.1 < j.1).image Sum.inl
  have hmeas : ∀ k : Fin n ⊕ Fin n, Measurable (Sum.elim X Y k) := by
    rintro (j | j)
    · exact hX_meas j
    · exact hY_meas j
  have hsum :
      (fun ω => ∑ j : Fin n, if j.1 < i.1 then Y j ω else if i.1 < j.1 then X j ω else 0) =
      ∑ k ∈ s, Sum.elim X Y k := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_union]
    · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      simp only [Sum.elim_inr, Sum.elim_inl, Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> first | omega | simp
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      rcases hk1 with ⟨_, _, rfl⟩
      rcases hk2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h
  have hinl : Sum.inl i ∉ s := by
    simp [s]
  have hinr : Sum.inr i ∉ s := by
    simp [s]
  rw [hsum]
  exact ⟨hind.indepFun_finsetSum_of_notMem hmeas hinl,
    hind.indepFun_finsetSum_of_notMem hmeas hinr⟩

/-- **Multivariate Lindeberg Telescoping Replacement**: for mutually independent `ℝ^d`-valued
random vectors `X_1, …, X_n` and `Y_1, …, Y_n` with matching first and second moments,
the difference in expectations of a bounded measurable function with cubic Taylor remainder
bound `M` is bounded by `M * ∑_i (E‖X_i‖^3 + E‖Y_i‖^3)`. -/
theorem lindeberg_replacement_bound {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {M B : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (htaylor : ∀ x h,
      |f (x + h) - f x - ⟪g x, h⟫_ℝ
        - (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, H x j k * h j * h k| ≤ M * ‖h‖ ^ 3)
    {X Y : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hind : iIndepFun (Sum.elim X Y) μ)
    (hX_int : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) μ)
    (hY_int : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) μ)
    (hmean : ∀ i : Fin n, ∀ j : Fin d, ∫ ω, X i ω j ∂μ = ∫ ω, Y i ω j ∂μ)
    (hcov : ∀ i : Fin n, ∀ j k : Fin d,
      ∫ ω, X i ω j * X i ω k ∂μ = ∫ ω, Y i ω j * Y i ω k ∂μ) :
    |∫ ω, f (∑ i : Fin n, X i ω) ∂μ - ∫ ω, f (∑ i : Fin n, Y i ω) ∂μ| ≤
      M * ∑ i : Fin n, (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => ∑ j : Fin n, if j.1 < k then Y j ω else X j ω
  let I : ℕ → ℝ := fun k => ∫ ω, f (S k ω) ∂μ
  have hI0 : I 0 = ∫ ω, f (∑ i : Fin n, X i ω) ∂μ := by
    simp [I, S]
  have hIn : I n = ∫ ω, f (∑ i : Fin n, Y i ω) ∂μ := by
    simp [I, S, Fin.is_lt]
  have hstep : ∀ i : Fin n,
      |I i.1 - I (i.1 + 1)| ≤ M * (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) := by
    intro i
    let W : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω => ∑ j : Fin n, if j.1 < i.1 then Y j ω else if i.1 < j.1 then X j ω else 0
    have hW_meas : Measurable W := by
      refine Finset.measurable_sum Finset.univ fun j _ => ?_
      split_ifs
      · exact hY_meas j
      · exact hX_meas j
      · exact measurable_const
    have hWX_eq : ∀ ω, S i.1 ω = W ω + X i ω := by
      intro ω
      have hXi : X i ω = ∑ j : Fin n, if j = i then X j ω else 0 := by
        simp
      rw [hXi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : j.1 < i.1
      · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ h1
        simp [h1, hne]
      · by_cases h2 : i.1 < j.1
        · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ h2
          simp [h1, h2, hne]
        · have heq : j = i := Fin.ext (by omega)
          simp [heq]
    have hWY_eq : ∀ ω, S (i.1 + 1) ω = W ω + Y i ω := by
      intro ω
      have hYi : Y i ω = ∑ j : Fin n, if j = i then Y j ω else 0 := by
        simp
      rw [hYi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : j.1 < i.1
      · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ h1
        have hlt : j.1 < i.1 + 1 := by omega
        simp [h1, hne, hlt]
      · by_cases h2 : i.1 < j.1
        · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ h2
          have hnot : ¬ j.1 < i.1 + 1 := by omega
          simp [h1, h2, hne, hnot]
        · have heq : j = i := Fin.ext (by omega)
          have hlt : j.1 < i.1 + 1 := by omega
          simp [heq]
    have ⟨hWX, hWY⟩ := indepFun_hybridSum_of_iIndepFun hX_meas hY_meas hind i
    have hbound := lindeberg_single_step hf_meas hf_bdd htaylor hW_meas (hX_meas i) (hY_meas i)
      hWX hWY (hX_int i) (hY_int i) (hmean i) (hcov i)
    simpa only [I, hWX_eq, hWY_eq] using hbound
  calc
    |∫ ω, f (∑ i : Fin n, X i ω) ∂μ - ∫ ω, f (∑ i : Fin n, Y i ω) ∂μ|
        = |I 0 - I n| := by rw [hI0, hIn]
    _ = |∑ i : Fin n, (I i.1 - I (i.1 + 1))| := by
          rw [Fin.sum_univ_eq_sum_range (fun k => I k - I (k + 1)), Finset.sum_range_sub']
    _ ≤ ∑ i : Fin n, |I i.1 - I (i.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, M * (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) :=
          Finset.sum_le_sum fun i _ => hstep i
    _ = M * ∑ i : Fin n, (∫ ω, ‖X i ω‖ ^ 3 ∂μ + ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) := by
          rw [Finset.mul_sum]

/-! ### Section 4: Smooth Convex-Set Approximation and Gaussian Anti-Concentration -/

/-- Markov tail bound for the Euclidean norm of a standard Gaussian vector in `ℝ^d`. -/
lemma stdGaussian_norm_ge_le {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | t ≤ ‖z‖} ≤ (d : ℝ) / t ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) μ := by
    have hscale := integrable_stdGaussian_scaling (d := d) (r := 1 / 2) (by norm_num)
    refine (hscale.const_mul ((8 / 3 : ℝ) * 2 ^ d)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpow : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    have hexp : (3 / 8 : ℝ) * ‖z‖ ^ 2 + 1 ≤ Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) :=
      Real.add_one_le_exp _
    have hring : ((1 : ℝ) - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2 = (3 / 8 : ℝ) * ‖z‖ ^ 2 := by ring
    rw [hring]
    have hmul : ((8 / 3 : ℝ) * 2 ^ d) * ((1 / 2 : ℝ) ^ d * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2)) =
        (8 / 3 : ℝ) * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) := by
      calc
        ((8 / 3 : ℝ) * 2 ^ d) * ((1 / 2 : ℝ) ^ d * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2))
            = (8 / 3 : ℝ) * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
                Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) := by ring
        _ = (8 / 3 : ℝ) * Real.exp ((3 / 8 : ℝ) * ‖z‖ ^ 2) := by rw [hpow, mul_one]
    rw [hmul]
    linarith
  have hnorm_sq : ∫ z, ‖z‖ ^ 2 ∂μ = (d : ℝ) := by
    have hderiv := hasDerivAt_stdGaussian_smul (d := d) (P := Set.univ) MeasurableSet.univ
    have hconst : (fun r : ℝ => μ.real {x | r⁻¹ • x ∈ (Set.univ : Set _)}) = fun _ => (1 : ℝ) := by
      funext r
      simp [μ]
    rw [hconst] at hderiv
    have hzero : ∫ x in Set.univ, ((d : ℝ) - ‖x‖ ^ 2) ∂μ = 0 :=
      hderiv.unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    rw [Measure.restrict_univ, integral_sub (integrable_const _) hint] at hzero
    simp only [integral_const, probReal_univ, one_smul] at hzero
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun z => ‖z‖ ^ 2)
    (Filter.Eventually.of_forall fun z => sq_nonneg _) hint (t ^ 2)
  have hset : {z : EuclideanSpace ℝ (Fin d) | t ≤ ‖z‖} = {z | t ^ 2 ≤ ‖z‖ ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hz <;> nlinarith [norm_nonneg z]
  rw [← hset, hnorm_sq] at hmarkov
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Pointwise upper sandwich for the indicator of `A` using the Gaussian mollification of
the `r`-thickening of `A`. -/
lemma indicator_le_gaussianSmooth_thickening {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    {σ r : ℝ} (hσ : 0 < σ) (_hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    Set.indicator A (fun _ => (1 : ℝ)) x ≤
      gaussianSmooth (Metric.thickening r A) σ x +
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | r / σ ≤ ‖z‖} := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let T : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun z : EuclideanSpace ℝ (Fin d) => x + σ • z) ⁻¹' Metric.thickening r A
    have hT : MeasurableSet T :=
      ((measurable_id.const_smul σ).const_add x) Metric.isOpen_thickening.measurableSet
    have hgs : gaussianSmooth (Metric.thickening r A) σ x = μ.real T := by
      rw [gaussianSmooth, ← integral_indicator_one hT]
      congr 1
    have hsub : Set.univ ⊆ T ∪ {z : EuclideanSpace ℝ (Fin d) | r / σ ≤ ‖z‖} := by
      intro z _
      rcases lt_or_ge ‖z‖ (r / σ) with hz | hz
      · left
        change x + σ • z ∈ Metric.thickening r A
        rw [Metric.mem_thickening_iff]
        refine ⟨x, hx, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le, mul_comm]
        exact (lt_div_iff₀ hσ).mp hz
      · exact Or.inr hz
    rw [hgs]
    have h1 : (1 : ℝ) = μ.real Set.univ := by rw [probReal_univ]
    rw [h1]
    exact (measureReal_mono hsub).trans (measureReal_union_le T _)
  · rw [Set.indicator_of_notMem hx]
    exact add_nonneg (gaussianSmooth_mem_Icc _ _ _).1 measureReal_nonneg

/-- Pointwise lower sandwich for the indicator of `A` using the Gaussian mollification of
the interior of the `r`-inner shrinking of `A`. -/
lemma gaussianSmooth_innerShrinking_le_indicator {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    {σ r : ℝ} (hσ : 0 < σ) (_hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth (interior (innerShrinking A r)) σ x -
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | r / σ ≤ ‖z‖} ≤
      Set.indicator A (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    have h1 := (gaussianSmooth_mem_Icc (interior (innerShrinking A r)) σ x).2
    have h2 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | r / σ ≤ ‖z‖} :=
      measureReal_nonneg
    linarith
  · rw [Set.indicator_of_notMem hx]
    have hS_meas : MeasurableSet
        {z : EuclideanSpace ℝ (Fin d) | x + σ • z ∈ interior (innerShrinking A r)} :=
      (isOpen_interior.preimage ((continuous_id.const_smul σ).const_add x)).measurableSet
    have hsmooth : gaussianSmooth (interior (innerShrinking A r)) σ x =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          {z : EuclideanSpace ℝ (Fin d) | x + σ • z ∈ interior (innerShrinking A r)} := by
      rw [gaussianSmooth, ← integral_indicator_one hS_meas]
      congr 1
    rw [hsmooth, sub_nonpos]
    refine measureReal_mono fun z hz => ?_
    by_contra hlt
    have hdist : dist x (x + σ • z) < r := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hσ.le]
      exact (lt_div_iff₀' hσ).mp (not_le.mp hlt)
    have hy : x + σ • z ∈ innerShrinking A r := interior_subset hz
    simp only [innerShrinking, Set.mem_ofPred_eq] at hy
    exact hx (hy.2 (Metric.mem_closedBall.2 hdist.le))

/-- Upper bound on the standard Gaussian expectation of `gaussianSmooth (thickening r A) σ`
for a convex set `A ⊆ ℝ^d`, via `gaussian_outer_shell_le`. -/
lemma integral_gaussianSmooth_thickening_stdGaussian_le {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex ℝ A)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianSmooth (Metric.thickening r A) σ x
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real A +
        10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + (d : ℝ) * σ ^ 2 / r ^ 2 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x z => Set.indicator (Metric.thickening r A) (fun _ => (1 : ℝ)) (x + σ • z)
  have hmeas_f : Measurable (Function.uncurry f) :=
    (measurable_const.indicator Metric.isOpen_thickening.measurableSet).comp
      (continuous_add.comp
        (continuous_fst.prodMk ((continuous_const_smul σ).comp continuous_snd))).measurable
  have hf_int : Integrable (Function.uncurry f) (γ.prod γ) :=
    Integrable.of_bound hmeas_f.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      simp only [Function.uncurry, f]
      by_cases hp : p.1 + σ • p.2 ∈ Metric.thickening r A <;> simp [hp])
  have hswap :
      ∫ x, gaussianSmooth (Metric.thickening r A) σ x ∂γ =
        ∫ z, (∫ x, f x z ∂γ) ∂γ :=
    integral_integral_swap hf_int
  have hf_z : ∀ z : EuclideanSpace ℝ (Fin d), Integrable (fun x => f x z) γ := fun z =>
    Integrable.of_bound
      ((measurable_const.indicator Metric.isOpen_thickening.measurableSet).comp
        (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      1 (Eventually.of_forall fun x => by
        by_cases hx : x + σ • z ∈ Metric.thickening r A <;> simp [f, hx])
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | r / σ ≤ ‖z‖}
  have hmeas_S : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x, f x z ∂γ ≤
        γ.real (Metric.thickening (2 * r) A) +
          Set.indicator S (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ S
    · have hle1 : ∫ x, f x z ∂γ ≤ 1 := by
        calc
          ∫ x, f x z ∂γ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂γ :=
            integral_mono (hf_z z) (integrable_const (1 : ℝ)) fun x => by
              by_cases hx : x + σ • z ∈ Metric.thickening r A <;> simp [f, hx]
          _ = 1 := by simp [γ]
      have h0 : 0 ≤ γ.real (Metric.thickening (2 * r) A) := measureReal_nonneg
      rw [Set.indicator_of_mem hz]
      linarith
    · have hz' : ‖z‖ < r / σ := lt_of_not_ge hz
      have hσz : σ * ‖z‖ < r := by
        have h1 : ‖z‖ * σ < r := (lt_div_iff₀ hσ).mp hz'
        linarith
      have hle : ∫ x, f x z ∂γ ≤
          ∫ x, Set.indicator (Metric.thickening (2 * r) A) (fun _ => (1 : ℝ)) x ∂γ := by
        refine integral_mono (hf_z z)
          ((integrable_const (1 : ℝ)).indicator Metric.isOpen_thickening.measurableSet) fun x => ?_
        by_cases hx : x + σ • z ∈ Metric.thickening r A
        · have hx2 : x ∈ Metric.thickening (2 * r) A := by
            rw [Metric.mem_thickening_iff] at hx ⊢
            rcases hx with ⟨y, hyA, hdist⟩
            refine ⟨y, hyA, ?_⟩
            have hstep : dist x (x + σ • z) = σ * ‖z‖ := by
              rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hσ.le]
            calc
              dist x y ≤ dist x (x + σ • z) + dist (x + σ • z) y := dist_triangle _ _ _
              _ < r + r := by rw [hstep]; linarith
              _ = 2 * r := by ring
          simp [f, hx, hx2]
        · simp only [f, Set.indicator_of_notMem hx]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      rw [integral_indicator Metric.isOpen_thickening.measurableSet] at hle
      simp only [setIntegral_const, smul_eq_mul, mul_one] at hle
      rw [Set.indicator_of_notMem hz, add_zero]
      exact hle
  have hint_rhs : Integrable
      (fun z => γ.real (Metric.thickening (2 * r) A) + Set.indicator S (fun _ => (1 : ℝ)) z) γ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hmeas_S)
  have hmain : ∫ z, (∫ x, f x z ∂γ) ∂γ ≤ γ.real (Metric.thickening (2 * r) A) + γ.real S := by
    calc
      ∫ z, (∫ x, f x z ∂γ) ∂γ
          ≤ ∫ z, (γ.real (Metric.thickening (2 * r) A) +
              Set.indicator S (fun _ => (1 : ℝ)) z) ∂γ :=
        integral_mono hf_int.integral_prod_right hint_rhs hpt
      _ = γ.real (Metric.thickening (2 * r) A) + γ.real S := by
        rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hmeas_S),
          integral_const, integral_indicator hmeas_S]
        simp [γ]
  have hthick : γ.real (Metric.thickening (2 * r) A) ≤
      γ.real A + γ.real (Metric.thickening (2 * r) A \ A) := by
    calc
      γ.real (Metric.thickening (2 * r) A)
          ≤ γ.real (A ∪ (Metric.thickening (2 * r) A \ A)) :=
        measureReal_mono (fun x hx => by
          by_cases h : x ∈ A
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)
      _ ≤ γ.real A + γ.real (Metric.thickening (2 * r) A \ A) :=
        measureReal_union_le A (Metric.thickening (2 * r) A \ A)
  have houter := gaussian_outer_shell_le A hA (by positivity : (0 : ℝ) ≤ 2 * r)
  have htail : γ.real S ≤ (d : ℝ) * σ ^ 2 / r ^ 2 := by
    have h1 := stdGaussian_norm_ge_le (d := d) (div_pos hr hσ)
    have hdiv : (d : ℝ) / (r / σ) ^ 2 = (d : ℝ) * σ ^ 2 / r ^ 2 := by
      field_simp [hσ.ne', hr.ne']
    linarith
  calc
    ∫ x, gaussianSmooth (Metric.thickening r A) σ x ∂γ
        = ∫ z, (∫ x, f x z ∂γ) ∂γ := hswap
    _ ≤ γ.real (Metric.thickening (2 * r) A) + γ.real S := hmain
    _ ≤ (γ.real A + γ.real (Metric.thickening (2 * r) A \ A)) + γ.real S := by linarith
    _ ≤ γ.real A + 10 * (d : ℝ) ^ (1 / 4 : ℝ) * r + (d : ℝ) * σ ^ 2 / r ^ 2 := by
      have h10 : 5 * (d : ℝ) ^ (1 / 4 : ℝ) * (2 * r) = 10 * (d : ℝ) ^ (1 / 4 : ℝ) * r := by ring
      linarith

/-- Lower bound on the standard Gaussian expectation of
`gaussianSmooth (interior (innerShrinking A r)) σ` for a convex set `A ⊆ ℝ^d`,
via `gaussian_inner_shell_le`. -/
lemma integral_gaussianSmooth_innerShrinking_stdGaussian_ge {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex ℝ A)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real A -
      10 * (d : ℝ) ^ (1 / 4 : ℝ) * r - (d : ℝ) * σ ^ 2 / r ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin d),
        gaussianSmooth (interior (innerShrinking A r)) σ x
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  set I : Set (EuclideanSpace ℝ (Fin d)) := innerShrinking A (2 * r)
  set S : Set (EuclideanSpace ℝ (Fin d)) := interior I
  have hS_meas : MeasurableSet S := isOpen_interior.measurableSet
  have hI_conv : Convex ℝ I := by
    intro x hx y hy a b ha hb hab
    refine ⟨hA hx.1 hy.1 ha hb hab, ?_⟩
    intro v hv
    set u : EuclideanSpace ℝ (Fin d) := v - (a • x + b • y)
    have hu : ‖u‖ ≤ 2 * r := by
      simpa [u, dist_eq_norm] using Metric.mem_closedBall.mp hv
    have hxu : x + u ∈ A := hx.2 (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hu)
    have hyu : y + u ∈ A := hy.2 (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hu)
    have hv_eq : a • (x + u) + b • (y + u) = v := by
      calc a • (x + u) + b • (y + u)
          = (a • x + b • y) + (a + b) • u := by
            rw [smul_add, smul_add, add_smul]
            abel
        _ = (a • x + b • y) + u := by rw [hab, one_smul]
        _ = v := add_sub_cancel _ _
    rw [← hv_eq]
    exact hA hxu hyu ha hb hab
  have hS_ge : γ.real A - 10 * (d : ℝ) ^ (1 / 4 : ℝ) * r ≤ γ.real S := by
    have hsub : A ⊆ S ∪ (A \ I) ∪ frontier I := by
      intro x hx
      by_cases hxI : x ∈ I
      · by_cases hxS : x ∈ S
        · exact Or.inl (Or.inl hxS)
        · exact Or.inr ⟨subset_closure hxI, hxS⟩
      · exact Or.inl (Or.inr ⟨hx, hxI⟩)
    have h1 : γ.real A ≤ γ.real (S ∪ (A \ I) ∪ frontier I) := measureReal_mono hsub
    have h2 : γ.real (S ∪ (A \ I) ∪ frontier I) ≤ γ.real (S ∪ (A \ I)) + γ.real (frontier I) :=
      measureReal_union_le _ _
    have h3 : γ.real (S ∪ (A \ I)) ≤ γ.real S + γ.real (A \ I) := measureReal_union_le _ _
    have hfr : γ.real (frontier I) = 0 := by
      rw [Measure.real, stdGaussian_frontier_eq_zero_of_convex I hI_conv, ENNReal.toReal_zero]
    have hshell : γ.real (A \ I) ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) * (2 * r) :=
      gaussian_inner_shell_le A hA (by linarith)
    linarith
  have h_sub : ∀ x ∈ S, ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ < r / σ →
      x + σ • z ∈ interior (innerShrinking A r) := by
    intro x hx z hz
    have hx' : x ∈ I := interior_subset hx
    have hσz : ‖σ • z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact (lt_div_iff₀' hσ).mp hz
    have hδ : 0 < r - ‖σ • z‖ := sub_pos.mpr hσz
    refine mem_interior.mpr ⟨Metric.ball (x + σ • z) (r - ‖σ • z‖), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ⟩
    intro w hw
    have hball : Metric.closedBall w r ⊆ A := by
      intro v hv
      apply hx'.2
      rw [Metric.mem_closedBall] at hv ⊢
      rw [Metric.mem_ball] at hw
      have h1 : dist v x ≤ dist v w + dist w x := dist_triangle v w x
      have h2 : dist w x ≤ dist w (x + σ • z) + dist (x + σ • z) x :=
        dist_triangle w (x + σ • z) x
      have h3 : dist (x + σ • z) x = ‖σ • z‖ := by simp [dist_eq_norm]
      linarith
    exact ⟨hball (Metric.mem_closedBall_self hr.le), hball⟩
  have htail_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | r / σ ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hgood_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < r / σ} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have h_ptwise : ∀ x : EuclideanSpace ℝ (Fin d),
      Set.indicator S (1 : EuclideanSpace ℝ (Fin d) → ℝ) x - γ.real {z | r / σ ≤ ‖z‖} ≤
        gaussianSmooth (interior (innerShrinking A r)) σ x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hcompl : {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < r / σ} =
          {z : EuclideanSpace ℝ (Fin d) | r / σ ≤ ‖z‖}ᶜ := by
        ext z
        simp [not_le]
      have hprob : 1 - γ.real {z | r / σ ≤ ‖z‖} = γ.real {z | ‖z‖ < r / σ} := by
        rw [hcompl, measureReal_compl htail_meas]
        simp [probReal_univ]
      rw [hprob, ← integral_indicator_one hgood_meas]
      have hpre_meas : MeasurableSet
          ((fun z : EuclideanSpace ℝ (Fin d) => x + σ • z) ⁻¹' interior (innerShrinking A r)) :=
        isOpen_interior.measurableSet.preimage (by fun_prop)
      have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          Set.indicator (interior (innerShrinking A r)) (fun _ => (1 : ℝ)) (x + σ • z)) γ := by
        have heq : (fun z : EuclideanSpace ℝ (Fin d) =>
            Set.indicator (interior (innerShrinking A r)) (fun _ => (1 : ℝ)) (x + σ • z)) =
            Set.indicator ((fun z : EuclideanSpace ℝ (Fin d) => x + σ • z) ⁻¹'
              interior (innerShrinking A r)) (fun _ => (1 : ℝ)) := by
          ext z
          by_cases hz : x + σ • z ∈ interior (innerShrinking A r) <;> simp [hz]
        rw [heq]
        exact (integrable_const (1 : ℝ)).indicator hpre_meas
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hgood_meas) hint_rhs fun z => ?_
      by_cases hz : ‖z‖ < r / σ
      · rw [Set.indicator_of_mem hz, Pi.one_apply, Set.indicator_of_mem (h_sub x hx z hz)]
      · rw [Set.indicator_of_notMem hz]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [Set.indicator_of_notMem hx]
      have h1 : 0 ≤ γ.real {z | r / σ ≤ ‖z‖} := measureReal_nonneg
      have h2 : 0 ≤ gaussianSmooth (interior (innerShrinking A r)) σ x :=
        (gaussianSmooth_mem_Icc _ _ _).1
      linarith
  have hint_smooth : Integrable (gaussianSmooth (interior (innerShrinking A r)) σ) γ := by
    refine Integrable.of_bound
      (measurable_gaussianSmooth isOpen_interior.measurableSet σ).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    have hmem := gaussianSmooth_mem_Icc (interior (innerShrinking A r)) σ x
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have hint_ind : Integrable (Set.indicator S (1 : EuclideanSpace ℝ (Fin d) → ℝ)) γ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Set.indicator S (1 : EuclideanSpace ℝ (Fin d) → ℝ) x - γ.real {z | r / σ ≤ ‖z‖}) γ :=
    hint_ind.sub (integrable_const _)
  have h_int : γ.real S - γ.real {z | r / σ ≤ ‖z‖} ≤
      ∫ x, gaussianSmooth (interior (innerShrinking A r)) σ x ∂γ := by
    have hmono := integral_mono hint_lhs hint_smooth h_ptwise
    rw [integral_sub hint_ind (integrable_const _),
      integral_indicator_one hS_meas, integral_const, smul_eq_mul, probReal_univ, one_mul] at hmono
    exact hmono
  have htail : γ.real {z | r / σ ≤ ‖z‖} ≤ (d : ℝ) * σ ^ 2 / r ^ 2 := by
    have h1 := stdGaussian_norm_ge_le (d := d) (div_pos hr hσ)
    have h2 : (d : ℝ) / (r / σ) ^ 2 = (d : ℝ) * σ ^ 2 / r ^ 2 := by
      field_simp
    linarith
  linarith

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing
