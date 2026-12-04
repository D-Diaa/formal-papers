module

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Szegő Unit-Circle Measure and Jensen–Verblunsky Lower Bounds

Associates to a weight function `w : ℝ → ℝ` on `[-1, 1]` its symmetric Szegő measure
`MeasureTheory.szegoCircleMeasure w` on `Circle` with density `(1 / 2) * w(cos θ) * |sin θ| dθ`,
establishes total mass, infinite support, conjugation symmetry, and the change-of-variables bridge
to `Set.Icc (-1) 1`, proves the variational lower bound for `Polynomial.opucNormSq` over
polynomials normalized by `Q(0) = 1`, and combines Jensen's circle formula with exponential
convexity to deduce a uniform positive lower bound on `Polynomial.opucNormSq` and convergence of
Verblunsky parameter norms `‖Polynomial.verblunskyAlpha μ n‖ → 0` for continuous strictly
positive weights on `[-1, 1]`.

## Main declarations

* `MeasureTheory.szegoCircleMeasure`, `MeasureTheory.szegoCircleMeasure_def`,
  `MeasureTheory.isFiniteMeasure_szegoCircleMeasure`, `MeasureTheory.integral_szegoCircleMeasure`,
  `MeasureTheory.integral_szegoCircleMeasure_Icc`, `MeasureTheory.real_univ_szegoCircleMeasure`,
  `MeasureTheory.infinite_support_szegoCircleMeasure`,
  `MeasureTheory.integral_szegoCircleMeasure_star`.
* `Polynomial.opucNormSq_le_circlePolyInner_of_eval_zero_eq_one`,
  `Polynomial.opucNormSq_eq_mul_prod_opucRho`,
  `Polynomial.zero_le_circleAverage_log_norm_of_eval_zero_eq_one`,
  `Polynomial.exists_pos_le_circlePolyInner_szegoCircleMeasure`,
  `Polynomial.exists_pos_le_opucNormSq_szegoCircleMeasure`,
  `Polynomial.tendsto_norm_verblunskyAlpha_szegoCircleMeasure`.
-/

@[expose] public section
noncomputable section

open Complex Filter Finset MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open scoped ENNReal

namespace MeasureTheory

private lemma continuous_clamp_Icc : Continuous fun t : ℝ ↦ max (-1 : ℝ) (min 1 t) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma mapsTo_clamp_Icc : Set.MapsTo (fun t : ℝ ↦ max (-1 : ℝ) (min 1 t)) Set.univ
    (Set.Icc (-1) 1) := fun t _ ↦
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma continuous_szegoCircleDensity {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc (-1) 1)) :
    Continuous fun ζ : ℂ ↦ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im| := by
  have hw_comp : Continuous fun t : ℝ ↦ w (max (-1) (min 1 t)) :=
    hwc.comp_continuous continuous_clamp_Icc fun t ↦ mapsTo_clamp_Icc (Set.mem_univ t)
  exact (continuous_const.mul (hw_comp.comp Complex.continuous_re)).mul
    (continuous_abs.comp Complex.continuous_im)

private lemma szegoCircleDensity_nonneg {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t) (ζ : ℂ) :
    0 ≤ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im| := by
  refine mul_nonneg (mul_nonneg Real.pi_pos.le ?_) (abs_nonneg _)
  exact hw_nonneg _ (mapsTo_clamp_Icc (Set.mem_univ ζ.re))

/-- The symmetric Szegő measure on `Circle` associated with a weight function `w : ℝ → ℝ` on
`[-1, 1]`, realized via `TauCeti.circleDensityMeasure` with density
`ζ ↦ π * w(clamp(Re ζ)) * |Im ζ|`. -/
def szegoCircleMeasure (w : ℝ → ℝ) : Measure Circle :=
  TauCeti.circleDensityMeasure fun ζ : ℂ ↦ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im|

/-- Definitional unfolding of `MeasureTheory.szegoCircleMeasure`. -/
theorem szegoCircleMeasure_def (w : ℝ → ℝ) :
    szegoCircleMeasure w =
      TauCeti.circleDensityMeasure (fun ζ : ℂ ↦ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im|) :=
  rfl

/-- If `w` is continuous on `[-1, 1]`, then `MeasureTheory.szegoCircleMeasure w` is a finite
Borel measure on `Circle`. -/
theorem isFiniteMeasure_szegoCircleMeasure {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc (-1) 1)) :
    IsFiniteMeasure (szegoCircleMeasure w) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure
    (((continuous_szegoCircleDensity hwc).comp (continuous_circleMap 0 1)).intervalIntegrable
      0 (2 * Real.pi))

/-- Integration against `MeasureTheory.szegoCircleMeasure w` equals the `(0, 2π)` integral against
`(1 / 2) * w(cos θ) * |sin θ|`. -/
theorem integral_szegoCircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc (-1) 1))
    (hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t) (g : ℂ → E) :
    ∫ z : Circle, g (z : ℂ) ∂(szegoCircleMeasure w) =
      (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w (Real.cos θ) * |Real.sin θ|) • g (Circle.exp θ) := by
  have hφc : Continuous fun ζ : ℂ ↦ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im| :=
    continuous_szegoCircleDensity hwc
  have havg := TauCeti.integral_circleDensityMeasure (E := E)
    ((hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable)
    (fun ζ _ ↦ szegoCircleDensity_nonneg hw_nonneg ζ) g
  rw [szegoCircleMeasure_def, havg, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hmap : circleMap 0 1 θ = (Circle.exp θ : ℂ) := by
    simp [circleMap, Circle.coe_exp]
  have hre : (circleMap 0 1 θ).re = Real.cos θ := by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have him : (circleMap 0 1 θ).im = Real.sin θ := by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  have hclamp : max (-1 : ℝ) (min 1 (Real.cos θ)) = Real.cos θ := by
    rw [min_eq_right (Real.cos_le_one θ), max_eq_right (Real.neg_one_le_cos θ)]
  have hcoeff : (2 * Real.pi)⁻¹ *
      (Real.pi * w (max (-1) (min 1 (circleMap 0 1 θ).re)) * |(circleMap 0 1 θ).im|) =
      1 / 2 * (w (Real.cos θ) * |Real.sin θ|) := by
    rw [hre, him, hclamp]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  dsimp only
  rw [smul_smul, smul_smul, hcoeff, hmap]

/-- Change-of-variables bridge between `MeasureTheory.szegoCircleMeasure w` on `Circle` and
weighted integration on `Set.Icc (-1) 1`. -/
theorem integral_szegoCircleMeasure_Icc {w f : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t)
    (hfc : ContinuousOn f (Set.Icc (-1) 1)) :
    ∫ z : Circle, f (z : ℂ).re ∂(szegoCircleMeasure w) = ∫ t in Set.Icc (-1) 1, f t * w t := by
  have h1 := integral_szegoCircleMeasure (E := ℝ) hwc hw_nonneg (fun ζ : ℂ ↦ f ζ.re)
  simp only [smul_eq_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  rw [h1]
  let φ : ℝ → ℝ := fun t ↦
    f (max (-1) (min 1 t)) * w (max (-1) (min 1 t))
  have hφ_cont : Continuous φ :=
    (hfc.comp_continuous continuous_clamp_Icc fun t ↦ mapsTo_clamp_Icc (Set.mem_univ t)).mul
      (hwc.comp_continuous continuous_clamp_Icc fun t ↦ mapsTo_clamp_Icc (Set.mem_univ t))
  have hφ_eq : ∀ t ∈ Set.Icc (-1) 1, φ t = f t * w t := fun t ht ↦ by
    simp [φ, min_eq_right ht.2, max_eq_right ht.1]
  have hcos_maps : Set.MapsTo Real.cos Set.univ (Set.Icc (-1) 1) := fun θ _ ↦
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hcont_all : Continuous fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ| :=
    (((hfc.mul hwc).comp_continuous Real.continuous_cos fun θ ↦ hcos_maps (Set.mem_univ θ)).mul
      (continuous_abs.comp Real.continuous_sin))
  have hint01 : IntervalIntegrable (fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ|)
      volume 0 Real.pi := Continuous.intervalIntegrable hcont_all 0 Real.pi
  have hint12 : IntervalIntegrable (fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ|)
      volume Real.pi (2 * Real.pi) := Continuous.intervalIntegrable hcont_all Real.pi (2 * Real.pi)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint01 hint12).symm
  have hrew : (fun θ : ℝ ↦ w (Real.cos θ) * |Real.sin θ| * f (Real.cos θ)) =
      fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ| := by
    ext θ; ring
  rw [hrew, hsplit]
  have hfirst : ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ| =
      ∫ t in (-1 : ℝ)..1, φ t := by
    have hcongr : Set.EqOn
        (fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ|)
        (fun θ : ℝ ↦ -((φ ∘ Real.cos) θ * (-Real.sin θ))) (Set.uIcc 0 Real.pi) := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have hcos_mem : Real.cos θ ∈ Set.Icc (-1) 1 := hcos_maps (Set.mem_univ θ)
      simp [Function.comp_apply, hφ_eq _ hcos_mem, abs_of_nonneg hsin]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := φ)
      (fun θ _ ↦ Real.hasDerivAt_cos θ)
      Real.continuous_sin.neg.continuousOn hφ_cont
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
    linarith
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ| =
      ∫ t in (-1 : ℝ)..1, φ t := by
    have hcongr : Set.EqOn
        (fun θ : ℝ ↦ f (Real.cos θ) * w (Real.cos θ) * |Real.sin θ|)
        (fun θ : ℝ ↦ (φ ∘ Real.cos) θ * (-Real.sin θ)) (Set.uIcc Real.pi (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hsin_shift : Real.sin θ = -Real.sin (θ - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      have hsin_nonpos : Real.sin θ ≤ 0 := by
        rw [hsin_shift]
        exact neg_nonpos.mpr
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      have hcos_mem : Real.cos θ ∈ Set.Icc (-1) 1 := hcos_maps (Set.mem_univ θ)
      simp [Function.comp_apply, hφ_eq _ hcos_mem, abs_of_nonpos hsin_nonpos]
    rw [intervalIntegral.integral_congr hcongr]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := Real.pi) (b := 2 * Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := φ)
      (fun θ _ ↦ Real.hasDerivAt_cos θ)
      Real.continuous_sin.neg.continuousOn hφ_cont
    simpa [Real.cos_pi, Real.cos_two_pi] using hsub
  rw [hfirst, hsecond, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have hcongr_Icc : Set.EqOn φ (fun t ↦ f t * w t) (Set.Icc (-1) 1) := hφ_eq
  rw [setIntegral_congr_fun measurableSet_Icc hcongr_Icc]
  ring

/-- The total mass `(szegoCircleMeasure w).real Set.univ` equals `∫ t in Set.Icc (-1) 1, w t`. -/
theorem real_univ_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t) :
    (szegoCircleMeasure w).real Set.univ = ∫ t in Set.Icc (-1) 1, w t := by
  have h1 := integral_szegoCircleMeasure_Icc hwc hw_nonneg continuousOn_const (f := fun _ ↦ (1 : ℝ))
  simpa [integral_const] using h1

/-- If `w` is continuous and strictly positive on `Set.Icc (-1) 1`, then
`MeasureTheory.szegoCircleMeasure w` has infinite topological support on `Circle`. -/
theorem infinite_support_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    (szegoCircleMeasure w).support.Infinite := by
  have hφc : Continuous fun ζ : ℂ ↦ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im| :=
    continuous_szegoCircleDensity hwc
  have hφ_nonneg : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      0 ≤ Real.pi * w (max (-1) (min 1 ζ.re)) * |ζ.im| :=
    fun ζ _ ↦ szegoCircleDensity_nonneg (fun t ht ↦ (hw_pos t ht).le) ζ
  have hsub : Circle.exp '' Set.Ioo (0 : ℝ) Real.pi ⊆ (szegoCircleMeasure w).support := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine mem_support_circleDensityMeasure_of_pos hφc hφ_nonneg ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hre : (Circle.exp θ : ℂ).re = Real.cos θ := by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (Circle.exp θ : ℂ).im = Real.sin θ := by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hclamp : max (-1 : ℝ) (min 1 (Real.cos θ)) = Real.cos θ := by
      rw [min_eq_right (Real.cos_le_one θ), max_eq_right (Real.neg_one_le_cos θ)]
    simp only [hre, him, hclamp]
    refine mul_pos (mul_pos Real.pi_pos ?_) (abs_pos.mpr hsin.ne')
    exact hw_pos _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsub_Ioc : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioc 0 (2 * Real.pi) :=
    fun _ hθ ↦ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hinj : Set.InjOn Circle.exp (Set.Ioo (0 : ℝ) Real.pi) :=
    (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi)).mono hsub_Ioc
  exact ((Set.Ioo_infinite Real.pi_pos).image hinj).mono hsub

/-- Complex-conjugation symmetry of `MeasureTheory.szegoCircleMeasure w` on `Circle`. -/
theorem integral_szegoCircleMeasure_star {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t)
    (g : ℂ → ℂ) :
    ∫ z : Circle, g (starRingEnd ℂ (z : ℂ)) ∂(szegoCircleMeasure w) =
      ∫ z : Circle, g (z : ℂ) ∂(szegoCircleMeasure w) := by
  rw [integral_szegoCircleMeasure (E := ℂ) hwc hw_nonneg (fun ζ ↦ g (starRingEnd ℂ ζ)),
    integral_szegoCircleMeasure (E := ℂ) hwc hw_nonneg g]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun θ : ℝ ↦ (w (Real.cos θ) * |Real.sin θ|) • g (Circle.exp θ))
    (a := 0) (b := 2 * Real.pi) (d := 2 * Real.pi)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcos : Real.cos (2 * Real.pi - θ) = Real.cos θ := Real.cos_two_pi_sub θ
  have hsin : |Real.sin (2 * Real.pi - θ)| = |Real.sin θ| := by
    rw [Real.sin_two_pi_sub, abs_neg]
  have h2pi : Circle.exp (2 * Real.pi) = 1 := by
    ext
    simp
  have hexp : (Circle.exp (2 * Real.pi - θ) : ℂ) = starRingEnd ℂ (Circle.exp θ : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.exp_sub, h2pi, one_div]
  rw [hcos, hsin, hexp]

end MeasureTheory

namespace Polynomial

private lemma analyticAt_eval (Q : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ Q.eval w) z := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hfun : (fun w : ℂ ↦ (p + q).eval w) = (fun w : ℂ ↦ p.eval w) + fun w : ℂ ↦ q.eval w := by
      ext w; exact eval_add
    rw [hfun]
    exact ihp.add ihq
  | monomial n c =>
    have hfun : (fun w : ℂ ↦ (monomial n c).eval w) = (fun _ : ℂ ↦ c) * (id ^ n) := by
      ext w; exact eval_monomial
    rw [hfun]
    exact analyticAt_const.mul (analyticAt_id.pow n)

/-- Variational lower bound for `opucNormSq`: for any finite measure `μ` on `Circle` with infinite
support and any polynomial `Q : ℂ[X]` of degree at most `n` normalized by `Q.eval 0 = 1`,
`opucNormSq μ n ≤ (circlePolyInner μ Q Q).re`. -/
theorem opucNormSq_le_circlePolyInner_of_eval_zero_eq_one {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (n : ℕ) {Q : ℂ[X]}
    (hdeg : Q.degree ≤ (n : WithBot ℕ)) (hQ0 : Q.eval 0 = 1) :
    opucNormSq μ n ≤ (circlePolyInner μ Q Q).re := by
  let R : ℂ[X] := Q - opucPhiStar μ n
  have hR_deg : R.degree ≤ (n : WithBot ℕ) :=
    (degree_sub_le _ _).trans (max_le hdeg (degree_opucPhiStar_le μ n))
  have hR0 : R.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]; simp [R, hQ0]
  have hR_sum : R = ∑ k ∈ Finset.Ico 1 (n + 1), C (R.coeff k) * X ^ k := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_Ico]
    split_ifs with hk
    · rfl
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact hR0
      · have hkn : n < k := by omega
        exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hR_deg (WithBot.coe_lt_coe.mpr hkn))
  have horth1 : circlePolyInner μ (opucPhiStar μ n) R = 0 := by
    conv_lhs => rhs; rw [hR_sum]
    rw [circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem := Finset.mem_Ico.mp hk
    rw [circlePolyInner_C_mul_right,
      opucPhiStar_orthog_X_pow hsupp n hk_mem.1 (Nat.lt_succ_iff.mp hk_mem.2), mul_zero]
  have horth2 : circlePolyInner μ R (opucPhiStar μ n) = 0 := by
    rw [← circlePolyInner_conj_symm, horth1, map_zero]
  have hQ_eq : Q = opucPhiStar μ n + R := by simp [R]
  have hpyth : circlePolyInner μ Q Q =
      circlePolyInner μ (opucPhiStar μ n) (opucPhiStar μ n) + circlePolyInner μ R R := by
    conv_lhs => rw [hQ_eq]
    simp [horth1, horth2]
  have hre := congrArg Complex.re hpyth
  rw [circlePolyInner_opucPhiStar_self, Complex.add_re, ← opucNormSq_def] at hre
  linarith [circlePolyInner_self_re_nonneg μ R]

/-- Product expansion of `opucNormSq`:
`opucNormSq μ n = (∏ k ∈ Finset.range n, opucRho μ (k + 1)) * μ.real Set.univ`. -/
theorem opucNormSq_eq_mul_prod_opucRho {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormSq μ n = (∏ k ∈ Finset.range n, opucRho μ (k + 1)) * μ.real Set.univ := by
  induction n with
  | zero => simp [opucNormSq_zero]
  | succ n ih =>
    rw [opucNormSq_succ_eq_opucRho_mul hsupp n, ih, Finset.prod_range_succ]
    ring

/-- Polynomial Jensen circle inequality: for every polynomial `Q : ℂ[X]` with `Q.eval 0 = 1`,
the normalized circle average of `Real.log ‖Q.eval z‖` on the unit circle is nonnegative. -/
theorem zero_le_circleAverage_log_norm_of_eval_zero_eq_one {Q : ℂ[X]} (hQ0 : Q.eval 0 = 1) :
    0 ≤ Real.circleAverage (fun z : ℂ ↦ Real.log ‖Q.eval z‖) 0 1 := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ Q.eval z) (Metric.closedBall 0 |1|) :=
    fun z _ ↦ analyticAt_eval Q z
  have hne0 : (fun z : ℂ ↦ Q.eval z) 0 ≠ 0 := by simp [hQ0]
  rw [AnalyticOnNhd.circleAverage_log_norm han hne0]
  have hlog0 : Real.log ‖Q.eval 0‖ = 0 := by simp [hQ0]
  rw [hlog0, add_zero]
  refine finsum_nonneg fun u ↦ ?_
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
  · by_cases hu0 : u = 0
    · subst hu0
      have hdiv0 : divisor (fun z : ℂ ↦ Q.eval z) (Metric.closedBall 0 |1|) 0 = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hu,
          (han 0 hu).analyticOrderAt_eq_zero.mpr hne0]
        simp
      simp [hdiv0]
    · have hdiv_nonneg : (0 : ℝ) ≤
          (divisor (fun z : ℂ ↦ Q.eval z) (Metric.closedBall 0 |1|) u : ℝ) := by
        exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u
      refine mul_nonneg hdiv_nonneg (Real.log_nonneg ?_)
      rw [abs_one, Metric.mem_closedBall, dist_zero_right] at hu
      rw [zero_sub, norm_neg, one_mul]
      exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr hu
  · have hzero : divisor (fun z : ℂ ↦ Q.eval z) (Metric.closedBall 0 |1|) u = 0 :=
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
    simp [hzero]

/-- Uniform positive lower bound for `circlePolyInner (szegoCircleMeasure w) Q Q` over all
polynomials `Q : ℂ[X]` normalized by `Q.eval 0 = 1`, whenever `w` is continuous and strictly
positive on `Set.Icc (-1) 1`. -/
theorem exists_pos_le_circlePolyInner_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Q : ℂ[X], Q.eval 0 = 1 →
      c₀ ≤ (circlePolyInner (szegoCircleMeasure w) Q Q).re := by
  obtain ⟨t_min, ht_min, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) hwc
  have hw_min_pos : 0 < w t_min := hw_pos t_min ht_min
  let L_sin : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log |Real.sin θ|
  refine ⟨Real.pi * w t_min * Real.exp L_sin,
    mul_pos (mul_pos Real.pi_pos hw_min_pos) (Real.exp_pos _), fun Q hQ0 ↦ ?_⟩
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hw_nonneg : ∀ t ∈ Set.Icc (-1) 1, 0 ≤ w t := fun t ht ↦ (hw_pos t ht).le
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  have hcoe_exp_cont : Continuous fun θ : ℝ ↦ (Circle.exp θ : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  have hre_inner : (circlePolyInner μ Q Q).re =
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * w (Real.cos θ) * |Real.sin θ| := by
    have hre : (∫ z : Circle, Q.eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ)) ∂μ).re =
        ∫ z : Circle, (Q.eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ))).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (integrable_mul_star_eval_circle μ Q Q)).symm
    rw [circlePolyInner_def, hre]
    have hpt : (fun z : Circle ↦ (Q.eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ))).re) =
        fun z : Circle ↦ ‖Q.eval (z : ℂ)‖ ^ 2 := by
      ext z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hpt, integral_szegoCircleMeasure (E := ℝ) hwc hw_nonneg (fun ζ : ℂ ↦ ‖Q.eval ζ‖ ^ 2)]
    simp only [smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hint_w_ge :
      w t_min * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * w (Real.cos θ) * |Real.sin θ| := by
    rw [← intervalIntegral.integral_const_mul]
    have hint_lhs : IntervalIntegrable
        (fun θ : ℝ ↦ w t_min * (‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (μ := volume)
        ((continuous_const : Continuous fun _ : ℝ ↦ w t_min).mul
          (((continuous_norm.comp (Q.continuous.comp hcoe_exp_cont)).pow 2).mul
            (continuous_abs.comp Real.continuous_sin))) 0 (2 * Real.pi)
    have hcos_maps : Set.MapsTo Real.cos Set.univ (Set.Icc (-1) 1) := fun θ _ ↦
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hint_rhs : IntervalIntegrable
        (fun θ : ℝ ↦ ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * w (Real.cos θ) * |Real.sin θ|)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (μ := volume)
        ((((continuous_norm.comp (Q.continuous.comp hcoe_exp_cont)).pow 2).mul
          (hwc.comp_continuous Real.continuous_cos fun θ ↦ hcos_maps (Set.mem_univ θ))).mul
          (continuous_abs.comp Real.continuous_sin)) 0 (2 * Real.pi)
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_lhs hint_rhs fun θ _ ↦ ?_
    · have hw_ge : w t_min ≤ w (Real.cos θ) :=
        hmin ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hfac_nonneg : 0 ≤ ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| :=
        mul_nonneg (sq_nonneg _) (abs_nonneg _)
      calc
        w t_min * (‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|)
            ≤ w (Real.cos θ) * (‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|) :=
              mul_le_mul_of_nonneg_right hw_ge hfac_nonneg
        _ = ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * w (Real.cos θ) * |Real.sin θ| := by ring
  let ν : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
  let f : ℝ → ℝ := fun θ ↦ 2 * Real.log ‖Q.eval (Circle.exp θ : ℂ)‖ + Real.log |Real.sin θ|
  have hlogQ_int : IntervalIntegrable
      (fun θ ↦ Real.log ‖Q.eval (Circle.exp θ : ℂ)‖) volume 0 (2 * Real.pi) := by
    have hcirc : CircleIntegrable (fun z : ℂ ↦ Real.log ‖Q.eval z‖) 0 1 :=
      (AnalyticOnNhd.meromorphicOn
        (fun z _ ↦ analyticAt_eval Q z : AnalyticOnNhd ℂ (fun z ↦ Q.eval z)
          (Metric.sphere 0 |1|))).circleIntegrable_log_norm
    simpa [CircleIntegrable, circleMap, Circle.coe_exp] using hcirc
  have hlogsin_int : IntervalIntegrable (fun θ ↦ Real.log |Real.sin θ|) volume 0 (2 * Real.pi) := by
    have h1 : (fun θ : ℝ ↦ Real.log |Real.sin θ|) = Real.log ∘ Real.sin := by
      ext θ; exact Real.log_abs _
    rw [h1]; exact intervalIntegrable_log_sin
  have hf_int_interval : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (hlogQ_int.const_mul 2).add hlogsin_int
  have hf_int : Integrable f ν :=
    hf_int_interval.1.smul_measure ENNReal.ofReal_ne_top
  have hcont : Continuous fun θ : ℝ ↦ ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| :=
    ((continuous_norm.comp (Q.continuous.comp hcoe_exp_cont)).pow 2).mul
      (continuous_abs.comp Real.continuous_sin)
  have hcont_int : Integrable (fun θ : ℝ ↦ ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|) ν :=
    (Continuous.intervalIntegrable hcont 0 (2 * Real.pi)).1.smul_measure ENNReal.ofReal_ne_top
  have hae_eq : (fun θ ↦ Real.exp (f θ)) =ᵐ[ν]
      fun θ ↦ ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := by
    have hbad_finite : ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
        Q.eval (Circle.exp θ : ℂ) = 0 ∨ Real.sin θ = 0}).Finite := by
      have h1 : ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | Q.eval (Circle.exp θ : ℂ) = 0}).Finite := by
        have hinj_coe_exp : Set.InjOn (fun θ : ℝ ↦ (Circle.exp θ : ℂ))
            (Set.Ioc 0 (2 * Real.pi)) :=
          Circle.coe_injective.injOn.comp
            (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi))
            (Set.mapsTo_univ _ _)
        refine (Q.roots.toFinset.finite_toSet.subset ?_).of_finite_image
          (hinj_coe_exp.mono fun _ hθ ↦ hθ.1)
        rintro _ ⟨θ, ⟨_, hθ_root⟩, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
        exact hθ_root
      have h2 : ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | Real.sin θ = 0}).Finite := by
        refine ({Real.pi, 2 * Real.pi} : Set ℝ).toFinite.subset fun θ hθ ↦ ?_
        obtain ⟨⟨hθ0, hθ2pi⟩, hsin0⟩ := hθ
        rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          by_contra hle; push Not at hle
          have : (k : ℝ) * Real.pi ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) Real.pi_pos.le
          linarith
        have hk_le : k ≤ 2 := by
          by_contra hgt; push Not at hgt
          have : (3 : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) Real.pi_pos.le
          linarith [Real.pi_pos]
        interval_cases k <;> simp [← hk]
      have hunion : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
          Q.eval (Circle.exp θ : ℂ) = 0 ∨ Real.sin θ = 0} =
          {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | Q.eval (Circle.exp θ : ℂ) = 0} ∪
          {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | Real.sin θ = 0} := by
        ext θ; simp [and_or_left]
      rw [hunion]
      exact h1.union h2
    rw [Filter.EventuallyEq, ae_iff]
    dsimp only [ν]
    rw [smul_apply, Measure.restrict_apply' measurableSet_Ioc]
    have hsub_bad : {a | ¬(Real.exp (f a) = ‖Q.eval (Circle.exp a : ℂ)‖ ^ 2 * |Real.sin a|)} ∩
        Set.Ioc 0 (2 * Real.pi) ⊆ {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
        Q.eval (Circle.exp θ : ℂ) = 0 ∨ Real.sin θ = 0} := by
      intro θ ⟨hne, hmem⟩
      refine ⟨hmem, ?_⟩
      by_contra hneither
      push Not at hneither
      apply hne
      have h1 : 0 < ‖Q.eval (Circle.exp θ : ℂ)‖ := norm_pos_iff.mpr hneither.1
      have h2 : 0 < |Real.sin θ| := abs_pos.mpr hneither.2
      dsimp [f]
      rw [Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      rw [Circle.coe_exp] at h1
      rw [Real.exp_log h1, Real.exp_log h2]
    rw [measure_mono_null hsub_bad (hbad_finite.measure_zero volume), smul_zero]
  have hexp_f_int : Integrable (fun θ ↦ Real.exp (f θ)) ν :=
    hcont_int.congr hae_eq.symm
  have hjensen := ConvexOn.map_integral_le (μ := ν) convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_f_int
  have hL_le : L_sin ≤ ∫ θ, f θ ∂ν := by
    have hint_f_eq : ∫ θ, f θ ∂ν =
        2 * Real.circleAverage (fun z : ℂ ↦ Real.log ‖Q.eval z‖) 0 1 + L_sin := by
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_add (hlogQ_int.const_mul 2) hlogsin_int,
        intervalIntegral.integral_const_mul, smul_eq_mul, mul_add]
      congr 1
      · simp [Real.circleAverage_def, circleMap, Circle.coe_exp]; ring
    rw [hint_f_eq]
    linarith [zero_le_circleAverage_log_norm_of_eval_zero_eq_one hQ0]
  have hexp_int_eq : ∫ θ, Real.exp (f θ) ∂ν =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := by
    rw [integral_congr_ae hae_eq]
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  have hexp_L_le : Real.exp L_sin ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := by
    calc
      Real.exp L_sin ≤ Real.exp (∫ θ, f θ ∂ν) := Real.exp_le_exp.mpr hL_le
      _ ≤ ∫ θ, Real.exp (f θ) ∂ν := hjensen
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := hexp_int_eq
  have hpi_mul : Real.pi * Real.exp L_sin ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := by
    have h2pi_mul : (2 * Real.pi) * Real.exp L_sin ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ| := by
      have := mul_le_mul_of_nonneg_left hexp_L_le Real.two_pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at this
    linarith
  rw [hre_inner]
  calc
    Real.pi * w t_min * Real.exp L_sin
        = w t_min * (Real.pi * Real.exp L_sin) := by ring
    _ ≤ w t_min * ((1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|) :=
          mul_le_mul_of_nonneg_left hpi_mul hw_min_pos.le
    _ = (1 / 2) * (w t_min * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * |Real.sin θ|) := by ring
    _ ≤ (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q.eval (Circle.exp θ : ℂ)‖ ^ 2 * w (Real.cos θ) * |Real.sin θ| :=
          mul_le_mul_of_nonneg_left hint_w_ge (by norm_num)

/-- Uniform positive lower bound on the squared OPUC norms `opucNormSq (szegoCircleMeasure w) n`
for every continuous strictly positive weight `w` on `Set.Icc (-1) 1`. -/
theorem exists_pos_le_opucNormSq_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, c₀ ≤ opucNormSq (szegoCircleMeasure w) n := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_le_circlePolyInner_szegoCircleMeasure hwc hw_pos
  refine ⟨c₀, hc₀, fun n ↦ ?_⟩
  have h1 := hbound (opucPhiStar (szegoCircleMeasure w) n)
    (eval_zero_opucPhiStar (szegoCircleMeasure w) n)
  have h2 := congrArg Complex.re
    (circlePolyInner_opucPhiStar_self (szegoCircleMeasure w) n)
  rw [← opucNormSq_def] at h2
  rwa [h2] at h1

/-- Asymptotic vanishing of Verblunsky parameter norms: for any continuous strictly positive
weight `w` on `Set.Icc (-1) 1`, `‖verblunskyAlpha (szegoCircleMeasure w) n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_verblunskyAlpha_szegoCircleMeasure {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Set.Icc (-1) 1)) (hw_pos : ∀ t ∈ Set.Icc (-1) 1, 0 < w t) :
    Filter.Tendsto (fun n ↦ ‖verblunskyAlpha (szegoCircleMeasure w) n‖)
      Filter.atTop (nhds 0) := by
  let μ := szegoCircleMeasure w
  have : IsFiniteMeasure μ := isFiniteMeasure_szegoCircleMeasure hwc
  have hsupp : μ.support.Infinite := infinite_support_szegoCircleMeasure hwc hw_pos
  obtain ⟨c₀, hc₀, hlow⟩ := exists_pos_le_opucNormSq_szegoCircleMeasure hwc hw_pos
  have hanti : Antitone (opucNormSq μ) := antitone_nat_of_succ_le fun n ↦ by
    rw [opucNormSq_succ hsupp n]
    have hle1 : 1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 ≤ 1 := by
      linarith [sq_nonneg ‖verblunskyAlpha μ (n + 1)‖]
    exact mul_le_of_le_one_left (opucNormSq_nonneg μ n) hle1
  have hbdd : BddBelow (Set.range (opucNormSq μ)) := ⟨c₀, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  have htend_L : Filter.Tendsto (opucNormSq μ) Filter.atTop (nhds (⨅ n, opucNormSq μ n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_pos : 0 < ⨅ n, opucNormSq μ n :=
    lt_of_lt_of_le hc₀ (le_ciInf fun n ↦ hlow n)
  have htend_succ : Filter.Tendsto (fun n ↦ opucNormSq μ (n + 1)) Filter.atTop
      (nhds (⨅ n, opucNormSq μ n)) :=
    htend_L.comp (tendsto_add_atTop_nat 1)
  have htend_ratio : Filter.Tendsto (fun n ↦ opucNormSq μ (n + 1) / opucNormSq μ n) Filter.atTop
      (nhds 1) :=
    (htend_succ.div htend_L hL_pos.ne').trans_eq
      (congrArg (nhds : ℝ → Filter ℝ) (div_self hL_pos.ne'))
  have hratio_eq : (fun n ↦ opucNormSq μ (n + 1) / opucNormSq μ n) =
      fun n ↦ 1 - ‖verblunskyAlpha μ (n + 1)‖ ^ 2 := by
    ext n
    rw [opucNormSq_succ hsupp n, mul_div_cancel_right₀ _ (opucNormSq_pos hsupp n).ne']
  rw [hratio_eq] at htend_ratio
  have htend_sq : Filter.Tendsto (fun n ↦ ‖verblunskyAlpha μ (n + 1)‖ ^ 2) Filter.atTop
      (nhds 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ)).sub htend_ratio).congr
      fun n ↦ sub_sub_cancel (1 : ℝ) _).trans_eq
      (congrArg (nhds : ℝ → Filter ℝ) (sub_self (1 : ℝ)))
  have htend_norm_succ : Filter.Tendsto (fun n ↦ ‖verblunskyAlpha μ (n + 1)‖) Filter.atTop
      (nhds 0) :=
    Filter.Tendsto.congr (fun n ↦ Real.sqrt_sq (norm_nonneg _))
      (((Real.continuous_sqrt.tendsto 0).comp htend_sq).trans_eq
        (congrArg (nhds : ℝ → Filter ℝ) Real.sqrt_zero))
  exact (tendsto_add_atTop_iff_nat 1).mp htend_norm_succ

end Polynomial
