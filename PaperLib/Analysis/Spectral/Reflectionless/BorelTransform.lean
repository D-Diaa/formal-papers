module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.WeylResolvent
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.Pick.Boundary
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Borel Transforms, Gap Dirichlet Zeros, and Boundary Non-Vanishing

Complex-analytic theory of Borel (Cauchy/Stieltjes) transforms of finite Borel measures on `ℝ`,
monotonicity and canonical Dirichlet zeros inside open spectral gaps, reflectionless probability
measures, elementary complex logarithm integrals on the upper half-plane, boundary non-vanishing
and Radon–Nikodym vertical limits for Herglotz Borel transforms, and uniqueness of bounded
imaginary-part holomorphic functions on the open upper half-plane.

## Main declarations

- `Reflectionless.borelTransform`, `Reflectionless.borelTransform_def`: Borel transform
  `z ↦ ∫ E, ((E : ℂ) - z)⁻¹ ∂μ` of a Borel measure `μ` on `ℝ`.
- `Reflectionless.im_borelTransform_eq`, `Reflectionless.im_borelTransform_pos`,
  `Reflectionless.borelTransform_ne_zero`, `Reflectionless.norm_borelTransform_le`,
  `Reflectionless.differentiableOn_borelTransform_upperHalfPlane`,
  `Reflectionless.continuousAt_borelTransform_upperHalfPlane`,
  `Reflectionless.tendsto_mul_borelTransform_atTop_im`,
  `Reflectionless.borelTransform_real_eq_ofReal`, `Reflectionless.ext_of_borelTransform`:
  Herglotz, continuity, normalization, and uniqueness properties.
- `Reflectionless.continuousAt_borelTransform_of_gap`,
  `Reflectionless.hasDerivAt_re_borelTransform_of_gap`,
  `Reflectionless.strictMonoOn_re_borelTransform_of_gap`,
  `Reflectionless.measure_Ioo_eq_zero_of_continuousOn_im_zero`: continuity, derivative, strict
  monotonicity, and Stieltjes gap-vanishing criterion in open intervals.
- `Reflectionless.dirichletZero`, `Reflectionless.dirichletZero_def`,
  `Reflectionless.dirichletZero_mem_Icc`,
  `Reflectionless.re_borelTransform_neg_of_lt_dirichletZero`,
  `Reflectionless.re_borelTransform_pos_of_gt_dirichletZero`,
  `Reflectionless.dirichletZero_eq_iff_re_eq_zero`: canonical Dirichlet zero in an open gap.
- `Reflectionless.IsReflectionlessOn`, `Reflectionless.isReflectionlessOn_def`,
  `Reflectionless.isReflectionlessOn_iff`: reflectionless probability measures on a subset of `ℝ`.
- `Reflectionless.setIntegral_Ioo_inv_sub_eq_log_sub`,
  `Reflectionless.setIntegral_Icc_inv_sub_eq_log_sub`: logarithm integrals over intervals.
- `Reflectionless.ae_tendsto_im_borelTransform_rnDeriv`,
  `Reflectionless.ae_not_tendsto_borelTransform_zero`,
  `Reflectionless.eq_const_of_diff_upperHalfPlane_im_zero`,
  `Reflectionless.im_eq_zero_of_bdd_ae_tendsto_zero`: vertical boundary limits and upper-half-plane
  harmonic vanishing/constancy principles.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace Reflectionless

/-! ### 1. Borel Transform of a Measure and Gap Monotonicity -/

/-- The Borel (Cauchy/Stieltjes) transform `z ↦ ∫ E, ((E : ℂ) - z)⁻¹ ∂μ` of a Borel measure `μ`
on `ℝ`. -/
def borelTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ

/-- Definitional expansion of `borelTransform`. -/
theorem borelTransform_def (μ : Measure ℝ) (z : ℂ) :
    borelTransform μ z = ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ := rfl

@[simp, grind =]
theorem borelTransform_zero (z : ℂ) : borelTransform 0 z = 0 := by
  simp [borelTransform_def]

private lemma borelTransform_eq_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    borelTransform μ z = MeasureTheory.resolventTransform μ z := by
  rw [borelTransform_def, MeasureTheory.resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun E ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- Two finite Borel measures on `ℝ` whose Borel transforms agree on the open upper half-plane are
equal. -/
theorem ext_of_borelTransform {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → borelTransform μ z = borelTransform ν z) : μ = ν :=
  MeasureTheory.Measure.ext_of_resolventTransform fun z hz ↦ by
    rw [← borelTransform_eq_resolventTransform, ← borelTransform_eq_resolventTransform, h z hz]

/-- For a finite measure `μ`, the imaginary part of `borelTransform μ z` equals the Poisson
integral `∫ E, z.im / ((E - z.re) ^ 2 + z.im ^ 2) ∂μ`. -/
theorem im_borelTransform_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℂ) :
    (borelTransform μ z).im = ∫ E : ℝ, z.im / ((E - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [borelTransform_eq_resolventTransform, MeasureTheory.im_resolventTransform]

/-- For a probability measure `μ`, `borelTransform μ` maps the open upper half-plane into itself. -/
theorem im_borelTransform_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    0 < (borelTransform μ z).im := by
  rw [borelTransform_eq_resolventTransform]
  exact MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero μ) hz

/-- For a probability measure `μ`, `borelTransform μ z` is nonzero on the open upper half-plane. -/
theorem borelTransform_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    borelTransform μ z ≠ 0 := fun h ↦ (im_borelTransform_pos μ hz).ne' (by simp [h])

/-- For a probability measure `μ` and `0 < z.im`, `‖borelTransform μ z‖ ≤ z.im⁻¹`. -/
theorem norm_borelTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    ‖borelTransform μ z‖ ≤ z.im⁻¹ := by
  rw [borelTransform_eq_resolventTransform]
  simpa [abs_of_pos hz] using MeasureTheory.norm_resolventTransform_le (μ := μ) hz.ne'

/-- For any finite measure `μ`, `borelTransform μ` is complex differentiable on the open upper
half-plane. -/
theorem differentiableOn_borelTransform_upperHalfPlane (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (borelTransform μ) UpperHalfPlane.upperHalfPlaneSet := by
  rw [funext (borelTransform_eq_resolventTransform μ)]
  refine (MeasureTheory.analyticOn_resolventTransform (μ := μ)).differentiableOn.mono fun z hz ↦ ?_
  rintro ⟨x, -, rfl⟩; exact (show (0 : ℝ) < ((x : ℂ)).im from hz).ne' (by simp)

/-- For any finite measure `μ` and `0 < z.im`, `borelTransform μ` is continuous at `z`. -/
theorem continuousAt_borelTransform_upperHalfPlane (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : 0 < z.im) : ContinuousAt (borelTransform μ) z :=
  (((differentiableOn_borelTransform_upperHalfPlane μ) z hz).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).continuousAt

/-- Normalization at infinity along the positive imaginary axis: for a probability measure `μ`,
`(I * y) * borelTransform μ (I * y) → -1` as `y → ∞`. -/
theorem tendsto_mul_borelTransform_atTop_im (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun y : ℝ ↦ (Complex.I * (y : ℂ)) * borelTransform μ (Complex.I * (y : ℂ)))
      atTop (𝓝 (-1)) := by
  have h := MeasureTheory.tendsto_mul_I_mul_resolventTransform (μ := μ)
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, ofReal_one] at h
  exact h.congr fun y ↦ by rw [borelTransform_eq_resolventTransform, mul_comm Complex.I (y : ℂ)]

/-- For any finite measure `μ` and real `x`, the Borel transform at `(x : ℂ)` is real. -/
theorem borelTransform_real_eq_ofReal (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    borelTransform μ (x : ℂ) = (((borelTransform μ (x : ℂ)).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [im_borelTransform_eq]

private lemma notMem_support_of_gap {μ : Measure ℝ} {a b x : ℝ}
    (hgap : μ (Ioo a b) = 0) (hx : x ∈ Ioo a b) :
    (x : ℂ) ∉ algebraMap ℝ ℂ '' μ.support := fun ⟨t, ht, htx⟩ ↦ by
  obtain rfl : t = x := Complex.ofReal_injective (by simpa [Complex.coe_algebraMap] using htx)
  obtain ⟨u, hu, hupos⟩ := Filter.frequently_smallSets.mp
    (Measure.mem_support_iff.mp ht) (Ioo a b) (isOpen_Ioo.mem_nhds hx)
  exact lt_irrefl 0 (hgap ▸ hupos.trans_le (measure_mono hu))

/-- Inside an open gap `(a, b)` of a finite measure `μ`, `borelTransform μ` is continuous on `ℂ` at
`(x : ℂ)`. -/
theorem continuousAt_borelTransform_of_gap {μ : Measure ℝ} [IsFiniteMeasure μ] {a b x : ℝ}
    (hgap : μ (Ioo a b) = 0) (hx : x ∈ Ioo a b) : ContinuousAt (borelTransform μ) (x : ℂ) := by
  rw [funext (borelTransform_eq_resolventTransform μ)]
  exact (MeasureTheory.hasDerivAt_resolventTransform (x : ℂ)
    (notMem_support_of_gap hgap hx)).continuousAt

/-- Inside an open gap `(a, b)` of a finite measure `μ`, the Borel transform is real
differentiable at `x` with derivative `∫ E, ((E - x) ^ 2)⁻¹ ∂μ`. -/
theorem hasDerivAt_re_borelTransform_of_gap (μ : Measure ℝ) [IsFiniteMeasure μ] {a b x : ℝ}
    (hgap : μ (Ioo a b) = 0) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t : ℝ ↦ (borelTransform μ (t : ℂ)).re) (∫ E : ℝ, ((E - x) ^ 2)⁻¹ ∂μ) x := by
  have hC : HasDerivAt (borelTransform μ) (∫ E : ℝ, (((E : ℂ) - x) ^ 2)⁻¹ ∂μ) (x : ℂ) := by
    rw [funext (borelTransform_eq_resolventTransform μ)]
    convert MeasureTheory.hasDerivAt_resolventTransform (μ := μ) (x : ℂ)
      (notMem_support_of_gap hgap hx) using 1
    exact integral_congr_ae (ae_of_all _ fun E ↦ by simp [resolvent, Ring.inverse_eq_inv', inv_pow])
  convert (by simpa [Function.comp_def] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (by simpa using hC.comp_ofReal) :
      HasDerivAt (fun t : ℝ ↦ (borelTransform μ (t : ℂ)).re)
        (∫ E : ℝ, (((E : ℂ) - x) ^ 2)⁻¹ ∂μ).re x) using 1
  rw [show (fun E : ℝ ↦ (((E : ℂ) - x) ^ 2)⁻¹) = fun E : ℝ ↦ ((((E - x) ^ 2)⁻¹ : ℝ) : ℂ) by
    ext E; push_cast; rfl, integral_complex_ofReal, Complex.ofReal_re]

/-- Inside an open gap `(a, b)` of a probability measure `μ`, `t ↦ (borelTransform μ t).re` is
strictly increasing. -/
theorem strictMonoOn_re_borelTransform_of_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hgap : μ (Ioo a b) = 0) :
    StrictMonoOn (fun t : ℝ ↦ (borelTransform μ (t : ℂ)).re) (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (fun x hx ↦ (hasDerivAt_re_borelTransform_of_gap μ hgap hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro x hx; rw [(hasDerivAt_re_borelTransform_of_gap μ hgap hx).deriv]
  have hint : Integrable (fun E : ℝ ↦ ((E - x) ^ 2)⁻¹) μ := by
    refine Integrable.of_bound (by fun_prop)
      ((Metric.infDist (x : ℂ) (algebraMap ℝ ℂ '' μ.support))⁻¹ ^ 2) ?_
    filter_upwards [Measure.support_mem_ae] with E hE
    have hle := MeasureTheory.norm_resolvent_le_inv_infDist_support (notMem_support_of_gap hgap hx)
      hE
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv] at hle
    rw [show ‖((E - x) ^ 2)⁻¹‖ = ‖((E : ℂ) - x)‖⁻¹ ^ 2 by
      rw [Real.norm_eq_abs, abs_inv, abs_pow, inv_pow,
        show (E : ℂ) - (x : ℂ) = ((E - x : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]]
    exact pow_le_pow_left₀ (by positivity) hle 2
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hint]
  have hmeas : μ (Ioo a b)ᶜ = 1 := by
    rw [prob_compl_eq_one_sub measurableSet_Ioo, hgap, tsub_zero]
  exact lt_of_lt_of_le (hmeas ▸ zero_lt_one)
    (measure_mono fun E hE ↦ by simp [sub_ne_zero.mpr (fun h : E = x ↦ hE (h ▸ hx))])

private lemma tendsto_add_I_mul_ofReal (E : ℝ) :
    Tendsto (fun y : ℝ ↦ (E : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))

/-- Stieltjes inversion criterion for vanishing on an open interval: if `borelTransform μ` agrees on
the open upper half-plane with a function `H` whose imaginary part is continuous on
`[c, d] ×ℂ [0, 1]` and vanishes on `(c, d)` where `H` is continuous, then `μ (Ioo c d) = 0`. -/
theorem measure_Ioo_eq_zero_of_continuousOn_im_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {H : ℂ → ℂ} {c d : ℝ} (hcd : c < d)
    (heq : ∀ z : ℂ, 0 < z.im → borelTransform μ z = H z)
    (hcont : ContinuousOn (fun z ↦ (H z).im) (Icc c d ×ℂ Icc (0 : ℝ) 1))
    (hzero : ∀ x ∈ Ioo c d, ContinuousAt H (x : ℂ) ∧ (H (x : ℂ)).im = 0) :
    μ (Ioo c d) = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hcont
  have hint0 : Tendsto (fun η : ℝ ↦ ∫ x in c..d, (H ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (∫ _ in c..d, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η ⟨hη0, hη1⟩
      exact ((hcont.comp (by fun_prop) fun x hx ↦ ⟨by simpa [uIcc_of_le hcd.le] using hx,
        by simp [hη0.le, hη1.le]⟩).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η ⟨hη0, hη1⟩
      exact ae_of_all _ fun x hx ↦ by
        rw [uIoc_of_le hcd.le] at hx
        exact hC _ ⟨by simp [hx.1.le, hx.2], by simp [hη0.le, hη1.le]⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton d)] with x hxd hx
      rw [uIoc_of_le hcd.le] at hx
      obtain ⟨hxC, hx0⟩ := hzero x ⟨hx.1, lt_of_le_of_ne hx.2 hxd⟩
      simpa [Function.comp_def, hx0] using
        (Complex.continuous_im.continuousAt.comp hxC).tendsto.comp
          ((tendsto_add_I_mul_ofReal x).congr fun _ ↦ by rw [mul_comm])
  have hmul := hint0.const_mul Real.pi⁻¹; rw [intervalIntegral.integral_zero, mul_zero] at hmul
  have hz := tendsto_nhds_unique
    (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hcd)
    (hmul.congr' (by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [← borelTransform_eq_resolventTransform, heq _ (by simpa using hη)]))
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp <| by
    linarith [measureReal_nonneg (μ := μ) (s := Ioo c d),
      measureReal_nonneg (μ := μ) (s := {c}), measureReal_nonneg (μ := μ) (s := {d})]

/-! ### 2. Dirichlet Zeros in Open Gaps -/

/-- The canonical Dirichlet parameter `ξ ∈ [a, b]` associated with a measure `μ` in an open gap
`(a, b)`: the unique zero of `t ↦ (borelTransform μ t).re` in `(a, b)` if one exists, `a` if the
real part stays positive throughout `(a, b)`, and `b` if it stays negative throughout `(a, b)`. -/
def dirichletZero (μ : Measure ℝ) (a b : ℝ) : ℝ :=
  sSup ({a} ∪ {x ∈ Ioo a b | (borelTransform μ (x : ℂ)).re ≤ 0})

/-- Definitional expansion of `dirichletZero`. -/
theorem dirichletZero_def (μ : Measure ℝ) (a b : ℝ) :
    dirichletZero μ a b = sSup ({a} ∪ {x ∈ Ioo a b | (borelTransform μ (x : ℂ)).re ≤ 0}) := rfl

private lemma bddAbove_dirichletSet (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    BddAbove ({a} ∪ {x ∈ Ioo a b | (borelTransform μ (x : ℂ)).re ≤ 0}) :=
  ⟨b, fun _ hx ↦ hx.elim (fun h ↦ h ▸ hab.le) fun hxI ↦ hxI.1.2.le⟩

/-- For `a < b`, `dirichletZero μ a b` lies in `[a, b]`. -/
theorem dirichletZero_mem_Icc (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    dirichletZero μ a b ∈ Icc a b :=
  ⟨le_csSup (bddAbove_dirichletSet μ hab) (Or.inl rfl), csSup_le ⟨a, Or.inl rfl⟩
    fun _ hx ↦ hx.elim (fun h ↦ h ▸ hab.le) fun hxI ↦ hxI.1.2.le⟩

/-- For `x ∈ (a, dirichletZero μ a b)` in a gap `(a, b)` of a probability measure `μ`,
`(borelTransform μ x).re < 0`. -/
theorem re_borelTransform_neg_of_lt_dirichletZero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b x : ℝ} (hgap : μ (Ioo a b) = 0) (hx : x ∈ Ioo a (dirichletZero μ a b)) :
    (borelTransform μ (x : ℂ)).re < 0 := by
  obtain ⟨y, rfl | ⟨hyI, hyre⟩, hxy⟩ := exists_lt_of_lt_csSup ⟨a, Or.inl rfl⟩ hx.2
  · exact absurd (hx.1.trans hxy) (lt_irrefl _)
  · exact (strictMonoOn_re_borelTransform_of_gap μ hgap ⟨hx.1, hxy.trans hyI.2⟩ hyI hxy).trans_le
      hyre

/-- For `x ∈ (dirichletZero μ a b, b)`, `0 < (borelTransform μ x).re`. -/
theorem re_borelTransform_pos_of_gt_dirichletZero (μ : Measure ℝ)
    {a b x : ℝ} (hx : x ∈ Ioo (dirichletZero μ a b) b) :
    0 < (borelTransform μ (x : ℂ)).re := by
  have hab : a < b := by
    by_contra! h
    have hξ : dirichletZero μ a b = a := by
      rw [dirichletZero_def, show {t ∈ Ioo a b | (borelTransform μ (t : ℂ)).re ≤ 0} = ∅ by
        ext t; simp only [mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro ht _; linarith, union_empty, csSup_singleton]
    linarith [hx.1, hx.2]
  by_contra! hle
  exact hx.1.not_ge (le_csSup (bddAbove_dirichletSet μ hab)
    (Or.inr ⟨⟨(dirichletZero_mem_Icc μ hab).1.trans_lt hx.1, hx.2⟩, hle⟩))

/-- For an interior point `ξ ∈ (a, b)` of a gap of a probability measure `μ`,
`dirichletZero μ a b = ξ` if and only if `(borelTransform μ ξ).re = 0`. -/
theorem dirichletZero_eq_iff_re_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b ξ : ℝ} (hgap : μ (Ioo a b) = 0) (hξ : ξ ∈ Ioo a b) :
    dirichletZero μ a b = ξ ↔ (borelTransform μ (ξ : ℂ)).re = 0 := by
  have hcont := (hasDerivAt_re_borelTransform_of_gap μ hgap hξ).continuousAt
  refine ⟨fun heq ↦ le_antisymm ?_ ?_, fun hre ↦ le_antisymm
    (csSup_le ⟨a, Or.inl rfl⟩ fun t ht ↦ ht.elim (fun h ↦ h ▸ hξ.1.le) fun ⟨htI, htre⟩ ↦ by
      by_contra! hgt; linarith [strictMonoOn_re_borelTransform_of_gap μ hgap hξ htI hgt])
    (le_csSup (bddAbove_dirichletSet μ (hξ.1.trans hξ.2)) (Or.inr ⟨hξ, hre.le⟩))⟩
  · by_contra! hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto (Ioi_mem_nhds hgt))
    let d := min (δ / 2) ((ξ - a) / 2)
    have hd : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hξ.1))
    have hpos : 0 < (borelTransform μ ((ξ - d : ℝ) : ℂ)).re := hball (by
      rw [Real.dist_eq, show ξ - d - ξ = -d by ring, abs_neg, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    linarith [re_borelTransform_neg_of_lt_dirichletZero μ hgap (x := ξ - d)
      ⟨by linarith [min_le_right (δ / 2) ((ξ - a) / 2)], by rw [heq]; linarith⟩]
  · by_contra! hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto (Iio_mem_nhds hlt))
    let d := min (δ / 2) ((b - ξ) / 2)
    have hd : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hξ.2))
    have hneg : (borelTransform μ ((ξ + d : ℝ) : ℂ)).re < 0 := hball (by
      rw [Real.dist_eq, show ξ + d - ξ = d by ring, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    linarith [re_borelTransform_pos_of_gt_dirichletZero μ (x := ξ + d)
      ⟨by rw [heq]; linarith, by linarith [min_le_right (δ / 2) ((b - ξ) / 2)]⟩]

/-! ### 3. Reflectionless Measures, Log Integrals, and Boundary Limits -/

/-- A probability measure `μ` on `ℝ` is reflectionless on a set `S ⊆ ℝ` if it is supported on `S`
(i.e. `μ Sᶜ = 0`) and `(borelTransform μ (E + I * y)).re → 0` as `y ↓ 0` for Lebesgue-a.e.
`E ∈ S`. -/
def IsReflectionlessOn (μ : Measure ℝ) (S : Set ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
    ∀ᵐ E : ℝ ∂(volume.restrict S),
      Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).re)
        (𝓝[>] 0) (𝓝 0)

/-- Definitional expansion of `IsReflectionlessOn`. -/
theorem isReflectionlessOn_def (μ : Measure ℝ) (S : Set ℝ) :
    IsReflectionlessOn μ S = (IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
      ∀ᵐ E : ℝ ∂(volume.restrict S),
        Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).re)
          (𝓝[>] 0) (𝓝 0)) := rfl

@[simp, grind =]
theorem isReflectionlessOn_iff (μ : Measure ℝ) (S : Set ℝ) :
    IsReflectionlessOn μ S ↔ IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧
      ∀ᵐ E : ℝ ∂(volume.restrict S),
        Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).re)
          (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Elementary complex logarithm integral on the upper half-plane: for `a ≤ b` and `0 < z.im`,
`∫ t in Ioo a b, ((t : ℂ) - z)⁻¹ = Complex.log (z - b) - Complex.log (z - a)`. -/
theorem setIntegral_Ioo_inv_sub_eq_log_sub {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : 0 < z.im) :
    ∫ t in Ioo a b, ((t : ℂ) - z)⁻¹ = Complex.log (z - (b : ℂ)) - Complex.log (z - (a : ℂ)) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ Complex.log (z - s))
    (fun t _ ↦ ?_) (((Complex.continuous_ofReal.sub continuous_const).inv₀
      fun _ h ↦ hz.ne' (by simpa using congrArg Complex.im h)).intervalIntegrable a b)
  convert ((by simpa using (hasDerivAt_id (x := t)).ofReal_comp.const_sub z :
    HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) t).clog_real
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne'])))) using 1
  have h1 : (t : ℂ) - z ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have h2 : z - (t : ℂ) ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  field_simp [h1, h2]; ring

/-- Elementary complex logarithm integral over the closed interval `[a, b]` on the open upper
half-plane. -/
theorem setIntegral_Icc_inv_sub_eq_log_sub {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : 0 < z.im) :
    ∫ t in Icc a b, ((t : ℂ) - z)⁻¹ = Complex.log (z - (b : ℂ)) - Complex.log (z - (a : ℂ)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo]; exact setIntegral_Ioo_inv_sub_eq_log_sub hab hz

/-- Vertical Fatou limit for the imaginary part of a Borel transform: for any finite Borel measure
`μ` on `ℝ`, `(borelTransform μ (E + I * y)).im → π * (μ.rnDeriv volume E).toReal` as `y ↓ 0` for
Lebesgue-almost every `E ∈ ℝ`. -/
theorem ae_tendsto_im_borelTransform_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).im)
        (𝓝[>] 0) (𝓝 (Real.pi * (μ.rnDeriv volume E).toReal)) := by
  filter_upwards [Dynamics.ae_tendsto_poissonIntegral_rnDeriv μ] with E hE
  refine (hE.const_mul Real.pi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (_ : 0 < y)
  rw [im_borelTransform_eq, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]; simp

/-- A holomorphic function on the open upper half-plane with vanishing imaginary part everywhere on
the open upper half-plane is equal to a real constant. -/
theorem eq_const_of_diff_upperHalfPlane_im_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (f z).im = 0) :
    ∃ c : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = (c : ℂ) := by
  have hconn : IsConnected UpperHalfPlane.upperHalfPlaneSet :=
    ⟨⟨Complex.I, by change (0 : ℝ) < Complex.I.im; simp⟩,
      (convex_halfSpace_gt Complex.imCLM.isLinear 0).isPreconnected⟩
  obtain ⟨w, hw⟩ :=
    ((analyticOnNhd_iff_differentiableOn UpperHalfPlane.isOpen_upperHalfPlaneSet).mpr
      hf).eq_const_of_im_eq_const him UpperHalfPlane.isOpen_upperHalfPlaneSet hconn
  refine ⟨w.re, fun z hz ↦ ?_⟩
  have hzim := him z hz; rw [hw z hz] at hzim ⊢; exact Complex.ext rfl (by simp [hzim])

private def cotHalf (θ : ℝ) : ℝ := -Real.cos (θ / 2) / Real.sin (θ / 2)

private lemma exp_mul_I_ne_one_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Complex.exp (θ * Complex.I) ≠ 1 := fun h1 ↦ by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hre : θ = (k : ℝ) * (2 * Real.pi) := by simpa [Complex.mul_im] using congrArg Complex.im hk
  have : (0 : ℤ) < k ∧ k < 1 :=
    ⟨by exact_mod_cast (by nlinarith [hθ.1, Real.pi_pos] : (0 : ℝ) < k),
     by exact_mod_cast (by nlinarith [hθ.2, Real.pi_pos] : (k : ℝ) < 1)⟩
  omega

private lemma cayleyCircle_eq_cotHalf {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Complex.I * (1 + Complex.exp (θ * Complex.I)) / (1 - Complex.exp (θ * Complex.I)) =
      (cotHalf θ : ℂ) := by
  have hcsin : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).ne'
  rw [cotHalf, div_eq_iff (sub_ne_zero.mpr (exp_mul_I_ne_one_of_Ioo hθ).symm), Complex.ofReal_div,
    Complex.ofReal_neg, div_mul_eq_mul_div, eq_div_iff hcsin, Complex.exp_mul_I,
    show (θ : ℂ) = 2 * ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_two_mul, Complex.sin_two_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination -2 * (Real.cos (θ / 2) : ℂ) * hsc +
    2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

private def cayleyRadius (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

private lemma cayleyRadius_mem_Ioo (n : ℕ) : 0 < cayleyRadius n ∧ cayleyRadius n < 1 := by
  have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by dsimp [cayleyRadius]; linarith [inv_lt_one_of_one_lt₀ h2],
    by dsimp [cayleyRadius]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩

private lemma circleMap_cayleyRadius_mem_ball (n : ℕ) (θ : ℝ) :
    circleMap 0 (cayleyRadius n) θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, circleMap, zero_add, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (cayleyRadius_mem_Ioo n).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (cayleyRadius_mem_Ioo n).2

private lemma circleAverage_cayleyRadius_clm {g : ℂ → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), L (g (circleMap 0 (cayleyRadius n) θ)) =
      L (g 0) := by
  have hrn := cayleyRadius_mem_Ioo n
  have hsub : Metric.closedBall (0 : ℂ) |cayleyRadius n| ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hrn.1] at hz
    exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz.trans_lt hrn.2)
  have hcl : DiffContOnCl ℂ g (Metric.ball 0 |cayleyRadius n|) :=
    (hg.mono (by rw [closure_ball (0 : ℂ) (abs_pos.mpr hrn.1.ne').ne']; exact hsub)).diffContOnCl
  have hcomm := L.circleAverage_comp_comm
    ((hg.continuousOn.mono (Metric.sphere_subset_closedBall.trans hsub)).circleIntegrable')
  rw [hcl.circleAverage] at hcomm
  simpa [Real.circleAverage_def, smul_eq_mul, Function.comp_def] using hcomm

private lemma tendsto_cayley_circleMap {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) (y : ℝ) :
    Tendsto (fun n ↦ Complex.I * (1 + circleMap 0 (cayleyRadius n) θ) /
      (1 - circleMap 0 (cayleyRadius n) θ) + Complex.I * (y : ℂ)) atTop
      (𝓝 ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))) := by
  have hrn : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h1
  have hw : Tendsto (fun n ↦ circleMap 0 (cayleyRadius n) θ) atTop
      (𝓝 (Complex.exp (θ * Complex.I))) := by
    simpa [circleMap, cayleyRadius] using
      ((Complex.continuous_ofReal.tendsto 1).comp hrn).mul_const _
  rw [← cayleyCircle_eq_cotHalf hθ]
  exact ((TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
    (exp_mul_I_ne_one_of_Ioo hθ)).continuousAt.tendsto.comp hw).add tendsto_const_nhds

private lemma cayley_add_I_mem_uhp {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) {y : ℝ} (hy : 0 < y) :
    Complex.I * (1 + w) / (1 - w) + Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
  have hcw : 0 < (Complex.I * (1 + w) / (1 - w)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
  change 0 < (Complex.I * (1 + w) / (1 - w) + Complex.I * (y : ℂ)).im; simp; linarith

private lemma ae_cotHalf_of_ae {P : ℝ → Prop} (hP : ∀ᵐ E : ℝ ∂volume, P E) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))), P (cotHalf θ) := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  have hψN : volume ((fun E ↦ Real.pi + 2 * Real.arctan E) '' {E : ℝ | ¬ P E}) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun E _ ↦ (differentiableAt_const _ |>.add
        ((Real.differentiableAt_arctan E).const_mul 2)).differentiableWithinAt) (ae_iff.mp hP)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hψN] with θ hθN hθ
  by_contra hnot; refine hθN ⟨cotHalf θ, hnot, ?_⟩
  dsimp only; rw [cotHalf, show -Real.cos (θ / 2) / Real.sin (θ / 2) =
    Real.tan (θ / 2 - Real.pi / 2) by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two],
    Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring

/-- Bounded harmonic vanishing principle on the open upper half-plane: if `D` is complex
differentiable on `ℂ⁺` with uniformly bounded imaginary part `|(D z).im| ≤ M` and `(D (E + I*y)).im`
tends to `0` as `y ↓ 0` for Lebesgue-a.e. `E ∈ ℝ`, then `(D z).im = 0` for all `z ∈ ℂ⁺`. -/
theorem im_eq_zero_of_bdd_ae_tendsto_zero {D : ℂ → ℂ} {M : ℝ}
    (hD_diff : DifferentiableOn ℂ D UpperHalfPlane.upperHalfPlaneSet)
    (hD_bdd : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, |(D z).im| ≤ M)
    (hD_ae : ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (D ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (D z).im = 0 := fun z₀ (hz₀ : 0 < z₀.im) ↦ by
  let A : ℂ → ℂ := fun z ↦ (z₀.re : ℂ) + (z₀.im : ℂ) * z
  have hA_uhp : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, A z ∈ UpperHalfPlane.upperHalfPlaneSet :=
    fun z (hz : 0 < z.im) ↦ by
      change 0 < ((z₀.re : ℂ) + (z₀.im : ℂ) * z).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, zero_add, add_zero]; exact mul_pos hz₀ hz
  let D₀ : ℂ → ℂ := D ∘ A
  have hD₀_diff : DifferentiableOn ℂ D₀ UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    (((hD_diff _ (hA_uhp z hz)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hA_uhp z hz))).comp z
      ((differentiableAt_const _).add (differentiableAt_id.const_mul _))).differentiableWithinAt
  have havg : ∀ y : ℝ, 0 < y → (D₀ (Complex.I + Complex.I * (y : ℂ))).im =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (D₀ ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))).im := fun y hy ↦ by
    let gy : ℂ → ℂ := fun w ↦ D₀ (Complex.I * (1 + w) / (1 - w) + Complex.I * (y : ℂ))
    have hgy_diff : DifferentiableOn ℂ gy (Metric.ball 0 1) := fun w hw ↦
      (((hD₀_diff _ (cayley_add_I_mem_uhp hw hy)).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (cayley_add_I_mem_uhp hw hy))).comp w
        ((TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
          (by rintro rfl; simp at hw)).differentiableAt.add_const _)).differentiableWithinAt
    have hlim_int : Tendsto (fun n : ℕ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (gy (circleMap 0 (cayleyRadius n) θ)).im) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), (D₀ ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))).im)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n ↦
          ((Complex.continuous_im.comp_continuousOn hgy_diff.continuousOn).comp_continuous
            (by unfold circleMap; fun_prop)
            (circleMap_cayleyRadius_mem_ball n)).aestronglyMeasurable
      · exact Eventually.of_forall fun n ↦ ae_of_all _ fun θ _ ↦ by
          rw [Real.norm_eq_abs]
          exact hD_bdd _ (hA_uhp _ (cayley_add_I_mem_uhp (circleMap_cayleyRadius_mem_ball n θ) hy))
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (2 * Real.pi))]
          with θ hθne hθmem
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθmem
        have hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨hθmem.1, lt_of_le_of_ne hθmem.2 hθne⟩
        have hz : ((cotHalf θ : ℂ) + Complex.I * (y : ℂ)) ∈ UpperHalfPlane.upperHalfPlaneSet := by
          change 0 < ((cotHalf θ : ℂ) + Complex.I * (y : ℂ)).im; simpa using hy
        exact (Complex.continuous_im.continuousAt.comp ((hD₀_diff _ hz).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).continuousAt).tendsto.comp
          (tendsto_cayley_circleMap hθ y)
    have hconst : Tendsto (fun n : ℕ ↦ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (gy (circleMap 0 (cayleyRadius n) θ)).im) atTop
        (𝓝 (D₀ (Complex.I + Complex.I * (y : ℂ))).im) :=
      (tendsto_const_nhds (x := (D₀ (Complex.I + Complex.I * (y : ℂ))).im)).congr fun n ↦ by
        simpa [gy] using (circleAverage_cayleyRadius_clm Complex.imCLM hgy_diff n).symm
    exact tendsto_nhds_unique hconst (hlim_int.const_mul (2 * Real.pi)⁻¹)
  have hD₀_ae : ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (D₀ ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0) := by
    have hinvN : volume ((fun t ↦ (t - z₀.re) / z₀.im) '' {E : ℝ | ¬ Tendsto (fun y : ℝ ↦
        (D ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0)}) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun _ _ ↦ ((differentiableAt_id.sub_const z₀.re).div_const z₀.im).differentiableWithinAt)
        (ae_iff.mp hD_ae)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hinvN] with E hEN
    have hE' : Tendsto (fun y : ℝ ↦
        (D (((z₀.re + z₀.im * E : ℝ) : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0) :=
      by_contra fun hnot ↦ hEN ⟨z₀.re + z₀.im * E, hnot, by
        dsimp only; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hz₀.ne']⟩
    have hmul : Tendsto (fun y : ℝ ↦ z₀.im * y) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using tendsto_const_nhds.mul (tendsto_id (x := 𝓝 (0 : ℝ))) :
          Tendsto (fun y : ℝ ↦ z₀.im * y) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact mul_pos hz₀ hy)
    exact (hE'.comp hmul).congr fun _ ↦ by
      dsimp only [D₀, Function.comp_def, A]; congr 2; push_cast; ring
  have hint0 : Tendsto (fun y : ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (D₀ ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))).im)
      (𝓝[>] 0) (𝓝 (∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact ((Complex.continuous_im.comp <| continuous_iff_continuousAt.mpr fun (x : ℝ) ↦
        have hx : (x : ℂ) + Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
          change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im; simpa using hy
        ContinuousAt.comp (g := D₀) ((hD₀_diff _ hx).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hx)).continuousAt
          (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦
            (t : ℂ) + Complex.I * (y : ℂ)))).measurable.comp
        (by unfold cotHalf; fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact ae_of_all _ fun θ _ ↦ by
        rw [Real.norm_eq_abs]
        exact hD_bdd _ (hA_uhp _ (by
          change 0 < ((cotHalf θ : ℂ) + Complex.I * (y : ℂ)).im; simpa using hy))
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_cotHalf_of_ae hD₀_ae),
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton (2 * Real.pi))]
        with θ hθD hθne hθmem
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθmem
      exact hθD ⟨hθmem.1, lt_of_le_of_ne hθmem.2 hθne⟩
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change (0 : ℝ) < Complex.I.im; simp
  have hz_lim : Tendsto (fun y : ℝ ↦ Complex.I + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 Complex.I) := by
    simpa using (tendsto_const_nhds (x := Complex.I)).add ((tendsto_const_nhds (x := Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))
  have hlhs : Tendsto (fun y : ℝ ↦ (D₀ (Complex.I + Complex.I * (y : ℂ))).im) (𝓝[>] 0)
      (𝓝 (D₀ Complex.I).im) :=
    (Complex.continuous_im.continuousAt.comp ((hD₀_diff _ hI).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI)).continuousAt).tendsto.comp hz_lim
  have hrhs0 : Tendsto (fun y : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (D₀ ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))).im)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [intervalIntegral.integral_zero] using hint0.const_mul (2 * Real.pi)⁻¹
  have h0 : (D₀ Complex.I).im = 0 := tendsto_nhds_unique hlhs <| hrhs0.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (havg y hy).symm
  have hAI : A Complex.I = z₀ := Complex.re_add_im z₀
  rwa [show D₀ Complex.I = D (A Complex.I) from rfl, hAI] at h0

/-- **Non-vanishing boundary lemma for Herglotz Borel transforms**: for any probability measure `μ`
on `ℝ`, the vertical boundary limit of `borelTransform μ (E + I * y)` as `y ↓ 0` cannot vanish on
a set of positive Lebesgue measure. -/
theorem ae_not_tendsto_borelTransform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ E : ℝ ∂volume,
      ¬ Tendsto (fun y : ℝ ↦ borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
  let u : ℂ → ℂ := fun w ↦ w / (w + Complex.I)
  have hu_den : ∀ w : ℂ, 0 < w.im → w + Complex.I ≠ 0 := fun w hw h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hu_norm : ∀ w : ℂ, 0 < w.im → 0 < ‖u w‖ ∧ ‖u w‖ < 1 := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
    refine ⟨norm_pos_iff.mpr (div_ne_zero hw0 (hu_den w hw)), ?_⟩
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hu_den w hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]; nlinarith
  have hu_slit : ∀ w : ℂ, 0 < w.im → u w ∈ Complex.slitPlane := fun w hw ↦ by
    rw [Complex.mem_slitPlane_iff]; by_contra h; push Not at h
    have hre := div_eq_iff (hu_den w hw) |>.mp (Complex.ext rfl h.2 : u w = ((u w).re : ℂ))
    have him := congrArg Complex.im hre
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, add_zero] at him
    nlinarith [h.1]
  let Φ : ℂ → ℝ := fun z ↦ -Real.log ‖u (borelTransform μ z)‖
  have hstep : ∀ y : ℝ, 0 < y →
      ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (Φ ((cotHalf θ : ℂ) + Complex.I * y)) ≤
        ENNReal.ofReal (2 * Real.pi * Φ (Complex.I + Complex.I * (y : ℂ))) := fun y hy ↦ by
    let gy : ℂ → ℂ := fun w ↦
      -Complex.log (u (borelTransform μ (Complex.I * (1 + w) / (1 - w) + Complex.I * (y : ℂ))))
    have hgy_diff : DifferentiableOn ℂ gy (Metric.ball 0 1) := fun w hw ↦ by
      have hz := cayley_add_I_mem_uhp hw hy
      have hF : DifferentiableAt ℂ (fun v ↦ borelTransform μ
          (Complex.I * (1 + v) / (1 - v) + Complex.I * (y : ℂ))) w :=
        DifferentiableAt.comp (g := borelTransform μ) w
          (differentiableOn_borelTransform_upperHalfPlane μ _ hz |>.differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz))
          ((TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
            (by rintro rfl; simp at hw)).differentiableAt.add_const _)
      exact ((hF.div (hF.add_const _) (hu_den _ (im_borelTransform_pos μ hz))).clog
        (hu_slit _ (im_borelTransform_pos μ hz))).neg.differentiableWithinAt
    have hgy_int : ∀ n : ℕ, ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gy (circleMap 0 (cayleyRadius n) θ)).re =
        ENNReal.ofReal (2 * Real.pi * (gy 0).re) := fun n ↦ by
      have hcont : Continuous (fun θ : ℝ ↦ (gy (circleMap 0 (cayleyRadius n) θ)).re) :=
        (Complex.continuous_re.comp_continuousOn hgy_diff.continuousOn).comp_continuous
          (by unfold circleMap; fun_prop) (circleMap_cayleyRadius_mem_ball n)
      rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun θ ↦ by
            change (0 : ℝ) ≤ (gy (circleMap 0 (cayleyRadius n) θ)).re
            simp only [gy, Complex.neg_re, Complex.log_re, neg_nonneg]
            exact Real.log_nonpos (norm_nonneg _) (hu_norm _ (im_borelTransform_pos μ
              (cayley_add_I_mem_uhp (circleMap_cayleyRadius_mem_ball n θ) hy))).2.le),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact congrArg ENNReal.ofReal <| (inv_mul_eq_iff_eq_mul₀ (by positivity)).mp
        (circleAverage_cayleyRadius_clm Complex.reCLM hgy_diff n)
    have hlim : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))),
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (gy (circleMap 0 (cayleyRadius n) θ)).re) atTop
          (𝓝 (ENNReal.ofReal (Φ ((cotHalf θ : ℂ) + Complex.I * (y : ℂ))))) := by
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with θ hθ
      have hz : 0 < ((cotHalf θ : ℂ) + Complex.I * (y : ℂ)).im := by simpa using hy
      have hF := (continuousAt_borelTransform_upperHalfPlane μ hz).tendsto.comp
        (tendsto_cayley_circleMap hθ y)
      have hU := hF.div (hF.add tendsto_const_nhds) (hu_den _ (im_borelTransform_pos μ hz))
      have hL := ((Real.continuousAt_log
        (hu_norm _ (im_borelTransform_pos μ hz)).1.ne').tendsto.comp hU.norm).neg
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hL).congr fun n ↦ by
        simp [gy, u, Complex.neg_re, Complex.log_re]
    calc ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (Φ ((cotHalf θ : ℂ) + Complex.I * y))
        = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
            liminf (fun n : ℕ ↦ ENNReal.ofReal (gy (circleMap 0 (cayleyRadius n) θ)).re) atTop :=
          lintegral_congr_ae (hlim.mono fun _ h ↦ h.liminf_eq.symm)
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gy (circleMap 0 (cayleyRadius n) θ)).re) atTop :=
          lintegral_liminf_le fun n ↦ ENNReal.continuous_ofReal.measurable.comp
            ((Complex.continuous_re.comp_continuousOn hgy_diff.continuousOn).comp_continuous
              (by unfold circleMap; fun_prop) (circleMap_cayleyRadius_mem_ball n)).measurable
      _ = ENNReal.ofReal (2 * Real.pi * Φ (Complex.I + Complex.I * (y : ℂ))) := by
          simp_rw [hgy_int, liminf_const]; simp [gy, Φ, Complex.neg_re, Complex.log_re]
  let yn : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hyn : ∀ k, 0 < yn k := fun _ ↦ by dsimp [yn]; positivity
  have hyn0 : Tendsto yn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hyn)
  let Fk : ℕ → ℝ → ℝ≥0∞ := fun k θ ↦ ENNReal.ofReal (Φ ((cotHalf θ : ℂ) + Complex.I * (yn k : ℂ)))
  have hFk_meas : ∀ k, Measurable (Fk k) := fun k ↦ by
    have hcont : Continuous (fun x : ℝ ↦ u (borelTransform μ ((x : ℂ) + Complex.I * (yn k : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        have hx : 0 < ((x : ℂ) + Complex.I * (yn k : ℂ)).im := by simpa using hyn k
        have hF : ContinuousAt (fun t : ℝ ↦ borelTransform μ ((t : ℂ) + Complex.I * (yn k : ℂ)))
            x := ContinuousAt.comp (g := borelTransform μ)
          (continuousAt_borelTransform_upperHalfPlane μ hx)
          (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦
            (t : ℂ) + Complex.I * (yn k : ℂ)))
        exact hF.div (hF.add continuousAt_const) (hu_den _ (im_borelTransform_pos μ hx))
    exact ENNReal.continuous_ofReal.measurable.comp
      ((Real.measurable_log.comp (continuous_norm.measurable.comp
        (hcont.measurable.comp (by unfold cotHalf; fun_prop)))).neg)
  have hI_lim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (2 * Real.pi * Φ (Complex.I + Complex.I * (yn k : ℂ)))) atTop
      (𝓝 (ENNReal.ofReal (2 * Real.pi * Φ Complex.I))) := by
    have hz : Tendsto (fun k ↦ Complex.I + Complex.I * (yn k : ℂ)) atTop (𝓝 Complex.I) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto 0).comp (hyn0.mono_right nhdsWithin_le_nhds)))
    have hF := (continuousAt_borelTransform_upperHalfPlane μ (by simp)).tendsto.comp hz
    have hU := hF.div (hF.add tendsto_const_nhds) (hu_den _ (im_borelTransform_pos μ (by simp)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp <|
      (((Real.continuousAt_log (hu_norm _ (im_borelTransform_pos μ (by simp))).1.ne').tendsto.comp
        hU.norm).neg).const_mul _
  have hfin : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), liminf (fun k ↦ Fk k θ) atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| (lintegral_liminf_le hFk_meas).trans <|
      (liminf_le_liminf (Eventually.of_forall fun k ↦ hstep (yn k) (hyn k))).trans_eq
        hI_lim.liminf_eq
  have hae_θ := ae_lt_top (Measurable.liminf hFk_meas) hfin
  have hnull : volume (cotHalf '' {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) |
      ¬ liminf (fun k ↦ Fk k θ) atTop < ⊤}) = 0 := by
    have hae0 : volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) |
        ¬ liminf (fun k ↦ Fk k θ) atTop < ⊤} = 0 := by
      have h := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae_θ)
      convert h using 2; ext θ; simp only [mem_ofPred_eq, not_imp]
    refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun θ hθ ↦ ?_) hae0
    have hsin : Real.sin (θ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1.1]) (by linarith [hθ.1.2])).ne'
    have hnum : DifferentiableAt ℝ (fun t : ℝ ↦ -Real.cos (t / 2)) θ :=
      (Real.differentiableAt_cos.comp θ ((differentiableAt_id (x := θ)).div_const 2)).neg
    have hden : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin (t / 2)) θ :=
      Real.differentiableAt_sin.comp θ ((differentiableAt_id (x := θ)).div_const 2)
    exact (hnum.div hden hsin).differentiableWithinAt
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with E hE hlim0
  let θ := Real.pi + 2 * Real.arctan E
  have hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan E], by linarith [Real.arctan_lt_pi_div_two E]⟩
  have hcot : cotHalf θ = E := by
    rw [cotHalf, show θ / 2 = Real.arctan E + Real.pi / 2 by dsimp [θ]; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg, ← Real.tan_eq_sin_div_cos,
      Real.tan_arctan]
  have hlt : liminf (fun k ↦ Fk k θ) atTop < ⊤ := by_contra fun h ↦ hE ⟨θ, ⟨hθ, h⟩, hcot⟩
  have hFk_top : Tendsto (fun k ↦ Fk k θ) atTop (𝓝 ⊤) := by
    have hF0 : Tendsto (fun k ↦ borelTransform μ ((E : ℂ) + Complex.I * (yn k : ℂ)))
        atTop (𝓝 0) := hlim0.comp hyn0
    have hU0 : Tendsto (fun k ↦ u (borelTransform μ ((E : ℂ) + Complex.I * (yn k : ℂ))))
        atTop (𝓝 0) := by
      simpa [u, Function.comp_def, Pi.div_def] using
        hF0.div (hF0.add tendsto_const_nhds) (by simp)
    have hnorm0 : Tendsto (fun k ↦ ‖u (borelTransform μ ((E : ℂ) + Complex.I * (yn k : ℂ)))‖)
        atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hU0.norm)
        (Eventually.of_forall fun k ↦
          (hu_norm _ (im_borelTransform_pos μ (by simpa using hyn k))).1)
    have hlog_top : Tendsto (fun k ↦ Φ ((E : ℂ) + Complex.I * (yn k : ℂ))) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm0)
    exact (ENNReal.tendsto_ofReal_atTop.comp hlog_top).congr fun k ↦ by dsimp [Fk]; rw [hcot]
  exact hlt.ne hFk_top.liminf_eq

end Reflectionless
