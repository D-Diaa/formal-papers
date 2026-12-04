module

public import PaperLib.Probability.RandomMatrix.ProductMarchenkoPastur.Density
public import PaperLib.Probability.SpikedSampleCovariance.SilversteinEdge

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Product Marchenko–Pastur Measures, Cubic Stieltjes Law, and Explicit Support

For aspect ratio `γ > 0` and variance scale `σ² > 0`, the two-factor product Marchenko–Pastur
squared law `PaperLib.ProbabilityTheory.productMPSqMeasure γ σSq` is
`F_{γ, F_{γ, δ_{(σ²)²}}}`, and its singular-value pushforward under `Real.sqrt` is
`PaperLib.ProbabilityTheory.productMarchenkoPasturMeasure γ σSq`. All results are proved under
standard Lean axioms.

## Main declarations

- `productMPSqMeasure`, `productMarchenkoPasturMeasure`, `productMPSqExplicitMeasure`,
  `productMPExplicitMeasure` (with `_def`, `_of_pos`, `_of_nonpos_left`, `_of_nonpos_right`,
  scaling via `generalizedMarchenkoPasturMeasure_map_mul` and
  `generalizedMarchenkoPasturMeasure_iterated_map_mul`, and `IsCompactNonnegProbMeasure`).
- `generalizedCompanionMPStieltjes_twoStage_cubic`,
  `generalizedCompanionMPStieltjes_twoStage_scale_cubic`,
  `generalizedCompanionMPStieltjes_productMP_cubic`,
  `generalizedCompanionMPStieltjes_iteratedDirac_cubic`,
  `generalizedCompanionMPStieltjes_iteratedDirac_scale_cubic`,
  `generalizedCompanionMPStieltjes_productMP_scale_cubic`,
  `productMPSqMeasure_singleton_zero`, `productMarchenkoPasturMeasure_singleton_zero`: two-stage
  cubic companion Stieltjes equations on `ℂ⁺` and exact origin atom mass `max 0 (1 - γ⁻¹)`.
- `tendsto_im_companionStieltjes_productMP_bulk`,
  `tendsto_im_companionStieltjes_productMP_outside`, `productMPSqMeasure_eq_explicit`,
  `productMarchenkoPasturMeasure_eq_explicit`, `support_productMPSqMeasure`,
  `support_productMarchenkoPasturMeasure`, `upperSupportEdge_productMPSqMeasure`,
  `upperSupportEdge_productMarchenkoPasturMeasure`: Stieltjes–Perron density and support.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Product Marchenko–Pastur measures and variance scaling -/

section MeasuresAndScaling

/-- Two-factor product Marchenko–Pastur squared-eigenvalue measure `F_{γ, F_{γ, δ_{(σ²)²}}}`. -/
noncomputable def productMPSqMeasure (γ σSq : ℝ) : Measure ℝ :=
  generalizedMarchenkoPasturMeasure γ
    (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2)))

/-- Definitional formula for `productMPSqMeasure`. -/
theorem productMPSqMeasure_def (γ σSq : ℝ) :
    productMPSqMeasure γ σSq = generalizedMarchenkoPasturMeasure γ
      (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) := (rfl)

/-- Two-factor product Marchenko–Pastur singular-value measure `(productMPSqMeasure γ σSq).map √·`.
-/
noncomputable def productMarchenkoPasturMeasure (γ σSq : ℝ) : Measure ℝ :=
  (productMPSqMeasure γ σSq).map Real.sqrt

/-- Definitional formula for `productMarchenkoPasturMeasure`. -/
theorem productMarchenkoPasturMeasure_def (γ σSq : ℝ) :
    productMarchenkoPasturMeasure γ σSq = (productMPSqMeasure γ σSq).map Real.sqrt := (rfl)

/-- Explicit squared-domain product MP measure: zero atom `max 0 (1 - γ⁻¹) δ₀` plus Lebesgue
density `productMPSqDensity γ σSq` (`0` outside `0 < γ ∧ 0 < σSq`). -/
noncomputable def productMPSqExplicitMeasure (γ σSq : ℝ) : Measure ℝ :=
  if 0 < γ ∧ 0 < σSq then ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
    volume.withDensity (fun y ↦ ENNReal.ofReal (productMPSqDensity γ σSq y)) else 0

/-- Definitional formula for `productMPSqExplicitMeasure`. -/
theorem productMPSqExplicitMeasure_def (γ σSq : ℝ) :
    productMPSqExplicitMeasure γ σSq = if 0 < γ ∧ 0 < σSq then
      ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
        volume.withDensity (fun y ↦ ENNReal.ofReal (productMPSqDensity γ σSq y)) else 0 := (rfl)

/-- Explicit singular-value product MP measure: zero atom `max 0 (1 - γ⁻¹) δ₀` plus Lebesgue
density `productMarchenkoPasturDensity γ σSq` (`0` outside `0 < γ ∧ 0 < σSq`). -/
noncomputable def productMPExplicitMeasure (γ σSq : ℝ) : Measure ℝ :=
  if 0 < γ ∧ 0 < σSq then ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
    volume.withDensity (fun t ↦ ENNReal.ofReal (productMarchenkoPasturDensity γ σSq t)) else 0

/-- Definitional formula for `productMPExplicitMeasure`. -/
theorem productMPExplicitMeasure_def (γ σSq : ℝ) :
    productMPExplicitMeasure γ σSq = if 0 < γ ∧ 0 < σSq then
      ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
        volume.withDensity (fun t ↦ ENNReal.ofReal (productMarchenkoPasturDensity γ σSq t))
      else 0 := (rfl)

/-- Explicit form of `productMPSqExplicitMeasure` on `0 < γ ∧ 0 < σSq`. -/
theorem productMPSqExplicitMeasure_of_pos {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqExplicitMeasure γ σSq = ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
      volume.withDensity (fun y ↦ ENNReal.ofReal (productMPSqDensity γ σSq y)) := by
  rw [productMPSqExplicitMeasure_def, ite_eq_left ⟨hγ, hσ⟩]

/-- Explicit form of `productMPExplicitMeasure` on `0 < γ ∧ 0 < σSq`. -/
theorem productMPExplicitMeasure_of_pos {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPExplicitMeasure γ σSq = ENNReal.ofReal (max 0 (1 - γ⁻¹)) • Measure.dirac 0 +
      volume.withDensity (fun t ↦ ENNReal.ofReal (productMarchenkoPasturDensity γ σSq t)) := by
  rw [productMPExplicitMeasure_def, ite_eq_left ⟨hγ, hσ⟩]

/-- `productMPSqExplicitMeasure γ σSq = 0` when `γ ≤ 0`. -/
@[simp] theorem productMPSqExplicitMeasure_of_nonpos_left {γ σSq : ℝ} (hγ : γ ≤ 0) :
    productMPSqExplicitMeasure γ σSq = 0 := by
  rw [productMPSqExplicitMeasure_def, ite_eq_right (fun h ↦ hγ.not_gt h.1)]

/-- `productMPExplicitMeasure γ σSq = 0` when `γ ≤ 0`. -/
@[simp] theorem productMPExplicitMeasure_of_nonpos_left {γ σSq : ℝ} (hγ : γ ≤ 0) :
    productMPExplicitMeasure γ σSq = 0 := by
  rw [productMPExplicitMeasure_def, ite_eq_right (fun h ↦ hγ.not_gt h.1)]

/-- `productMPSqExplicitMeasure γ σSq = 0` when `σSq ≤ 0`. -/
@[simp] theorem productMPSqExplicitMeasure_of_nonpos_right {γ σSq : ℝ} (hσ : σSq ≤ 0) :
    productMPSqExplicitMeasure γ σSq = 0 := by
  rw [productMPSqExplicitMeasure_def, ite_eq_right (fun h ↦ hσ.not_gt h.2)]

/-- `productMPExplicitMeasure γ σSq = 0` when `σSq ≤ 0`. -/
@[simp] theorem productMPExplicitMeasure_of_nonpos_right {γ σSq : ℝ} (hσ : σSq ≤ 0) :
    productMPExplicitMeasure γ σSq = 0 := by
  rw [productMPExplicitMeasure_def, ite_eq_right (fun h ↦ hσ.not_gt h.2)]

private lemma support_map_continuous_compact {H : Measure ℝ} (hH : IsCompact H.support)
    {f : ℝ → ℝ} (hf : Continuous f) : (H.map f).support = f '' H.support := by
  have hcl := (hH.image hf).isClosed; ext y; constructor
  · intro hy; by_contra hnot
    have h0 : (H.map f) (f '' H.support)ᶜ = 0 := by
      rw [Measure.map_apply hf.measurable hcl.isOpen_compl.measurableSet]
      exact measure_mono_null (show f ⁻¹' (f '' H.support)ᶜ ⊆ H.supportᶜ from
        fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩) Measure.measure_compl_support
    exact h0.not_gt ((Measure.mem_support_iff_forall y).mp hy _ (hcl.isOpen_compl.mem_nhds hnot))
  · rintro ⟨t, ht, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have hpos := (Measure.mem_support_iff_forall t).mp ht _ ((hV_open.preimage hf).mem_nhds hV_mem)
    rw [← Measure.map_apply hf.measurable hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hV_sub)

private lemma isCompactNonnegProbMeasure_map_nonneg {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ t ∈ H.support, 0 ≤ f t) : IsCompactNonnegProbMeasure (H.map f) := by
  have := hH.isProbabilityMeasure; rw [isCompactNonnegProbMeasure_iff]
  refine ⟨⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ?_, ?_⟩ <;> rw [support_map_continuous_compact hH.isCompact_support hf]
  · exact hH.isCompact_support.image hf
  · rintro _ ⟨t, ht, rfl⟩; exact hf0 t ht

private lemma im_div_ofReal_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    0 < (z / (a : ℂ)).im := by
  rw [show z / (a : ℂ) = ((a⁻¹ : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]
  exact mul_pos (inv_pos.mpr ha) hz

private lemma generalizedCompanionMPStieltjes_map_mul {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    generalizedCompanionMPStieltjes γ (H.map (fun t : ℝ ↦ a * t)) z =
      (a : ℂ)⁻¹ * generalizedCompanionMPStieltjes γ H (z / (a : ℂ)) := by
  have hHa := isCompactNonnegProbMeasure_map_nonneg hH (by fun_prop)
    (fun t ht ↦ mul_nonneg ha.le (hH.support_subset_Ici ht))
  have hw_im := im_div_ofReal_pos ha hz
  set m := generalizedCompanionMPStieltjes γ H (z / (a : ℂ))
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  set m' : ℂ := (a : ℂ)⁻¹ * m
  have hm'_im : 0 < m'.im := by
    rw [show m' = ((a⁻¹ : ℝ) : ℂ) * m by dsimp [m']; push_cast; rfl, im_ofReal_mul]
    exact mul_pos (inv_pos.mpr ha) (im_generalizedCompanionMPStieltjes_pos hγ hH hw_im)
  refine (eq_generalizedCompanionMPStieltjes_of_fixedPoint hγ hHa hz hm'_im ?_).symm
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * m')) :=
    Complex.continuous_ofReal.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add,
          zero_im] at him
        rcases mul_eq_zero.mp him with rfl | h1 <;> [simp at h0; exact hm'_im.ne' h1]
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable,
    show (∫ t : ℝ, ((a * t : ℝ) : ℂ) / (1 + ((a * t : ℝ) : ℂ) * m') ∂H) =
      (a : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [m']; push_cast; field_simp [ha_ne],
    show -m'⁻¹ = (a : ℂ) * (-m⁻¹) by dsimp [m']; rw [mul_inv_rev, inv_inv]; ring,
    neg_inv_generalizedCompanionMPStieltjes_eq hγ hH hw_im]
  field_simp [ha_ne]; rfl

/-- Scaling of `generalizedMarchenkoPasturMeasure` under positive scaling of `H`. -/
theorem generalizedMarchenkoPasturMeasure_map_mul {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) :
    generalizedMarchenkoPasturMeasure γ (H.map (fun t : ℝ ↦ a * t)) =
      (generalizedMarchenkoPasturMeasure γ H).map (fun t : ℝ ↦ a * t) := by
  have hHa := isCompactNonnegProbMeasure_map_nonneg hH (by fun_prop)
    (fun t ht ↦ mul_nonneg ha.le (hH.support_subset_Ici ht))
  have hMP := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ hH
  have := (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ hHa).isProbabilityMeasure
  have := (isCompactNonnegProbMeasure_map_nonneg hMP (by fun_prop)
    (fun t ht ↦ mul_nonneg ha.le (hMP.support_subset_Ici ht))).isProbabilityMeasure
  refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have hw_im := im_div_ofReal_pos ha hz
  have haff := MeasureTheory.resolventTransform_map_affine
    (μ := generalizedMarchenkoPasturMeasure γ H) 0 a ha.ne' z
  simp only [zero_add, ofReal_zero, sub_zero] at haff; rw [haff]
  have hr1 := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hγ hHa hz
  rw [resolventTransform_generalizedCompanionMPMeasure hγ.le hHa hz,
    generalizedCompanionMPStieltjes_map_mul hγ.le ha hH hz,
    ← resolventTransform_generalizedCompanionMPMeasure hγ.le hH hw_im,
    resolventTransform_generalizedCompanionMPMeasure_eq_add_div hγ hH hw_im] at hr1
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hγ.ne')
  have hmul : (a : ℂ)⁻¹ * (((γ : ℂ) - 1) / (z / (a : ℂ))) = ((γ : ℂ) - 1) / z := by
    field_simp [ofReal_ne_zero.mpr ha.ne', show z ≠ 0 from fun h ↦ by simp [h] at hz]
  linear_combination -hr1 + hmul

/-- Two-stage scaling of `generalizedMarchenkoPasturMeasure` under positive scaling of `H`. -/
theorem generalizedMarchenkoPasturMeasure_iterated_map_mul {γ₁ γ₂ a : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (ha : 0 < a) {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) :
    generalizedMarchenkoPasturMeasure γ₂
        (generalizedMarchenkoPasturMeasure γ₁ (H.map (fun t : ℝ ↦ a * t))) =
      (generalizedMarchenkoPasturMeasure γ₂
        (generalizedMarchenkoPasturMeasure γ₁ H)).map (fun t : ℝ ↦ a * t) := by
  rw [generalizedMarchenkoPasturMeasure_map_mul hγ₁ ha hH,
    generalizedMarchenkoPasturMeasure_map_mul hγ₂ ha
      (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ₁ hH)]

/-- For `0 < γ`, `productMPSqMeasure γ σSq` is a compactly supported nonnegative prob. measure. -/
theorem isCompactNonnegProbMeasure_productMPSqMeasure {γ : ℝ} (hγ : 0 < γ) (σSq : ℝ) :
    IsCompactNonnegProbMeasure (productMPSqMeasure γ σSq) :=
  isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
      (isCompactNonnegProbMeasure_dirac (sq_nonneg σSq)))

/-- For `0 < γ`, `productMarchenkoPasturMeasure γ σSq` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_productMarchenkoPasturMeasure {γ : ℝ} (hγ : 0 < γ)
    (σSq : ℝ) : IsCompactNonnegProbMeasure (productMarchenkoPasturMeasure γ σSq) :=
  isCompactNonnegProbMeasure_map_nonneg (isCompactNonnegProbMeasure_productMPSqMeasure hγ σSq)
    Real.continuous_sqrt (fun t _ ↦ Real.sqrt_nonneg t)

/-- Variance scaling of `productMPSqMeasure`. -/
theorem productMPSqMeasure_scale {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqMeasure γ σSq = (productMPSqMeasure γ 1).map (fun x : ℝ ↦ σSq ^ 2 * x) := by
  have hdir : Measure.dirac (σSq ^ 2) = (Measure.dirac (1 : ℝ)).map (fun x : ℝ ↦ σSq ^ 2 * x) := by
    rw [Measure.map_dirac' (by fun_prop)]; simp
  rw [productMPSqMeasure_def, hdir,
    generalizedMarchenkoPasturMeasure_iterated_map_mul hγ hγ (sq_pos_of_pos hσ)
      (isCompactNonnegProbMeasure_dirac zero_le_one),
    productMPSqMeasure_def, one_pow]

/-- Variance scaling of `productMarchenkoPasturMeasure`. -/
theorem productMarchenkoPasturMeasure_scale {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMarchenkoPasturMeasure γ σSq =
      (productMarchenkoPasturMeasure γ 1).map (fun t : ℝ ↦ σSq * t) := by
  rw [productMarchenkoPasturMeasure_def, productMarchenkoPasturMeasure_def,
    productMPSqMeasure_scale hγ hσ, Measure.map_map Real.continuous_sqrt.measurable (by fun_prop),
    Measure.map_map (by fun_prop) Real.continuous_sqrt.measurable]
  congr 1; funext x
  simp only [Function.comp_apply, Real.sqrt_mul (sq_nonneg σSq), Real.sqrt_sq hσ.le]

/-- Variance scaling of `productMPSqDensity`. -/
theorem productMPSqDensity_scale (γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (y : ℝ) :
    productMPSqDensity γ σSq y = (σSq ^ 2)⁻¹ * productMPSqDensity γ 1 (y / σSq ^ 2) := by
  rw [productMPSqDensity_def, productMPSqDensity_def]; have hσ2 := sq_pos_of_pos hσ
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, ite_eq_left (div_pos hy hσ2), Real.sqrt_div hy.le, Real.sqrt_sq hσ.le,
      productMarchenkoPasturDensity_scale γ hσ (Real.sqrt y)]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hy).ne']
  · rw [ite_eq_right hy, ite_eq_right (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hy)
      hσ2.le)), mul_zero]

private lemma map_withDensity_mul_left {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (fun x : ℝ ↦ a * x) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (a⁻¹ * f (y / a))) := by
  have hm : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
  ext s hs; rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have himg : (fun x : ℝ ↦ a * x) '' ((fun x : ℝ ↦ a * x) ⁻¹' s) = s := by
    ext y; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨y / a, by rwa [mul_div_cancel₀ _ ha.ne'], mul_div_cancel₀ _ ha.ne'⟩⟩
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := (fun x : ℝ ↦ a * x) ⁻¹' s) (f := fun x : ℝ ↦ a * x) (f' := fun _ ↦ a) (hm hs)
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h) (fun y ↦ ENNReal.ofReal (a⁻¹ * f (y / a)))
  rw [himg] at hjac; rw [hjac]; refine setLIntegral_congr_fun (hm hs) fun x _ ↦ ?_
  rw [abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne', ← ENNReal.ofReal_mul ha.le, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

private lemma map_smul_dirac_zero {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ≥0∞) :
    (a • Measure.dirac (0 : ℝ)).map f = a • Measure.dirac (f 0) := by
  ext s hs; rw [Measure.map_apply hf hs, smul_apply, smul_apply, Measure.dirac_apply' _ (hf hs),
    Measure.dirac_apply' _ hs]; rfl

/-- Variance scaling of `productMPSqExplicitMeasure`. -/
theorem productMPSqExplicitMeasure_scale {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqExplicitMeasure γ σSq =
      (productMPSqExplicitMeasure γ 1).map (fun x : ℝ ↦ σSq ^ 2 * x) := by
  have hm : Measurable (fun x : ℝ ↦ σSq ^ 2 * x) := by fun_prop
  rw [productMPSqExplicitMeasure_of_pos hγ hσ, productMPSqExplicitMeasure_of_pos hγ zero_lt_one,
    Measure.map_add _ _ hm, map_smul_dirac_zero hm, mul_zero,
    map_withDensity_mul_left (sq_pos_of_pos hσ)]
  congr 2; funext y; rw [productMPSqDensity_scale γ hσ y]

/-- Variance scaling of `productMPExplicitMeasure`. -/
theorem productMPExplicitMeasure_scale {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPExplicitMeasure γ σSq =
      (productMPExplicitMeasure γ 1).map (fun t : ℝ ↦ σSq * t) := by
  have hm : Measurable (fun t : ℝ ↦ σSq * t) := by fun_prop
  rw [productMPExplicitMeasure_of_pos hγ hσ, productMPExplicitMeasure_of_pos hγ zero_lt_one,
    Measure.map_add _ _ hm, map_smul_dirac_zero hm, mul_zero, map_withDensity_mul_left hσ]
  congr 2; funext t; rw [productMarchenkoPasturDensity_scale γ hσ t]

private lemma setLIntegral_eq_inter_Ioi {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = ∫⁻ x in s ∩ Ioi 0, ENNReal.ofReal (f x) := by
  rw [← lintegral_indicator hs, ← lintegral_indicator (hs.inter measurableSet_Ioi)]
  refine lintegral_congr fun x ↦ ?_; by_cases hx : 0 < x
  · by_cases hs' : x ∈ s <;> simp [indicator, mem_inter_iff, mem_Ioi, hx, hs']
  · simp [indicator, mem_inter_iff, mem_Ioi, hx, hf x (not_lt.mp hx)]

/-- Pushforward of `productMPSqExplicitMeasure` by `Real.sqrt` equals `productMPExplicitMeasure`. -/
theorem map_sqrt_productMPSqExplicitMeasure {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    (productMPSqExplicitMeasure γ σSq).map Real.sqrt = productMPExplicitMeasure γ σSq := by
  have hm := Real.continuous_sqrt.measurable
  rw [productMPSqExplicitMeasure_of_pos hγ hσ, productMPExplicitMeasure_of_pos hγ hσ,
    Measure.map_add _ _ hm, map_smul_dirac_zero hm, Real.sqrt_zero]
  congr 1; ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    setLIntegral_eq_inter_Ioi (fun _ ↦ productMPSqDensity_eq_zero_of_le_zero) (hm hs),
    setLIntegral_eq_inter_Ioi (fun _ ↦ productMarchenkoPasturDensity_eq_zero_of_le_zero) hs]
  have himg : (fun t : ℝ ↦ t ^ 2) '' (s ∩ Ioi 0) = (Real.sqrt ⁻¹' s) ∩ Ioi 0 := by
    ext y; simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
    exact ⟨fun ⟨t, ⟨hts, ht0⟩, hty⟩ ↦ hty ▸ ⟨by rwa [Real.sqrt_sq ht0.le], sq_pos_of_pos ht0⟩,
      fun ⟨hys, hy0⟩ ↦ ⟨Real.sqrt y, ⟨hys, Real.sqrt_pos.mpr hy0⟩, Real.sq_sqrt hy0.le⟩⟩
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi)
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h1 : 0 < t₁ := ht₁.2; have h2 : 0 < t₂ := ht₂.2; change t₁ ^ 2 = t₂ ^ 2 at h; nlinarith)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht ↦ ?_
  have ht0 : 0 < t := ht.2
  rw [abs_of_pos (by linarith : 0 < 2 * t), ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * t),
    ← productMarchenkoPasturDensity_eq_two_mul_sqDensity γ σSq ht0]

end MeasuresAndScaling

/-! ### Part 2: Cubic companion Stieltjes equation and origin atom -/

section CubicStieltjesAndAtom

private lemma generalizedMarchenkoPasturMeasure_dirac_one {γ : ℝ} (hγ : 0 < γ) :
    generalizedMarchenkoPasturMeasure γ (Measure.dirac 1) = marchenkoPasturMeasure γ := by
  rw [generalizedMarchenkoPasturMeasure_dirac hγ zero_le_one]; simp

private lemma isCompactNonnegProbMeasure_mp {γ : ℝ} (hγ : 0 < γ) :
    IsCompactNonnegProbMeasure (marchenkoPasturMeasure γ) := by
  rw [← generalizedMarchenkoPasturMeasure_dirac_one hγ]
  exact isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hγ
    (isCompactNonnegProbMeasure_dirac zero_le_one)

private lemma companionStieltjes_twoStage_dirac_neg_inv_eq {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ₂ (marchenkoPasturMeasure γ₁) z
    0 < (-s⁻¹).im ∧
      (γ₂ : ℂ) * generalizedCompanionMPStieltjes γ₁ (Measure.dirac 1) (-s⁻¹) =
        -((γ₁ : ℂ) * z * s ^ 2 + ((γ₁ : ℂ) - (γ₂ : ℂ)) * s) := by
  dsimp only
  have hD := isCompactNonnegProbMeasure_dirac (a := (1 : ℝ)) zero_le_one
  have hMP := isCompactNonnegProbMeasure_mp hγ₁; have := hMP.isProbabilityMeasure
  set s := generalizedCompanionMPStieltjes γ₂ (marchenkoPasturMeasure γ₁) z
  have hs_im : 0 < s.im := im_generalizedCompanionMPStieltjes_pos hγ₂.le hMP hz
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_im
  set w : ℂ := -s⁻¹
  have hw_im : 0 < w.im := by
    rw [show w = -s⁻¹ from rfl, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hs_im (Complex.normSq_pos.mpr hs_ne)
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  refine ⟨hw_im, ?_⟩
  have hfix := neg_inv_generalizedCompanionMPStieltjes_eq hγ₂.le hMP hz
  rw [show (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂marchenkoPasturMeasure γ₁) =
      s⁻¹ * (1 + w * resolventTransform (marchenkoPasturMeasure γ₁) w) by
    rw [resolventTransform_apply, ← integral_const_mul]
    conv_rhs => rw [show (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂marchenkoPasturMeasure γ₁ by simp,
      ← integral_add (integrable_const _)
        ((integrable_resolvent_of_im_ne_zero hw_im.ne').const_mul w), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have htw : (t : ℂ) - w ≠ 0 := fun h ↦ hw_im.ne' (by simpa using (congrArg Complex.im h).symm)
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    rw [show 1 + (t : ℂ) * s = s * ((t : ℂ) - w) by dsimp only [w]; field_simp [hs_ne]; ring]
    field_simp [hs_ne, htw]; dsimp only [w]; field_simp [hs_ne]; ring] at hfix
  set m_comp := generalizedCompanionMPStieltjes γ₁ (Measure.dirac 1) w
  have hcomp_rel := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hγ₁ hD hw_im
  rw [resolventTransform_generalizedCompanionMPMeasure hγ₁.le hD hw_im,
    generalizedMarchenkoPasturMeasure_dirac_one hγ₁] at hcomp_rel
  change m_comp = (γ₁ : ℂ) * resolventTransform (marchenkoPasturMeasure γ₁) w +
    ((γ₁ : ℂ) - 1) / w at hcomp_rel
  have hws : w * s = -1 := by dsimp only [w]; field_simp [hs_ne]
  have hcm : w * ((γ₁ : ℂ) * resolventTransform (marchenkoPasturMeasure γ₁) w) =
      w * m_comp - ((γ₁ : ℂ) - 1) := by
    field_simp [hw_ne] at hcomp_rel; linear_combination -hcomp_rel
  have hγ₁_ne : (γ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ₁.ne'
  have hstep : (γ₂ : ℂ) * (w * m_comp) = (γ₁ : ℂ) * (z * s) + (γ₁ : ℂ) - (γ₂ : ℂ) := by
    have hmul : w = z - (γ₂ : ℂ) * s⁻¹ + s⁻¹ * -(γ₂ : ℂ) *
        (w * ((γ₁ : ℂ) * resolventTransform (marchenkoPasturMeasure γ₁) w) / (γ₁ : ℂ)) := by
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hγ₁_ne]
      linear_combination hfix
    rw [hcm] at hmul; have hmul2 := congrArg (· * ((γ₁ : ℂ) * s)) hmul
    have hsimp : (z - (γ₂ : ℂ) * s⁻¹ + s⁻¹ * -(γ₂ : ℂ) *
        ((w * m_comp - ((γ₁ : ℂ) - 1)) / (γ₁ : ℂ))) * ((γ₁ : ℂ) * s) =
        (γ₁ : ℂ) * (z * s) - (γ₂ : ℂ) * (w * m_comp) - (γ₂ : ℂ) := by
      field_simp [hs_ne, hγ₁_ne]; ring
    rw [hsimp] at hmul2
    have hmul3 : w * ((γ₁ : ℂ) * s) = -(γ₁ : ℂ) := by linear_combination (γ₁ : ℂ) * hws
    rw [hmul3] at hmul2; linear_combination hmul2
  calc (γ₂ : ℂ) * m_comp = -(w * s) * ((γ₂ : ℂ) * m_comp) := by rw [hws]; ring
    _ = -((γ₂ : ℂ) * (w * m_comp)) * s := by ring
    _ = -((γ₁ : ℂ) * z * s ^ 2 + ((γ₁ : ℂ) - (γ₂ : ℂ)) * s) := by rw [hstep]; ring

/-- **General two-stage cubic companion Stieltjes equation** for distinct aspect ratios
`(γ₁, γ₂)`:
`γ₁ z² s³ + z (2 γ₁ - γ₂ - γ₁ γ₂) s² + ((γ₁ - γ₂)(1 - γ₂) - γ₂ z) s - γ₂ = 0`. -/
theorem generalizedCompanionMPStieltjes_twoStage_cubic {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ₂ (marchenkoPasturMeasure γ₁) z
    (γ₁ : ℂ) * z ^ 2 * s ^ 3 +
      z * (2 * (γ₁ : ℂ) - (γ₂ : ℂ) - (γ₁ : ℂ) * (γ₂ : ℂ)) * s ^ 2 +
      (((γ₁ : ℂ) - (γ₂ : ℂ)) * (1 - (γ₂ : ℂ)) - (γ₂ : ℂ) * z) * s - (γ₂ : ℂ) = 0 := by
  dsimp only
  have hD := isCompactNonnegProbMeasure_dirac (a := (1 : ℝ)) zero_le_one
  obtain ⟨hw_im, hm_comp_eq⟩ := companionStieltjes_twoStage_dirac_neg_inv_eq hγ₁ hγ₂ hz
  set s := generalizedCompanionMPStieltjes γ₂ (marchenkoPasturMeasure γ₁) z
  have hs_im : 0 < s.im := im_generalizedCompanionMPStieltjes_pos hγ₂.le
    (isCompactNonnegProbMeasure_mp hγ₁) hz
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_im
  set w : ℂ := -s⁻¹; set m_comp := generalizedCompanionMPStieltjes γ₁ (Measure.dirac 1) w
  have hm_im : 0 < m_comp.im := im_generalizedCompanionMPStieltjes_pos hγ₁.le hD hw_im
  have hm_ne : m_comp ≠ 0 := fun h ↦ by simp [h] at hm_im
  have h1m_ne : 1 + m_comp ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hfixD := neg_inv_generalizedCompanionMPStieltjes_eq hγ₁.le hD hw_im
  rw [integral_dirac] at hfixD; simp only [ofReal_one, one_mul] at hfixD
  change -m_comp⁻¹ = w - (γ₁ : ℂ) * (1 / (1 + m_comp)) at hfixD
  have hclear : -(1 + m_comp) = m_comp * (w * (1 + m_comp) - (γ₁ : ℂ)) := by
    field_simp [hm_ne, h1m_ne] at hfixD; linear_combination hfixD
  have hws : w * s = -1 := by dsimp only [w]; field_simp [hs_ne]
  have hclear' : -(1 + m_comp) * s = m_comp * (-(1 + m_comp) - (γ₁ : ℂ) * s) := by
    calc -(1 + m_comp) * s = (m_comp * (w * (1 + m_comp) - (γ₁ : ℂ))) * s :=
          congrArg (· * s) hclear
      _ = m_comp * ((w * s) * (1 + m_comp) - (γ₁ : ℂ) * s) := by ring
      _ = m_comp * (-(1 + m_comp) - (γ₁ : ℂ) * s) := by rw [hws]; ring
  have hscaled : ((γ₂ : ℂ) * m_comp) ^ 2 + (γ₂ : ℂ) * ((γ₂ : ℂ) * m_comp) -
      (γ₂ : ℂ) * (1 - (γ₁ : ℂ)) * s * ((γ₂ : ℂ) * m_comp) - (γ₂ : ℂ) ^ 2 * s = 0 := by
    linear_combination (γ₂ : ℂ) ^ 2 * hclear'
  rw [show (γ₂ : ℂ) * m_comp = -((γ₁ : ℂ) * z * s ^ 2 + ((γ₁ : ℂ) - (γ₂ : ℂ)) * s) from
    hm_comp_eq] at hscaled
  apply mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hγ₁.ne') hs_ne)
  linear_combination hscaled

/-- **Scaled general two-stage cubic companion Stieltjes equation** for `F_{γ₁, δ_a}`:
`a γ₁ z² s³ + a z (2 γ₁ - γ₂ - γ₁ γ₂) s² + (a (γ₁ - γ₂)(1 - γ₂) - γ₂ z) s - γ₂ = 0`. -/
theorem generalizedCompanionMPStieltjes_twoStage_scale_cubic {γ₁ γ₂ a : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ₂
      (generalizedMarchenkoPasturMeasure γ₁ (Measure.dirac a)) z
    (a : ℂ) * (γ₁ : ℂ) * z ^ 2 * s ^ 3 +
      (a : ℂ) * z * (2 * (γ₁ : ℂ) - (γ₂ : ℂ) - (γ₁ : ℂ) * (γ₂ : ℂ)) * s ^ 2 +
      ((a : ℂ) * ((γ₁ : ℂ) - (γ₂ : ℂ)) * (1 - (γ₂ : ℂ)) - (γ₂ : ℂ) * z) * s -
      (γ₂ : ℂ) = 0 := by
  dsimp only
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [generalizedMarchenkoPasturMeasure_dirac hγ₁ ha.le,
    generalizedCompanionMPStieltjes_map_mul hγ₂.le ha (isCompactNonnegProbMeasure_mp hγ₁) hz]
  have hcub := generalizedCompanionMPStieltjes_twoStage_cubic hγ₁ hγ₂ (im_div_ofReal_pos ha hz)
  dsimp only at hcub
  set u := generalizedCompanionMPStieltjes γ₂ (marchenkoPasturMeasure γ₁) (z / (a : ℂ))
  field_simp [ha_ne] at hcub ⊢
  linear_combination hcub

/-- **Cubic companion Stieltjes equation** for the unit-scale two-factor product MP law:
`z² s³ + z (1 - γ) s² - z s - 1 = 0` for `0 < γ`, `0 < z.im`. -/
theorem generalizedCompanionMPStieltjes_productMP_cubic {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ) z
    z ^ 2 * s ^ 3 + z * (1 - (γ : ℂ)) * s ^ 2 - z * s - 1 = 0 := by
  dsimp only
  have hcub := generalizedCompanionMPStieltjes_twoStage_cubic hγ hγ hz
  dsimp only at hcub
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hγ.ne')
  linear_combination hcub

/-- Cubic companion Stieltjes equation for the iterated Dirac specialization `F_{γ, δ₁}`. -/
theorem generalizedCompanionMPStieltjes_iteratedDirac_cubic {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ
      (generalizedMarchenkoPasturMeasure γ (Measure.dirac 1)) z
    z ^ 2 * s ^ 3 + z * (1 - (γ : ℂ)) * s ^ 2 - z * s - 1 = 0 := by
  dsimp only; rw [generalizedMarchenkoPasturMeasure_dirac_one hγ]
  exact generalizedCompanionMPStieltjes_productMP_cubic hγ hz

/-- Direct-scale cubic companion Stieltjes equation for `F_{γ, δ_a}`:
`a z² s³ + a z (1 - γ) s² - z s - 1 = 0` for `0 < γ`, `0 < a`, `0 < z.im`. -/
theorem generalizedCompanionMPStieltjes_iteratedDirac_scale_cubic {γ a : ℝ} (hγ : 0 < γ)
    (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ
      (generalizedMarchenkoPasturMeasure γ (Measure.dirac a)) z
    (a : ℂ) * z ^ 2 * s ^ 3 + (a : ℂ) * z * (1 - (γ : ℂ)) * s ^ 2 - z * s - 1 = 0 := by
  dsimp only
  have hcub := generalizedCompanionMPStieltjes_twoStage_scale_cubic hγ hγ ha hz
  dsimp only at hcub
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hγ.ne')
  linear_combination hcub

/-- General-scale cubic companion Stieltjes equation for `F₁ = F_{γ, δ_{σ⁴}}`:
`(σ²)² z² s³ + (σ²)² z (1 - γ) s² - z s - 1 = 0` for `0 < γ`, `0 < σSq`, `0 < z.im`. -/
theorem generalizedCompanionMPStieltjes_productMP_scale_cubic {γ σSq : ℝ} (hγ : 0 < γ)
    (hσ : 0 < σSq) {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ
      (generalizedMarchenkoPasturMeasure γ (Measure.dirac (σSq ^ 2))) z
    ((σSq : ℂ) ^ 2) * z ^ 2 * s ^ 3 + ((σSq : ℂ) ^ 2) * z * (1 - (γ : ℂ)) * s ^ 2 -
      z * s - 1 = 0 := by
  simpa using generalizedCompanionMPStieltjes_iteratedDirac_scale_cubic hγ (sq_pos_of_pos hσ) hz

private lemma im_neg_mul_sq_companionStieltjes_pos {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.im) :
    let s := generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ) z
    0 < (-z * s ^ 2).im := by
  dsimp only
  obtain ⟨hw_im, hm_eq⟩ := companionStieltjes_twoStage_dirac_neg_inv_eq hγ hγ hz
  have hm_eq' : generalizedCompanionMPStieltjes γ (Measure.dirac 1)
      (-(generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ) z)⁻¹) =
      -z * (generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ) z) ^ 2 := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr hγ.ne')
    linear_combination hm_eq
  rw [← hm_eq']
  exact im_generalizedCompanionMPStieltjes_pos hγ.le
    (isCompactNonnegProbMeasure_dirac zero_le_one) hw_im

private lemma tendsto_mul_I_nhdsGT_zero : Tendsto (fun η : ℝ ↦ (η : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).mono_left
    nhdsWithin_le_nhds).mul (tendsto_const_nhds (x := I))

private lemma tendsto_re_mul_resolventTransform_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun η : ℝ ↦ η * (resolventTransform μ ((η : ℂ) * I)).re) (𝓝[>] 0) (𝓝 0) := by
  have hdom : Tendsto (fun η : ℝ ↦ ∫ x : ℝ, η * (resolvent (R := ℝ) ((η : ℂ) * I) x).re ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact ((integrable_resolvent_of_im_ne_zero (μ := μ) (z := (η : ℂ) * I)
        (by simpa using (show 0 < η from hη).ne')).re.const_mul η).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη_pos : 0 < η := hη; refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη_pos]
      have hle := (Complex.abs_re_le_norm _).trans
        (Complex.norm_resolvent_real_le ((η : ℂ) * I) x (by simpa using hη_pos.ne'))
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        abs_of_pos hη_pos] at hle
      exact (mul_le_mul_of_nonneg_left hle hη_pos.le).trans_eq (mul_inv_cancel₀ hη_pos.ne')
    · simp_rw [show ∀ η : ℝ, η * (resolvent (R := ℝ) ((η : ℂ) * I) x).re =
        η * x / (x ^ 2 + η ^ 2) from fun η ↦ by
        simp [resolvent, Ring.inverse_eq_inv', Complex.inv_re, Complex.normSq_apply, sq]; ring]
      by_cases hx : x = 0
      · subst hx; simp
      · have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        have hq := (hid.mul_const x).div (tendsto_const_nhds.add (hid.pow 2))
          (by positivity : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
        rw [zero_mul, zero_div] at hq; exact hq
  rw [integral_zero] at hdom; refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [resolventTransform_apply, integral_const_mul]; congr 1
  simpa only [RCLike.re_eq_complex_re] using integral_re (integrable_resolvent_of_im_ne_zero
    (μ := μ) (z := (η : ℂ) * I) (by simpa using (show 0 < η from hη).ne'))

/-- Exact atom mass at `0` for `productMPSqMeasure γ σSq`. -/
theorem productMPSqMeasure_singleton_zero {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqMeasure γ σSq {0} = ENNReal.ofReal (max 0 (1 - γ⁻¹)) := by
  suffices h1 : productMPSqMeasure γ 1 {0} = ENNReal.ofReal (max 0 (1 - γ⁻¹)) by
    rw [productMPSqMeasure_scale hγ hσ, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      show (fun x : ℝ ↦ σSq ^ 2 * x) ⁻¹' {0} = {0} by ext x; simp [(sq_pos_of_pos hσ).ne'], h1]
  have hMP := isCompactNonnegProbMeasure_mp hγ
  let μ_comp := generalizedCompanionMPMeasure γ (marchenkoPasturMeasure γ)
  have := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hγ.le hMP).isProbabilityMeasure
  let S : ℝ → ℂ := fun η ↦
    generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ) ((η : ℂ) * I)
  have hcomp_atom : μ_comp.real {0} = max 0 (1 - γ) := by
    have hlim_c : Tendsto (fun η : ℝ ↦ -((η : ℂ) * I) * S η) (𝓝[>] 0)
        (𝓝 ((μ_comp.real {0} : ℝ) : ℂ)) := by
      have him_atom : Tendsto (fun η : ℝ ↦ η * (resolventTransform μ_comp ((η : ℂ) * I)).im)
          (𝓝[>] 0) (𝓝 (μ_comp.real {0})) := by
        simpa using MeasureTheory.tendsto_mul_im_resolventTransform (μ := μ_comp) 0
      refine (show Tendsto (fun η : ℝ ↦
          ((η * (resolventTransform μ_comp ((η : ℂ) * I)).im : ℝ) : ℂ) -
            ((η * (resolventTransform μ_comp ((η : ℂ) * I)).re : ℝ) : ℂ) * I)
          (𝓝[>] 0) (𝓝 ((μ_comp.real {0} : ℝ) : ℂ)) by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp him_atom).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_re_mul_resolventTransform_zero μ_comp)).mul tendsto_const_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      rw [show S η = resolventTransform μ_comp ((η : ℂ) * I) from
        (resolventTransform_generalizedCompanionMPMeasure hγ.le hMP
          (by simpa using (show 0 < η from hη))).symm]
      apply Complex.ext <;> simp [mul_re, mul_im]
    have ht := tendsto_mul_I_nhdsGT_zero
    have hpoly : Tendsto (fun η : ℝ ↦ (-((η : ℂ) * I) * S η) ^ 3 -
        (1 - (γ : ℂ)) * (-((η : ℂ) * I) * S η) ^ 2 -
        (η : ℂ) * I * (-((η : ℂ) * I) * S η) + (η : ℂ) * I) (𝓝[>] 0)
        (𝓝 (((μ_comp.real {0} : ℝ) : ℂ) ^ 3 -
          (1 - (γ : ℂ)) * ((μ_comp.real {0} : ℝ) : ℂ) ^ 2)) := by
      simpa using (((hlim_c.pow 3).sub (tendsto_const_nhds.mul (hlim_c.pow 2))).sub
        (ht.mul hlim_c)).add ht
    have hpoly_zero : Tendsto (fun η : ℝ ↦ (-((η : ℂ) * I) * S η) ^ 3 -
        (1 - (γ : ℂ)) * (-((η : ℂ) * I) * S η) ^ 2 -
        (η : ℂ) * I * (-((η : ℂ) * I) * S η) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hcub' : ((η : ℂ) * I) ^ 2 * S η ^ 3 + ((η : ℂ) * I) * (1 - (γ : ℂ)) * S η ^ 2 -
            ((η : ℂ) * I) * S η - 1 = 0 :=
          generalizedCompanionMPStieltjes_productMP_cubic hγ (by simpa using (show 0 < η from hη))
        linear_combination ((η : ℂ) * I) * hcub'
    have hroot : (μ_comp.real {0}) ^ 3 - (1 - γ) * (μ_comp.real {0}) ^ 2 = 0 := by
      exact_mod_cast tendsto_nhds_unique hpoly hpoly_zero
    have hlb := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hγ.le hMP
    have hnn : 0 ≤ μ_comp.real {0} := measureReal_nonneg
    rcases mul_eq_zero.mp (show (μ_comp.real {0}) ^ 2 * (μ_comp.real {0} - (1 - γ)) = 0 by
        linear_combination hroot) with h0 | h1γ
    · rw [eq_zero_of_pow_eq_zero h0] at hlb ⊢; exact (max_eq_left hlb).symm
    · rw [sub_eq_zero.mp h1γ] at hnn ⊢; exact (max_eq_right hnn).symm
  rw [productMPSqMeasure_def, one_pow, generalizedMarchenkoPasturMeasure_dirac_one hγ]
  rcases le_or_gt 1 γ with hge | hlt
  · rw [generalizedMarchenkoPasturMeasure_of_one_le hge hMP]
    have hcomp0 : μ_comp {0} = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ_comp _), ← measureReal_def, hcomp_atom,
        max_eq_left (by linarith), ENNReal.ofReal_zero]
    change ENNReal.ofReal (1 - γ⁻¹) * Measure.dirac 0 {0} +
        ENNReal.ofReal γ⁻¹ * μ_comp {0} = _
    rw [Measure.dirac_apply_of_mem (mem_singleton 0), mul_one, hcomp0, mul_zero, add_zero]
    congr 1; exact (max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge))).symm
  · rw [generalizedMarchenkoPasturMeasure_of_lt_one hγ hlt hMP]
    change ENNReal.ofReal γ⁻¹ * (μ_comp.restrict {0}ᶜ {0} +
        ENNReal.ofReal (μ_comp.real {0} - (1 - γ)) * Measure.dirac 0 {0}) = _
    rw [Measure.restrict_apply (measurableSet_singleton 0), inter_compl_self, measure_empty,
      zero_add, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one, hcomp_atom,
      max_eq_right (by linarith), sub_self, ENNReal.ofReal_zero, mul_zero,
      max_eq_left (sub_nonpos.mpr (one_le_inv₀ hγ |>.mpr hlt.le)), ENNReal.ofReal_zero]

/-- Exact atom mass at `0` for `productMarchenkoPasturMeasure γ σSq`. -/
theorem productMarchenkoPasturMeasure_singleton_zero {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMarchenkoPasturMeasure γ σSq {0} = ENNReal.ofReal (max 0 (1 - γ⁻¹)) := by
  rw [productMarchenkoPasturMeasure_def,
    Measure.map_apply Real.continuous_sqrt.measurable (measurableSet_singleton 0)]
  have hμ := isCompactNonnegProbMeasure_productMPSqMeasure hγ σSq
  have hneg : productMPSqMeasure γ σSq (Iio 0) = 0 :=
    measure_mono_null (show Iio (0 : ℝ) ⊆ (productMPSqMeasure γ σSq).supportᶜ from
      fun x hx hsupp ↦ not_le_of_gt hx (hμ.support_subset_Ici hsupp)) Measure.measure_compl_support
  rw [show Real.sqrt ⁻¹' {0} = Iic 0 by ext x; simp [Real.sqrt_eq_zero'], ← Iio_union_right,
    measure_union (by simp) (measurableSet_singleton 0), hneg, zero_add,
    productMPSqMeasure_singleton_zero hγ hσ]

end CubicStieltjesAndAtom

/-! ### Part 3: Stieltjes–Perron boundary density and exact support identification -/

section StieltjesPerronAndSupport

private noncomputable def pmpDepressedP (γ y : ℝ) : ℝ := -(3 * y + (1 - γ) ^ 2) / (3 * y ^ 2)

private noncomputable def pmpDepressedQ (γ y : ℝ) : ℝ :=
  -(9 * (γ + 2) * y + 2 * (γ - 1) ^ 3) / (27 * y ^ 3)

private lemma pmpDepressed_radicand (γ y : ℝ) (hγ : 0 < γ) (hy : 0 < y) :
    Real.depressedCubicRadicand (pmpDepressedP γ y) (pmpDepressedQ γ y) =
      (y - productMPSqLowerEdge γ 1) * (productMPSqUpperEdge γ 1 - y) / (27 * y ^ 5) := by
  rw [Real.depressedCubicRadicand_def, pmpDepressedP, pmpDepressedQ,
    show (y - productMPSqLowerEdge γ 1) * (productMPSqUpperEdge γ 1 - y) =
      -y ^ 2 + (8 + 20 * γ - γ ^ 2) / 4 * y - (1 - γ) ^ 3 by
      linear_combination y * productMPSqLowerEdge_add_upperEdge γ 1 -
        productMPSqLowerEdge_mul_upperEdge hγ.le 1]
  field_simp [hy.ne']; ring

private lemma pmp_cubic_depressed_eq {γ y : ℝ} (hy : y ≠ 0) (s : ℂ) :
    let u : ℂ := s + (((1 - γ) / (3 * y) : ℝ) : ℂ)
    ((y : ℂ) ^ 2 * s ^ 3 + (y : ℂ) * (1 - (γ : ℂ)) * s ^ 2 - (y : ℂ) * s - 1) / (y : ℂ) ^ 2 =
      u ^ 3 + (pmpDepressedP γ y : ℂ) * u + (pmpDepressedQ γ y : ℂ) := by
  dsimp only [pmpDepressedP, pmpDepressedQ]; push_cast; field_simp [ofReal_ne_zero.mpr hy]; ring

private lemma im_eq_pi_gamma_sqDensity_of_cubic_root {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y)
    (hlo : productMPSqLowerEdge γ 1 < y) (hhi : y < productMPSqUpperEdge γ 1)
    {s : ℂ} (hs_im : 0 < s.im)
    (hcub : (y : ℂ) ^ 2 * s ^ 3 + (y : ℂ) * (1 - (γ : ℂ)) * s ^ 2 - (y : ℂ) * s - 1 = 0) :
    s.im = Real.pi * γ * productMPSqDensity γ 1 y := by
  set p := pmpDepressedP γ y; set q := pmpDepressedQ γ y
  set u : ℂ := s + (((1 - γ) / (3 * y) : ℝ) : ℂ)
  have hu_cub : u ^ 3 + (p : ℂ) * u + (q : ℂ) = 0 := by
    have hred := pmp_cubic_depressed_eq (γ := γ) hy.ne' s; rw [hcub, zero_div] at hred
    exact hred.symm
  have hR_pos : 0 < Real.depressedCubicRadicand p q := by
    rw [pmpDepressed_radicand γ y hγ hy]
    exact div_pos (mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)) (by positivity)
  set r := Real.sqrt (Real.depressedCubicRadicand p q)
  set A := Real.signedCbrt (-q / 2 + r); set B := Real.signedCbrt (-q / 2 - r)
  have hA3 : (A : ℂ) ^ 3 = -(q : ℂ) / 2 + (r : ℂ) := by
    exact_mod_cast Real.signedCbrt_pow_three (-q / 2 + r)
  have hB3 : (B : ℂ) ^ 3 = -(q : ℂ) / 2 - (r : ℂ) := by
    exact_mod_cast Real.signedCbrt_pow_three (-q / 2 - r)
  have hAB : (A : ℂ) * (B : ℂ) = -(p : ℂ) / 3 := by
    have hprod : (-q / 2 + r) * (-q / 2 - r) = (-p / 3) ^ 3 := by
      rw [show (-q / 2 + r) * (-q / 2 - r) = q ^ 2 / 4 - r ^ 2 by ring,
        Real.sq_sqrt hR_pos.le, Real.depressedCubicRadicand_def]; ring
    exact_mod_cast (show A * B = -p / 3 by rw [← Real.signedCbrt_mul, hprod, Real.signedCbrt_cube])
  rw [show u ^ 3 + (p : ℂ) * u + (q : ℂ) = (u - ((A + B : ℝ) : ℂ)) *
    ((u + (((A + B) / 2 : ℝ) : ℂ)) ^ 2 + (((3 / 4 * (A - B) ^ 2 : ℝ) : ℂ))) by
    push_cast; linear_combination hA3 + hB3 + 3 * u * hAB] at hu_cub
  have hu_im : u.im = s.im := by
    rw [show u = s + (((1 - γ) / (3 * y) : ℝ) : ℂ) from rfl, add_im, ofReal_im, add_zero]
  set w : ℂ := u + (((A + B) / 2 : ℝ) : ℂ)
  have hw_im : w.im = s.im := by
    rw [show w = u + (((A + B) / 2 : ℝ) : ℂ) from rfl, add_im, ofReal_im, add_zero, hu_im]
  have hquad : w ^ 2 + (((3 / 4 * (A - B) ^ 2 : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hu_cub).resolve_left fun h ↦ by
      have := congrArg Complex.im h; rw [sub_im, ofReal_im, sub_zero, hu_im, zero_im] at this
      linarith
  have hw_re : w.re = 0 := by
    have him := congrArg Complex.im hquad
    rw [add_im, sq, mul_im, ofReal_im, add_zero, zero_im, hw_im] at him; nlinarith
  have hre_quad := congrArg Complex.re hquad
  rw [add_re, sq, mul_re, ofReal_re, zero_re, hw_re, hw_im] at hre_quad
  have hBA_pos : 0 < A - B :=
    sub_pos.mpr (Real.strictMono_signedCbrt (by linarith [Real.sqrt_pos.mpr hR_pos]))
  have hs_im_eq : s.im = Real.sqrt 3 / 2 * (A - B) := by
    have hsq : (Real.sqrt 3 / 2 * (A - B)) ^ 2 = s.im ^ 2 := by
      rw [show s.im ^ 2 = 3 / 4 * (A - B) ^ 2 by linarith, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [show 0 ≤ Real.sqrt 3 / 2 * (A - B) by positivity]
  set t := Real.sqrt y; have ht_pos : 0 < t := Real.sqrt_pos.mpr hy
  have ht2 : t ^ 2 = y := Real.sq_sqrt hy.le
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3cube : (Real.sqrt 3 * y) ^ 3 = 3 * Real.sqrt 3 * y ^ 3 := by
    linear_combination Real.sqrt 3 * y ^ 3 * h3
  have h27 : Real.sqrt (27 * y ^ 5) = 3 * Real.sqrt 3 * y ^ 2 * t := by
    rw [show 27 * y ^ 5 = (3 * Real.sqrt 3 * y ^ 2 * t) ^ 2 by
      linear_combination -9 * y ^ 4 * (t ^ 2 * h3 + 3 * ht2), Real.sqrt_sq (by positivity)]
  have hV_mul : (Real.sqrt 3 * y) ^ 3 * (-q / 2) = productMPCardanoV γ 1 t := by
    rw [h3cube, productMPCardanoV_def, show q = pmpDepressedQ γ y from rfl, pmpDepressedQ, ht2]
    have hdiv : (3 * Real.sqrt 3 * y ^ 3) / (54 * y ^ 3) = 1 / (6 * Real.sqrt 3) := by
      rw [show (54 : ℝ) = 18 * Real.sqrt 3 ^ 2 by rw [h3]; norm_num]
      field_simp [hy.ne', h3_pos.ne']; norm_num
    calc 3 * Real.sqrt 3 * y ^ 3 * (-(-(9 * (γ + 2) * y + 2 * (γ - 1) ^ 3) / (27 * y ^ 3)) / 2)
        = (9 * (γ + 2) * y + 2 * (γ - 1) ^ 3) * ((3 * Real.sqrt 3 * y ^ 3) / (54 * y ^ 3)) := by
          ring
      _ = (9 * (γ + 2) * 1 * y + 2 * (γ - 1) ^ 3 * 1 ^ 3) / (6 * Real.sqrt 3) := by
          rw [hdiv]; ring
  have hU_mul : (Real.sqrt 3 * y) ^ 3 * r = productMPCardanoU γ 1 t := by
    rw [h3cube, show r = Real.sqrt (Real.depressedCubicRadicand p q) from rfl,
      pmpDepressed_radicand γ y hγ hy,
      Real.sqrt_div (mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr hhi.le)), h27,
      productMPCardanoU_def, ht2]
    field_simp [hy.ne', ht_pos.ne', h3_pos.ne']; exact ht2.symm
  have hA_sc : Real.sqrt 3 * y * A =
      Real.signedCbrt (productMPCardanoV γ 1 t + productMPCardanoU γ 1 t) := by
    rw [← hV_mul, ← hU_mul, ← mul_add, Real.signedCbrt_mul, Real.signedCbrt_cube]
  have hB_sc : Real.sqrt 3 * y * B =
      Real.signedCbrt (productMPCardanoV γ 1 t - productMPCardanoU γ 1 t) := by
    rw [← hV_mul, ← hU_mul, ← mul_sub, Real.signedCbrt_mul, Real.signedCbrt_cube]
  rw [productMPSqDensity_def, ite_eq_left hy, show Real.sqrt y = t from rfl,
    productMarchenkoPasturDensity_eq_signedCbrt_sub hγ zero_lt_one ht_pos
      (ht2.symm ▸ hlo.le) (ht2.symm ▸ hhi.le), ← hA_sc, ← hB_sc, ← mul_sub, hs_im_eq, ← ht2]
  field_simp [ht_pos.ne', Real.pi_pos.ne', hγ.ne']

private lemma real_root_pos_of_discriminant_neg {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y)
    (hlo : productMPSqLowerEdge γ 1 < y) (hhi : y < productMPSqUpperEdge γ 1)
    {s₀ : ℝ} (hcub : y ^ 2 * s₀ ^ 3 + y * (1 - γ) * s₀ ^ 2 - y * s₀ - 1 = 0) : 0 < s₀ := by
  have hR_pos : 0 < Real.depressedCubicRadicand (pmpDepressedP γ y) (pmpDepressedQ γ y) := by
    rw [pmpDepressed_radicand γ y hγ hy]
    exact div_pos (mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)) (by positivity)
  have hΔ_neg : Real.depressedCubicDiscriminant (pmpDepressedP γ y) (pmpDepressedQ γ y) < 0 := by
    linarith [Real.depressedCubicRadicand_eq_neg_discriminant_div (pmpDepressedP γ y)
      (pmpDepressedQ γ y)]
  let P : ℝ → ℝ := fun x ↦ y ^ 2 * x ^ 3 + y * (1 - γ) * x ^ 2 - y * x - 1
  let M : ℝ := (|1 - γ| + 2) / y + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hPM : 0 < P M := by
    have h1 : y * M = |1 - γ| + 2 + y := by dsimp [M]; field_simp [hy.ne']
    have hge1 : 1 ≤ M := by dsimp [M]; linarith [show 0 ≤ (|1 - γ| + 2) / y by positivity]
    dsimp [P]
    rw [show y ^ 2 * M ^ 3 + y * (1 - γ) * M ^ 2 - y * M - 1 =
      (y * M) * (M * (y * M + (1 - γ)) - 1) - 1 by ring, h1]
    have h4 : 0 ≤ |1 - γ| + (1 - γ) := by linarith [neg_abs_le (1 - γ)]
    nlinarith [abs_nonneg (1 - γ),
      show 1 ≤ M * (|1 - γ| + 2 + y + (1 - γ)) - 1 by nlinarith]
  obtain ⟨s₁, hs₁_mem, hs₁_root⟩ := intermediate_value_Icc hM_pos.le
    (by fun_prop : Continuous P).continuousOn ⟨by dsimp [P]; norm_num, hPM.le⟩
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1 fun h ↦ by
    rw [← h] at hs₁_root; dsimp [P] at hs₁_root; norm_num at hs₁_root
  have hto_dep : ∀ x : ℝ, P x = 0 →
      Real.depressedCubic (pmpDepressedP γ y) (pmpDepressedQ γ y) (x + (1 - γ) / (3 * y)) = 0 :=
    fun x hx ↦ by
      have hC := pmp_cubic_depressed_eq (γ := γ) hy.ne' (x : ℂ)
      rw [show (y : ℂ) ^ 2 * (x : ℂ) ^ 3 + (y : ℂ) * (1 - (γ : ℂ)) * (x : ℂ) ^ 2 -
        (y : ℂ) * (x : ℂ) - 1 = 0 by exact_mod_cast hx, zero_div] at hC
      rw [Real.depressedCubic_def]; exact_mod_cast hC.symm
  have heq := ((Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ_neg _).mp
    (hto_dep s₀ hcub)).trans
    ((Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ_neg _).mp
      (hto_dep s₁ hs₁_root)).symm
  linarith

private lemma norm_le_of_pmp_cubic {γ : ℝ} {z s : ℂ} (hz0 : z ≠ 0)
    (hcub : z ^ 2 * s ^ 3 + z * (1 - (γ : ℂ)) * s ^ 2 - z * s - 1 = 0) :
    ‖s‖ ≤ 1 + (‖z * (1 - (γ : ℂ))‖ + ‖z‖ + 1) / ‖z‖ ^ 2 := by
  by_cases hs1 : ‖s‖ ≤ 1
  · linarith [show 0 ≤ (‖z * (1 - (γ : ℂ))‖ + ‖z‖ + 1) / ‖z‖ ^ 2 by positivity]
  · push Not at hs1; have hns := zero_lt_one.trans hs1; have hnz := norm_pos_iff.mpr hz0
    have h1 : ‖z‖ ^ 2 * ‖s‖ ^ 3 ≤ ‖z * (1 - (γ : ℂ))‖ * ‖s‖ ^ 2 + ‖z‖ * ‖s‖ + 1 := by
      have hn := congrArg norm (show z ^ 2 * s ^ 3 =
        -(z * (1 - (γ : ℂ)) * s ^ 2) + z * s + 1 by linear_combination hcub)
      rw [norm_mul, norm_pow, norm_pow] at hn
      calc ‖z‖ ^ 2 * ‖s‖ ^ 3 = ‖-(z * (1 - (γ : ℂ)) * s ^ 2) + z * s + 1‖ := hn
        _ ≤ ‖-(z * (1 - (γ : ℂ)) * s ^ 2)‖ + ‖z * s‖ + 1 := by
          grw [norm_add_le, norm_add_le, norm_one]
        _ = ‖z * (1 - (γ : ℂ))‖ * ‖s‖ ^ 2 + ‖z‖ * ‖s‖ + 1 := by
          rw [norm_neg, norm_mul (z * (1 - (γ : ℂ))), norm_pow, norm_mul z s]
    have h2 : (‖s‖ * ‖z‖ ^ 2) * ‖s‖ ^ 2 ≤ (‖z * (1 - (γ : ℂ))‖ + ‖z‖ + 1) * ‖s‖ ^ 2 := by
      have : ‖z‖ * ‖s‖ ≤ ‖z‖ * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hnz.le
      nlinarith
    linarith [(le_div_iff₀ (sq_pos_of_pos hnz)).mpr (le_of_mul_le_mul_right h2 (sq_pos_of_pos hns))]

private lemma tendsto_ofReal_add_I_nhdsGT (y : ℝ) :
    Tendsto (fun η : ℝ ↦ (y : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
  simpa using (tendsto_const_nhds (x := (y : ℂ))).add tendsto_mul_I_nhdsGT_zero

private lemma clusterPt_frequently_mem {α : Type*} [TopologicalSpace α] {x : α} {f : Filter α}
    (hx : ClusterPt x f) {U : Set α} (hU : U ∈ 𝓝 x) : ∃ᶠ y in f, y ∈ U := fun hnot ↦
  hx.ne (Filter.inf_eq_bot_iff.mpr ⟨U, hU, Uᶜ, hnot, inter_compl_self U⟩)

private lemma clusterPt_companionStieltjes_spec {γ y : ℝ} (hγ : 0 < γ)
    {s₀ : ℂ} (hs₀ : ClusterPt s₀ (map (fun η : ℝ ↦ generalizedCompanionMPStieltjes γ
      (marchenkoPasturMeasure γ) ((y : ℂ) + (η : ℂ) * I)) (𝓝[>] 0))) :
    (y : ℂ) ^ 2 * s₀ ^ 3 + (y : ℂ) * (1 - (γ : ℂ)) * s₀ ^ 2 - (y : ℂ) * s₀ - 1 = 0 ∧
      0 ≤ s₀.im := by
  let S : ℝ → ℂ := fun η ↦ generalizedCompanionMPStieltjes γ
    (marchenkoPasturMeasure γ) ((y : ℂ) + (η : ℂ) * I)
  have hcl_pair : ClusterPt ((y : ℂ), s₀)
      (map (fun η : ℝ ↦ ((y : ℂ) + (η : ℂ) * I, S η)) (𝓝[>] 0)) := by
    rw [ClusterPt, Filter.neBot_iff] at hs₀ ⊢; intro hbot
    rw [nhds_prod_eq, Filter.inf_eq_bot_iff] at hbot; obtain ⟨U, hU, V, hV, hdisj⟩ := hbot
    obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := Filter.mem_prod_iff.mp hU
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, S η ∉ U₂ := by
      filter_upwards [(tendsto_ofReal_add_I_nhdsGT y).eventually hU₁, hV] with η hη1 hη2 hηU2
      have : ((y : ℂ) + (η : ℂ) * I, S η) ∈ U ∩ V := ⟨hUsub ⟨hη1, hηU2⟩, hη2⟩; rwa [hdisj] at this
    exact hs₀ (Filter.inf_eq_bot_iff.mpr ⟨U₂, hU₂, U₂ᶜ, h3, inter_compl_self U₂⟩)
  let F : ℂ × ℂ → ℂ := fun p ↦ p.1 ^ 2 * p.2 ^ 3 + p.1 * (1 - (γ : ℂ)) * p.2 ^ 2 -
    p.1 * p.2 - 1
  have hF_t0 : Tendsto (fun η : ℝ ↦ F ((y : ℂ) + (η : ℂ) * I, S η)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (generalizedCompanionMPStieltjes_productMP_cubic hγ
        (by simpa using (show 0 < η from hη))).symm
  refine ⟨eq_of_nhds_neBot ((hcl_pair.map (by fun_prop : Continuous F).continuousAt
    tendsto_map).mono hF_t0), by_contra fun hlt ↦ ?_⟩; push Not at hlt
  obtain ⟨η, hη_neg, hη_pos⟩ := ((Filter.frequently_map.mp <| clusterPt_frequently_mem hs₀
    ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hlt)).and_eventually
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hpos := im_generalizedCompanionMPStieltjes_pos hγ.le
    (isCompactNonnegProbMeasure_mp hγ)
    (show 0 < ((y : ℂ) + (η : ℂ) * I).im by simpa using (show 0 < η from hη_pos))
  linarith [show (generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
      ((y : ℂ) + (η : ℂ) * I)).im < 0 from hη_neg]

private lemma tendsto_im_of_bdd_of_clusterPt {S : ℝ → ℂ} {R L : ℝ}
    (hS_bdd : ∀ᶠ η : ℝ in 𝓝[>] 0, ‖S η‖ ≤ R)
    (hcluster : ∀ s₀ : ℂ, ClusterPt s₀ (map S (𝓝[>] 0)) → s₀.im = L) :
    Tendsto (fun η : ℝ ↦ (S η).im) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨s₀, ⟨_, hs₀_far⟩, hs₀_cl⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right <|
    isClosed_le continuous_const (continuous_abs.comp
      (Complex.continuous_im.sub continuous_const))).exists_clusterPt_of_frequently <|
    Filter.frequently_map.mpr <| (hnot.and_eventually hS_bdd).mono fun η ⟨h1, h2⟩ ↦
      ⟨by simpa [Metric.mem_closedBall], not_lt.mp (by simpa [Real.dist_eq] using h1)⟩
  have hfar : ε ≤ |s₀.im - L| := hs₀_far; rw [hcluster s₀ hs₀_cl, sub_self, abs_zero] at hfar
  linarith

private lemma norm_companionStieltjes_le_of_Icc {γ a b x η : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hax : a ≤ x) (hxb : x ≤ b) (hη0 : 0 < η) (hη1 : η < 1) :
    ‖generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
      ((x : ℂ) + (η : ℂ) * I)‖ ≤ 1 + ((b + 1) * ‖(1 - (γ : ℂ))‖ + (b + 1) + 1) / a ^ 2 := by
  have hz_im : 0 < ((x : ℂ) + (η : ℂ) * I).im := by simpa using hη0
  have hx_pos : 0 < x := ha.trans_le hax; have hb_pos : 0 < b := hx_pos.trans_le hxb
  have ha_le : a ≤ ‖(x : ℂ) + (η : ℂ) * I‖ := hax.trans <| by
    simpa [abs_of_pos hx_pos] using Complex.abs_re_le_norm ((x : ℂ) + (η : ℂ) * I)
  have hz_le : ‖(x : ℂ) + (η : ℂ) * I‖ ≤ b + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos, abs_of_pos hη0]; linarith
  refine (norm_le_of_pmp_cubic (fun h ↦ by simp [h] at hz_im)
    (generalizedCompanionMPStieltjes_productMP_cubic hγ hz_im)).trans ?_
  rw [norm_mul]; have : 0 ≤ (b + 1) * ‖(1 - (γ : ℂ))‖ + (b + 1) + 1 := by positivity
  gcongr

/-- **Stieltjes–Perron boundary limit inside the bulk**: for `0 < γ` and
`y ∈ (max 0 (productMPSqLowerEdge γ 1), productMPSqUpperEdge γ 1)`, as `η ↓ 0`,
`Im s(y + i η) → π γ · productMPSqDensity γ 1 y`. -/
theorem tendsto_im_companionStieltjes_productMP_bulk {γ y : ℝ} (hγ : 0 < γ)
    (hy_mem : y ∈ Ioo (max 0 (productMPSqLowerEdge γ 1)) (productMPSqUpperEdge γ 1)) :
    Tendsto (fun η : ℝ ↦ (generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
        ((y : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (Real.pi * γ * productMPSqDensity γ 1 y)) := by
  have hy : 0 < y := (le_max_left _ _).trans_lt hy_mem.1
  have hlo : productMPSqLowerEdge γ 1 < y := (le_max_right _ _).trans_lt hy_mem.1
  refine tendsto_im_of_bdd_of_clusterPt (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun η ⟨hη0, hη1⟩ ↦ norm_companionStieltjes_le_of_Icc hγ hy le_rfl le_rfl hη0 hη1)
    fun s₀ hs₀ ↦ ?_
  obtain ⟨hcub0, hs₀_im_nn⟩ := clusterPt_companionStieltjes_spec hγ hs₀
  rcases hs₀_im_nn.eq_or_lt with hs₀_im_zero | hs₀_im_pos
  · exfalso
    have hcubR : y ^ 2 * s₀.re ^ 3 + y * (1 - γ) * s₀.re ^ 2 - y * s₀.re - 1 = 0 := by
      rw [show s₀ = (s₀.re : ℂ) from Complex.ext rfl (by simp [← hs₀_im_zero])] at hcub0
      exact_mod_cast hcub0
    have hs₀_re_pos := real_root_pos_of_discriminant_neg hγ hy hlo hy_mem.2 hcubR
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ |w.im| < w.re / 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) (Complex.continuous_re.div_const 2))
    obtain ⟨η, ⟨hs_re, hs_im_lt⟩, hη_pos⟩ := ((Filter.frequently_map.mp <|
      clusterPt_frequently_mem hs₀ (hopen.mem_nhds ⟨hs₀_re_pos, by
        rw [← hs₀_im_zero, abs_zero]; linarith⟩)).and_eventually
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hz_im : 0 < ((y : ℂ) + (η : ℂ) * I).im := by simpa using (show 0 < η from hη_pos)
    set s := generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
      ((y : ℂ) + (η : ℂ) * I)
    have hs_im_pos := im_generalizedCompanionMPStieltjes_pos hγ.le
      (isCompactNonnegProbMeasure_mp hγ) hz_im
    have hpos_neg : 0 < (-((y : ℂ) + (η : ℂ) * I) * s ^ 2).im :=
      im_neg_mul_sq_companionStieltjes_pos hγ hz_im
    rw [show (-((y : ℂ) + (η : ℂ) * I) * s ^ 2).im =
      -(η * (s.re ^ 2 - s.im ^ 2) + 2 * y * s.re * s.im) by
      simp only [neg_mul, neg_im, sq, mul_im, mul_re, add_re, add_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring] at hpos_neg
    rw [abs_of_pos hs_im_pos] at hs_im_lt
    nlinarith [show 0 < η from hη_pos, show 0 < s.re ^ 2 - s.im ^ 2 by nlinarith,
      show 0 < 2 * y * s.re * s.im by positivity]
  · exact im_eq_pi_gamma_sqDensity_of_cubic_root hγ hy hlo hy_mem.2 hs₀_im_pos hcub0

/-- **Stieltjes–Perron boundary limit outside the bulk**: for `0 < γ`, `y ≠ 0`, and
`y ∉ [max 0 (productMPSqLowerEdge γ 1), productMPSqUpperEdge γ 1]`, `Im s(y + i η) → 0`. -/
theorem tendsto_im_companionStieltjes_productMP_outside {γ y : ℝ} (hγ : 0 < γ) (hy0 : y ≠ 0)
    (hout : y ∉ Icc (max 0 (productMPSqLowerEdge γ 1)) (productMPSqUpperEdge γ 1)) :
    Tendsto (fun η : ℝ ↦ (generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
        ((y : ℂ) + (η : ℂ) * I)).im) (𝓝[>] 0) (𝓝 0) := by
  have hMP := isCompactNonnegProbMeasure_mp hγ
  rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · refine squeeze_zero' ?_ ?_ (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds).div_const (y ^ 2))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (im_generalizedCompanionMPStieltjes_pos hγ.le hMP
        (by simpa using (show 0 < η from hη))).le
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact im_generalizedCompanionMPStieltjes_le_of_re_neg hγ.le hMP hy_neg hη
  · have hout' : y < productMPSqLowerEdge γ 1 ∨ productMPSqUpperEdge γ 1 < y := by
      by_cases hlo : productMPSqLowerEdge γ 1 ≤ y
      · exact Or.inr (lt_of_not_ge fun hhi ↦ hout ⟨max_le hy_pos.le hlo, hhi⟩)
      · exact Or.inl (not_le.mp hlo)
    refine tendsto_im_of_bdd_of_clusterPt (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun η ⟨hη0, hη1⟩ ↦ norm_companionStieltjes_le_of_Icc hγ hy_pos le_rfl le_rfl hη0 hη1)
      fun s₀ hs₀ ↦ ?_
    obtain ⟨hcub0, _⟩ := clusterPt_companionStieltjes_spec hγ hs₀
    set p := pmpDepressedP γ y; set q := pmpDepressedQ γ y
    set u : ℂ := s₀ + (((1 - γ) / (3 * y) : ℝ) : ℂ)
    have hu_cub : u ^ 3 + (p : ℂ) * u + (q : ℂ) = 0 := by
      have hred := pmp_cubic_depressed_eq (γ := γ) hy_pos.ne' s₀
      rw [hcub0, zero_div] at hred; exact hred.symm
    by_contra hne
    have hu_im : u.im = s₀.im := by
      rw [show u = s₀ + (((1 - γ) / (3 * y) : ℝ) : ℂ) from rfl, add_im, ofReal_im, add_zero]
    have him_exp : u.im * (3 * u.re ^ 2 - u.im ^ 2 + p) = 0 := by
      have := congrArg Complex.im hu_cub
      simp only [pow_three, add_im, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, add_zero,
        zero_im] at this; linear_combination this
    have hre_exp : u.re ^ 3 - 3 * u.re * u.im ^ 2 + p * u.re + q = 0 := by
      have := congrArg Complex.re hu_cub
      simp only [pow_three, add_re, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
        zero_re] at this; linear_combination this
    have hu_im_sq : u.im ^ 2 = 3 * u.re ^ 2 + p := by
      have := (mul_eq_zero.mp him_exp).resolve_left (by rwa [hu_im]); linarith
    have hR_neg : Real.depressedCubicRadicand p q < 0 := by
      rw [pmpDepressed_radicand γ y hγ hy_pos]
      have hlt := productMPSqLowerEdge_lt_upperEdge hγ zero_lt_one
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      rcases hout' with h1 | h2
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hR_pos_contra : 0 < Real.depressedCubicRadicand p q := by
      rw [Real.depressedCubicRadicand_def, show q = 8 * u.re ^ 3 + 2 * p * u.re by
          linear_combination hre_exp + 3 * u.re * hu_im_sq,
        show (8 * u.re ^ 3 + 2 * p * u.re) ^ 2 / 4 + p ^ 3 / 27 =
          (3 * u.re ^ 2 + p) * (12 * u.re ^ 2 + p) ^ 2 / 27 by ring, ← hu_im_sq]
      have : 0 < u.im ^ 2 := sq_pos_of_ne_zero (by rwa [hu_im])
      have : 0 < (12 * u.re ^ 2 + p) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by nlinarith [sq_nonneg u.re]
      positivity
    linarith

private lemma im_resolventTransform_productMPSq_eq {γ x η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    (resolventTransform (productMPSqMeasure γ 1) ((x : ℂ) + (η : ℂ) * I)).im =
      γ⁻¹ * ((generalizedCompanionMPStieltjes γ (marchenkoPasturMeasure γ)
          ((x : ℂ) + (η : ℂ) * I)).im -
        (((γ : ℂ) - 1) / ((x : ℂ) + (η : ℂ) * I)).im) := by
  have hMP := isCompactNonnegProbMeasure_mp hγ
  have hz : 0 < ((x : ℂ) + (η : ℂ) * I).im := by simpa using hη
  have hcomp := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hγ hMP hz
  rw [resolventTransform_generalizedCompanionMPMeasure hγ.le hMP hz,
    show generalizedMarchenkoPasturMeasure γ (marchenkoPasturMeasure γ) =
      productMPSqMeasure γ 1 by
      rw [productMPSqMeasure_def, one_pow, generalizedMarchenkoPasturMeasure_dirac_one hγ]]
    at hcomp
  have him := congrArg Complex.im hcomp
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him
  field_simp [hγ.ne']; linarith

private lemma tendsto_im_resolventTransform_productMPSq {γ y : ℝ} (hγ : 0 < γ) (hy0 : y ≠ 0)
    (hne_lo : y ≠ productMPSqLowerEdge γ 1) (hne_hi : y ≠ productMPSqUpperEdge γ 1) :
    Tendsto (fun η : ℝ ↦ (resolventTransform (productMPSqMeasure γ 1) ((y : ℂ) + (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (Real.pi * productMPSqDensity γ 1 y)) := by
  have hrel : (fun η : ℝ ↦
      (resolventTransform (productMPSqMeasure γ 1) ((y : ℂ) + (η : ℂ) * I)).im) =ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ γ⁻¹ * ((generalizedCompanionMPStieltjes γ
        (marchenkoPasturMeasure γ) ((y : ℂ) + (η : ℂ) * I)).im -
        ((((γ : ℂ) - 1) / ((y : ℂ) + (η : ℂ) * I)).im)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη; exact im_resolventTransform_productMPSq_eq hγ hη
  have hterm2 : Tendsto (fun η : ℝ ↦ ((((γ : ℂ) - 1) / ((y : ℂ) + (η : ℂ) * I)).im))
      (𝓝[>] 0) (𝓝 0) := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp <|
      (tendsto_const_nhds (x := ((γ : ℂ) - 1))).div (tendsto_ofReal_add_I_nhdsGT y)
        (ofReal_ne_zero.mpr hy0)
    rwa [show (((γ : ℂ) - 1) / (y : ℂ)).im = 0 by
      rw [show ((γ : ℂ) - 1) / (y : ℂ) = (((γ - 1) / y : ℝ) : ℂ) by push_cast; rfl,
        ofReal_im]] at him
  by_cases hbulk : y ∈ Ioo (max 0 (productMPSqLowerEdge γ 1)) (productMPSqUpperEdge γ 1)
  · have hcomb := ((tendsto_im_companionStieltjes_productMP_bulk hγ hbulk).sub
      hterm2).const_mul γ⁻¹
    rw [sub_zero, show γ⁻¹ * (Real.pi * γ * productMPSqDensity γ 1 y) =
      Real.pi * productMPSqDensity γ 1 y by field_simp [hγ.ne']] at hcomb
    exact hcomb.congr' hrel.symm
  · have hout : y ∉ Icc (max 0 (productMPSqLowerEdge γ 1)) (productMPSqUpperEdge γ 1) := by
      rintro ⟨h1, h2⟩; refine hbulk ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 hne_hi⟩
      rcases le_total 0 (productMPSqLowerEdge γ 1) with hle | hle <;>
        [rw [max_eq_right hle]; rw [max_eq_left hle]] <;> [exact hne_lo.symm; exact hy0.symm]
    have hdens0 : productMPSqDensity γ 1 y = 0 := by
      by_cases hy_pos : 0 < y
      · rw [productMPSqDensity_def, ite_eq_left hy_pos, productMarchenkoPasturDensity_def,
          ite_eq_right ?_, zero_div]
        rintro ⟨-, -, -, hlo, hhi⟩; rw [Real.sq_sqrt hy_pos.le] at hlo hhi
        exact hout ⟨max_le hy_pos.le hlo, hhi⟩
      · exact productMPSqDensity_eq_zero_of_le_zero (not_lt.mp hy_pos)
    have hcomb := ((tendsto_im_companionStieltjes_productMP_outside hγ hy0 hout).sub
      hterm2).const_mul γ⁻¹
    rw [sub_zero, mul_zero] at hcomb; rw [hdens0, mul_zero]; exact hcomb.congr' hrel.symm

private lemma continuousOn_productMPSqDensity_Icc {γ a b : ℝ} (ha : 0 < a) :
    ContinuousOn (productMPSqDensity γ 1) (Icc a b) := by
  have h1 := (continuousOn_productMarchenkoPasturDensity_Ioi γ 1).comp
    Real.continuous_sqrt.continuousOn
    (fun x (hx : x ∈ Icc a b) ↦ Real.sqrt_pos.mpr (ha.trans_le hx.1))
  refine (h1.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun x hx ↦
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.trans_le hx.1)).ne').congr
    fun x hx ↦ by rw [productMPSqDensity_def, ite_eq_left (ha.trans_le hx.1)]; rfl

private lemma interval_inversion_productMPSq {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hab : a < b) :
    (productMPSqMeasure γ 1).real (Ioo a b) +
      ((productMPSqMeasure γ 1).real {a} + (productMPSqMeasure γ 1).real {b}) / 2 =
    ∫ x in a..b, productMPSqDensity γ 1 x := by
  have := (isCompactNonnegProbMeasure_productMPSqMeasure hγ 1).isProbabilityMeasure
  let R : ℝ := 1 + ((b + 1) * ‖(1 - (γ : ℂ))‖ + (b + 1) + 1) / a ^ 2
  have hDCT : Tendsto (fun η : ℝ ↦
      π⁻¹ * ∫ x in a..b, (resolventTransform (productMPSqMeasure γ 1) (x + η * I)).im)
      (𝓝[>] 0) (𝓝 (π⁻¹ * ∫ x in a..b, Real.pi * productMPSqDensity γ 1 x)) := by
    refine Tendsto.const_mul π⁻¹ ?_; simp_rw [intervalIntegral.integral_of_le hab.le]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ γ⁻¹ * (R + |γ - 1| / a)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine (Complex.continuous_im.comp
        (continuous_iff_continuousAt.mpr fun x ↦ ?_)).aestronglyMeasurable
      have hnot : (x : ℂ) + (η : ℂ) * I ∉ algebraMap ℝ ℂ '' (productMPSqMeasure γ 1).support := by
        rintro ⟨t, -, ht⟩
        have := congrArg Complex.im ht; simp at this; linarith [show 0 < η from hη]
      exact ContinuousAt.comp (hasDerivAt_resolventTransform _ hnot).continuousAt
        (Complex.continuous_ofReal.add continuous_const).continuousAt
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η ⟨hη0, hη1⟩
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x ⟨hax, hxb⟩ ↦ ?_)
      have ha_le : a ≤ ‖(x : ℂ) + (η : ℂ) * I‖ := hax.le.trans <| by
        simpa [abs_of_pos (ha.trans hax)] using Complex.abs_re_le_norm ((x : ℂ) + (η : ℂ) * I)
      rw [Real.norm_eq_abs, im_resolventTransform_productMPSq_eq hγ hη0, abs_mul,
        abs_of_pos (inv_pos.mpr hγ)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        ((Complex.abs_im_le_norm _).trans (norm_companionStieltjes_le_of_Icc hγ ha hax.le hxb hη0
          hη1)) ((Complex.abs_im_le_norm _).trans ?_))) (inv_nonneg.mpr hγ.le)
      rw [norm_div, show (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (abs_nonneg _) ha ha_le
    · have hae1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ productMPSqLowerEdge γ 1 :=
        compl_mem_ae_iff.mpr (measure_singleton _)
      have hae2 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ productMPSqUpperEdge γ 1 :=
        compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hae1.and hae2)]
        with x hx ⟨h1, h2⟩
      exact tendsto_im_resolventTransform_productMPSq hγ (ha.trans hx.1).ne' h1 h2
  have heq := tendsto_nhds_unique
    (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := productMPSqMeasure γ 1) hab)
    hDCT
  rwa [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne',
    one_mul] at heq

private lemma productMPSqMeasure_one_eq_explicit {γ : ℝ} (hγ : 0 < γ) :
    productMPSqMeasure γ 1 = productMPSqExplicitMeasure γ 1 := by
  have hμ := isCompactNonnegProbMeasure_productMPSqMeasure hγ 1; have := hμ.isProbabilityMeasure
  have hatom_pos : ∀ a : ℝ, 0 < a → (productMPSqMeasure γ 1).real {a} = 0 := fun a ha ↦ by
    have hf_int : IntegrableOn (productMPSqDensity γ 1) (uIcc a (a + 1)) volume := by
      rw [uIcc_of_le (by linarith)]
      exact (continuousOn_productMPSqDensity_Icc (b := a + 1) ha).integrableOn_Icc
    have ht := (intervalIntegral.continuousOn_primitive_interval hf_int a
      left_mem_uIcc).tendsto.mono_left
      (nhdsWithin_mono a (Ioo_subset_Icc_self.trans Icc_subset_uIcc))
    rw [intervalIntegral.integral_same] at ht
    have hle : (productMPSqMeasure γ 1).real {a} / 2 ≤ 0 := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (f := 𝓝[>] a))
      (ht.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT (by linarith : a < a + 1)))) <| by
        filter_upwards [self_mem_nhdsWithin] with b hb
        linarith [interval_inversion_productMPSq hγ ha hb,
          measureReal_nonneg (μ := productMPSqMeasure γ 1) (s := Ioo a b),
          measureReal_nonneg (μ := productMPSqMeasure γ 1) (s := {b})]
    linarith [measureReal_nonneg (μ := productMPSqMeasure γ 1) (s := {a})]
  have hIoc_pos : ∀ a b : ℝ, 0 < a → a < b →
      productMPSqMeasure γ 1 (Ioc a b) = productMPSqExplicitMeasure γ 1 (Ioc a b) :=
    fun a b ha hab ↦ by
      have h1 := interval_inversion_productMPSq hγ ha hab
      rw [hatom_pos a ha, hatom_pos b (ha.trans hab), add_zero, zero_div, add_zero,
        ← show (productMPSqMeasure γ 1).real (Ioc a b) = (productMPSqMeasure γ 1).real (Ioo a b) by
          rw [← Ioo_union_right hab, measureReal_union (by simp) (measurableSet_singleton b),
            hatom_pos b (ha.trans hab), add_zero], intervalIntegral.integral_of_le hab.le] at h1
      rw [productMPSqExplicitMeasure_of_pos hγ zero_lt_one]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioc,
        indicator_of_notMem (fun h : (0 : ℝ) ∈ Ioc a b ↦ by linarith [h.1]), mul_zero, zero_add,
        withDensity_apply _ measurableSet_Ioc]
      rw [← ofReal_integral_eq_lintegral_ofReal ((continuousOn_productMPSqDensity_Icc
          (b := b) ha).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun x ↦ productMPSqDensity_nonneg γ 1 x),
        ← h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hneg_l : productMPSqMeasure γ 1 (Iio 0) = 0 :=
    measure_mono_null (show Iio (0 : ℝ) ⊆ (productMPSqMeasure γ 1).supportᶜ from
      fun t ht hsupp ↦ not_le_of_gt ht (hμ.support_subset_Ici hsupp)) Measure.measure_compl_support
  have hneg_r : productMPSqExplicitMeasure γ 1 (Iio 0) = 0 := by
    rw [productMPSqExplicitMeasure_of_pos hγ zero_lt_one]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (by simp : (0 : ℝ) ∉ Iio 0),
      mul_zero, zero_add, withDensity_apply _ measurableSet_Iio]
    refine (lintegral_eq_zero_iff (measurable_productMPSqDensity γ 1).ennreal_ofReal).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    simp [productMPSqDensity_eq_zero_of_le_zero (le_of_lt ht)]
  have hIic0 : productMPSqMeasure γ 1 (Iic 0) = productMPSqExplicitMeasure γ 1 (Iic 0) := by
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton 0),
      measure_union (by simp) (measurableSet_singleton 0), hneg_l, hneg_r, zero_add, zero_add,
      productMPSqMeasure_singleton_zero hγ zero_lt_one,
      productMPSqExplicitMeasure_of_pos hγ zero_lt_one]; simp
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [measure_mono_null (fun t ht ↦ lt_of_le_of_lt ht hx) hneg_l,
      measure_mono_null (fun t ht ↦ lt_of_le_of_lt ht hx) hneg_r]
  · exact hIic0
  · rw [← Iic_union_Ioc_eq_Iic hx.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic0]
    congr 1; let s : ℕ → Set ℝ := fun n ↦ Ioc (x / ((n : ℝ) + 2)) x
    have hs_mono : Monotone s := fun m n hmn ↦ Ioc_subset_Ioc_left <|
      div_le_div_of_nonneg_left hx.le (by positivity) (by gcongr)
    have hs_union : ⋃ n : ℕ, s n = Ioc 0 x := by
      ext t; simp only [mem_iUnion, s, mem_Ioc]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨lt_trans (by positivity) h1, h2⟩, fun ⟨ht0, htx⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x / t)
      exact ⟨n, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ ht0).mp hn]), htx⟩
    rw [← hs_union, hs_mono.measure_iUnion, hs_mono.measure_iUnion]; congr 1; funext n
    exact hIoc_pos _ x (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))

/-- **Exact squared-domain product MP measure**: `productMPSqMeasure = productMPSqExplicitMeasure`.
-/
theorem productMPSqMeasure_eq_explicit {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMPSqMeasure γ σSq = productMPSqExplicitMeasure γ σSq := by
  rw [productMPSqMeasure_scale hγ hσ, productMPSqMeasure_one_eq_explicit hγ,
    productMPSqExplicitMeasure_scale hγ hσ]

/-- **Exact singular-value product MP measure**:
`productMarchenkoPasturMeasure = productMPExplicitMeasure`. -/
theorem productMarchenkoPasturMeasure_eq_explicit {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    productMarchenkoPasturMeasure γ σSq = productMPExplicitMeasure γ σSq := by
  rw [productMarchenkoPasturMeasure_def, productMPSqMeasure_eq_explicit hγ hσ,
    map_sqrt_productMPSqExplicitMeasure hγ hσ]

/-- Exact topological support of `productMPSqMeasure γ σSq` for `0 < γ` and `0 < σSq`. -/
theorem support_productMPSqMeasure {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    (productMPSqMeasure γ σSq).support =
      Icc (max 0 (productMPSqLowerEdge γ σSq)) (productMPSqUpperEdge γ σSq) := by
  rw [productMPSqMeasure_eq_explicit hγ hσ, productMPSqExplicitMeasure_of_pos hγ hσ]
  have hsupp_dens :
      (volume.withDensity fun y ↦ ENNReal.ofReal (productMPSqDensity γ σSq y)).support =
      Icc (max 0 (productMPSqLowerEdge γ σSq)) (productMPSqUpperEdge γ σSq) := by
    have hlt := max_lt (productMPSqUpperEdge_pos hγ hσ) (productMPSqLowerEdge_lt_upperEdge hγ hσ)
    rw [Measure.support_withDensity_eq_closure
        (U := Ioo (max 0 (productMPSqLowerEdge γ σSq)) (productMPSqUpperEdge γ σSq))
        (measurable_productMPSqDensity γ σSq).ennreal_ofReal isOpen_Ioo ?_, closure_Ioo hlt.ne]
    ext y; rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ioo,
      productMPSqDensity_def]; constructor
    · intro hpos; split_ifs at hpos with hy
      · obtain ⟨-, -, ha, hb⟩ := (productMarchenkoPasturDensity_pos_iff γ σSq _).mp
          ((div_pos_iff_of_pos_right (by positivity [Real.sqrt_pos.mpr hy])).mp hpos)
        exact ⟨by rw [← productMPLowerEdge_sq hγ.le σSq, ← Real.sq_sqrt hy.le]
                  exact pow_lt_pow_left₀ ha (productMPLowerEdge_nonneg γ hσ.le) two_ne_zero,
               by rw [← productMPUpperEdge_sq hγ.le σSq, ← Real.sq_sqrt hy.le]
                  exact pow_lt_pow_left₀ hb (Real.sqrt_nonneg y) two_ne_zero⟩
      · exact absurd hpos (lt_irrefl 0)
    · rintro ⟨hlo, hhi⟩; have hy : 0 < y := (le_max_left _ _).trans_lt hlo; rw [ite_eq_left hy]
      refine div_pos ((productMarchenkoPasturDensity_pos_iff γ σSq _).mpr ⟨hγ, hσ, ?_, ?_⟩)
        (by positivity [Real.sqrt_pos.mpr hy])
      · nlinarith [productMPLowerEdge_nonneg γ hσ.le, Real.sqrt_nonneg y,
          show productMPLowerEdge γ σSq ^ 2 < Real.sqrt y ^ 2 by
            rwa [productMPLowerEdge_sq hγ.le σSq, Real.sq_sqrt hy.le]]
      · nlinarith [productMPUpperEdge_pos hγ.le hσ, Real.sqrt_nonneg y,
          show Real.sqrt y ^ 2 < productMPUpperEdge γ σSq ^ 2 by
            rwa [productMPUpperEdge_sq hγ.le σSq, Real.sq_sqrt hy.le]]
  rcases le_or_gt γ 1 with hle | hgt
  · rw [show ENNReal.ofReal (max 0 (1 - γ⁻¹)) = 0 by
      rw [max_eq_left (sub_nonpos.mpr (one_le_inv₀ hγ |>.mpr hle)), ENNReal.ofReal_zero],
      zero_smul, zero_add, hsupp_dens]
  · have hpos : ENNReal.ofReal (max 0 (1 - γ⁻¹)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt))
        (le_max_right _ _))).ne'
    have hdir0 : (Measure.dirac (0 : ℝ)).support = {0} := by
      ext x; rw [Measure.mem_support_iff_forall, mem_singleton_iff]
      exact ⟨fun hx ↦ by_contra fun hne ↦ by
          have h0 := hx {0}ᶜ (isOpen_compl_singleton.mem_nhds hne); simp at h0,
        by rintro rfl U hU; rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one⟩
    rw [Measure.support_add, Measure.support_smul_measure _ _ hpos, hdir0, hsupp_dens,
      singleton_union]
    exact insert_eq_of_mem ⟨by
      rw [max_eq_left ((productMPSqLowerEdge_nonpos_iff hγ hσ).mpr hgt.le)],
      (productMPSqUpperEdge_pos hγ hσ).le⟩

/-- Exact topological support of `productMarchenkoPasturMeasure γ σSq` for `0 < γ` and `0 < σSq`.
-/
theorem support_productMarchenkoPasturMeasure {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    (productMarchenkoPasturMeasure γ σSq).support =
      Icc (productMPLowerEdge γ σSq) (productMPUpperEdge γ σSq) := by
  have hsq := isCompactNonnegProbMeasure_productMPSqMeasure hγ σSq
  rw [productMarchenkoPasturMeasure_def,
    support_map_continuous_compact hsq.isCompact_support Real.continuous_sqrt,
    support_productMPSqMeasure hγ hσ]
  have ha_eq : Real.sqrt (max 0 (productMPSqLowerEdge γ σSq)) = productMPLowerEdge γ σSq := by
    rw [← productMPLowerEdge_sq hγ.le σSq, Real.sqrt_sq (productMPLowerEdge_nonneg γ hσ.le)]
  have hb_eq : Real.sqrt (productMPSqUpperEdge γ σSq) = productMPUpperEdge γ σSq := by
    rw [← productMPUpperEdge_sq hγ.le σSq, Real.sqrt_sq (productMPUpperEdge_pos hγ.le hσ).le]
  ext t; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨y, ⟨hlo, hhi⟩, hyt⟩ ↦ hyt ▸ ⟨ha_eq ▸ Real.sqrt_le_sqrt hlo,
      hb_eq ▸ Real.sqrt_le_sqrt hhi⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  have ht0 := (productMPLowerEdge_nonneg γ hσ.le).trans ha
  exact ⟨t ^ 2, ⟨by rw [← productMPLowerEdge_sq hγ.le σSq]
                    exact pow_le_pow_left₀ (productMPLowerEdge_nonneg γ hσ.le) ha 2,
                 by rw [← productMPUpperEdge_sq hγ.le σSq]
                    exact pow_le_pow_left₀ ht0 hb 2⟩, Real.sqrt_sq ht0⟩

/-- Upper support edge of `productMPSqMeasure γ σSq` equals `productMPSqUpperEdge γ σSq`. -/
theorem upperSupportEdge_productMPSqMeasure {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    upperSupportEdge (productMPSqMeasure γ σSq) = productMPSqUpperEdge γ σSq := by
  rw [upperSupportEdge_def, support_productMPSqMeasure hγ hσ, csSup_Icc]
  exact (max_lt (productMPSqUpperEdge_pos hγ hσ) (productMPSqLowerEdge_lt_upperEdge hγ hσ)).le

/-- Upper support edge of `productMarchenkoPasturMeasure γ σSq` equals `productMPUpperEdge γ σSq`.
-/
theorem upperSupportEdge_productMarchenkoPasturMeasure {γ σSq : ℝ} (hγ : 0 < γ) (hσ : 0 < σSq) :
    upperSupportEdge (productMarchenkoPasturMeasure γ σSq) = productMPUpperEdge γ σSq := by
  rw [upperSupportEdge_def, support_productMarchenkoPasturMeasure hγ hσ, csSup_Icc]
  exact (productMPLowerEdge_lt_upperEdge hγ hσ).le

end StieltjesPerronAndSupport

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete evaluation at `(γ, σ²) = (1, 1)`: zero origin atom and support `[0, 27 / 4]`. -/
theorem productMPSqMeasure_one_one_atom_and_support :
    productMPSqMeasure 1 1 {0} = 0 ∧
      (productMPSqMeasure 1 1).support = Icc 0 (27 / 4) :=
  ⟨by rw [productMPSqMeasure_singleton_zero zero_lt_one zero_lt_one]; norm_num,
    by rw [support_productMPSqMeasure zero_lt_one zero_lt_one, productMPSqLowerEdge_one,
      productMPSqUpperEdge_one]; norm_num⟩

example : productMPSqMeasure 2 1 {0} = ENNReal.ofReal (1 / 2) := by
  rw [productMPSqMeasure_singleton_zero (by norm_num) zero_lt_one]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
