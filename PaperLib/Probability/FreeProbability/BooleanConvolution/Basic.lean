module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.Complex.Pick.Boundary
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Analytic Boolean Convolution and the Reciprocal Cauchy Transform

This module develops the analytic theory of Boolean convolution on Borel probability measures
on `ℝ` via the Cauchy transform `G_μ(z) = ∫ (z - x)⁻¹ dμ(x)` and its reciprocal
`F_μ(z) = 1 / G_μ(z)` (equivalently the self-energy `K_μ(z) = z - F_μ(z)`), building directly
on `Mathlib.MeasureTheory.resolventTransform`, `TauCeti.MeasureTheory.Measure.ResolventTransform`,
and `TauCeti.Analysis.Complex.Pick`.

## Main declarations

* `PaperLib.ProbabilityTheory.cauchyTransform`: the Cauchy transform
  `G_μ(z) = -resolventTransform μ z = ∫ x, (z - x)⁻¹ ∂μ`.
* `PaperLib.ProbabilityTheory.recipCauchyTransform`: the reciprocal Cauchy transform
  `F_μ(z) = (G_μ(z))⁻¹`.
* `PaperLib.ProbabilityTheory.selfEnergy`: the Boolean self-energy (Speicher–Woroudi $K$-transform)
  `K_μ(z) = z - F_μ(z)`.
* `PaperLib.ProbabilityTheory.im_cauchyTransform_neg`,
  `PaperLib.ProbabilityTheory.im_recipCauchyTransform_ge`,
  `PaperLib.ProbabilityTheory.im_selfEnergy_le_zero`: Pick-class and half-plane inequalities.
* `PaperLib.ProbabilityTheory.cauchyTransform_map_affine`,
  `PaperLib.ProbabilityTheory.recipCauchyTransform_map_affine`:
  exact covariance under real affine pushforwards `x ↦ a + b * x` (`b ≠ 0`).
* `PaperLib.ProbabilityTheory.existsUnique_isProbabilityMeasure_cauchyTransform_eq`:
  characterization of Cauchy transforms of Borel probability measures among holomorphic functions
  `G : ℂ → ℂ` with `Im G(z) ≤ 0` on `ℂ⁺` and `i y G(i y) → 1` as `y → +∞`.
* `PaperLib.ProbabilityTheory.existsUnique_isProbabilityMeasure_recipCauchyTransform_eq`:
  reciprocal characterization via Pick functions `F` on `ℂ⁺` with `Im F(z) ≥ Im z` and
  `F(i y) / (i y) → 1`.
* `PaperLib.ProbabilityTheory.booleanConv`: the Boolean convolution `μ ⊎ ν` of two probability
  measures, uniquely characterized by `F_{μ ⊎ ν}(z) = F_μ(z) + F_ν(z) - z` (equivalently
  `K_{μ ⊎ ν} = K_μ + K_ν`, with uniqueness helper
  `PaperLib.ProbabilityTheory.eq_booleanConv_of_recipCauchyTransform`).
* `PaperLib.ProbabilityTheory.booleanConvPow`: the `n`-fold Boolean convolution power `μ^{⊎ n}`
  (`n : ℕ`), characterized by `F_{μ^{⊎ n}}(z) = n F_μ(z) - (n - 1) z`.
* `PaperLib.ProbabilityTheory.booleanConv_comm`, `PaperLib.ProbabilityTheory.booleanConv_assoc`,
  `PaperLib.ProbabilityTheory.booleanConv_dirac_zero`,
  `PaperLib.ProbabilityTheory.booleanConvPow_zero`,
  `PaperLib.ProbabilityTheory.booleanConvPow_one`,
  `PaperLib.ProbabilityTheory.booleanConvPow_add`,
  `PaperLib.ProbabilityTheory.booleanConvPow_map_mul`: algebraic and dilation identities.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped Topology ComplexConjugate ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Cauchy transform, reciprocal Cauchy transform, and self-energy -/

/-- The Cauchy transform of a Borel measure `μ` on `ℝ`,
`G_μ(z) = ∫ x, (z - x)⁻¹ ∂μ = -resolventTransform μ z`. -/
def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  -resolventTransform μ z

/-- Definitional unfolding of `cauchyTransform`. -/
theorem cauchyTransform_def (μ : Measure ℝ) (z : ℂ) :
    cauchyTransform μ z = -resolventTransform μ z := by
  rw [cauchyTransform]

/-- Integral representation `G_μ(z) = ∫ x, (z - x)⁻¹ ∂μ`. -/
theorem cauchyTransform_eq_integral (μ : Measure ℝ) (z : ℂ) :
    cauchyTransform μ z = ∫ x, (z - (x : ℂ))⁻¹ ∂μ := by
  rw [cauchyTransform_def, resolventTransform_apply, ← integral_neg]
  congr 1
  ext x
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]

/-- The reciprocal Cauchy transform `F_μ(z) = (G_μ(z))⁻¹`. -/
def recipCauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (cauchyTransform μ z)⁻¹

/-- Definitional unfolding of `recipCauchyTransform`. -/
theorem recipCauchyTransform_def (μ : Measure ℝ) (z : ℂ) :
    recipCauchyTransform μ z = (cauchyTransform μ z)⁻¹ := by
  rw [recipCauchyTransform]

/-- The Boolean self-energy (Speicher–Woroudi $K$-transform) `K_μ(z) = z - F_μ(z)`. -/
def selfEnergy (μ : Measure ℝ) (z : ℂ) : ℂ :=
  z - recipCauchyTransform μ z

/-- Definitional unfolding of `selfEnergy`. -/
theorem selfEnergy_def (μ : Measure ℝ) (z : ℂ) :
    selfEnergy μ z = z - recipCauchyTransform μ z := by
  rw [selfEnergy]

/-- `F_μ(z) = z - K_μ(z)`. -/
theorem recipCauchyTransform_eq_sub_selfEnergy (μ : Measure ℝ) (z : ℂ) :
    recipCauchyTransform μ z = z - selfEnergy μ z := by
  rw [selfEnergy_def]; ring

/-! ### Basic analytic properties on the upper half-plane -/

section BasicProperties

variable {μ : Measure ℝ}

/-- Imaginary part of the Cauchy transform:
`Im G_μ(z) = -∫ x, z.im / ((x - z.re)^2 + z.im^2) ∂μ`. -/
theorem im_cauchyTransform [IsFiniteMeasure μ] (z : ℂ) :
    (cauchyTransform μ z).im = -∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [cauchyTransform_def, Complex.neg_im, im_resolventTransform]

/-- For a nonzero finite measure `μ` and `z ∈ ℂ⁺`, `Im G_μ(z) < 0`. -/
theorem im_cauchyTransform_neg [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (cauchyTransform μ z).im < 0 := by
  rw [cauchyTransform_def, Complex.neg_im]
  linarith [im_resolventTransform_pos hμ hz]

/-- For a nonzero finite measure `μ` and `z ∈ ℂ⁺`, `G_μ(z) ≠ 0`. -/
theorem cauchyTransform_ne_zero [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    cauchyTransform μ z ≠ 0 := by
  intro h
  have := im_cauchyTransform_neg hμ hz
  rw [h] at this
  simp at this

/-- For a finite measure `μ` and `z ∈ ℂ⁺`, `‖G_μ(z)‖ ≤ μ(ℝ) / Im z`. -/
theorem norm_cauchyTransform_le [IsFiniteMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    ‖cauchyTransform μ z‖ ≤ μ.real Set.univ / z.im := by
  rw [cauchyTransform_def, norm_neg, div_eq_inv_mul]
  simpa [abs_of_pos hz] using norm_resolventTransform_le (μ := μ) hz.ne'

/-- On `ℂ⁺`, `G_μ` is differentiable. -/
theorem differentiableOn_cauchyTransform [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (cauchyTransform μ) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hd := hasDerivAt_resolventTransform (μ := μ) z (by
    rintro ⟨x, _, hx⟩
    have := congrArg Complex.im hx
    simp only [Complex.coe_algebraMap, Complex.ofReal_im] at this
    linarith)
  exact (hd.neg.differentiableAt).differentiableWithinAt

/-- Cauchy–Schwarz bound for probability measures:
`Im z * ‖G_μ(z)‖ ^ 2 ≤ -Im G_μ(z)` for every probability measure `μ` and `z ∈ ℂ⁺`. -/
theorem im_mul_norm_cauchyTransform_sq_le [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    z.im * ‖cauchyTransform μ z‖ ^ 2 ≤ -(cauchyTransform μ z).im := by
  have hint_res : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ := by
    refine (integrable_resolvent_of_im_ne_zero (μ := μ) hz.ne').neg.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.neg_apply, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg,
      neg_sub]
  have hnorm_le : ‖cauchyTransform μ z‖ ≤ ∫ x, ‖(z - (x : ℂ))⁻¹‖ ∂μ := by
    rw [cauchyTransform_eq_integral]
    exact norm_integral_le_integral_norm _
  have hsq_integrable : Integrable (fun x : ℝ ↦ ‖(z - (x : ℂ))⁻¹‖ ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (z.im⁻¹ ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖(z - (x : ℂ))⁻¹‖ ≤ z.im⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ hz ?_
      have := abs_im_le_norm (z - (x : ℂ))
      simpa [abs_of_pos hz] using this
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : (∫ x, ‖(z - (x : ℂ))⁻¹‖ ∂μ) ^ 2 ≤ ∫ x, ‖(z - (x : ℂ))⁻¹‖ ^ 2 ∂μ := by
    set m := ∫ x, ‖(z - (x : ℂ))⁻¹‖ ∂μ
    have hnn : 0 ≤ ∫ x, (‖(z - (x : ℂ))⁻¹‖ - m) ^ 2 ∂μ :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∫ x, (‖(z - (x : ℂ))⁻¹‖ - m) ^ 2 ∂μ =
        (∫ x, ‖(z - (x : ℂ))⁻¹‖ ^ 2 ∂μ) - m ^ 2 := by
      have h1 : (fun x : ℝ ↦ (‖(z - (x : ℂ))⁻¹‖ - m) ^ 2) =
          fun x : ℝ ↦ ‖(z - (x : ℂ))⁻¹‖ ^ 2 - (2 * m) * ‖(z - (x : ℂ))⁻¹‖ + m ^ 2 := by
        ext x; ring
      have hsub_int :
          Integrable (fun x : ℝ ↦ ‖(z - (x : ℂ))⁻¹‖ ^ 2 - (2 * m) * ‖(z - (x : ℂ))⁻¹‖) μ :=
        hsq_integrable.sub (hint_res.norm.const_mul (2 * m))
      rw [h1, integral_add hsub_int (integrable_const _),
        integral_sub hsq_integrable (hint_res.norm.const_mul (2 * m)), integral_const_mul,
        integral_const]
      simp only [probReal_univ, one_smul, m]
      ring
    linarith
  have hnormsq_eq : ∫ x, ‖(z - (x : ℂ))⁻¹‖ ^ 2 ∂μ =
      ∫ x, ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂μ := by
    congr 1; ext x
    rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    congr 1
    ring
  have him_eq : -(cauchyTransform μ z).im = z.im * ∫ x, ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂μ := by
    rw [im_cauchyTransform, neg_neg, ← integral_const_mul]
    simp_rw [div_eq_mul_inv]
  rw [him_eq, ← hnormsq_eq]
  have hsq : ‖cauchyTransform μ z‖ ^ 2 ≤ (∫ x, ‖(z - (x : ℂ))⁻¹‖ ∂μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact mul_le_mul_of_nonneg_left (hsq.trans hcs) hz.le

/-- **Fundamental Pick inequality for the reciprocal Cauchy transform.**
For every probability measure `μ` and `z ∈ ℂ⁺`, `Im z ≤ Im F_μ(z)`. -/
theorem im_recipCauchyTransform_ge [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (recipCauchyTransform μ z).im := by
  have hμ : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hGne : cauchyTransform μ z ≠ 0 := cauchyTransform_ne_zero hμ hz
  have hnorm_pos : 0 < ‖cauchyTransform μ z‖ ^ 2 := pow_pos (norm_pos_iff.2 hGne) 2
  rw [recipCauchyTransform_def, Complex.inv_im, Complex.normSq_eq_norm_sq, le_div_iff₀ hnorm_pos]
  linarith [im_mul_norm_cauchyTransform_sq_le (μ := μ) hz]

/-- Equivalently, `Im K_μ(z) ≤ 0` on `ℂ⁺` for every probability measure `μ`. -/
theorem im_selfEnergy_le_zero [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    (selfEnergy μ z).im ≤ 0 := by
  rw [selfEnergy_def, Complex.sub_im]
  linarith [im_recipCauchyTransform_ge (μ := μ) hz]

/-- `F_μ` is differentiable on `ℂ⁺` for every nonzero finite measure `μ`. -/
theorem differentiableOn_recipCauchyTransform [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    DifferentiableOn ℂ (recipCauchyTransform μ) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  exact (differentiableOn_cauchyTransform z hz).inv (cauchyTransform_ne_zero hμ hz)

/-- `K_μ` is differentiable on `ℂ⁺` for every nonzero finite measure `μ`. -/
theorem differentiableOn_selfEnergy [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    DifferentiableOn ℂ (selfEnergy μ) UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_id.sub (differentiableOn_recipCauchyTransform hμ)

/-- Total-mass asymptotic along the imaginary axis: `(i y) G_μ(i y) → μ(ℝ)` as `y → +∞`. -/
theorem tendsto_mul_I_mul_cauchyTransform [IsFiniteMeasure μ] :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * cauchyTransform μ ((y : ℂ) * I))
      atTop (𝓝 ((μ.real Set.univ : ℝ) : ℂ)) := by
  have h := tendsto_mul_I_mul_resolventTransform (μ := μ)
  have hneg := h.neg
  simpa only [cauchyTransform_def, mul_neg, neg_neg] using hneg

/-- For a probability measure `μ`, `(i y) G_μ(i y) → 1` as `y → +∞`. -/
theorem tendsto_mul_I_mul_cauchyTransform_one [IsProbabilityMeasure μ] :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * cauchyTransform μ ((y : ℂ) * I))
      atTop (𝓝 (1 : ℂ)) := by
  simpa only [probReal_univ, Complex.ofReal_one] using tendsto_mul_I_mul_cauchyTransform (μ := μ)

/-- For a probability measure `μ`, `F_μ(i y) / (i y) → 1` as `y → +∞`. -/
theorem tendsto_recipCauchyTransform_div_mul_I [IsProbabilityMeasure μ] :
    Tendsto (fun y : ℝ ↦ recipCauchyTransform μ ((y : ℂ) * I) / ((y : ℂ) * I))
      atTop (𝓝 (1 : ℂ)) := by
  have hinv := (tendsto_mul_I_mul_cauchyTransform_one (μ := μ)).inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  rw [recipCauchyTransform_def, mul_inv, mul_comm, div_eq_mul_inv]

/-- For a probability measure `μ`, `K_μ(i y) / (i y) → 0` as `y → +∞`. -/
theorem tendsto_selfEnergy_div_mul_I [IsProbabilityMeasure μ] :
    Tendsto (fun y : ℝ ↦ selfEnergy μ ((y : ℂ) * I) / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (tendsto_recipCauchyTransform_div_mul_I (μ := μ))
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  rw [selfEnergy_def, sub_div, div_self hyI]

/-- Affine covariance of the Cauchy transform under `x ↦ a + b * x` (`b ≠ 0`). -/
theorem cauchyTransform_map_affine (μ : Measure ℝ) (a b : ℝ) (hb : b ≠ 0) (z : ℂ) :
    cauchyTransform (μ.map (fun x : ℝ ↦ a + b * x)) z =
      (b : ℂ)⁻¹ * cauchyTransform μ ((z - a) / b) := by
  rw [cauchyTransform_def, cauchyTransform_def, resolventTransform_map_affine a b hb z]
  ring

/-- Affine covariance of the reciprocal Cauchy transform under `x ↦ a + b * x` (`b ≠ 0`). -/
theorem recipCauchyTransform_map_affine (μ : Measure ℝ) (a b : ℝ) (hb : b ≠ 0) (z : ℂ) :
    recipCauchyTransform (μ.map (fun x : ℝ ↦ a + b * x)) z =
      (b : ℂ) * recipCauchyTransform μ ((z - a) / b) := by
  rw [recipCauchyTransform_def, recipCauchyTransform_def, cauchyTransform_map_affine μ a b hb z,
    mul_inv, inv_inv]

/-- Scaling covariance of `G_μ` under dilation `D_c μ = μ.map (c * ·)` (`c ≠ 0`). -/
theorem cauchyTransform_map_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    cauchyTransform (μ.map (fun x : ℝ ↦ c * x)) z =
      (c : ℂ)⁻¹ * cauchyTransform μ (z / c) := by
  simpa using cauchyTransform_map_affine μ 0 c hc z

/-- Scaling covariance of `F_μ` under dilation `D_c μ = μ.map (c * ·)` (`c ≠ 0`). -/
theorem recipCauchyTransform_map_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    recipCauchyTransform (μ.map (fun x : ℝ ↦ c * x)) z =
      (c : ℂ) * recipCauchyTransform μ (z / c) := by
  simpa using recipCauchyTransform_map_affine μ 0 c hc z

/-- Translation covariance of `F_μ` under shift `x ↦ x + a`. -/
theorem recipCauchyTransform_map_add_const (μ : Measure ℝ) (a : ℝ) (z : ℂ) :
    recipCauchyTransform (μ.map (fun x : ℝ ↦ x + a)) z =
      recipCauchyTransform μ (z - a) := by
  have hfun : (fun x : ℝ ↦ x + a) = (fun x : ℝ ↦ a + 1 * x) := by ext x; ring
  rw [hfun, recipCauchyTransform_map_affine μ a 1 one_ne_zero z]
  simp

/-- Cauchy transform of a Dirac point mass `δ_a`. -/
@[simp]
theorem cauchyTransform_dirac (a : ℝ) (z : ℂ) :
    cauchyTransform (Measure.dirac a) z = (z - (a : ℂ))⁻¹ := by
  rw [cauchyTransform_eq_integral, integral_dirac]

/-- Reciprocal Cauchy transform of a Dirac point mass `δ_a`. -/
@[simp]
theorem recipCauchyTransform_dirac (a : ℝ) (z : ℂ) :
    recipCauchyTransform (Measure.dirac a) z = z - (a : ℂ) := by
  rw [recipCauchyTransform_def, cauchyTransform_dirac, inv_inv]

/-- Self-energy of a Dirac point mass `δ_a` is the constant `a`. -/
@[simp]
theorem selfEnergy_dirac (a : ℝ) (z : ℂ) :
    selfEnergy (Measure.dirac a) z = (a : ℂ) := by
  rw [selfEnergy_def, recipCauchyTransform_dirac]; ring

/-- Uniqueness of a finite measure from its Cauchy transform on `ℂ⁺`. -/
theorem Measure.ext_of_cauchyTransform {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z = cauchyTransform ν z) :
    μ = ν := by
  refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have := h z hz
  rw [cauchyTransform_def, cauchyTransform_def] at this
  exact neg_inj.1 this

/-- Uniqueness of a probability measure from its reciprocal Cauchy transform on `ℂ⁺`. -/
theorem Measure.ext_of_recipCauchyTransform {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → recipCauchyTransform μ z = recipCauchyTransform ν z) :
    μ = ν := by
  refine Measure.ext_of_cauchyTransform fun z hz ↦ ?_
  have := h z hz
  rw [recipCauchyTransform_def, recipCauchyTransform_def] at this
  exact inv_inj.1 this

end BasicProperties

/-! ### Nevanlinna–Pick characterization of probability Cauchy transforms -/

private lemma norm_nevanlinnaKernel_mul_I_div_le (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ‖TauCeti.nevanlinnaKernel ((y : ℂ) * I) x / ((y : ℂ) * I)‖ ≤ 2 := by
  rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div]
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hnum : ‖(1 : ℂ) + (x : ℂ) * ((y : ℂ) * I)‖ ≤ 1 + |x| * y := by
    calc ‖(1 : ℂ) + (x : ℂ) * ((y : ℂ) * I)‖
        ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) * ((y : ℂ) * I)‖ := norm_add_le _ _
      _ = 1 + |x| * y := by
          simp [Complex.norm_real, abs_of_pos hypos]
  have hden1 : |x| ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := by
    simpa using abs_re_le_norm ((x : ℂ) - (y : ℂ) * I)
  have hden2 : y ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := by
    have := abs_im_le_norm ((x : ℂ) - (y : ℂ) * I)
    simpa [abs_of_pos hypos] using this
  have hden_norm : ‖((x : ℂ) - (y : ℂ) * I) * ((y : ℂ) * I)‖ =
      ‖(x : ℂ) - (y : ℂ) * I‖ * y := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hypos]
  rw [hden_norm]
  have hdpos : 0 < ‖(x : ℂ) - (y : ℂ) * I‖ := lt_of_lt_of_le hypos hden2
  rw [div_le_iff₀ (mul_pos hdpos hypos)]
  nlinarith

private lemma tendsto_inv_mul_I_atTop :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
  have hy : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have h := hy.mul_const I⁻¹
  rw [zero_mul] at h
  exact h.congr fun y ↦ by rw [mul_inv, mul_comm]

private lemma tendsto_nevanlinnaKernel_mul_I_div (x : ℝ) :
    Tendsto (fun y : ℝ ↦ TauCeti.nevanlinnaKernel ((y : ℂ) * I) x / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  have hnum : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹ + (x : ℂ)) atTop (𝓝 (x : ℂ)) := by
    simpa [zero_add] using tendsto_inv_mul_I_atTop.add tendsto_const_nhds
  have hden_inv : Tendsto (fun y : ℝ ↦ ((x : ℂ) - (y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [norm_inv]
    refine inv_anti₀ hy ?_
    have := abs_im_le_norm ((x : ℂ) - (y : ℂ) * I)
    simpa [abs_of_pos hy] using this
  have hprod : Tendsto (fun y : ℝ ↦ (((y : ℂ) * I)⁻¹ + (x : ℂ)) * ((x : ℂ) - (y : ℂ) * I)⁻¹)
      atTop (𝓝 (0 : ℂ)) := by
    simpa using hnum.mul hden_inv
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero hy0 I_ne_zero
  have hxz : (x : ℂ) - (y : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [TauCeti.nevanlinnaKernel_def]
  field_simp [hy0, I_ne_zero, hyI, hxz]

/-- Along the imaginary axis, `(∫ nevanlinnaKernel (i y) x dρ) / (i y) → 0` for any finite
measure `ρ` on `ℝ`. -/
private lemma tendsto_integral_nevanlinnaKernel_div_mul_I (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun y : ℝ ↦ (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ) / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  have hlim : Tendsto
      (fun y : ℝ ↦ ∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x / ((y : ℂ) * I) ∂ρ)
      atTop (𝓝 (∫ _x, (0 : ℂ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun y ↦
        ((TauCeti.measurable_nevanlinnaKernel _).div_const _).aestronglyMeasurable)
      ?_ (integrable_const 2) (ae_of_all _ tendsto_nevanlinnaKernel_mul_I_div)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact ae_of_all _ fun x ↦ norm_nevanlinnaKernel_mul_I_div_le x hy
  rw [integral_zero] at hlim
  exact hlim.congr fun y ↦ by rw [integral_div]

/-- **Characterization of Cauchy transforms of Borel probability measures.**
Let `G : ℂ → ℂ` be holomorphic on `ℂ⁺` with `Im G(z) ≤ 0` for `z ∈ ℂ⁺` and
`(i y) G(i y) → 1` as `y → +∞`. Then there exists a unique Borel probability measure `μ` on `ℝ`
such that `G(z) = G_μ(z)` for all `z ∈ ℂ⁺`. -/
theorem existsUnique_isProbabilityMeasure_cauchyTransform_eq {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (G z).im ≤ 0)
    (hlim : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * G ((y : ℂ) * I)) atTop (𝓝 (1 : ℂ))) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → cauchyTransform μ z = G z := by
  -- Step 1: `-G` is a Pick function, so apply TauCeti's Nevanlinna representation to `-G`.
  have hnegG : DifferentiableOn ℂ (fun z ↦ -G z) UpperHalfPlane.upperHalfPlaneSet := hG.neg
  have hneg_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (-G z).im := fun z hz ↦ by
    rw [Complex.neg_im]; linarith [him z hz]
  obtain ⟨ρ, β, hρ_fin, hβ0, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hnegG hneg_im
  have : IsFiniteMeasure ρ := hρ_fin
  set c : ℝ := (-G I).re
  -- Step 2: Show `β = 0` by dividing `-G(i y)` by `i y` and letting `y → +∞`.
  have hG_zero : Tendsto (fun y : ℝ ↦ G ((y : ℂ) * I)) atTop (𝓝 (0 : ℂ)) := by
    have hprod := tendsto_inv_mul_I_atTop.mul hlim
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hyI, one_mul]
  have hβ_zero : β = 0 := by
    have hlhs : Tendsto (fun y : ℝ ↦ (-G ((y : ℂ) * I)) / ((y : ℂ) * I)) atTop (𝓝 (0 : ℂ)) := by
      simpa [div_eq_mul_inv] using hG_zero.neg.mul tendsto_inv_mul_I_atTop
    have hrhs : Tendsto (fun y : ℝ ↦
        ((β : ℂ) * ((y : ℂ) * I) + ∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ + (c : ℂ)) /
          ((y : ℂ) * I)) atTop (𝓝 (β : ℂ)) := by
      have h1 : Tendsto (fun y : ℝ ↦ (β : ℂ) +
          (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ) / ((y : ℂ) * I) +
          (c : ℂ) * ((y : ℂ) * I)⁻¹) atTop (𝓝 ((β : ℂ) + 0 + (c : ℂ) * 0)) :=
        (tendsto_const_nhds.add (tendsto_integral_nevanlinnaKernel_div_mul_I ρ)).add
          (tendsto_const_nhds.mul tendsto_inv_mul_I_atTop)
      simp only [add_zero, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
      rw [add_div, add_div, mul_div_cancel_right₀ _ hyI, div_eq_mul_inv (c : ℂ)]
    have heq : (fun y : ℝ ↦ (-G ((y : ℂ) * I)) / ((y : ℂ) * I)) =ᶠ[atTop]
        fun y : ℝ ↦
          ((β : ℂ) * ((y : ℂ) * I) + ∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ + (c : ℂ)) /
            ((y : ℂ) * I) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hz : ((y : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hy
      rw [hrep _ hz]
    have h0β : (0 : ℂ) = (β : ℂ) := tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)
    exact_mod_cast h0β.symm
  -- Step 3: Show `∫ (1 + x^2) dρ = 1` via monotone convergence on `y * Im (-G(i y)) → 1`.
  have hlim_im : Tendsto (fun y : ℝ ↦ y * (-G ((y : ℂ) * I)).im) atTop (𝓝 (1 : ℝ)) := by
    have hre := (Complex.continuous_re.tendsto 1).comp hlim
    simp only [Complex.one_re, Function.comp_def] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    simp [Complex.mul_re, Complex.mul_im]
  have h_im_rep (y : ℝ) (hy : 0 < y) :
      y * (-G ((y : ℂ) * I)).im =
        ∫ x, (y ^ 2 / (x ^ 2 + y ^ 2)) * (1 + x ^ 2) ∂ρ := by
    have hz : ((y : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hy
    have h1 := hrep ((y : ℂ) * I) hz
    rw [hβ_zero, Complex.ofReal_zero, zero_mul, zero_add] at h1
    have hint := TauCeti.integrable_nevanlinnaKernel hz ρ
    have hswap : (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ).im =
        ∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) x).im ∂ρ := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    have him1 : (-G ((y : ℂ) * I)).im =
        ∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) x).im ∂ρ := by
      rw [h1]; simp [hswap]
    rw [him1, ← integral_const_mul]
    congr 1; ext x
    rw [TauCeti.nevanlinnaKernel_im, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.sub_re, Complex.mul_re, sub_zero, Complex.sub_im,
      zero_sub]
    ring
  let μ : Measure ℝ := ρ.withDensity (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))
  have hμ_univ : μ Set.univ = 1 := by
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) := by fun_prop
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      ENNReal.ofReal ((((n : ℝ) + 1) ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) * (1 + x ^ 2))
    have hf_meas (n : ℕ) : AEMeasurable (f n) ρ := by
      dsimp only [f]; fun_prop
    have hf_mono : ∀ᵐ x ∂ρ, Monotone (fun n ↦ f n x) := ae_of_all _ fun x m n hmn ↦ by
      dsimp only [f]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact pow_le_pow_left₀ hm.le this 2
      have hdiv : ((m : ℝ) + 1) ^ 2 / (x ^ 2 + ((m : ℝ) + 1) ^ 2) ≤
          ((n : ℝ) + 1) ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x]
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hf_tendsto : ∀ᵐ x ∂ρ, Tendsto (fun n ↦ f n x) atTop (𝓝 (ENNReal.ofReal (1 + x ^ 2))) :=
      ae_of_all _ fun x ↦ by
        dsimp only [f]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2))
            atTop (𝓝 (1 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (x ^ 2 / ((n : ℝ) + 1) ^ 2 + 1))
              atTop (𝓝 ((1 : ℝ) / (0 + 1))) := by
            refine tendsto_const_nhds.div ?_ (by norm_num)
            have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
              have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop := by
                have := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
                exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp this
              exact tendsto_inv_atTop_zero.comp hsq
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := x ^ 2)).mul hinv |>.add
              tendsto_const_nhds
          simp only [zero_add, div_one] at h1
          refine h1.congr fun n ↦ ?_
          have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hpos]
        simpa [one_mul] using hratio.mul_const (1 + x ^ 2)
    have hmon := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tendsto
    have hseq : Tendsto (fun n : ℕ ↦ ∫⁻ x, f n x ∂ρ) atTop (𝓝 (1 : ℝ≥0∞)) := by
      have hlim_nat : Tendsto
          (fun n : ℕ ↦ ((n : ℝ) + 1) * (-G ((((n : ℝ) + 1 : ℝ) : ℂ) * I)).im)
          atTop (𝓝 (1 : ℝ)) :=
        hlim_im.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hof : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (((n : ℝ) + 1) * (-G ((((n : ℝ) + 1 : ℝ) : ℂ) * I)).im))
          atTop (𝓝 (ENNReal.ofReal 1)) :=
        (ENNReal.continuous_ofReal.tendsto 1).comp hlim_nat
      rw [ENNReal.ofReal_one] at hof
      refine hof.congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [h_im_rep ((n : ℝ) + 1) hn]
      have hz : ((((n : ℝ) + 1 : ℝ) : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa using hn
      have hint_eq : Integrable (fun x : ℝ ↦
          (((n : ℝ) + 1) ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) * (1 + x ^ 2)) ρ := by
        have hint := ((TauCeti.integrable_nevanlinnaKernel hz ρ).im).const_mul ((n : ℝ) + 1)
        refine hint.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [RCLike.im_eq_complex_im, TauCeti.nevanlinnaKernel_im, Complex.normSq_apply]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, Complex.sub_re, Complex.mul_re, sub_zero,
          Complex.sub_im, zero_sub]
        ring
      rw [ofReal_integral_eq_lintegral_ofReal hint_eq (ae_of_all _ fun x ↦ by positivity)]
    exact tendsto_nhds_unique hmon hseq
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  -- Step 4: Now `1 + x^2` is integrable w.r.t. `ρ`, so we split `nevanlinnaKernel` and find `c`.
  have h1sq_int : Integrable (fun x : ℝ ↦ 1 + x ^ 2) ρ := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have hlt : ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂ρ = 1 := by
      rw [← hμ_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : ∫⁻ x, ‖1 + x ^ 2‖ₑ ∂ρ = ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂ρ := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [heq, hlt]
    exact ENNReal.one_lt_top
  have hx_int : Integrable (fun x : ℝ ↦ x) ρ := by
    refine h1sq_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  -- Algebraic identity: `nevanlinnaKernel z x = -x + (1 + x^2) / (x - z)`.
  have hkern (z : ℂ) (x : ℝ) (hz : 0 < z.im) :
      TauCeti.nevanlinnaKernel z x = -(x : ℂ) + ((1 + x ^ 2 : ℝ) : ℂ) / ((x : ℂ) - z) := by
    have hxz : (x : ℂ) - z ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    rw [TauCeti.nevanlinnaKernel_def]
    push_cast
    field_simp [hxz]
    ring
  have hint_ker_eq (z : ℂ) (hz : 0 < z.im) :
      ∫ x, ((1 + x ^ 2 : ℝ) : ℂ) / ((x : ℂ) - z) ∂ρ = -cauchyTransform μ z := by
    rw [cauchyTransform_eq_integral, ← integral_neg]
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) := by fun_prop
    have hwd := integral_withDensity_eq_integral_toReal_smul (μ := ρ) hmeas
      (ae_of_all ρ fun _ ↦ ENNReal.ofReal_lt_top) (fun x : ℝ ↦ -((z - (x : ℂ))⁻¹))
    rw [hwd]
    congr 1; ext x
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, div_eq_mul_inv, ← inv_neg,
      neg_sub]
  set d : ℂ := -((∫ x, x ∂ρ : ℝ) : ℂ) + (c : ℂ)
  have hrep_d (z : ℂ) (hz : 0 < z.im) : -G z = d - cauchyTransform μ z := by
    have hzmem : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
    rw [hrep z hzmem, hβ_zero, Complex.ofReal_zero, zero_mul, zero_add]
    have h1 : ∫ x, TauCeti.nevanlinnaKernel z x ∂ρ =
        ∫ x, (-(x : ℂ) + ((1 + x ^ 2 : ℝ) : ℂ) / ((x : ℂ) - z)) ∂ρ :=
      integral_congr_ae (ae_of_all _ fun x ↦ hkern z x hz)
    have hint1 : Integrable (fun x : ℝ ↦ -(x : ℂ)) ρ := (hx_int.ofReal (𝕜 := ℂ)).neg
    have hmeas2 : Measurable (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) / ((x : ℂ) - z)) :=
      (Complex.measurable_ofReal.comp (by fun_prop)).div
        (Complex.measurable_ofReal.sub measurable_const)
    have hint2 : Integrable (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) / ((x : ℂ) - z)) ρ := by
      refine (h1sq_int.const_mul z.im⁻¹).mono' hmeas2.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
      have hden : z.im ≤ ‖(x : ℂ) - z‖ := by
        have := abs_im_le_norm ((x : ℂ) - z)
        simpa [abs_of_pos hz] using this
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hz hden) (by positivity)
    rw [h1, integral_add hint1 hint2, integral_neg, integral_complex_ofReal, hint_ker_eq z hz]
    dsimp only [d]
    ring
  -- Step 5: Let `y → +∞` in `-G(i y) = d - G_μ(i y)` to get `d = 0`.
  have hGμ_zero : Tendsto (fun y : ℝ ↦ cauchyTransform μ ((y : ℂ) * I)) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hb := norm_cauchyTransform_le (μ := μ) hz
    simpa [probReal_univ, one_div] using hb
  have hd_zero : d = 0 := by
    have h1 : Tendsto (fun y : ℝ ↦ -G ((y : ℂ) * I) + cauchyTransform μ ((y : ℂ) * I))
        atTop (𝓝 (0 : ℂ)) := by
      simpa using hG_zero.neg.add hGμ_zero
    have h2 : (fun y : ℝ ↦ -G ((y : ℂ) * I) + cauchyTransform μ ((y : ℂ) * I)) =ᶠ[atTop]
        fun _ ↦ d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have := hrep_d ((y : ℂ) * I) (by simpa using hy)
      linear_combination this
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) h1
  refine ⟨μ, ⟨hμ_prob, fun z hz ↦ ?_⟩, fun ν ⟨hν_prob, hν_eq⟩ ↦ ?_⟩
  · have := hrep_d z hz
    rw [hd_zero, zero_sub] at this
    exact (neg_inj.1 this).symm
  · have : IsProbabilityMeasure ν := hν_prob
    refine Measure.ext_of_cauchyTransform fun z hz ↦ ?_
    rw [hν_eq z hz]
    have := hrep_d z hz
    rw [hd_zero, zero_sub] at this
    exact neg_inj.1 this

/-- **Reciprocal Cauchy transform characterization of Borel probability measures.**
Let `F : ℂ → ℂ` be holomorphic on `ℂ⁺` with `Im z ≤ Im F(z)` for all `z ∈ ℂ⁺` and
`F(i y) / (i y) → 1` as `y → +∞`. Then there exists a unique Borel probability measure `μ` on `ℝ`
such that `F(z) = F_μ(z)` for all `z ∈ ℂ⁺`. -/
theorem existsUnique_isProbabilityMeasure_recipCauchyTransform_eq {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, z.im ≤ (F z).im)
    (hlim : Tendsto (fun y : ℝ ↦ F ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (1 : ℂ))) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → recipCauchyTransform μ z = F z := by
  have hFne : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z ≠ 0 := by
    intro z hz h0
    have := him z hz
    rw [h0, Complex.zero_im] at this
    have hz' : 0 < z.im := hz
    linarith
  have hG_diff : DifferentiableOn ℂ (fun z ↦ (F z)⁻¹) UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz ↦ (hF z hz).inv (hFne z hz)
  have hG_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ((F z)⁻¹).im ≤ 0 := by
    intro z hz
    rw [Complex.inv_im, neg_div]
    have hz' : 0 < z.im := hz
    have hFpos : 0 < (F z).im := lt_of_lt_of_le hz' (him z hz)
    have hns : 0 < Complex.normSq (F z) := Complex.normSq_pos.2 (hFne z hz)
    linarith [div_pos hFpos hns]
  have hG_lim : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * (F ((y : ℂ) * I))⁻¹) atTop (𝓝 (1 : ℂ)) := by
    have hinv := hlim.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    rw [inv_div, div_eq_mul_inv]
  obtain ⟨μ, ⟨hμ_prob, hμ_eq⟩, hμ_uniq⟩ :=
    existsUnique_isProbabilityMeasure_cauchyTransform_eq hG_diff hG_im hG_lim
  refine ⟨μ, ⟨hμ_prob, fun z hz ↦ ?_⟩, fun ν ⟨hν_prob, hν_eq⟩ ↦ ?_⟩
  · rw [recipCauchyTransform_def, hμ_eq z hz, inv_inv]
  · refine hμ_uniq ν ⟨hν_prob, fun z hz ↦ ?_⟩
    have := hν_eq z hz
    rw [recipCauchyTransform_def] at this
    rw [← this, inv_inv]

/-! ### Boolean convolution and Boolean convolution powers -/

/-- Existence and uniqueness of the Boolean convolution `μ ⊎ ν` of two probability measures. -/
private lemma existsUnique_booleanConv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ z : ℂ, 0 < z.im →
        recipCauchyTransform ρ z = recipCauchyTransform μ z + recipCauchyTransform ν z - z := by
  have hμ0 : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  have hν0 : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  refine existsUnique_isProbabilityMeasure_recipCauchyTransform_eq ?_ ?_ ?_
  · exact ((differentiableOn_recipCauchyTransform hμ0).add
      (differentiableOn_recipCauchyTransform hν0)).sub differentiableOn_id
  · intro z hz
    have h1 := im_recipCauchyTransform_ge (μ := μ) hz
    have h2 := im_recipCauchyTransform_ge (μ := ν) hz
    simp only [Complex.sub_im, Complex.add_im]
    linarith
  · have h1 := tendsto_recipCauchyTransform_div_mul_I (μ := μ)
    have h2 := tendsto_recipCauchyTransform_div_mul_I (μ := ν)
    have hsum : Tendsto (fun y : ℝ ↦
        recipCauchyTransform μ ((y : ℂ) * I) / ((y : ℂ) * I) +
          recipCauchyTransform ν ((y : ℂ) * I) / ((y : ℂ) * I) - 1)
        atTop (𝓝 ((1 : ℂ) + 1 - 1)) := (h1.add h2).sub tendsto_const_nhds
    norm_num at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    rw [sub_div, add_div, div_self hyI]

/-- The **Boolean convolution** `μ ⊎ ν` of two Borel probability measures on `ℝ`, uniquely
determined by `F_{μ ⊎ ν}(z) = F_μ(z) + F_ν(z) - z` (equivalently `K_{μ ⊎ ν} = K_μ + K_ν`)
on `ℂ⁺`. For non-probability measures, returns `Measure.dirac 0`. -/
def booleanConv (μ ν : Measure ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν) (Classical.propDecidable _)
    (fun h ↦
      let _ := h.1
      let _ := h.2
      Classical.choose (existsUnique_booleanConv μ ν).exists)
    (fun _ ↦ Measure.dirac 0)

/-- `booleanConv μ ν` is a probability measure whenever `μ` and `ν` are probability measures. -/
instance isProbabilityMeasure_booleanConv (μ ν : Measure ℝ)
    [hμ : IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν] :
    IsProbabilityMeasure (booleanConv μ ν) := by
  unfold booleanConv
  rw [dite_eq_left ⟨hμ, hν⟩]
  exact (Classical.choose_spec (existsUnique_booleanConv μ ν).exists).1

/-- Fundamental analytic characterization of Boolean convolution:
`F_{μ ⊎ ν}(z) = F_μ(z) + F_ν(z) - z` for all `z ∈ ℂ⁺`. -/
theorem recipCauchyTransform_booleanConv (μ ν : Measure ℝ)
    [hμ : IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (booleanConv μ ν) z =
      recipCauchyTransform μ z + recipCauchyTransform ν z - z := by
  unfold booleanConv
  rw [dite_eq_left ⟨hμ, hν⟩]
  exact (Classical.choose_spec (existsUnique_booleanConv μ ν).exists).2 z hz

/-- Uniqueness characterization of Boolean convolution: any Borel probability measure `ρ` whose
reciprocal Cauchy transform agrees with `F_μ + F_ν - id` on `ℂ⁺` equals `booleanConv μ ν`. -/
theorem eq_booleanConv_of_recipCauchyTransform {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ z : ℂ, 0 < z.im →
      recipCauchyTransform ρ z = recipCauchyTransform μ z + recipCauchyTransform ν z - z) :
    ρ = booleanConv μ ν :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [h z hz, recipCauchyTransform_booleanConv μ ν hz]

/-- Additivity of the Boolean self-energy: `K_{μ ⊎ ν}(z) = K_μ(z) + K_ν(z)` for `z ∈ ℂ⁺`. -/
theorem selfEnergy_booleanConv (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (booleanConv μ ν) z = selfEnergy μ z + selfEnergy ν z := by
  rw [selfEnergy_def, selfEnergy_def, selfEnergy_def, recipCauchyTransform_booleanConv μ ν hz]
  ring

/-- Commutativity of Boolean convolution. -/
theorem booleanConv_comm (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    booleanConv μ ν = booleanConv ν μ := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_booleanConv μ ν hz, recipCauchyTransform_booleanConv ν μ hz]
  ring

/-- Associativity of Boolean convolution. -/
theorem booleanConv_assoc (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    booleanConv (booleanConv μ ν) ρ = booleanConv μ (booleanConv ν ρ) := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_booleanConv _ ρ hz, recipCauchyTransform_booleanConv μ ν hz,
    recipCauchyTransform_booleanConv μ _ hz, recipCauchyTransform_booleanConv ν ρ hz]
  ring

/-- `Measure.dirac 0` is the identity element for Boolean convolution. -/
@[simp]
theorem booleanConv_dirac_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    booleanConv μ (Measure.dirac 0) = μ := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_booleanConv μ (Measure.dirac 0) hz, recipCauchyTransform_dirac]
  simp

/-- `Measure.dirac 0` is a left identity for Boolean convolution. -/
@[simp]
theorem dirac_zero_booleanConv (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    booleanConv (Measure.dirac 0) μ = μ := by
  rw [booleanConv_comm, booleanConv_dirac_zero]

/-- The `n`-fold Boolean convolution power `μ^{⊎ n}` for `n : ℕ`. -/
def booleanConvPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => booleanConv (booleanConvPow μ n) μ

/-- `booleanConvPow μ 0 = Measure.dirac 0`. -/
@[simp]
theorem booleanConvPow_zero (μ : Measure ℝ) : booleanConvPow μ 0 = Measure.dirac 0 := by
  rw [booleanConvPow]

/-- `booleanConvPow μ (n + 1) = booleanConv (booleanConvPow μ n) μ`. -/
theorem booleanConvPow_succ (μ : Measure ℝ) (n : ℕ) :
    booleanConvPow μ (n + 1) = booleanConv (booleanConvPow μ n) μ := by
  rw [booleanConvPow]

/-- `booleanConvPow μ n` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_booleanConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (booleanConvPow μ n) := by
  induction n with
  | zero => rw [booleanConvPow_zero]; infer_instance
  | succ n _ => rw [booleanConvPow_succ]; infer_instance

/-- `booleanConvPow μ 1 = μ`. -/
@[simp]
theorem booleanConvPow_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    booleanConvPow μ 1 = μ := by
  rw [booleanConvPow_succ, booleanConvPow_zero, dirac_zero_booleanConv]

/-- Reciprocal Cauchy transform of `μ^{⊎ n}`:
`F_{μ^{⊎ n}}(z) = n * F_μ(z) - (n - 1) * z` for all `z ∈ ℂ⁺` (written with `((n : ℂ) - 1)` so it
holds for `n = 0` as well). -/
theorem recipCauchyTransform_booleanConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (booleanConvPow μ n) z =
      (n : ℂ) * recipCauchyTransform μ z - ((n : ℂ) - 1) * z := by
  induction n with
  | zero =>
      rw [booleanConvPow_zero, recipCauchyTransform_dirac]
      simp
  | succ n ih =>
      rw [booleanConvPow_succ, recipCauchyTransform_booleanConv _ μ hz, ih]
      push_cast
      ring

/-- Self-energy of `μ^{⊎ n}`: `K_{μ^{⊎ n}}(z) = n * K_μ(z)` for all `z ∈ ℂ⁺`. -/
theorem selfEnergy_booleanConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (booleanConvPow μ n) z = (n : ℂ) * selfEnergy μ z := by
  rw [selfEnergy_def, selfEnergy_def, recipCauchyTransform_booleanConvPow μ n hz]
  ring

/-- Semigroup property `μ^{⊎ (m + n)} = μ^{⊎ m} ⊎ μ^{⊎ n}`. -/
theorem booleanConvPow_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    booleanConvPow μ (m + n) = booleanConv (booleanConvPow μ m) (booleanConvPow μ n) := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_booleanConvPow μ (m + n) hz,
    recipCauchyTransform_booleanConv _ _ hz,
    recipCauchyTransform_booleanConvPow μ m hz,
    recipCauchyTransform_booleanConvPow μ n hz]
  push_cast
  ring

/-- Dilation equivariance of Boolean convolution: `D_c(μ ⊎ ν) = D_c(μ) ⊎ D_c(ν)` for `c ≠ 0`. -/
theorem booleanConv_map_mul (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : c ≠ 0) :
    (booleanConv μ ν).map (fun x : ℝ ↦ c * x) =
      booleanConv (μ.map (fun x : ℝ ↦ c * x)) (ν.map (fun x : ℝ ↦ c * x)) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have h1 : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have h2 : IsProbabilityMeasure (ν.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have h3 : IsProbabilityMeasure ((booleanConv μ ν).map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hconj (ρ : Measure ℝ) (w : ℂ) :
        recipCauchyTransform ρ (conj w) = conj (recipCauchyTransform ρ w) := by
      rw [recipCauchyTransform_def, recipCauchyTransform_def, cauchyTransform_def,
        cauchyTransform_def, Measure.resolventTransform_conj, map_inv₀, map_neg]
    have hzc : 0 < (conj (z / c)).im := by
      have him : (z / (c : ℂ)).im = z.im / c := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
        ring
      simp only [Complex.conj_im, him]
      have : z.im / c < 0 := div_neg_of_pos_of_neg hz hneg
      linarith
    have hconj_eq := recipCauchyTransform_booleanConv μ ν hzc
    rw [hconj, hconj, hconj] at hconj_eq
    have hraw : recipCauchyTransform (booleanConv μ ν) (z / c) =
        recipCauchyTransform μ (z / c) + recipCauchyTransform ν (z / c) - z / c := by
      apply (starRingEnd ℂ).injective
      simpa only [map_sub, map_add] using hconj_eq
    rw [recipCauchyTransform_map_mul _ hc, recipCauchyTransform_booleanConv _ _ hz,
      recipCauchyTransform_map_mul _ hc, recipCauchyTransform_map_mul _ hc, hraw]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    field_simp [hc']
  · have hzc : 0 < (z / (c : ℂ)).im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.2 hpos) hz
    rw [recipCauchyTransform_map_mul _ hc, recipCauchyTransform_booleanConv _ _ hz,
      recipCauchyTransform_map_mul _ hc, recipCauchyTransform_map_mul _ hc,
      recipCauchyTransform_booleanConv μ ν hzc]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    field_simp [hc']

/-- Dilation equivariance of Boolean convolution powers. -/
theorem booleanConvPow_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {c : ℝ} (hc : c ≠ 0) :
    (booleanConvPow μ n).map (fun x : ℝ ↦ c * x) =
      booleanConvPow (μ.map (fun x : ℝ ↦ c * x)) n := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  induction n with
  | zero =>
      rw [booleanConvPow_zero, booleanConvPow_zero, Measure.map_dirac' hm]
      simp
  | succ n ih =>
      rw [booleanConvPow_succ, booleanConvPow_succ, booleanConv_map_mul _ _ hc, ih]

/-- Concrete witness: Boolean convolution of `δ_a` and `δ_b` is `δ_{a + b}`. -/
@[simp]
theorem booleanConv_dirac (a b : ℝ) :
    booleanConv (Measure.dirac a) (Measure.dirac b) = Measure.dirac (a + b) := by
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  rw [recipCauchyTransform_booleanConv _ _ hz, recipCauchyTransform_dirac,
    recipCauchyTransform_dirac, recipCauchyTransform_dirac]
  push_cast
  ring

end PaperLib.ProbabilityTheory

end
