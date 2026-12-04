module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Truncated Stolz Cones, the Voiculescu Transform, and the $R$-Transform

This module develops truncated Stolz cones at infinity in the complex upper half-plane,
non-tangential cone asymptotics and univalence of the reciprocal Cauchy transform `F_ν`,
Voiculescu's analytic right inverse `F_ν⁻¹`, the Voiculescu transform `φ_ν(z) = F_ν⁻¹(z) - z`,
and the free $R$-transform `R_ν(z) = φ_ν(1 / z)` for Borel probability measures on `ℝ`.

## Main declarations

* `ProbabilityTheory.uhpTruncCone`: truncated Stolz cones
  `Γ_{α, β} = {z : ℂ | β < Im z ∧ |Re z| < α * Im z}`, with openness, convexity, monotonicity,
  reflection symmetry (`ProbabilityTheory.neg_conj_mem_uhpTruncCone_iff`), nonemptiness
  (`ProbabilityTheory.uhpTruncCone_nonempty`), and emptiness guard
  (`ProbabilityTheory.uhpTruncCone_eq_empty_of_nonpos`).
* `ProbabilityTheory.tendsto_mul_cauchyTransform_uhpTruncCone`,
  `ProbabilityTheory.tendsto_recipCauchyTransform_div_uhpTruncCone`,
  `ProbabilityTheory.tendsto_selfEnergy_div_uhpTruncCone`,
  `ProbabilityTheory.tendsto_deriv_selfEnergy_uhpTruncCone`,
  `ProbabilityTheory.injOn_recipCauchyTransform_uhpTruncCone`: cone asymptotics of `G_ν`, `F_ν`,
  `K_ν`, and `K_ν'`, and univalence of `F_ν` on sufficiently high truncated Stolz cones.
* `ProbabilityTheory.recipCauchyInv`, `ProbabilityTheory.voiculescuTransform`,
  `ProbabilityTheory.rTransform`: canonical right inverse `F_ν⁻¹`, Voiculescu transform
  `φ_ν(z) = F_ν⁻¹(z) - z`, and free $R$-transform `R_ν(z) = φ_ν(1 / z)`.
* `ProbabilityTheory.existsUnique_recipCauchyTransform_eq_uhpTruncCone`,
  `ProbabilityTheory.recipCauchyTransform_recipCauchyInv`,
  `ProbabilityTheory.recipCauchyInv_recipCauchyTransform`,
  `ProbabilityTheory.differentiableOn_recipCauchyInv`,
  `ProbabilityTheory.differentiableOn_voiculescuTransform`: existence, uniqueness, right- and
  left-inverse identities, and holomorphicity on truncated Stolz cones.
* `ProbabilityTheory.im_voiculescuTransform_nonpos`,
  `ProbabilityTheory.tendsto_recipCauchyInv_div_uhpTruncCone`,
  `ProbabilityTheory.voiculescuTransform_div_tendsto_zero`: half-plane inequality
  `Im φ_ν(z) ≤ 0` and cone asymptotics `F_ν⁻¹(z) / z → 1` and `φ_ν(z) / z → 0`.
* `ProbabilityTheory.voiculescuTransform_eq_of_recipCauchyTransform_comp_eq`,
  `ProbabilityTheory.Measure.ext_of_voiculescuTransform_imag`: characterization of `φ_ν` via
  holomorphic right inverses and uniqueness of probability measures from `φ_ν` along the positive
  imaginary axis.
* `ProbabilityTheory.exists_cone_recipCauchyInv_of_isTightMeasureSet`,
  `ProbabilityTheory.tendsto_voiculescuTransform_of_tendsto`: uniform cone control across tight
  families of probability measures and continuity of `φ_ν` under weak convergence.
* `ProbabilityTheory.cauchyTransform_conj`, `ProbabilityTheory.recipCauchyTransform_conj`,
  `ProbabilityTheory.recipCauchyInv_dirac`, `ProbabilityTheory.voiculescuTransform_dirac`,
  `ProbabilityTheory.voiculescuTransform_map_add_const`,
  `ProbabilityTheory.voiculescuTransform_map_mul_pos`,
  `ProbabilityTheory.voiculescuTransform_map_mul_neg`: Schwarz reflection, Dirac evaluation,
  translation covariance, and positive/negative dilation covariance.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Metric Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Truncated Stolz cones -/

/-- The truncated Stolz cone `Γ_{α, β} = {z : ℂ | β < Im z ∧ |Re z| < α * Im z}`. -/
def uhpTruncCone (α β : ℝ) : Set ℂ :=
  {z : ℂ | β < z.im ∧ |z.re| < α * z.im}

/-- Definitional unfolding of `uhpTruncCone`. -/
theorem uhpTruncCone_def (α β : ℝ) :
    uhpTruncCone α β = {z : ℂ | β < z.im ∧ |z.re| < α * z.im} := by
  rw [uhpTruncCone]

/-- Membership characterization for `uhpTruncCone`. -/
@[simp, grind =]
theorem mem_uhpTruncCone_iff {α β : ℝ} {z : ℂ} :
    z ∈ uhpTruncCone α β ↔ β < z.im ∧ |z.re| < α * z.im :=
  Iff.rfl

/-- Reflection across the imaginary axis `z ↦ -conj z` preserves `uhpTruncCone α β`. -/
theorem neg_conj_mem_uhpTruncCone_iff {α β : ℝ} {z : ℂ} :
    -conj z ∈ uhpTruncCone α β ↔ z ∈ uhpTruncCone α β := by
  simp [mem_uhpTruncCone_iff]

/-- Every truncated Stolz cone with `0 ≤ β` lies inside the open upper half-plane. -/
theorem uhpTruncCone_subset_upperHalfPlaneSet {α β : ℝ} (hβ : 0 ≤ β) :
    uhpTruncCone α β ⊆ UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ lt_of_le_of_lt hβ hz.1

/-- Every truncated Stolz cone is open in `ℂ`. -/
theorem isOpen_uhpTruncCone (α β : ℝ) : IsOpen (uhpTruncCone α β) := by
  rw [uhpTruncCone_def]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_re.abs (continuous_const.mul Complex.continuous_im))

/-- Every truncated Stolz cone is convex over `ℝ`. -/
theorem convex_uhpTruncCone (α β : ℝ) : Convex ℝ (uhpTruncCone α β) := by
  intro z hz w hw a b ha hb hab
  simp only [mem_uhpTruncCone_iff, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hz hw ⊢
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hw.1]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; simp [hab, hz.1]
      · have : a * β + b * β = β := by linear_combination β * hab
        nlinarith [mul_lt_mul_of_pos_left hz.1 ha', mul_lt_mul_of_pos_left hw.1 hb']
  · calc |a * z.re + b * w.re|
        ≤ |a * z.re| + |b * w.re| := abs_add_le _ _
      _ = a * |z.re| + b * |w.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < α * (a * z.im + b * w.im) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; simpa [hab, mul_add] using hw.2
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp only [add_zero] at hab; simpa [hab, mul_add] using hz.2
            · nlinarith [hz.2, hw.2]

/-- Monotonicity of `uhpTruncCone` in the aperture `α` and height `β` (when `0 ≤ β₁`). -/
theorem uhpTruncCone_mono {α₁ α₂ β₁ β₂ : ℝ} (hα : α₁ ≤ α₂) (hβ : β₂ ≤ β₁)
    (hβ₁ : 0 ≤ β₁) : uhpTruncCone α₁ β₁ ⊆ uhpTruncCone α₂ β₂ := fun _ hz ↦
  ⟨lt_of_le_of_lt hβ hz.1,
    lt_of_lt_of_le hz.2 (mul_le_mul_of_nonneg_right hα (hβ₁.trans hz.1.le))⟩

/-- Pure imaginary points `(y : ℂ) * I` with `β < y` and `0 < y` belong to
`uhpTruncCone α β`. -/
theorem mul_I_mem_uhpTruncCone {α β y : ℝ} (hα : 0 < α) (hy0 : 0 < y) (hy : β < y) :
    (y : ℂ) * I ∈ uhpTruncCone α β := by
  simp only [mem_uhpTruncCone_iff, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.mul_re, sub_zero, abs_zero]
  exact ⟨hy, mul_pos hα hy0⟩

/-- Every truncated Stolz cone `uhpTruncCone α β` with positive aperture `0 < α` is nonempty. -/
theorem uhpTruncCone_nonempty {α β : ℝ} (hα : 0 < α) :
    (uhpTruncCone α β).Nonempty :=
  ⟨((max β 0 + 1 : ℝ) : ℂ) * I,
    mul_I_mem_uhpTruncCone hα (by positivity) (by linarith [le_max_left β 0])⟩

/-- When `α ≤ 0` and `0 ≤ β`, the truncated Stolz cone `uhpTruncCone α β` is empty. -/
theorem uhpTruncCone_eq_empty_of_nonpos {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    uhpTruncCone α β = ∅ := by
  ext z
  simp only [mem_uhpTruncCone_iff, mem_empty_iff_false, iff_false, not_and]
  intro hz
  have him : 0 < z.im := lt_of_le_of_lt hβ hz
  exact not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hα him.le).trans (abs_nonneg z.re))

/-- On `uhpTruncCone α β` with `0 ≤ β`, `‖z‖ < (α + 1) * z.im`. -/
theorem norm_lt_of_mem_uhpTruncCone {α β : ℝ} (hβ : 0 ≤ β) {z : ℂ}
    (hz : z ∈ uhpTruncCone α β) : ‖z‖ < (α + 1) * z.im := by
  have him : 0 < z.im := lt_of_le_of_lt hβ hz.1
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ = |z.re| + z.im := by rw [abs_of_pos him]
    _ < (α + 1) * z.im := by linarith [hz.2]

private lemma closedBall_half_im_subset_uhpTruncCone {α β : ℝ} (hα : 0 < α)
    {z : ℂ} (hz : z ∈ uhpTruncCone α β) :
    Metric.closedBall z (z.im / 2) ⊆ uhpTruncCone (2 * α + 1) (β / 2) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have him := (abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans hw)).1
  have hre := (Complex.abs_re_le_norm (w - z)).trans hw
  rw [Complex.sub_im] at him; rw [Complex.sub_re] at hre
  have hwre : |w.re| ≤ |z.re| + z.im / 2 := by
    calc |w.re| = |z.re + (w.re - z.re)| := by ring_nf
      _ ≤ |z.re| + |w.re - z.re| := abs_add_le _ _
      _ ≤ |z.re| + z.im / 2 := by linarith
  refine ⟨by linarith [hz.1], ?_⟩
  nlinarith [hz.2]

/-! ### Truncated Stolz cone asymptotics -/

private lemma norm_mul_cauchyTransform_sub_one_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ∈ uhpTruncCone α 0) {R : ℝ} (hR : 0 ≤ R) :
    ‖z * cauchyTransform ν z - 1‖ ≤ R / z.im + (α + 2) * ν.real {x | R < |x|} := by
  have him : 0 < z.im := hz.1
  have hnorm_z : ‖z‖ < (α + 1) * z.im := norm_lt_of_mem_uhpTruncCone le_rfl hz
  have hzx_ne (x : ℝ) : z - (x : ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h0
    linarith
  have hint_res : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) ν :=
    (integrable_resolvent_of_im_ne_zero (μ := ν) him.ne').neg.congr (ae_of_all _ fun x ↦ by
      simp [resolvent, ← inv_neg, neg_sub])
  have heq : z * cauchyTransform ν z - 1 = ∫ x, (x : ℂ) / (z - (x : ℂ)) ∂ν := by
    rw [cauchyTransform_eq_integral, ← integral_const_mul,
      show (1 : ℂ) = ∫ _x : ℝ, (1 : ℂ) ∂ν by simp,
      ← integral_sub (hint_res.const_mul z) (integrable_const (1 : ℂ))]
    congr 1; ext x; field_simp [hzx_ne x]; ring
  rw [heq]
  have hm : MeasurableSet {y : ℝ | R < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hint_rhs : Integrable (fun x : ℝ ↦ R / z.im + (α + 2) *
      Set.indicator {y : ℝ | R < |y|} (fun _ ↦ (1 : ℝ)) x) ν :=
    (integrable_const _).add ((Integrable.indicator (integrable_const _) hm).const_mul _)
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono ?_ hint_rhs fun x ↦ ?_).trans ?_
  · exact ((hint_res.const_mul z).sub (integrable_const 1)).norm.congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]; congr 1; field_simp [hzx_ne x]; ring)
  · have hden : z.im ≤ ‖z - (x : ℂ)‖ := by
      simpa [abs_of_pos him] using Complex.abs_im_le_norm (z - (x : ℂ))
    have hbd : ‖(x : ℂ) / (z - (x : ℂ))‖ ≤ α + 2 := by
      rw [show (x : ℂ) / (z - (x : ℂ)) = z / (z - (x : ℂ)) - 1 by
        field_simp [hzx_ne x]; ring]
      have hq : ‖z‖ / ‖z - (x : ℂ)‖ ≤ ((α + 1) * z.im) / z.im :=
        div_le_div₀ (by positivity) hnorm_z.le him hden
      calc ‖z / (z - (x : ℂ)) - 1‖ ≤ ‖z‖ / ‖z - (x : ℂ)‖ + 1 := by
            simpa [norm_div] using norm_sub_le (z / (z - (x : ℂ))) 1
        _ ≤ ((α + 1) * z.im) / z.im + 1 := by linarith
        _ = α + 2 := by field_simp [him.ne']; ring
    by_cases hx : R < |x|
    · have hx' : x ∈ {y : ℝ | R < |y|} := hx
      simp only [Set.indicator_of_mem hx', mul_one]
      exact hbd.trans (le_add_of_nonneg_left (div_nonneg hR him.le))
    · have hx' : x ∉ {y : ℝ | R < |y|} := by simpa using hx
      push Not at hx
      simp only [Set.indicator_of_notMem hx', mul_zero, add_zero, norm_div, Complex.norm_real,
        Real.norm_eq_abs]
      exact div_le_div₀ hR hx him hden
  · rw [integral_add (integrable_const _)
        ((Integrable.indicator (integrable_const _) hm).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator hm,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

private lemma exists_height_forall_norm_mul_cauchyTransform_sub_one_le {ι : Type*}
    (μs : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)]
    (htight : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ i, (μs i).real {x | R < |x|} ≤ δ)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0, ∀ i, ∀ z ∈ uhpTruncCone α β, ‖z * cauchyTransform (μs i) z - 1‖ ≤ ε := by
  obtain ⟨R, hR, hRbd⟩ := htight (ε / (2 * (α + 2))) (by positivity)
  refine ⟨max 1 (2 * R / ε), by positivity, fun i z hz ↦ ?_⟩
  have hβ : 2 * R / ε < z.im := lt_of_le_of_lt (le_max_right _ _) hz.1
  have him : 0 < z.im := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 2 * R / ε) hβ
  refine (norm_mul_cauchyTransform_sub_one_le (μs i) hα ⟨him, hz.2⟩ hR.le).trans ?_
  have h1 : R / z.im ≤ ε / 2 := by
    rw [div_le_iff₀ him]; linarith [(div_lt_iff₀ hε).1 hβ]
  have h2 : (α + 2) * (μs i).real {x | R < |x|} ≤ ε / 2 := by
    calc (α + 2) * (μs i).real {x | R < |x|}
        ≤ (α + 2) * (ε / (2 * (α + 2))) := mul_le_mul_of_nonneg_left (hRbd i) (by positivity)
      _ = ε / 2 := by field_simp [show α + 2 ≠ 0 by linarith]
  linarith

private lemma exists_height_forall_norm_selfEnergy_div_le {ι : Type*}
    (μs : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)]
    (htight : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ i, (μs i).real {x | R < |x|} ≤ δ)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0, ∀ i, ∀ z ∈ uhpTruncCone α β, ‖selfEnergy (μs i) z / z‖ ≤ ε := by
  obtain ⟨β, hβ, hbd⟩ := exists_height_forall_norm_mul_cauchyTransform_sub_one_le μs htight hα
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε))
  refine ⟨β, hβ, fun i z hz ↦ ?_⟩
  have him : 0 < z.im := hβ.trans hz.1
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him
  have hG0 := cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero (μs i)) him
  have h1 := hbd i z hz
  have h2 : 1 / 2 ≤ ‖z * cauchyTransform (μs i) z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z * cauchyTransform (μs i) z)
    rw [norm_one, norm_sub_rev] at this; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  rw [show selfEnergy (μs i) z / z =
    (z * cauchyTransform (μs i) z - 1) / (z * cauchyTransform (μs i) z) by
      rw [selfEnergy_def, recipCauchyTransform_def]; field_simp [hz0, hG0], norm_div]
  calc ‖z * cauchyTransform (μs i) z - 1‖ / ‖z * cauchyTransform (μs i) z‖
      ≤ (ε / 2) / (1 / 2) :=
        div_le_div₀ (by positivity) (h1.trans (min_le_right _ _)) (by norm_num) h2
    _ = ε := by ring

private lemma exists_height_forall_norm_deriv_selfEnergy_le {ι : Type*}
    (μs : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)]
    (htight : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ i, (μs i).real {x | R < |x|} ≤ δ)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0, ∀ i, ∀ z ∈ uhpTruncCone α β, ‖deriv (selfEnergy (μs i)) z‖ ≤ ε := by
  obtain ⟨β₀, hβ₀, hbd⟩ := exists_height_forall_norm_selfEnergy_div_le μs htight
    (by positivity : 0 < 2 * α + 1) (div_pos hε (by positivity : 0 < 2 * α + 3))
  refine ⟨2 * β₀, by positivity, fun i z hz ↦ ?_⟩
  have hzβ₀ : z ∈ uhpTruncCone α β₀ := uhpTruncCone_mono le_rfl (by linarith) (by positivity) hz
  have him : 0 < z.im := (by positivity : (0 : ℝ) < 2 * β₀).trans hz.1
  have hsub_cone : Metric.closedBall z (z.im / 2) ⊆ uhpTruncCone (2 * α + 1) β₀ := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      closedBall_half_im_subset_uhpTruncCone hα hz
  have hca := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le (f := selfEnergy (μs i))
    (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero _)) (half_pos him)
    (hsub_cone.trans (uhpTruncCone_subset_upperHalfPlaneSet hβ₀.le))
    (M := ε * (z.im / 2)) fun w hw ↦ ?_
  · exact hca.trans_eq (mul_div_cancel_right₀ ε (half_pos him).ne')
  · have hw_cone := hsub_cone hw
    have hw0 : w ≠ 0 := fun h ↦ by
      have hw_im := hw_cone.1
      simp only [h, Complex.zero_im] at hw_im
      linarith
    have hwz : ‖w - z‖ ≤ z.im / 2 :=
      (dist_eq_norm w z).symm.trans_le (Metric.mem_closedBall.mp hw)
    have hnorm_w : ‖w‖ ≤ (α + 3 / 2) * z.im := by
      have hnz := norm_lt_of_mem_uhpTruncCone (by positivity) hzβ₀
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (α + 3 / 2) * z.im := by linarith
    have hK := hbd i w hw_cone
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw0)] at hK
    calc ‖selfEnergy (μs i) w‖ ≤ (ε / (2 * α + 3)) * ((α + 3 / 2) * z.im) :=
          hK.trans (mul_le_mul_of_nonneg_left hnorm_w (by positivity))
      _ = ε * (z.im / 2) := by field_simp [show 2 * α + 3 ≠ 0 by linarith]

private lemma tight_of_isTightMeasureSet {ι : Type*} (μs : ι → Measure ℝ)
    (ht : IsTightMeasureSet (Set.range μs)) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ i, (μs i).real {x | R < |x|} ≤ δ := by
  intro δ hδ
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  obtain ⟨K, hKc, hK⟩ := ht (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 1, by positivity, fun i ↦ ?_⟩
  have hsub : {x : ℝ | max R₀ 1 < |x|} ⊆ Kᶜ := fun x hx hKx ↦ by
    have h1 := mem_closedBall_zero_iff.mp (hR₀ hKx)
    rw [Real.norm_eq_abs] at h1
    linarith [le_max_left R₀ 1, show max R₀ 1 < |x| from hx]
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono hsub).trans (hK (μs i) ⟨i, rfl⟩))

private lemma tight_const (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ _ : Unit, ν.real {x | R < |x|} ≤ δ :=
  tight_of_isTightMeasureSet (fun _ : Unit ↦ ν)
    (by simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := ν)))

private lemma tendsto_uhpTruncCone_of_forall {f : ℂ → ℂ} {L : ℂ} {α : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ β > 0, ∀ z ∈ uhpTruncCone α β, ‖f z - L‖ ≤ ε) :
    Tendsto f (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨β, _, hbd⟩ := h (ε / 2) (half_pos hε)
  rw [Filter.eventually_inf_principal, Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨max β 0 + 1, fun y hy z hzim hz0 ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hbd z ⟨by linarith [le_max_left β 0, hzim], hz0.2⟩).trans_lt (half_lt_self hε)

/-- Along any truncated Stolz cone `Γ_{α, 0}` (`α > 0`), `z * G_ν(z) → 1` as
`Im z → +∞`. -/
theorem tendsto_mul_cauchyTransform_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ z * cauchyTransform ν z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 (1 : ℂ)) :=
  tendsto_uhpTruncCone_of_forall fun _ hε ↦
    let ⟨β, hβ, hbd⟩ := exists_height_forall_norm_mul_cauchyTransform_sub_one_le
      (fun _ : Unit ↦ ν) (tight_const ν) hα hε
    ⟨β, hβ, hbd ()⟩

/-- Along any truncated Stolz cone `Γ_{α, 0}` (`α > 0`), `F_ν(z) / z → 1` as
`Im z → +∞`. -/
theorem tendsto_recipCauchyTransform_div_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ recipCauchyTransform ν z / z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 (1 : ℂ)) := by
  have hinv := (tendsto_mul_cauchyTransform_uhpTruncCone ν hα).inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [recipCauchyTransform_def, div_eq_mul_inv, mul_comm, mul_inv]

/-- Along any truncated Stolz cone `Γ_{α, 0}` (`α > 0`), `K_ν(z) / z → 0` as
`Im z → +∞`. -/
theorem tendsto_selfEnergy_div_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ selfEnergy ν z / z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 (0 : ℂ)) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (tendsto_recipCauchyTransform_div_uhpTruncCone ν hα)
  rw [sub_self] at h1
  refine h1.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_))
  have hz0 : z ≠ 0 := fun h ↦ by have := hz.1; simp [h] at this
  dsimp only; rw [selfEnergy_def, sub_div, div_self hz0]

/-- Along any truncated Stolz cone `Γ_{α, 0}` (`α > 0`), `deriv (selfEnergy ν) z → 0` as
`Im z → +∞`. -/
theorem tendsto_deriv_selfEnergy_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ deriv (selfEnergy ν) z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 (0 : ℂ)) :=
  tendsto_uhpTruncCone_of_forall fun _ hε ↦
    let ⟨β, hβ, hbd⟩ := exists_height_forall_norm_deriv_selfEnergy_le
      (fun _ : Unit ↦ ν) (tight_const ν) hα hε
    ⟨β, hβ, fun z hz ↦ by simpa only [sub_zero] using hbd () z hz⟩

/-! ### Voiculescu right inverse, Voiculescu transform, and $R$-transform -/

/-- The canonical right inverse `F_ν⁻¹` of the reciprocal Cauchy transform on truncated Stolz
cones. Outside points admitting a unique preimage in `closedBall z (z.im / 4)`, returns `z`. -/
def recipCauchyInv (ν : Measure ℝ) (z : ℂ) : ℂ :=
  @dite _ (0 < z.im ∧ ∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧
    recipCauchyTransform ν w = z) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.2.exists) (fun _ ↦ z)

/-- Definitional unfolding of `recipCauchyInv`. -/
theorem recipCauchyInv_def (ν : Measure ℝ) (z : ℂ) :
    recipCauchyInv ν z = @dite _ (0 < z.im ∧ ∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧
      recipCauchyTransform ν w = z) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h.2.exists) (fun _ ↦ z) := by
  rw [recipCauchyInv]

/-- The Voiculescu transform `φ_ν(z) = F_ν⁻¹(z) - z`. -/
def voiculescuTransform (ν : Measure ℝ) (z : ℂ) : ℂ := recipCauchyInv ν z - z

/-- Definitional unfolding of `voiculescuTransform`. -/
theorem voiculescuTransform_def (ν : Measure ℝ) (z : ℂ) :
    voiculescuTransform ν z = recipCauchyInv ν z - z := by
  rw [voiculescuTransform]

/-- The free $R$-transform `R_ν(z) = φ_ν(1 / z)`. -/
def rTransform (ν : Measure ℝ) (z : ℂ) : ℂ := voiculescuTransform ν (1 / z)

/-- Definitional unfolding of `rTransform`. -/
theorem rTransform_def (ν : Measure ℝ) (z : ℂ) :
    rTransform ν z = voiculescuTransform ν (1 / z) := by
  rw [rTransform]

/-- Outside the open upper half-plane (`Im z ≤ 0`), `recipCauchyInv ν z` returns `z`. -/
theorem recipCauchyInv_of_im_nonpos (ν : Measure ℝ) {z : ℂ} (hz : z.im ≤ 0) :
    recipCauchyInv ν z = z := by
  rw [recipCauchyInv_def, dite_eq_right fun ⟨hpos, _⟩ ↦ not_lt_of_ge hz hpos]

/-- For the zero measure, `recipCauchyInv 0 z = z`. -/
@[simp, grind =]
theorem recipCauchyInv_zero_left (z : ℂ) : recipCauchyInv 0 z = z := by
  rw [recipCauchyInv_def, dite_eq_right fun ⟨hz, ⟨w, ⟨_, hFw⟩, _⟩⟩ ↦ by
    rw [recipCauchyTransform_def, cauchyTransform_eq_integral, integral_zero_measure, inv_zero]
      at hFw
    exact hz.ne' (by simp [← hFw])]

/-- Evaluation of `recipCauchyInv` at `0`. -/
@[simp, grind =]
theorem recipCauchyInv_zero_right (ν : Measure ℝ) : recipCauchyInv ν 0 = 0 :=
  recipCauchyInv_of_im_nonpos ν (by simp)

/-- Evaluation of `recipCauchyInv` at a real point `(x : ℂ)`. -/
@[simp, grind =]
theorem recipCauchyInv_ofReal (ν : Measure ℝ) (x : ℝ) :
    recipCauchyInv ν (x : ℂ) = (x : ℂ) :=
  recipCauchyInv_of_im_nonpos ν (by simp)

/-- For the zero measure, `voiculescuTransform 0 z = 0`. -/
@[simp, grind =]
theorem voiculescuTransform_zero_left (z : ℂ) : voiculescuTransform 0 z = 0 := by
  rw [voiculescuTransform_def, recipCauchyInv_zero_left, sub_self]

/-- Evaluation of `voiculescuTransform` at `0`. -/
@[simp, grind =]
theorem voiculescuTransform_zero_right (ν : Measure ℝ) : voiculescuTransform ν 0 = 0 := by
  rw [voiculescuTransform_def, recipCauchyInv_zero_right, sub_self]

/-- Evaluation of `voiculescuTransform` at a real point `(x : ℂ)`. -/
@[simp, grind =]
theorem voiculescuTransform_ofReal (ν : Measure ℝ) (x : ℝ) :
    voiculescuTransform ν (x : ℂ) = 0 := by
  rw [voiculescuTransform_def, recipCauchyInv_ofReal, sub_self]

/-- For the zero measure, `rTransform 0 z = 0`. -/
@[simp, grind =]
theorem rTransform_zero_left (z : ℂ) : rTransform 0 z = 0 := by
  rw [rTransform_def, voiculescuTransform_zero_left]

/-- Evaluation of `rTransform` at `0`. -/
@[simp, grind =]
theorem rTransform_zero_right (ν : Measure ℝ) : rTransform ν 0 = 0 := by
  rw [rTransform_def, div_zero, voiculescuTransform_zero_right]

/-- Evaluation of `rTransform` at a real point `(x : ℂ)`. -/
@[simp, grind =]
theorem rTransform_ofReal (ν : Measure ℝ) (x : ℝ) : rTransform ν (x : ℂ) = 0 := by
  rw [rTransform_def, one_div, ← Complex.ofReal_inv, voiculescuTransform_ofReal]

/-- Inversion bridge `R_ν(z⁻¹) = φ_ν(z)`. -/
@[simp, grind =]
theorem rTransform_inv (ν : Measure ℝ) (z : ℂ) :
    rTransform ν z⁻¹ = voiculescuTransform ν z := by
  rw [rTransform_def, one_div, inv_inv]

/-- Characterization of `recipCauchyInv ν z` from a unique preimage in
`closedBall z (z.im / 4)`. -/
theorem recipCauchyInv_eq_of_mem_closedBall {ν : Measure ℝ} {z w : ℂ} (hz : 0 < z.im)
    (hu : ∃! u, u ∈ Metric.closedBall z (z.im / 4) ∧ recipCauchyTransform ν u = z)
    (hw : w ∈ Metric.closedBall z (z.im / 4)) (hFw : recipCauchyTransform ν w = z) :
    recipCauchyInv ν z = w := by
  have hcond : 0 < z.im ∧ ∃! u, u ∈ Metric.closedBall z (z.im / 4) ∧
      recipCauchyTransform ν u = z := ⟨hz, hu⟩
  rw [recipCauchyInv_def, dite_eq_left hcond]
  exact hu.unique (Classical.choose_spec hu.exists) ⟨hw, hFw⟩

private lemma norm_le_add_two_mul_im {α β : ℝ} (hβ : 0 ≤ β) {z w : ℂ}
    (hz : z ∈ uhpTruncCone α β) (hwz : w ∈ Metric.closedBall z (z.im / 4)) :
    ‖w‖ ≤ (α + 2) * z.im := by
  have h1 : ‖w - z‖ ≤ z.im / 4 := (dist_eq_norm w z).symm.trans_le (Metric.mem_closedBall.mp hwz)
  have hnz := norm_lt_of_mem_uhpTruncCone hβ hz
  calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
    _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (α + 2) * z.im := by nlinarith [hβ.trans_lt hz.1]

private lemma norm_selfEnergy_le_of_div_le {μ : Measure ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc : 0 ≤ c) {z w : ℂ} (hz : z ∈ uhpTruncCone α β)
    (hw : w ∈ Metric.closedBall z (z.im / 4)) (hw_im : 0 < w.im)
    (hK : ‖selfEnergy μ w / w‖ ≤ c / (α + 2)) :
    ‖selfEnergy μ w‖ ≤ c * z.im := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw0)] at hK
  have hα2 : α + 2 ≠ 0 := by linarith
  calc ‖selfEnergy μ w‖ ≤ (c / (α + 2)) * ((α + 2) * z.im) :=
        hK.trans (mul_le_mul_of_nonneg_left (norm_le_add_two_mul_im hβ hz hw) (by positivity))
    _ = c * z.im := by field_simp

private lemma injOn_recipCauchyTransform_of_deriv_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {U : Set ℂ} (hconv : Convex ℝ U) (hU : U ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hd : ∀ u ∈ U, ‖deriv (selfEnergy ν) u‖ ≤ 1 / 2) :
    InjOn (recipCauchyTransform ν) U := fun w₁ hw₁ w₂ hw₂ hFeq ↦ by
  have hle := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero ν)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hU hu))) hd hw₁ hw₂
  have hdiff : selfEnergy ν w₂ - selfEnergy ν w₁ = w₂ - w₁ := by
    rw [recipCauchyTransform_eq_sub_selfEnergy, recipCauchyTransform_eq_sub_selfEnergy] at hFeq
    linear_combination hFeq
  change ‖selfEnergy ν w₂ - selfEnergy ν w₁‖ ≤ 1 / 2 * ‖w₂ - w₁‖ at hle
  rw [hdiff] at hle; exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))).symm

/-- For every `α > 0`, the reciprocal Cauchy transform `F_ν` is univalent (injective) on a
sufficiently high truncated Stolz cone `uhpTruncCone α β`. -/
theorem injOn_recipCauchyTransform_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, InjOn (recipCauchyTransform ν) (uhpTruncCone α β) := by
  obtain ⟨β, hβ, hd⟩ := exists_height_forall_norm_deriv_selfEnergy_le
    (fun _ : Unit ↦ ν) (tight_const ν) hα (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨β, hβ, injOn_recipCauchyTransform_of_deriv_le ν (convex_uhpTruncCone α β)
    (uhpTruncCone_subset_upperHalfPlaneSet hβ.le) (hd ())⟩

private lemma norm_sub_mul_I_lt {w : ℂ} {y δ : ℝ} (hy : 0 < y)
    (h : dist (w / ((y : ℂ) * I)) 1 < δ) : ‖w - (y : ℂ) * I‖ < δ * y := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  rwa [dist_eq_norm, show w / ((y : ℂ) * I) - 1 = (w - (y : ℂ) * I) / ((y : ℂ) * I) by
    rw [sub_div, div_self hyI], norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy, Complex.norm_I, mul_one, div_lt_iff₀ hy] at h

private lemma existsUnique_fixedPt_selfEnergy_closedBall (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2),
      ‖selfEnergy ν w / w‖ ≤ 1 / (4 * (α + 1) * (α + 2)))
    (hd : ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖deriv (selfEnergy ν) w‖ ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ uhpTruncCone α β) :
    ∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧ recipCauchyTransform ν w = z := by
  have him : 0 < z.im := hβ.trans hz.1
  have hsub_cone : Metric.closedBall z (z.im / 4) ⊆ uhpTruncCone (2 * α + 1) (β / 2) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans
      (closedBall_half_im_subset_uhpTruncCone hα hz)
  have hsub_uhp : Metric.closedBall z (z.im / 4) ⊆ UpperHalfPlane.upperHalfPlaneSet :=
    hsub_cone.trans (uhpTruncCone_subset_upperHalfPlaneSet (by positivity))
  let T : ℂ → ℂ := fun w ↦ z + selfEnergy ν w
  have hmaps : MapsTo T (Metric.closedBall z (z.im / 4)) (Metric.closedBall z (z.im / 4)) :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, show T w - z = selfEnergy ν w by simp [T]]
      have hα1 : α + 1 ≠ 0 := by linarith
      have hα2 : α + 2 ≠ 0 := by linarith
      have hle := norm_selfEnergy_le_of_div_le hα hβ.le (by positivity : 0 ≤ 1 / (4 * (α + 1)))
        hz hw (hsub_uhp hw) ((hK w (hsub_cone hw)).trans_eq (by field_simp))
      exact hle.trans (by
        rw [show (1 / (4 * (α + 1))) * z.im = z.im / (4 * (α + 1)) by ring]
        exact div_le_div_of_nonneg_left him.le (by norm_num) (by linarith))
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict T (Metric.closedBall z (z.im / 4)) (Metric.closedBall z (z.im / 4))) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ?_⟩
    have hle := (convex_closedBall z (z.im / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (differentiableAt_const z).add
        ((differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero ν)).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hu))))
      (fun w hw ↦ by
        have hd_at :=
          (differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero ν)).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hsub_uhp hw))
        change ‖deriv (fun u ↦ z + selfEnergy ν u) w‖ ≤ 1 / 2
        rw [(hd_at.hasDerivAt.const_add z).deriv]; exact hd w (hsub_cone hw)) hw₂ hw₁
    simpa only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat, T, Pi.add_apply] using hle
  obtain ⟨w, hw_mem, hw_fix, _, _⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self (by positivity : 0 ≤ z.im / 4)) (edist_ne_top _ _)
  have hinj := injOn_recipCauchyTransform_of_deriv_le ν (convex_closedBall z (z.im / 4)) hsub_uhp
    fun u hu ↦ hd u (hsub_cone hu)
  have hFw : recipCauchyTransform ν w = z := by
    have : z + selfEnergy ν w = w := hw_fix.eq
    rw [recipCauchyTransform_eq_sub_selfEnergy]; linear_combination -this
  exact ⟨w, ⟨hw_mem, hFw⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦ hinj hw'_mem hw_mem (hw'_eq.trans hFw.symm)⟩

/-- Uniform Stolz-cone control of `recipCauchyInv` across any tight family of probability measures
on `ℝ`. -/
theorem exists_cone_recipCauchyInv_of_isTightMeasureSet {ι : Type*}
    (μs : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μs i)]
    (ht : IsTightMeasureSet (Set.range μs)) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0,
      (∀ i, ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖selfEnergy (μs i) w / w‖ ≤ ε) ∧
      (∀ i, ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖deriv (selfEnergy (μs i)) w‖ ≤ 1 / 2) ∧
      ∀ i, ∀ z ∈ uhpTruncCone α β,
        (∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧ recipCauchyTransform (μs i) w = z) ∧
        recipCauchyInv (μs i) z ∈ Metric.closedBall z (z.im / 4) ∧
        recipCauchyInv (μs i) z ∈ uhpTruncCone (2 * α + 1) (β / 2) ∧
        recipCauchyTransform (μs i) (recipCauchyInv (μs i) z) = z := by
  have htight := tight_of_isTightMeasureSet μs ht
  obtain ⟨β₁, _, hK⟩ := exists_height_forall_norm_selfEnergy_div_le μs
    htight (by positivity : 0 < 2 * α + 1)
    (lt_min (by positivity : 0 < 1 / (4 * (α + 1) * (α + 2))) hε)
  obtain ⟨β₂, _, hd⟩ := exists_height_forall_norm_deriv_selfEnergy_le
    μs htight (by positivity : 0 < 2 * α + 1) (by norm_num : (0 : ℝ) < 1 / 2)
  let β := 2 * max β₁ β₂; have hβ : 0 < β := by positivity
  have hK' : ∀ i, ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2),
      ‖selfEnergy (μs i) w / w‖ ≤ min (1 / (4 * (α + 1) * (α + 2))) ε := fun i w hw ↦
    hK i w (uhpTruncCone_mono le_rfl (by simp only [β]; linarith [le_max_left β₁ β₂])
      (by positivity) hw)
  have hd' : ∀ i, ∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2),
      ‖deriv (selfEnergy (μs i)) w‖ ≤ 1 / 2 :=
    fun i w hw ↦ hd i w (uhpTruncCone_mono le_rfl (by simp only [β]; linarith [le_max_right β₁ β₂])
      (by positivity) hw)
  refine ⟨β, hβ, fun i w hw ↦ (hK' i w hw).trans (min_le_right _ _), hd', fun i z hz ↦ ?_⟩
  have hu := existsUnique_fixedPt_selfEnergy_closedBall (μs i) hα hβ
    (fun w hw ↦ (hK' i w hw).trans (min_le_left _ _)) (hd' i) hz
  have ⟨w, ⟨hw_ball, hw_eq⟩, _⟩ := hu
  rw [recipCauchyInv_eq_of_mem_closedBall (hβ.trans hz.1) hu hw_ball hw_eq]
  exact ⟨hu, hw_ball, ((Metric.closedBall_subset_closedBall (by linarith [hβ.trans hz.1])).trans
    (closedBall_half_im_subset_uhpTruncCone hα hz)) hw_ball, hw_eq⟩

private lemma exists_cone_recipCauchyInv_setup (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ β > 0,
      (∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖selfEnergy ν w / w‖ ≤ ε) ∧
      (∀ w ∈ uhpTruncCone (2 * α + 1) (β / 2), ‖deriv (selfEnergy ν) w‖ ≤ 1 / 2) ∧
      ∀ z ∈ uhpTruncCone α β,
        (∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧ recipCauchyTransform ν w = z) ∧
        recipCauchyInv ν z ∈ Metric.closedBall z (z.im / 4) ∧
        recipCauchyInv ν z ∈ uhpTruncCone (2 * α + 1) (β / 2) ∧
        recipCauchyTransform ν (recipCauchyInv ν z) = z := by
  obtain ⟨β, hβ, hK, hd, hspec⟩ := exists_cone_recipCauchyInv_of_isTightMeasureSet
    (fun _ : Unit ↦ ν) (by simpa [Set.range_const] using (isTightMeasureSet_singleton (μ := ν)))
    hα hε
  exact ⟨β, hβ, hK (), hd (), hspec ()⟩

/-- Existence and uniqueness of the right inverse of `F_ν` on truncated Stolz cones. -/
theorem existsUnique_recipCauchyTransform_eq_uhpTruncCone (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      ∃! w ∈ uhpTruncCone (α + 1) (β / 2), recipCauchyTransform ν w = z := by
  obtain ⟨β, hβ, hK, hd, hspec⟩ := exists_cone_recipCauchyInv_setup ν hα
    (by positivity : 0 < 1 / (4 * (α + 1) * (α + 2)))
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  obtain ⟨_, hw_ball, hw_big, hw_eq⟩ := hspec z hz
  let w := recipCauchyInv ν z; have him : 0 < z.im := hβ.trans hz.1
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : α + 2 ≠ 0 := by linarith
  have hwz_le : ‖w - z‖ ≤ z.im / (4 * (α + 1)) := by
    have h1 : w - z = selfEnergy ν w := by
      rw [recipCauchyTransform_eq_sub_selfEnergy] at hw_eq; linear_combination hw_eq
    rw [h1, show z.im / (4 * (α + 1)) = (1 / (4 * (α + 1))) * z.im by ring]
    exact norm_selfEnergy_le_of_div_le hα hβ.le (by positivity : 0 ≤ 1 / (4 * (α + 1))) hz hw_ball
      (by linarith [hw_big.1]) ((hK w hw_big).trans_eq (by field_simp))
  have hw_cone : w ∈ uhpTruncCone (α + 1) (β / 2) := by
    have him_le := (abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans hwz_le)).1
    have hre_le := (Complex.abs_re_le_norm (w - z)).trans hwz_le
    rw [Complex.sub_im] at him_le; rw [Complex.sub_re] at hre_le
    have h34 : z.im / (4 * (α + 1)) ≤ z.im / 4 :=
      div_le_div_of_nonneg_left him.le (by norm_num) (by linarith)
    refine ⟨by linarith [hz.1], ?_⟩
    calc |w.re| = |z.re + (w.re - z.re)| := by ring_nf
      _ ≤ |z.re| + |w.re - z.re| := abs_add_le _ _
      _ < (α + 3 / 4) * z.im := by linarith [hz.2, hre_le.trans h34]
      _ = (α + 1) * (z.im - z.im / (4 * (α + 1))) := by field_simp; ring
      _ ≤ (α + 1) * w.im := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hinj := injOn_recipCauchyTransform_of_deriv_le ν (convex_uhpTruncCone (α + 1) (β / 2))
    (uhpTruncCone_subset_upperHalfPlaneSet (by positivity))
    fun u hu ↦ hd u (uhpTruncCone_mono (by linarith) le_rfl (by positivity) hu)
  exact ⟨w, ⟨hw_cone, hw_eq⟩,
    fun w' ⟨hw'_cone, hw'_eq⟩ ↦ hinj hw'_cone hw_cone (hw'_eq.trans hw_eq.symm)⟩

/-- Right-inverse property `F_ν(F_ν⁻¹(z)) = z` on truncated Stolz cones. -/
theorem recipCauchyTransform_recipCauchyInv (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β, recipCauchyTransform ν (recipCauchyInv ν z) = z :=
  let ⟨β, hβ, _, _, hspec⟩ := exists_cone_recipCauchyInv_setup ν hα one_pos
  ⟨β, hβ, fun z hz ↦ (hspec z hz).2.2.2⟩

/-- Left-inverse property `F_ν⁻¹(F_ν(z)) = z` on truncated Stolz cones. -/
theorem recipCauchyInv_recipCauchyTransform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β, recipCauchyInv ν (recipCauchyTransform ν z) = z := by
  obtain ⟨β₁, hβ₁, _, hd, hspec⟩ :=
    exists_cone_recipCauchyInv_setup ν (by positivity : 0 < α + 1) one_pos
  obtain ⟨β₂, hβ₂, hK⟩ := exists_height_forall_norm_selfEnergy_div_le
    (fun _ : Unit ↦ ν) (tight_const ν) hα (by positivity : 0 < 1 / (8 * (α + 1)))
  let β := max β₁ β₂; have hβ : 0 < β := lt_max_of_lt_left hβ₁
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hzβ₂ := uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz
  have him : 0 < z.im := hβ.trans hz.1
  have hKz : ‖selfEnergy ν z‖ ≤ z.im / 8 := by
    have h1 := hK () z hzβ₂
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (fun h ↦ by simp [h] at him))] at h1
    calc ‖selfEnergy ν z‖ ≤ (1 / (8 * (α + 1))) * ((α + 1) * z.im) :=
          h1.trans (mul_le_mul_of_nonneg_left (norm_lt_of_mem_uhpTruncCone hβ₂.le hzβ₂).le
            (by positivity))
      _ = z.im / 8 := by field_simp [show α + 1 ≠ 0 by linarith]
  let w := recipCauchyTransform ν z; have hwim := im_recipCauchyTransform_ge (μ := ν) him
  have hwz_eq : w - z = -selfEnergy ν z := by
    dsimp [w]
    rw [recipCauchyTransform_eq_sub_selfEnergy]
    ring
  have hre_le : |w.re - z.re| ≤ z.im / 8 :=
    (Complex.abs_re_le_norm (w - z)).trans (by simpa [hwz_eq] using hKz)
  have hw_cone : w ∈ uhpTruncCone (α + 1) β₁ := by
    refine ⟨lt_of_le_of_lt (le_max_left β₁ β₂) (lt_of_lt_of_le hz.1 hwim), ?_⟩
    calc |w.re| = |z.re + (w.re - z.re)| := by ring_nf
      _ ≤ |z.re| + |w.re - z.re| := abs_add_le _ _
      _ < (α + 1) * z.im := by linarith [hz.2, hre_le]
      _ ≤ (α + 1) * w.im := mul_le_mul_of_nonneg_left hwim (by linarith)
  have ⟨_, _, hw_big, hw_eq⟩ := hspec w hw_cone
  exact injOn_recipCauchyTransform_of_deriv_le ν (convex_uhpTruncCone (2 * (α + 1) + 1) (β₁ / 2))
    (uhpTruncCone_subset_upperHalfPlaneSet (by positivity)) hd
    hw_big (uhpTruncCone_mono (by linarith) (by linarith [le_max_left β₁ β₂]) hβ.le hz) hw_eq

/-- `recipCauchyInv ν` is holomorphic on a truncated Stolz cone `uhpTruncCone α β`. -/
theorem differentiableOn_recipCauchyInv (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, DifferentiableOn ℂ (recipCauchyInv ν) (uhpTruncCone α β) := by
  obtain ⟨β, hβ, _, hd, hspec⟩ := exists_cone_recipCauchyInv_setup ν hα one_pos
  let U := uhpTruncCone (2 * α + 1) (β / 2)
  have hU_sub := uhpTruncCone_subset_upperHalfPlaneSet (α := 2 * α + 1) (by positivity : 0 ≤ β / 2)
  have hF_inj := injOn_recipCauchyTransform_of_deriv_le ν
    (convex_uhpTruncCone (2 * α + 1) (β / 2)) hU_sub hd
  have hinv_diff := ((differentiableOn_recipCauchyTransform
    (IsProbabilityMeasure.ne_zero ν)).mono hU_sub).invFunOn (isOpen_uhpTruncCone _ _) hF_inj
  refine ⟨β, hβ, (hinv_diff.mono fun z hz ↦
    ⟨recipCauchyInv ν z, (hspec z hz).2.2.1, (hspec z hz).2.2.2⟩).congr fun z hz ↦ ?_⟩
  exact (hF_inj.leftInvOn_invFunOn (hspec z hz).2.2.1).symm.trans
    (congrArg (Function.invFunOn _ U) (hspec z hz).2.2.2)

/-- The Voiculescu transform `φ_ν` is holomorphic on a truncated Stolz cone
`uhpTruncCone α β`. -/
theorem differentiableOn_voiculescuTransform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, DifferentiableOn ℂ (voiculescuTransform ν) (uhpTruncCone α β) :=
  let ⟨β, hβ, hd⟩ := differentiableOn_recipCauchyInv ν hα
  ⟨β, hβ, (hd.sub differentiableOn_id).congr fun z _ ↦ voiculescuTransform_def ν z⟩

/-- On a sufficiently high truncated Stolz cone `uhpTruncCone α β`, the Voiculescu transform
satisfies `Im φ_ν(z) ≤ 0` (equivalently `Im F_ν⁻¹(z) ≤ Im z`). -/
theorem im_voiculescuTransform_nonpos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β, (voiculescuTransform ν z).im ≤ 0 := by
  obtain ⟨β, hβ, -, -, hspec⟩ := exists_cone_recipCauchyInv_setup ν hα one_pos
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  obtain ⟨-, -, hw_cone, hw_eq⟩ := hspec z hz
  have hw_im : 0 < (recipCauchyInv ν z).im := (half_pos hβ).trans hw_cone.1
  have hle := im_recipCauchyTransform_ge (μ := ν) hw_im
  rw [hw_eq] at hle
  rw [voiculescuTransform_def, Complex.sub_im]
  linarith

/-- Asymptotic of the Voiculescu transform: `φ_ν(z) / z → 0` on `uhpTruncCone α 0` as
`Im z → +∞`. -/
theorem voiculescuTransform_div_tendsto_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ voiculescuTransform ν z / z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 0) := by
  refine tendsto_uhpTruncCone_of_forall fun ε hε ↦ ?_
  obtain ⟨β, hβ, hK, _, hspec⟩ :=
    exists_cone_recipCauchyInv_setup ν hα (div_pos hε (by positivity : 0 < α + 2))
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  obtain ⟨_, hw_ball, hw_big, hw_eq⟩ := hspec z hz
  have him : 0 < z.im := hβ.trans hz.1
  have hphi : voiculescuTransform ν z = selfEnergy ν (recipCauchyInv ν z) := by
    rw [voiculescuTransform_def]; rw [recipCauchyTransform_eq_sub_selfEnergy] at hw_eq
    linear_combination hw_eq
  rw [sub_zero, hphi, norm_div]
  have hbd := norm_selfEnergy_le_of_div_le hα hβ.le hε.le hz hw_ball (by linarith [hw_big.1])
    (hK _ hw_big)
  have hzim : z.im ≤ ‖z‖ := by simpa [abs_of_pos him] using Complex.abs_im_le_norm z
  exact (div_le_div₀ (by positivity) hbd him hzim).trans_eq (mul_div_cancel_right₀ ε him.ne')

/-- Along any truncated Stolz cone `Γ_{α, 0}` (`α > 0`), `F_ν⁻¹(z) / z → 1` as
`Im z → +∞`. -/
theorem tendsto_recipCauchyInv_div_uhpTruncCone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℂ ↦ recipCauchyInv ν z / z)
      (Filter.comap Complex.im atTop ⊓ 𝓟 (uhpTruncCone α 0)) (𝓝 (1 : ℂ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℂ))).add (voiculescuTransform_div_tendsto_zero ν hα)
  rw [add_zero] at h
  refine h.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_))
  have hz0 : z ≠ 0 := fun h0 ↦ hz.1.ne' (by simp [h0])
  dsimp only
  rw [voiculescuTransform_def, sub_div, div_self hz0]
  ring

private lemma frequently_nhdsNE_mul_I {α β Y : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hY : β ≤ Y) :
    ∃ᶠ z in 𝓝[≠] (((Y + 1 : ℝ) : ℂ) * I),
      ∃ y : ℝ, Y < y ∧ z = (y : ℂ) * I ∧ z ∈ uhpTruncCone α β := by
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let t := min (δ / 2) 1; have ht : 0 < t := lt_min (half_pos hδ) one_pos
  refine ⟨((Y + 1 + t : ℝ) : ℂ) * I, hball ⟨?_, ?_⟩, Y + 1 + t, by linarith, rfl,
    mul_I_mem_uhpTruncCone hα (by linarith) (by linarith)⟩
  · rw [Metric.mem_ball, dist_eq_norm, show ((Y + 1 + t : ℝ) : ℂ) * I -
      ((Y + 1 : ℝ) : ℂ) * I = (t : ℂ) * I by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
    linarith [min_le_left (δ / 2) 1]
  · intro h
    have h0 := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at h0
    linarith

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
  change 0 < (a • z + b • w).im
  have hz' : 0 < z.im := hz; have hw' : 0 < w.im := hw
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; simp [hab, hw']
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp only [add_zero] at hab; simp [hab, hz']
    · nlinarith

/-- Characterization of the Voiculescu transform via holomorphic right inverses on truncated Stolz
cones. -/
theorem voiculescuTransform_eq_of_recipCauchyTransform_comp_eq (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {H : ℂ → ℂ} {α β : ℝ} (hα : 0 < α)
    (hH_diff : DifferentiableOn ℂ H (uhpTruncCone α β))
    (hH_eq : ∀ z ∈ uhpTruncCone α β, recipCauchyTransform ν (H z) = z)
    (hH_lim : Tendsto (fun y : ℝ ↦ H ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1)) :
    ∃ β' ≥ β, 0 < β' ∧ ∀ z ∈ uhpTruncCone α β', voiculescuTransform ν z = H z - z := by
  obtain ⟨β₀, _, _, _, hspec⟩ := exists_cone_recipCauchyInv_setup ν hα one_pos
  obtain ⟨β₂, _, hinv_diff⟩ := differentiableOn_recipCauchyInv ν hα
  obtain ⟨Y, hY⟩ := eventually_atTop.mp <|
    ((Metric.tendsto_nhds.mp hH_lim (1 / 4) (by norm_num)).and
      (eventually_gt_atTop (0 : ℝ))).mono fun y ⟨hd, hy⟩ ↦ (norm_sub_mul_I_lt hy hd).le
  let β' := max (max β β₀) (max β₂ (max Y 1))
  have hβ' : 0 < β' := lt_of_lt_of_le one_pos
    (le_trans (le_max_right Y 1) (le_trans (le_max_right β₂ _) (le_max_right _ _)))
  have hsub_β := uhpTruncCone_mono (α₁ := α) le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))
    hβ'.le
  have hsub_β₀ := uhpTruncCone_mono (α₁ := α) le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))
    hβ'.le
  have hsub_β₂ := uhpTruncCone_mono (α₁ := α) le_rfl (le_trans (le_max_left _ _) (le_max_right _ _))
    hβ'.le
  have heqOn := ((hinv_diff.mono hsub_β₂).analyticOnNhd
      (isOpen_uhpTruncCone α β')).eqOn_of_preconnected_of_frequently_eq
    ((hH_diff.mono hsub_β).analyticOnNhd (isOpen_uhpTruncCone α β'))
    (convex_uhpTruncCone α β').isPreconnected
    (mul_I_mem_uhpTruncCone hα (by positivity : 0 < β' + 1) (lt_add_one β')) <| by
      refine (frequently_nhdsNE_mul_I (Y := β') hα hβ'.le le_rfl).mono ?_
      rintro z ⟨y, hy, rfl, hz_mem⟩
      have hy_ge : Y ≤ y :=
        le_trans (le_trans (le_max_left Y 1) (le_trans (le_max_right β₂ _) (le_max_right _ _)))
          hy.le
      have hball : H ((y : ℂ) * I) ∈ Metric.closedBall ((y : ℂ) * I) (((y : ℂ) * I).im / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [div_eq_inv_mul] using hY y hy_ge
      exact recipCauchyInv_eq_of_mem_closedBall (by simpa using hβ'.trans hy)
        (hspec ((y : ℂ) * I) (hsub_β₀ hz_mem)).1 hball (hH_eq _ (hsub_β hz_mem))
  exact ⟨β', le_trans (le_max_left _ _) (le_max_left _ _), hβ',
    fun z hz ↦ by rw [voiculescuTransform_def, heqOn hz]⟩

/-- A probability measure on `ℝ` is uniquely determined by the values of its Voiculescu transform
on a ray `{(y : ℂ) * I | β < y}` along the positive imaginary axis. -/
theorem Measure.ext_of_voiculescuTransform_imag {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ}
    (h : ∀ y : ℝ, β < y → voiculescuTransform μ ((y : ℂ) * I) =
      voiculescuTransform ν ((y : ℂ) * I)) : μ = ν := by
  obtain ⟨β₁, _, hinv_μ⟩ := differentiableOn_recipCauchyInv μ one_pos
  obtain ⟨β₂, _, hinv_ν⟩ := differentiableOn_recipCauchyInv ν one_pos
  obtain ⟨β₃, _, hleft_μ⟩ := recipCauchyInv_recipCauchyTransform μ one_pos
  obtain ⟨β₄, _, hright_ν⟩ := recipCauchyTransform_recipCauchyInv ν one_pos
  let B := max (max β₁ β₂) (max (max β₃ β₄) (max β 1))
  have hB : 0 < B := lt_of_lt_of_le one_pos
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have heq_inv : Set.EqOn (recipCauchyInv μ) (recipCauchyInv ν) (uhpTruncCone 1 B) := by
    refine ((hinv_μ.mono (uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))
        hB.le)).analyticOnNhd (isOpen_uhpTruncCone 1 B)).eqOn_of_preconnected_of_frequently_eq
      ((hinv_ν.mono (uhpTruncCone_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))
        hB.le)).analyticOnNhd (isOpen_uhpTruncCone 1 B))
      (convex_uhpTruncCone 1 B).isPreconnected
      (mul_I_mem_uhpTruncCone one_pos (by positivity : 0 < B + 1) (lt_add_one B)) ?_
    refine (frequently_nhdsNE_mul_I (α := 1) (β := B) (Y := B) one_pos hB.le le_rfl).mono ?_
    rintro z ⟨y, hy, rfl, _⟩
    have hphi := h y (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hy)
    rw [voiculescuTransform_def, voiculescuTransform_def] at hphi; linear_combination hphi
  obtain ⟨Y, hY⟩ := eventually_atTop.mp <|
    ((Metric.tendsto_nhds.mp (tendsto_recipCauchyTransform_div_mul_I (μ := μ)) (1 / 2)
      (by norm_num)).and (eventually_gt_atTop (max (2 * B) 1))).mono fun y ⟨hd, hy⟩ ↦ by
      have hy0 : 0 < y := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hy.le)
      have hlt := norm_sub_mul_I_lt hy0 hd
      have hre := (Complex.abs_re_le_norm _).trans_lt hlt
      have him := (abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hlt)).1
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
        add_zero] at hre him
      exact (⟨by linarith [le_max_left (2 * B) 1], by rw [one_mul]; linarith⟩ :
        recipCauchyTransform μ ((y : ℂ) * I) ∈ uhpTruncCone 1 B)
  let C := max B Y; have hC : 0 < C := lt_of_lt_of_le hB (le_max_left _ _)
  have hC1_im : 0 < (((C + 1 : ℝ) : ℂ) * I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦
    ((differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero μ)).analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero ν)).analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet) isPreconnected_upperHalfPlaneSet hC1_im ?_ hz
  refine (frequently_nhdsNE_mul_I (α := 1) (β := C) (Y := C) one_pos hC.le le_rfl).mono ?_
  rintro w ⟨y, hy, rfl, _⟩
  have hFmem := hY y (le_trans (le_max_right B Y) hy.le)
  have hinv1 := hleft_μ _ (mul_I_mem_uhpTruncCone one_pos (hC.trans hy)
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_max_right _ _))) (lt_of_le_of_lt (le_max_left B Y) hy)))
  have hright := hright_ν _ (uhpTruncCone_mono le_rfl (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hB.le hFmem)
  rw [← heq_inv hFmem, hinv1] at hright; exact hright.symm

/-- Continuity of the Voiculescu transform under weak convergence of probability measures on `ℝ`:
if `μs → μ` weakly, then for every `α > 0` there exists `β > 0` such that
`voiculescuTransform (μs n) z → voiculescuTransform μ z` pointwise on `uhpTruncCone α β`. -/
theorem tendsto_voiculescuTransform_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs atTop (𝓝 μ)) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      Tendsto (fun n ↦ voiculescuTransform (μs n : Measure ℝ) z) atTop
        (𝓝 (voiculescuTransform (μ : Measure ℝ) z)) := by
  let νs : Option ℕ → Measure ℝ :=
    fun o ↦ Option.elim o (μ : Measure ℝ) fun n ↦ (μs n : Measure ℝ)
  have hprob : ∀ o, IsProbabilityMeasure (νs o) := fun o ↦ by
    cases o <;> dsimp [νs] <;> infer_instance
  have htight_seq : IsTightMeasureSet (Set.range fun n : ℕ ↦ (μs n : Measure ℝ)) :=
    isTightMeasureSet_range_of_tendsto_resolventTransform
      (g := resolventTransform (μ : Measure ℝ))
      (by simpa using tendsto_mul_I_mul_resolventTransform (μ := (μ : Measure ℝ)))
      fun y hy ↦ ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h (by simpa using hy.ne')
  have htight : IsTightMeasureSet (Set.range νs) := by
    refine ((isTightMeasureSet_singleton (μ := (μ : Measure ℝ))).union htight_seq).subset ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact Or.inl rfl
    | some n => exact Or.inr ⟨n, rfl⟩
  obtain ⟨β, hβ, -, hd, hspec⟩ :=
    exists_cone_recipCauchyInv_of_isTightMeasureSet νs htight hα one_pos
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  let w := recipCauchyInv (μ : Measure ℝ) z
  have hw_cone : w ∈ uhpTruncCone (2 * α + 1) (β / 2) := (hspec none z hz).2.2.1
  have hw_eq : recipCauchyTransform (μ : Measure ℝ) w = z := (hspec none z hz).2.2.2
  have hw_im : 0 < w.im := (half_pos hβ).trans hw_cone.1
  have hU_sub := uhpTruncCone_subset_upperHalfPlaneSet (α := 2 * α + 1) (half_pos hβ).le
  have hres := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto h hw_im.ne'
  have hF_tendsto : Tendsto (fun n ↦ recipCauchyTransform (μs n : Measure ℝ) w) atTop
      (𝓝 (recipCauchyTransform (μ : Measure ℝ) w)) := by
    have hG : Tendsto (fun n ↦ cauchyTransform (μs n : Measure ℝ) w) atTop
        (𝓝 (cauchyTransform (μ : Measure ℝ) w)) := by
      simpa only [cauchyTransform_def] using hres.neg
    simpa only [recipCauchyTransform_def] using
      hG.inv₀ (cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero (μ : Measure ℝ)) hw_im)
  have hinv_tendsto : Tendsto (fun n ↦ recipCauchyInv (μs n : Measure ℝ) z) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n ↦
        2 * ‖recipCauchyTransform (μs n : Measure ℝ) w - recipCauchyTransform (μ : Measure ℝ) w‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · let wn := recipCauchyInv (μs n : Measure ℝ) z
      have hwn_cone : wn ∈ uhpTruncCone (2 * α + 1) (β / 2) := (hspec (some n) z hz).2.2.1
      have hwn_eq : recipCauchyTransform (μs n : Measure ℝ) wn = z := (hspec (some n) z hz).2.2.2
      have hle := (convex_uhpTruncCone (2 * α + 1) (β / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun u hu ↦ (differentiableOn_selfEnergy
          (IsProbabilityMeasure.ne_zero (μs n : Measure ℝ))).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hU_sub hu)))
        (hd (some n)) hw_cone hwn_cone
      change ‖selfEnergy (μs n : Measure ℝ) wn - selfEnergy (μs n : Measure ℝ) w‖ ≤
        1 / 2 * ‖wn - w‖ at hle
      have hdecomp : wn - w = (recipCauchyTransform (μ : Measure ℝ) w -
          recipCauchyTransform (μs n : Measure ℝ) w) +
          (selfEnergy (μs n : Measure ℝ) wn - selfEnergy (μs n : Measure ℝ) w) := by
        have h1 := recipCauchyTransform_eq_sub_selfEnergy (μs n : Measure ℝ) wn
        have h2 := recipCauchyTransform_eq_sub_selfEnergy (μs n : Measure ℝ) w
        rw [hwn_eq] at h1; rw [hw_eq]
        linear_combination -h1 + h2
      have htri : ‖wn - w‖ ≤ ‖recipCauchyTransform (μ : Measure ℝ) w -
          recipCauchyTransform (μs n : Measure ℝ) w‖ +
          ‖selfEnergy (μs n : Measure ℝ) wn - selfEnergy (μs n : Measure ℝ) w‖ :=
        hdecomp ▸ norm_add_le _ _
      change ‖wn - w‖ ≤
        2 * ‖recipCauchyTransform (μs n : Measure ℝ) w - recipCauchyTransform (μ : Measure ℝ) w‖
      rw [norm_sub_rev (recipCauchyTransform (μs n : Measure ℝ) w)]
      linarith
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hF_tendsto).const_mul 2
  simpa only [voiculescuTransform_def, w] using hinv_tendsto.sub_const z

/-- Schwarz reflection symmetry of the Cauchy transform:
`G_μ(conj z) = conj (G_μ(z))`. -/
theorem cauchyTransform_conj (μ : Measure ℝ) (z : ℂ) :
    cauchyTransform μ (conj z) = conj (cauchyTransform μ z) := by
  rw [cauchyTransform_def, cauchyTransform_def, Measure.resolventTransform_conj, map_neg]

/-- Schwarz reflection symmetry of the reciprocal Cauchy transform:
`F_μ(conj z) = conj (F_μ(z))`. -/
theorem recipCauchyTransform_conj (μ : Measure ℝ) (z : ℂ) :
    recipCauchyTransform μ (conj z) = conj (recipCauchyTransform μ z) := by
  rw [recipCauchyTransform_def, recipCauchyTransform_def, cauchyTransform_conj, map_inv₀]

/-- The right inverse `recipCauchyInv` of a Dirac point mass `δ_a` equals `z + a` on
`{z | 0 < Im z ∧ 4 * |a| ≤ Im z}`. -/
theorem recipCauchyInv_dirac (a : ℝ) {z : ℂ} (hz : 0 < z.im) (ha : 4 * |a| ≤ z.im) :
    recipCauchyInv (Measure.dirac a) z = z + (a : ℂ) := by
  have hmem : z + (a : ℂ) ∈ Metric.closedBall z (z.im / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs]; linarith
  have hu : ∃! w, w ∈ Metric.closedBall z (z.im / 4) ∧
      recipCauchyTransform (Measure.dirac a) w = z :=
    ⟨z + a, ⟨hmem, by rw [recipCauchyTransform_dirac]; ring⟩,
      fun w ⟨_, hw⟩ ↦ by rw [recipCauchyTransform_dirac] at hw; linear_combination hw⟩
  exact recipCauchyInv_eq_of_mem_closedBall hz hu hmem (by rw [recipCauchyTransform_dirac]; ring)

/-- The Voiculescu transform of a Dirac point mass `δ_a` equals `a` on
`{z | 0 < Im z ∧ 4 * |a| ≤ Im z}`. -/
theorem voiculescuTransform_dirac (a : ℝ) {z : ℂ} (hz : 0 < z.im) (ha : 4 * |a| ≤ z.im) :
    voiculescuTransform (Measure.dirac a) z = (a : ℂ) := by
  rw [voiculescuTransform_def, recipCauchyInv_dirac a hz ha]; ring

/-- For the Dirac point mass at `0`, `recipCauchyInv (Measure.dirac 0) z = z`. -/
@[simp, grind =]
theorem recipCauchyInv_dirac_zero (z : ℂ) : recipCauchyInv (Measure.dirac 0) z = z := by
  by_cases hz : 0 < z.im
  · simpa using recipCauchyInv_dirac 0 hz (by simpa using hz.le)
  · exact recipCauchyInv_of_im_nonpos _ (not_lt.mp hz)

/-- For the Dirac point mass at `0`, `voiculescuTransform (Measure.dirac 0) z = 0`. -/
@[simp, grind =]
theorem voiculescuTransform_dirac_zero (z : ℂ) : voiculescuTransform (Measure.dirac 0) z = 0 := by
  rw [voiculescuTransform_def, recipCauchyInv_dirac_zero, sub_self]

/-- For the Dirac point mass at `0`, `rTransform (Measure.dirac 0) z = 0`. -/
@[simp, grind =]
theorem rTransform_dirac_zero (z : ℂ) : rTransform (Measure.dirac 0) z = 0 := by
  rw [rTransform_def, voiculescuTransform_dirac_zero]

/-- Translation covariance of the Voiculescu transform on truncated Stolz cones:
`φ_{μ * δ_a}(z) = φ_μ(z) + a`. -/
theorem voiculescuTransform_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (μ.map (fun x : ℝ ↦ x + a)) z = voiculescuTransform μ z + a := by
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x + a)) :=
    ⟨by rw [Measure.map_apply (measurable_add_const a) .univ]; simp⟩
  obtain ⟨β₁, hβ₁, hK₁, _, hspec₁⟩ := exists_cone_recipCauchyInv_setup μ hα
    (by positivity : 0 < 1 / (8 * (α + 2)))
  obtain ⟨β₂, _, _, _, hspec₂⟩ :=
    exists_cone_recipCauchyInv_setup (μ.map (fun x : ℝ ↦ x + a)) hα one_pos
  let β := max (max β₁ β₂) (8 * |a| + 1)
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hz₁ := uhpTruncCone_mono le_rfl (le_trans (le_max_left _ _) (le_max_left _ _)) hβ.le hz
  have hz₂ := uhpTruncCone_mono le_rfl (le_trans (le_max_right _ _) (le_max_left _ _)) hβ.le hz
  obtain ⟨_, hw_ball, hw_big, hw_eq⟩ := hspec₁ z hz₁
  let w := recipCauchyInv μ z
  have hwz_le : ‖w - z‖ ≤ z.im / 8 := by
    have h1 : w - z = selfEnergy μ w := by
      rw [recipCauchyTransform_eq_sub_selfEnergy] at hw_eq; linear_combination hw_eq
    have hα2 : α + 2 ≠ 0 := by linarith
    rw [h1, show z.im / 8 = (1 / 8) * z.im by ring]
    exact norm_selfEnergy_le_of_div_le hα hβ₁.le (by norm_num : (0 : ℝ) ≤ 1 / 8) hz₁ hw_ball
      (by linarith [hw_big.1]) ((hK₁ w hw_big).trans_eq (by field_simp))
  have hmem : w + a ∈ Metric.closedBall z (z.im / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show w + a - z = (w - z) + a by ring]
    calc ‖(w - z) + (a : ℂ)‖ ≤ ‖w - z‖ + |a| := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (w - z) (a : ℂ)
      _ ≤ z.im / 4 := by linarith [lt_of_le_of_lt (le_max_right _ _) hz.1]
  rw [voiculescuTransform_def, voiculescuTransform_def,
    recipCauchyInv_eq_of_mem_closedBall (hβ.trans hz.1) (hspec₂ z hz₂).1 hmem
      (by rw [recipCauchyTransform_map_add_const, add_sub_cancel_right]; exact hw_eq)]
  ring

/-- Scaling covariance of the Voiculescu transform under positive dilation `c > 0`. -/
theorem voiculescuTransform_map_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (μ.map (fun x : ℝ ↦ c * x)) z =
        (c : ℂ) * voiculescuTransform μ (z / c) := by
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul c) .univ]; simp⟩
  obtain ⟨β₁, hβ₁, _, _, hspec₁⟩ := exists_cone_recipCauchyInv_setup μ hα one_pos
  obtain ⟨β₂, _, _, _, hspec₂⟩ :=
    exists_cone_recipCauchyInv_setup (μ.map (fun x : ℝ ↦ c * x)) hα one_pos
  let β := max (c * β₁) β₂; have hβ : 0 < β := lt_of_lt_of_le (mul_pos hc hβ₁) (le_max_left _ _)
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hzc_im : (z / (c : ℂ)).im = z.im / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]; ring
  have hzc_re : (z / (c : ℂ)).re = z.re / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
  have hzc_cone : z / c ∈ uhpTruncCone α β₁ :=
    ⟨by rw [hzc_im, lt_div_iff₀ hc]; linarith [lt_of_le_of_lt (le_max_left (c * β₁) β₂) hz.1],
     by rw [hzc_re, hzc_im, abs_div, abs_of_pos hc, mul_div_assoc',
          div_lt_div_iff_of_pos_right hc]; exact hz.2⟩
  have hz₂ := uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz
  have hball₁ := (hspec₁ _ hzc_cone).2.1; have hFeq₁ := (hspec₁ _ hzc_cone).2.2.2
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hmem : (c : ℂ) * recipCauchyInv μ (z / c) ∈ Metric.closedBall z (z.im / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hball₁ ⊢; rw [hzc_im] at hball₁
    rw [show (c : ℂ) * recipCauchyInv μ (z / c) - z =
        (c : ℂ) * (recipCauchyInv μ (z / c) - z / c) by field_simp [hc0],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hball₁ hc.le).trans_eq (by field_simp [hc.ne'])
  rw [voiculescuTransform_def, voiculescuTransform_def,
    recipCauchyInv_eq_of_mem_closedBall (hβ.trans hz.1) (hspec₂ z hz₂).1 hmem
      (by rw [recipCauchyTransform_map_mul _ hc.ne', mul_div_cancel_left₀ _ hc0, hFeq₁]
          field_simp [hc0])]
  field_simp [hc0]

/-- Scaling covariance of the Voiculescu transform under negative dilation `c < 0`. -/
theorem voiculescuTransform_map_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : c < 0) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ z ∈ uhpTruncCone α β,
      voiculescuTransform (μ.map (fun x : ℝ ↦ c * x)) z =
        (c : ℂ) * conj (voiculescuTransform μ (conj (z / c))) := by
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul c) .univ]; simp⟩
  obtain ⟨β₁, hβ₁, _, _, hspec₁⟩ := exists_cone_recipCauchyInv_setup μ hα one_pos
  obtain ⟨β₂, _, _, _, hspec₂⟩ :=
    exists_cone_recipCauchyInv_setup (μ.map (fun x : ℝ ↦ c * x)) hα one_pos
  have hc_neg : 0 < -c := neg_pos.2 hc
  let β := max ((-c) * β₁) β₂
  have hβ : 0 < β := lt_of_lt_of_le (mul_pos hc_neg hβ₁) (le_max_left _ _)
  refine ⟨β, hβ, fun z hz ↦ ?_⟩
  have hzc_im : (conj (z / (c : ℂ))).im = z.im / (-c) := by
    rw [Complex.conj_im, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    ring
  have hzc_re : (conj (z / (c : ℂ))).re = z.re / c := by
    rw [Complex.conj_re, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    ring
  have hzc_cone : conj (z / c) ∈ uhpTruncCone α β₁ :=
    ⟨by rw [hzc_im, lt_div_iff₀ hc_neg]
        linarith [lt_of_le_of_lt (le_max_left ((-c) * β₁) β₂) hz.1],
     by rw [hzc_re, hzc_im, abs_div, abs_of_neg hc, mul_div_assoc',
          div_lt_div_iff_of_pos_right hc_neg]; exact hz.2⟩
  have hz₂ := uhpTruncCone_mono le_rfl (le_max_right _ _) hβ.le hz
  have hball₁ := (hspec₁ _ hzc_cone).2.1; have hFeq₁ := (hspec₁ _ hzc_cone).2.2.2
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne
  let w := (c : ℂ) * conj (recipCauchyInv μ (conj (z / c)))
  have hmem : w ∈ Metric.closedBall z (z.im / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hball₁ ⊢; rw [hzc_im] at hball₁
    have hdiff : w - z = (c : ℂ) * conj (recipCauchyInv μ (conj (z / c)) - conj (z / c)) := by
      dsimp [w]; rw [map_sub, Complex.conj_conj]; field_simp [hc0]
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hc, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hball₁ hc_neg.le).trans_eq (by field_simp [hc.ne])
  have hFeq : recipCauchyTransform (μ.map (fun x : ℝ ↦ c * x)) w = z := by
    rw [recipCauchyTransform_map_mul _ hc.ne]
    simp only [w, mul_div_cancel_left₀ _ hc0, recipCauchyTransform_conj, hFeq₁, Complex.conj_conj]
    field_simp [hc0]
  rw [voiculescuTransform_def, voiculescuTransform_def,
    recipCauchyInv_eq_of_mem_closedBall (hβ.trans hz.1) (hspec₂ z hz₂).1 hmem hFeq,
    map_sub, Complex.conj_conj]
  dsimp [w]; field_simp [hc0]

end ProbabilityTheory
