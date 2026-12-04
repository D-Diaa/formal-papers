/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.LayerCake
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Monotonicity under Convolution and Universal Density Bounds

This module studies radially decreasing functions valued in `ℝ≥0∞` and `ℝ` on finite-dimensional
real inner product spaces, proving that radial monotonicity is preserved under Lebesgue and
Bochner convolution, extending this to iterated convolutions and sums of independent random
vectors, and deriving universal pointwise and ball-integral upper bounds for normalized radially
decreasing densities.

## Main declarations

* `MeasureTheory.IsRadiallyDecreasingENNReal`: radial decreasing predicate for `ℝ≥0∞`-valued
  functions, with `_def`/`_iff` API, lift from real-valued `IsRadiallyDecreasing`, Borel
  measurability, ball indicators, and linear-isometry invariance.
* `MeasureTheory.isRadiallyDecreasingENNReal_lconvolution`,
  `MeasureTheory.isRadiallyDecreasing_convolution`,
  `MeasureTheory.isRadiallyDecreasing_convolution_real`: preservation of radial monotonicity under
  Lebesgue convolution (`f ⋆ₗ[μ] g`) and real Bochner convolution against an additive Haar measure.
* `MeasureTheory.hasLaw_add_withDensity_lconvolution`, `MeasureTheory.iterLConvolution`,
  `MeasureTheory.isRadiallyDecreasingENNReal_iterLConvolution`,
  `MeasureTheory.hasLaw_sum_withDensity_iterLConvolution`: convolution-density law of sums of
  independent random vectors and iterated convolutions of i.i.d. sums.
* `MeasureTheory.IsRadiallyDecreasingENNReal.le_inv_volume_closedBall`,
  `MeasureTheory.IsRadiallyDecreasingENNReal.lintegral_closedBall_le_origin`,
  `MeasureTheory.IsRadiallyDecreasingENNReal.lintegral_closedBall_le_ratio_pow`,
  `MeasureTheory.IsRadiallyDecreasingENNReal.le_three_div_four_pi_norm_cube`,
  `MeasureTheory.IsRadiallyDecreasing.le_three_div_four_pi_norm_cube`,
  `MeasureTheory.IsRadiallyDecreasingENNReal.lintegral_closedBall_le_inv_cube`,
  `MeasureTheory.IsRadiallyDecreasingENNReal.lintegral_closedBall_one_le_inv_cube`:
  universal pointwise and ball-integral upper bounds for normalized radially decreasing densities
  in general dimension and in `EuclideanSpace ℝ (Fin 3)`.
* `MeasureTheory.exists_not_isRadiallyDecreasingENNReal`,
  `MeasureTheory.exists_isRadiallyDecreasingENNReal_lconvolution_witness`:
  concrete non-tautology and non-vacuity witnesses.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set Topology PaperLib.MeasureTheory
open scoped Convolution ENNReal NNReal ProbabilityTheory

/-! ### Radially decreasing `ℝ≥0∞`-valued functions -/

section RadiallyDecreasingENNReal

variable {E : Type*}

/-- A function `φ : E → ℝ≥0∞` on a space with a norm is *radially decreasing* if `‖x‖ ≤ ‖y‖`
implies `φ y ≤ φ x`. -/
def IsRadiallyDecreasingENNReal [Norm E] (φ : E → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x

theorem isRadiallyDecreasingENNReal_def [Norm E] (φ : E → ℝ≥0∞) :
    IsRadiallyDecreasingENNReal φ ↔ ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x := Iff.rfl

@[simp, grind =]
theorem isRadiallyDecreasingENNReal_iff [Norm E] {φ : E → ℝ≥0∞} :
    IsRadiallyDecreasingENNReal φ ↔ ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x := Iff.rfl

/-- A radially decreasing `ℝ≥0∞`-valued function depends only on the norm. -/
theorem IsRadiallyDecreasingENNReal.eq_of_norm_eq [Norm E] {φ : E → ℝ≥0∞}
    (hφ : IsRadiallyDecreasingENNReal φ) {x y : E} (h : ‖x‖ = ‖y‖) : φ x = φ y :=
  le_antisymm (hφ h.ge) (hφ h.le)

/-- Lifting a real-valued radially decreasing function via `ENNReal.ofReal` preserves radial
monotonicity. -/
theorem IsRadiallyDecreasing.ofReal [Norm E] {φ : E → ℝ} (hφ : IsRadiallyDecreasing φ) :
    IsRadiallyDecreasingENNReal (fun x ↦ ENNReal.ofReal (φ x)) := fun _ _ hxy ↦
  ENNReal.ofReal_le_ofReal ((isRadiallyDecreasing_def φ).mp hφ hxy)

/-- A constant multiple of the indicator of a centered open ball is radially decreasing. -/
theorem IsRadiallyDecreasingENNReal.indicator_ball [SeminormedAddCommGroup E] (r : ℝ)
    (c : ℝ≥0∞) : IsRadiallyDecreasingENNReal ((ball (0 : E) r).indicator fun _ ↦ c) := by
  intro x y hxy
  by_cases hy : y ∈ ball (0 : E) r
  · rw [indicator_of_mem hy, indicator_of_mem (mem_ball_zero_iff.mpr (hxy.trans_lt
      (mem_ball_zero_iff.mp hy)))]
  · rw [indicator_of_notMem hy]; exact zero_le

/-- A constant multiple of the indicator of a centered closed ball is radially decreasing. -/
theorem IsRadiallyDecreasingENNReal.indicator_closedBall [SeminormedAddCommGroup E] (r : ℝ)
    (c : ℝ≥0∞) : IsRadiallyDecreasingENNReal ((closedBall (0 : E) r).indicator fun _ ↦ c) := by
  intro x y hxy
  by_cases hy : y ∈ closedBall (0 : E) r
  · rw [indicator_of_mem hy, indicator_of_mem (mem_closedBall_zero_iff.mpr (hxy.trans
      (mem_closedBall_zero_iff.mp hy)))]
  · rw [indicator_of_notMem hy]; exact zero_le

/-- Precomposition with a linear isometry equivalence preserves radial monotonicity. -/
theorem IsRadiallyDecreasingENNReal.comp_linearIsometryEquiv {𝕜 : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {φ : E → ℝ≥0∞}
    (hφ : IsRadiallyDecreasingENNReal φ) (U : E ≃ₗᵢ[𝕜] E) :
    IsRadiallyDecreasingENNReal (φ ∘ U) := fun _ _ hxy ↦
  hφ (by simpa only [LinearIsometryEquiv.norm_map] using hxy)

/-- Every strict superlevel set `{z | c < φ z}` of a radially decreasing `ℝ≥0∞`-valued function
is empty, `univ`, a centered open ball, or a centered closed ball. -/
private lemma superlevelENNReal_eq_ball_or_closedBall_or_univ [NormedAddCommGroup E]
    {φ : E → ℝ≥0∞} (hφ : IsRadiallyDecreasingENNReal φ) (c : ℝ≥0∞) :
    {z : E | c < φ z} = ∅ ∨ {z : E | c < φ z} = univ ∨
      ∃ R ≥ 0, {z : E | c < φ z} = ball (0 : E) R ∨
        {z : E | c < φ z} = closedBall (0 : E) R := by
  let S : Set E := {z : E | c < φ z}
  by_cases hempty : S = ∅
  · exact Or.inl hempty
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  by_cases hbdd : BddAbove (norm '' S)
  · right; right
    set R : ℝ := sSup (norm '' S)
    have hR_nonneg : 0 ≤ R := by
      obtain ⟨z₀, hz₀⟩ := hne
      exact (norm_nonneg z₀).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
    have hball_sub : ball (0 : E) R ⊆ S := fun w hw ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ :=
        exists_lt_of_lt_csSup (hne.image norm) (mem_ball_zero_iff.mp hw)
      exact lt_of_lt_of_le (show c < φ z from hz) (hφ hwz.le)
    have hsub_closed : S ⊆ closedBall (0 : E) R := fun w hw ↦
      mem_closedBall_zero_iff.mpr (le_csSup hbdd ⟨w, hw, rfl⟩)
    refine ⟨R, hR_nonneg, ?_⟩
    by_cases hsph : ∃ w ∈ sphere (0 : E) R, w ∈ S
    · right
      obtain ⟨w₀, hw₀_sph, hw₀_S⟩ := hsph
      refine Subset.antisymm hsub_closed fun w hw ↦ lt_of_lt_of_le (show c < φ w₀ from hw₀_S)
        (hφ ((mem_closedBall_zero_iff.mp hw).trans_eq (mem_sphere_zero_iff_norm.mp hw₀_sph).symm))
    · left
      push Not at hsph
      refine Subset.antisymm (fun w hw ↦ mem_ball_zero_iff.mpr (lt_of_le_of_ne
        (mem_closedBall_zero_iff.mp (hsub_closed hw))
        fun heq ↦ hsph w (mem_sphere_zero_iff_norm.mpr heq) hw)) hball_sub
  · right; left
    rw [not_bddAbove_iff] at hbdd
    exact eq_univ_of_forall fun w ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := hbdd ‖w‖
      exact lt_of_lt_of_le (show c < φ z from hz) (hφ hwz.le)

/-- Every radially decreasing `ℝ≥0∞`-valued function on a normed space with Borel `σ`-algebra is
Borel measurable. -/
theorem IsRadiallyDecreasingENNReal.measurable [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {φ : E → ℝ≥0∞} (hφ : IsRadiallyDecreasingENNReal φ) : Measurable φ := by
  refine measurable_of_Ioi fun c ↦ ?_
  change MeasurableSet {z : E | c < φ z}
  rcases superlevelENNReal_eq_ball_or_closedBall_or_univ hφ c with h | h | ⟨R, _, h | h⟩
  · exact h ▸ MeasurableSet.empty
  · exact h ▸ MeasurableSet.univ
  · exact h ▸ measurableSet_ball
  · exact h ▸ measurableSet_closedBall

end RadiallyDecreasingENNReal

/-! ### Lebesgue convolution and radial monotonicity preservation -/

section LConvolutionBasic

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- On an additive commutative group, Lebesgue convolution takes the difference form
`(f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (x - y) ∂μ`. -/
theorem lconvolution_eq_lintegral_sub (f g : G → ℝ≥0∞) (μ : Measure G) (x : G) :
    (f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (x - y) ∂μ := by
  rw [lconvolution_def]
  refine lintegral_congr fun y ↦ ?_
  rw [sub_eq_neg_add]

/-- Total mass of a Lebesgue convolution against an `SFinite` left-invariant measure is the
product of the total masses. -/
theorem lintegral_lconvolution [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (f ⋆ₗ[μ] g) x ∂μ = (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  simp_rw [lconvolution_def]
  have hmeas : Measurable (fun p : G × G ↦ f p.2 * g (-p.2 + p.1)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_snd.neg.add measurable_fst))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner (y : G) : ∫⁻ x, f y * g (-y + x) ∂μ = f y * ∫⁻ x, g x ∂μ := by
    have hg' : Measurable (fun x : G ↦ g (-y + x)) := hg.comp (measurable_const_add (-y))
    rw [lintegral_const_mul _ hg', lintegral_add_left_eq_self g (-y)]
  simp_rw [hinner]
  exact lintegral_mul_const _ hf

end LConvolutionBasic

section RadialConvolutionPreservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Monotonicity of superlevel-set intersection volume for radially decreasing functions. -/
private lemma measure_superlevel_inter_anti (μ : Measure E) [μ.IsAddHaarMeasure]
    {x x' : E} (hxx' : ‖x‖ ≤ ‖x'‖) {S T : Set E}
    (hS : S = ∅ ∨ S = univ ∨ ∃ R ≥ 0, S = ball (0 : E) R ∨ S = closedBall (0 : E) R)
    (hT : T = ∅ ∨ T = univ ∨ ∃ r ≥ 0, T = ball (0 : E) r ∨ T = closedBall (0 : E) r) :
    μ (((fun z ↦ x' - z) ⁻¹' S) ∩ T) ≤ μ (((fun z ↦ x - z) ⁻¹' S) ∩ T) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim x' x]
  have hpre_ball (c : E) (R : ℝ) : (fun z ↦ c - z) ⁻¹' ball (0 : E) R = ball c R := by
    ext z; simp [mem_ball, dist_eq_norm, norm_sub_rev]
  have hpre_closed (c : E) (R : ℝ) : (fun z ↦ c - z) ⁻¹' closedBall (0 : E) R = closedBall c R := by
    ext z; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hball_T (R : ℝ) : μ (ball x' R ∩ T) ≤ μ (ball x R ∩ T) := by
    rcases hT with rfl | rfl | ⟨r, _, rfl | rfl⟩
    · simp
    · simp [μ.addHaar_ball_center x', μ.addHaar_ball_center x]
    · exact measure_ball_inter_ball_anti μ hxx' R r
    · have hae : closedBall (0 : E) r =ᵐ[μ] ball (0 : E) r :=
        Measure.addHaar_closedBall_ae_eq_ball μ 0 r
      rw [measure_congr (EventuallyEqSet.inter (.refl _ _) hae),
        measure_congr (EventuallyEqSet.inter (.refl _ _) hae)]
      exact measure_ball_inter_ball_anti μ hxx' R r
  rcases hS with rfl | rfl | ⟨R, _, rfl | rfl⟩
  · simp
  · simp
  · rw [hpre_ball, hpre_ball]; exact hball_T R
  · rw [hpre_closed, hpre_closed,
      measure_congr (EventuallyEqSet.inter (Measure.addHaar_closedBall_ae_eq_ball μ x' R)
        (.refl _ _)),
      measure_congr (EventuallyEqSet.inter (Measure.addHaar_closedBall_ae_eq_ball μ x R)
        (.refl _ _))]
    exact hball_T R

/-- **Preservation of radial monotonicity under Lebesgue convolution.**
If `f, g : E → ℝ≥0∞` are radially decreasing on a finite-dimensional real inner product space
with additive Haar measure `μ`, then `f ⋆ₗ[μ] g` is radially decreasing. -/
theorem isRadiallyDecreasingENNReal_lconvolution (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ≥0∞} (hf : IsRadiallyDecreasingENNReal f) (hg : IsRadiallyDecreasingENNReal g) :
    IsRadiallyDecreasingENNReal (f ⋆ₗ[μ] g) := by
  intro x x' hxx'
  rw [lconvolution_eq_lintegral_sub, lconvolution_eq_lintegral_sub]
  have hf_meas : Measurable f := hf.measurable
  have hg_meas (c : E) : Measurable (fun y : E ↦ g (c - y)) :=
    hg.measurable.comp (measurable_const.sub measurable_id)
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf_meas.aemeasurable
      (hg_meas x').aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf_meas.aemeasurable
      (hg_meas x).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have hset_g (c : E) : {y : E | ENNReal.ofReal s < g (c - y)} =
      (fun z ↦ c - z) ⁻¹' {w : E | ENNReal.ofReal s < g w} := rfl
  rw [hset_g x', hset_g x, inter_comm, inter_comm {y : E | ENNReal.ofReal t < f y}]
  exact measure_superlevel_inter_anti μ hxx'
    (superlevelENNReal_eq_ball_or_closedBall_or_univ hg (ENNReal.ofReal s))
    (superlevelENNReal_eq_ball_or_closedBall_or_univ hf (ENNReal.ofReal t))

/-- **Preservation of radial monotonicity under real Bochner convolution.**
For nonnegative radially decreasing `f, g : E → ℝ` whose convolution exists everywhere,
`f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g` is radially decreasing. -/
theorem isRadiallyDecreasing_convolution (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_rd : IsRadiallyDecreasing f) (hg_rd : IsRadiallyDecreasing g)
    (hfg : ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) μ) :
    IsRadiallyDecreasing (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) := by
  rw [isRadiallyDecreasing_def]
  intro x x' hxx'
  have hnn : 0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) x := by
    rw [convolution_def]
    exact integral_nonneg fun y ↦ mul_nonneg (hf_nn y) (hg_nn (x - y))
  have hle := isRadiallyDecreasingENNReal_lconvolution μ (IsRadiallyDecreasing.ofReal hf_rd)
    (IsRadiallyDecreasing.ofReal hg_rd) hxx'
  rw [lconvolution_ofReal_apply_eq_ofReal_convolution hf_nn hg_nn x' (hfg x'),
    lconvolution_ofReal_apply_eq_ofReal_convolution hf_nn hg_nn x (hfg x)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle

/-- Real-integral form of radial monotonicity preservation under convolution: if `f, g : E → ℝ`
are nonnegative and radially decreasing and `y ↦ f y * g (x - y)` is integrable for every `x`,
then `x ↦ ∫ y, f y * g (x - y) ∂μ` is radially decreasing. -/
theorem isRadiallyDecreasing_convolution_real (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_rd : IsRadiallyDecreasing f) (hg_rd : IsRadiallyDecreasing g)
    (hfg : ∀ x, Integrable (fun y ↦ f y * g (x - y)) μ) :
    IsRadiallyDecreasing (fun x ↦ ∫ y, f y * g (x - y) ∂μ) := by
  have hconv : (fun x ↦ ∫ y, f y * g (x - y) ∂μ) = f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g := by
    ext x
    rw [convolution_def]
    rfl
  rw [hconv]
  exact isRadiallyDecreasing_convolution μ hf_nn hg_nn hf_rd hg_rd hfg

end RadialConvolutionPreservation

/-! ### Independent sums and iterated Lebesgue convolutions -/

section IteratedConvolution

variable {G : Type*} [MeasurableSpace G]

/-- Iterated Lebesgue self-convolution of `f : G → ℝ≥0∞` with respect to `μ`:
`iterLConvolution μ f 0 = f` and `iterLConvolution μ f (n + 1) = iterLConvolution μ f n ⋆ₗ[μ] f`.
Thus `iterLConvolution μ f (m - 1)` is the `m`-fold convolution density for `m ≥ 1`. -/
def iterLConvolution [Add G] [Neg G] (μ : Measure G) (f : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => f
  | n + 1 => iterLConvolution μ f n ⋆ₗ[μ] f

theorem iterLConvolution_def [Add G] [Neg G] (μ : Measure G) (f : G → ℝ≥0∞) :
    iterLConvolution μ f =
      Nat.rec f (fun _ acc ↦ acc ⋆ₗ[μ] f) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun h ↦ h ⋆ₗ[μ] f) ih

@[simp, grind =]
theorem iterLConvolution_zero [Add G] [Neg G] (μ : Measure G) (f : G → ℝ≥0∞) :
    iterLConvolution μ f 0 = f := by rfl

@[simp, grind =]
theorem iterLConvolution_succ [Add G] [Neg G] (μ : Measure G) (f : G → ℝ≥0∞) (n : ℕ) :
    iterLConvolution μ f (n + 1) = iterLConvolution μ f n ⋆ₗ[μ] f := by rfl

/-- Iterated Lebesgue convolution preserves measurability. -/
theorem measurable_iterLConvolution [Add G] [Neg G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] {f : G → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (iterLConvolution μ f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact measurable_lconvolution μ ih hf

/-- The total mass of the `n`-th iterated convolution is `(∫⁻ f ∂μ) ^ (n + 1)`. -/
theorem lintegral_iterLConvolution [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] {f : G → ℝ≥0∞} (hf : Measurable f)
    (n : ℕ) :
    ∫⁻ x, iterLConvolution μ f n x ∂μ = (∫⁻ x, f x ∂μ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterLConvolution_succ, lintegral_lconvolution (measurable_iterLConvolution hf n) hf, ih,
      ← pow_succ]

/-- The sum of two independent random vectors with densities `f` and `g` with respect to an
`SFinite` left-invariant measure `μ` has density `f ⋆ₗ[μ] g`. -/
theorem hasLaw_add_withDensity_lconvolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (μ.withDensity g)] {X Y : Ω → G}
    (hXY : ProbabilityTheory.IndepFun X Y P)
    (hX : ProbabilityTheory.HasLaw X (μ.withDensity f) P)
    (hY : ProbabilityTheory.HasLaw Y (μ.withDensity g) P) :
    ProbabilityTheory.HasLaw (X + Y) (μ.withDensity (f ⋆ₗ[μ] g)) P := by
  rw [← conv_withDensity_eq_lconvolution hf hg]
  exact hXY.hasLaw_add hX hY

/-- The partial sum `∑ s ∈ Finset.range m, V s` (`m ≥ 1`) of i.i.d. random vectors with common
density `f` with respect to an `SFinite` left-invariant measure `μ` has density
`iterLConvolution μ f (m - 1)`. -/
theorem hasLaw_sum_withDensity_iterLConvolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] {f : G → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] {V : ℕ → Ω → G}
    (hV_indep : ProbabilityTheory.iIndepFun V P)
    (hV_law : ∀ s, ProbabilityTheory.HasLaw (V s) (μ.withDensity f) P)
    {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ s ∈ Finset.range m, V s ω)
      (μ.withDensity (iterLConvolution μ f (m - 1))) P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  simp only [Nat.add_sub_cancel]
  have hmass : ∫⁻ x, f x ∂μ = 1 := by
    have h1 := measure_univ (μ := μ.withDensity f)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  induction n with
  | zero =>
    simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, iterLConvolution_zero]
      using hV_law 0
  | succ n ih =>
    have hprob_n : IsProbabilityMeasure (μ.withDensity (iterLConvolution μ f n)) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_iterLConvolution hf n, hmass, one_pow]
    have hind : ProbabilityTheory.IndepFun (fun ω ↦ ∑ s ∈ Finset.range (n + 1), V s ω)
        (V (n + 1)) P := by
      have h := hV_indep.indepFun_finsetSum_of_notMem₀ (fun s ↦ (hV_law s).aemeasurable)
        (Finset.notMem_range_self (n := n + 1))
      have hsum : (∑ j ∈ Finset.range (n + 1), V j) =
          fun ω ↦ ∑ s ∈ Finset.range (n + 1), V s ω := by
        ext ω; exact Finset.sum_apply ω (Finset.range (n + 1)) V
      rwa [hsum] at h
    have hsum_eq : (fun ω ↦ ∑ s ∈ Finset.range (n + 1 + 1), V s ω) =
        (fun ω ↦ ∑ s ∈ Finset.range (n + 1), V s ω) + V (n + 1) := by
      ext ω
      rw [Finset.sum_range_succ, Pi.add_apply]
    rw [hsum_eq, iterLConvolution_succ]
    exact hasLaw_add_withDensity_lconvolution (measurable_iterLConvolution hf n) hf hind ih
      (hV_law (n + 1))

end IteratedConvolution

section IteratedRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Iterated Lebesgue convolution preserves radial decreasing monotonicity. -/
theorem isRadiallyDecreasingENNReal_iterLConvolution (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : IsRadiallyDecreasingENNReal f) (n : ℕ) :
    IsRadiallyDecreasingENNReal (iterLConvolution μ f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact isRadiallyDecreasingENNReal_lconvolution μ ih hf

end IteratedRadial

/-! ### Universal radial density bounds -/

section UniversalBounds

variable {E : Type*}

/-- **Universal pointwise radial density bound.**
If `φ : E → ℝ≥0∞` is radially decreasing and `∫⁻ y, φ y ∂μ ≤ 1`, then
`φ x ≤ (μ (closedBall 0 ‖x‖))⁻¹` for every `x : E`. -/
theorem IsRadiallyDecreasingENNReal.le_inv_volume_closedBall [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {φ : E → ℝ≥0∞}
    (hφ : IsRadiallyDecreasingENNReal φ) (hφ_le : ∫⁻ y, φ y ∂μ ≤ 1) (x : E) :
    φ x ≤ (μ (closedBall (0 : E) ‖x‖))⁻¹ := by
  have hmul : φ x * μ (closedBall (0 : E) ‖x‖) ≤ 1 := by
    calc φ x * μ (closedBall (0 : E) ‖x‖)
        = ∫⁻ _ in closedBall (0 : E) ‖x‖, φ x ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in closedBall (0 : E) ‖x‖, φ y ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun y hy ↦
            hφ (mem_closedBall_zero_iff.mp hy)
      _ ≤ ∫⁻ y, φ y ∂μ := setLIntegral_le_lintegral _ _
      _ ≤ 1 := hφ_le
  rcases eq_or_ne (μ (closedBall (0 : E) ‖x‖)) 0 with h0 | h0
  · rw [h0, ENNReal.inv_zero]; exact le_top
  rcases eq_or_ne (μ (closedBall (0 : E) ‖x‖)) ⊤ with htop | htop
  · rw [htop, ENNReal.inv_top]
    by_contra hne
    have hpos : φ x ≠ 0 := fun hz ↦ hne (by rw [hz])
    rw [htop, ENNReal.mul_top hpos] at hmul
    exact ENNReal.not_top_le_coe hmul
  · exact ENNReal.le_inv_iff_mul_le.mpr hmul

/-- **Centering maximizes ball mass for radially decreasing functions.**
If `φ : E → ℝ≥0∞` is radially decreasing on a finite-dimensional real inner product space with
additive Haar measure `μ`, then `∫⁻ y in closedBall x r, φ y ∂μ ≤ ∫⁻ y in closedBall 0 r, φ y ∂μ`
for all `x : E` and `r : ℝ`. -/
theorem IsRadiallyDecreasingENNReal.lintegral_closedBall_le_origin [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → ℝ≥0∞}
    (hφ : IsRadiallyDecreasingENNReal φ) (x : E) (r : ℝ) :
    ∫⁻ y in closedBall x r, φ y ∂μ ≤ ∫⁻ y in closedBall (0 : E) r, φ y ∂μ := by
  let g : E → ℝ≥0∞ := (closedBall (0 : E) r).indicator 1
  have hg_rd : IsRadiallyDecreasingENNReal g :=
    IsRadiallyDecreasingENNReal.indicator_closedBall r 1
  have hconv_eq (c : E) : (φ ⋆ₗ[μ] g) c = ∫⁻ y in closedBall c r, φ y ∂μ := by
    rw [lconvolution_eq_lintegral_sub, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    have hmem : c - y ∈ closedBall (0 : E) r ↔ y ∈ closedBall c r := by
      simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hy : y ∈ closedBall c r
    · simp [g, indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
    · simp [g, indicator_of_notMem (fun h ↦ hy (hmem.mp h)), indicator_of_notMem hy]
  rw [← hconv_eq x, ← hconv_eq 0]
  exact isRadiallyDecreasingENNReal_lconvolution μ hφ hg_rd (by simp [norm_nonneg])

/-- **General-dimension ball-integral upper bound.**
If `φ : E → ℝ≥0∞` is radially decreasing on a finite-dimensional real normed space with additive
Haar measure `μ`, `∫⁻ y, φ y ∂μ ≤ 1`, and `r < ‖x‖`, then
`∫⁻ y in closedBall x r, φ y ∂μ ≤ ENNReal.ofReal ((r / (‖x‖ - r)) ^ finrank ℝ E)`. -/
theorem IsRadiallyDecreasingENNReal.lintegral_closedBall_le_ratio_pow [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ≥0∞}
    (hφ : IsRadiallyDecreasingENNReal φ) (hφ_le : ∫⁻ y, φ y ∂μ ≤ 1)
    {x : E} {r : ℝ} (hrx : r < ‖x‖) :
    ∫⁻ y in closedBall x r, φ y ∂μ ≤ ENNReal.ofReal ((r / (‖x‖ - r)) ^ finrank ℝ E) := by
  by_cases hr : r ≤ 0
  · rcases lt_or_eq_of_le hr with hneg | rfl
    · rw [closedBall_eq_empty.mpr hneg, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    · have : Nontrivial E := ⟨⟨x, 0, norm_pos_iff.mp hrx⟩⟩
      rw [closedBall_zero, Measure.restrict_singleton, measure_singleton, zero_smul,
        lintegral_zero_measure]
      exact zero_le
  push Not at hr
  have hx_pos : 0 < ‖x‖ := hr.trans hrx
  have hs_pos : 0 < ‖x‖ - r := sub_pos.mpr hrx
  set s : ℝ := ‖x‖ - r
  set z : E := (s / ‖x‖) • x
  have hz_norm : ‖z‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos.le hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']
  have hpoint (y : E) (hy : y ∈ closedBall x r) : φ y ≤ (μ (closedBall (0 : E) s))⁻¹ := by
    have hdist : ‖x - y‖ ≤ r := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
    have hnorm : s ≤ ‖y‖ := by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      linarith
    calc φ y ≤ φ z := hφ (hz_norm.trans_le hnorm)
      _ ≤ (μ (closedBall (0 : E) ‖z‖))⁻¹ := hφ.le_inv_volume_closedBall hφ_le z
      _ = (μ (closedBall (0 : E) s))⁻¹ := by rw [hz_norm]
  have hball1_pos : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ (0 : E) zero_lt_one).ne'
  have hball1_fin : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hs_pow_pos : 0 < s ^ finrank ℝ E := pow_pos hs_pos _
  have hs_ne0 : ENNReal.ofReal (s ^ finrank ℝ E) ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pow_pos).ne'
  calc ∫⁻ y in closedBall x r, φ y ∂μ
      ≤ ∫⁻ _ in closedBall x r, (μ (closedBall (0 : E) s))⁻¹ ∂μ :=
        setLIntegral_mono' measurableSet_closedBall hpoint
    _ = (μ (closedBall (0 : E) s))⁻¹ * μ (closedBall x r) := setLIntegral_const _ _
    _ = (ENNReal.ofReal (s ^ finrank ℝ E))⁻¹ * ENNReal.ofReal (r ^ finrank ℝ E) := by
        rw [μ.addHaar_closedBall (0 : E) hs_pos.le, μ.addHaar_closedBall x hr.le,
          ENNReal.mul_inv (.inl hs_ne0) (.inl ENNReal.ofReal_ne_top)]
        rw [mul_assoc, mul_left_comm (μ (ball (0 : E) 1))⁻¹, ← mul_assoc,
          ENNReal.inv_mul_cancel hball1_pos hball1_fin, mul_one]
    _ = ENNReal.ofReal ((r / s) ^ finrank ℝ E) := by
        rw [← ENNReal.ofReal_inv_of_pos hs_pow_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pow_pos.le), div_pow, div_eq_mul_inv, mul_comm]

/-- **3D pointwise radial density upper bound (`ℝ≥0∞` form).**
If `φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞` is radially decreasing with `∫⁻ y, φ y ≤ 1`, then
`φ x ≤ ENNReal.ofReal (3 / (4 * Real.pi * ‖x‖ ^ 3))` for every `x ≠ 0`. -/
theorem IsRadiallyDecreasingENNReal.le_three_div_four_pi_norm_cube
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hφ : IsRadiallyDecreasingENNReal φ)
    (hφ_le : ∫⁻ y, φ y ≤ 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    φ x ≤ ENNReal.ofReal (3 / (4 * Real.pi * ‖x‖ ^ 3)) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hvol_pos : 0 < ‖x‖ ^ 3 * (Real.pi * 4 / 3) :=
    mul_pos (pow_pos hnorm_pos 3) (by positivity)
  calc φ x ≤ (volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ‖x‖))⁻¹ :=
        hφ.le_inv_volume_closedBall hφ_le x
    _ = (ENNReal.ofReal ‖x‖ ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3))⁻¹ := by
        rw [EuclideanSpace.volume_closedBall_fin_three]
    _ = (ENNReal.ofReal (‖x‖ ^ 3 * (Real.pi * 4 / 3)))⁻¹ := by
        rw [← ENNReal.ofReal_pow hnorm_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hnorm_pos.le 3)]
    _ = ENNReal.ofReal ((‖x‖ ^ 3 * (Real.pi * 4 / 3))⁻¹) :=
        (ENNReal.ofReal_inv_of_pos hvol_pos).symm
    _ = ENNReal.ofReal (3 / (4 * Real.pi * ‖x‖ ^ 3)) := by
        congr 1; field_simp

/-- **3D pointwise radial density upper bound (real-valued form).**
If `f : EuclideanSpace ℝ (Fin 3) → ℝ` is nonnegative, radially decreasing, integrable, and
satisfies `∫ y, f y ≤ 1`, then `f x ≤ 3 / (4 * Real.pi * ‖x‖ ^ 3)` for every `x ≠ 0`. -/
theorem IsRadiallyDecreasing.le_three_div_four_pi_norm_cube
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_rd : IsRadiallyDecreasing f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume) (hf_le : ∫ y, f y ≤ 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    f x ≤ 3 / (4 * Real.pi * ‖x‖ ^ 3) := by
  have hlint : ∫⁻ y, ENNReal.ofReal (f y) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)]
    exact (ENNReal.ofReal_le_ofReal hf_le).trans_eq ENNReal.ofReal_one
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((IsRadiallyDecreasing.ofReal hf_rd).le_three_div_four_pi_norm_cube hlint hx)

/-- **3D ball-integral upper bound for normalized radially decreasing densities.**
If `φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞` is radially decreasing with `∫⁻ y, φ y ≤ 1` and
`r < ‖x‖`, then `∫⁻ y in closedBall x r, φ y ≤ ENNReal.ofReal ((r / (‖x‖ - r)) ^ 3)`. -/
theorem IsRadiallyDecreasingENNReal.lintegral_closedBall_le_inv_cube
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hφ : IsRadiallyDecreasingENNReal φ)
    (hφ_le : ∫⁻ y, φ y ≤ 1) {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hrx : r < ‖x‖) :
    ∫⁻ y in closedBall x r, φ y ≤ ENNReal.ofReal ((r / (‖x‖ - r)) ^ 3) := by
  simpa only [finrank_euclideanSpace_fin, Fintype.card_fin] using
    hφ.lintegral_closedBall_le_ratio_pow hφ_le hrx

/-- **3D unit-ball upper bound for normalized radially decreasing densities.**
If `φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞` is radially decreasing with `∫⁻ y, φ y ≤ 1` and
`1 < ‖x‖`, then `∫⁻ y in closedBall x 1, φ y ≤ ENNReal.ofReal (1 / (‖x‖ - 1) ^ 3)`. -/
theorem IsRadiallyDecreasingENNReal.lintegral_closedBall_one_le_inv_cube
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hφ : IsRadiallyDecreasingENNReal φ)
    (hφ_le : ∫⁻ y, φ y ≤ 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    ∫⁻ y in closedBall x 1, φ y ≤ ENNReal.ofReal (1 / (‖x‖ - 1) ^ 3) := by
  simpa only [div_pow, one_pow] using hφ.lintegral_closedBall_le_inv_cube hφ_le hx

end UniversalBounds

/-! ### Non-tautology and non-vacuity witnesses -/

section Witnesses

variable {E : Type*}

/-- Non-tautology witness: on any nontrivial normed space, `y ↦ ENNReal.ofReal ‖y‖` is not
radially decreasing. -/
theorem exists_not_isRadiallyDecreasingENNReal [NormedAddCommGroup E] [Nontrivial E] :
    ∃ φ : E → ℝ≥0∞, ¬ IsRadiallyDecreasingENNReal φ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨fun y ↦ ENNReal.ofReal ‖y‖, fun h ↦ ?_⟩
  have hle : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal ‖(0 : E)‖ := h (by simp [norm_nonneg])
  rw [norm_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact hx (norm_le_zero_iff.mp hle)

/-- Non-vacuity witness: on any finite-dimensional real inner product space with additive Haar
measure `μ`, the normalized unit closed ball indicator `f` is radially decreasing of total mass
`1`, its self-convolution `f ⋆ₗ[μ] f` is radially decreasing, and `(f ⋆ₗ[μ] f) 0 ≠ 0`. -/
theorem exists_isRadiallyDecreasingENNReal_lconvolution_witness [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ f g : E → ℝ≥0∞,
      IsRadiallyDecreasingENNReal f ∧ IsRadiallyDecreasingENNReal g ∧
        ∫⁻ y, f y ∂μ = 1 ∧ ∫⁻ y, g y ∂μ = 1 ∧
        IsRadiallyDecreasingENNReal (f ⋆ₗ[μ] g) ∧ (f ⋆ₗ[μ] g) 0 ≠ 0 := by
  set c : ℝ≥0∞ := (μ (closedBall (0 : E) 1))⁻¹
  let f : E → ℝ≥0∞ := (closedBall (0 : E) 1).indicator fun _ ↦ c
  have hball_pos : μ (closedBall (0 : E) 1) ≠ 0 :=
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
  have hball_fin : μ (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hc_pos : c ≠ 0 := ENNReal.inv_ne_zero.mpr hball_fin
  have hf_rd : IsRadiallyDecreasingENNReal f :=
    IsRadiallyDecreasingENNReal.indicator_closedBall 1 c
  have hf_mass : ∫⁻ y, f y ∂μ = 1 := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
      ENNReal.inv_mul_cancel hball_pos hball_fin]
  have hconv_zero : (f ⋆ₗ[μ] f) 0 = c * c * μ (closedBall (0 : E) 1) := by
    rw [lconvolution_eq_lintegral_sub]
    have hfun : (fun y : E ↦ f y * f (0 - y)) =
        (closedBall (0 : E) 1).indicator fun _ ↦ c * c := by
      ext y
      have hneg : 0 - y ∈ closedBall (0 : E) 1 ↔ y ∈ closedBall (0 : E) 1 := by simp
      by_cases hy : y ∈ closedBall (0 : E) 1
      · dsimp only [f]
        rw [indicator_of_mem hy, indicator_of_mem (hneg.mpr hy), indicator_of_mem hy]
      · dsimp only [f]
        rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    rw [hfun, lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  refine ⟨f, f, hf_rd, hf_rd, hf_mass, hf_mass,
    isRadiallyDecreasingENNReal_lconvolution μ hf_rd hf_rd, ?_⟩
  rw [hconv_zero]
  exact mul_ne_zero (mul_ne_zero hc_pos hc_pos) hball_pos

end Witnesses

end MeasureTheory
