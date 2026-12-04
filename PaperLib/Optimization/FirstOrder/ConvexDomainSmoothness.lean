/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.Smooth
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convex-Domain Gradient Smoothness, Finite Averaging, and Compact $C^2$ Regularity

Bridges and regularity results for coordinate-free localized `L`-smoothness
(`PaperLib.Optimization.HasLipschitzGradOn`) on convex domains, finite-subset averaging, compact
closed-ball $C^2$ bounds on proper Hilbert spaces, and global gradient-norm bounds for Lipschitz
functions, proved under standard Lean axioms:

1. **Gradient-based localized smoothness and shifted descent**:
   `Optimization.hasLipschitzGradOn_of_differentiableAt` packages differentiability and Lipschitz
   gradient bounds into `PaperLib.Optimization.HasLipschitzGradOn`, and
   `Optimization.HasLipschitzGradOn.apply_add_le_add_inner_add_div_norm_sq` provides the
   shifted descent upper bound `f (x + d) ≤ f x + ⟪grad x, d⟫_ℝ + L / 2 * ‖d‖ ^ 2`.
2. **Finite-subset averaging**: `Optimization.norm_finsetAvg_le`,
   `Optimization.norm_finsetAvg_sub_le`, and
   `Optimization.HasLipschitzGradOn.finset_avg` preserve norm bounds, difference bounds,
   and localized `L`-smoothness under uniform `Finset` averaging (including the empty finset).
3. **Closed-ball $C^2$ regularity on proper Hilbert spaces**:
   `Optimization.exists_hasLipschitzGradOn_closedBall_of_contDiff_two` and
   `Optimization.exists_family_hasLipschitzGradOn_closedBall_of_contDiff_two` establish uniform
   localized `L`-smoothness and uniform gradient bounds on any closed ball `Metric.closedBall c R`
   for single $C^2$ functions and finite families thereof.
4. **Global gradient-norm bounds for Lipschitz functions**:
   `Optimization.norm_gradient_le_of_lipschitzWith`, `Optimization.norm_gradient_le_of_lipschitz`,
   and `Optimization.bddAbove_range_norm_gradient_of_lipschitz`.
5. **Non-vacuity and sharpness witnesses**:
   `Optimization.exists_closedBall_hasLipschitzGradOn_quartic_witness` (local closed-ball
   smoothness vs. failure of global smoothness for `x ↦ x ^ 4`) and
   `Optimization.norm_gradient_lipschitzWith_tight` (tightness of `‖gradient f x‖ ≤ K` for
   `LipschitzWith K f`).

## Main declarations

* `Optimization.hasLipschitzGradOn_of_differentiableAt`,
  `Optimization.HasLipschitzGradOn.apply_add_le_add_inner_add_div_norm_sq`.
* `Optimization.norm_finsetAvg_le`, `Optimization.norm_finsetAvg_sub_le`,
  `Optimization.HasLipschitzGradOn.finset_avg`.
* `Optimization.exists_hasLipschitzGradOn_closedBall_of_contDiff_two`,
  `Optimization.exists_family_hasLipschitzGradOn_closedBall_of_contDiff_two`.
* `Optimization.norm_gradient_le_of_lipschitzWith`, `Optimization.norm_gradient_le_of_lipschitz`,
  `Optimization.bddAbove_range_norm_gradient_of_lipschitz`.
* `Optimization.exists_closedBall_hasLipschitzGradOn_quartic_witness`,
  `Optimization.norm_gradient_lipschitzWith_tight`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology
open PaperLib.Optimization

namespace Optimization

/-! ### 1. Gradient Bridge and Shifted Descent Lemma -/

section GradientAndShift

/-- Construct `PaperLib.Optimization.HasLipschitzGradOn L f (gradient f) C₀` from pointwise
differentiability on `C₀`, nonnegativity `0 ≤ L`, and `L`-Lipschitz continuity of `gradient f` on
`C₀`. -/
theorem hasLipschitzGradOn_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ} {C₀ : Set E} (hL : 0 ≤ L)
    (hdiff : ∀ x ∈ C₀, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ C₀, ∀ y ∈ C₀, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    HasLipschitzGradOn L f (gradient f) C₀ := by
  rw [hasLipschitzGradOn_def]
  refine ⟨hL, fun x hx ↦ ?_, hlip⟩
  have hg : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hdiff x hx).hasGradientAt
  refine hg.congr_fderiv ?_
  ext v
  simp

/-- **Shifted localized descent lemma:** if `(f, grad)` has `L`-Lipschitz gradient on a convex
subset `C₀`, and both `x` and `x + d` lie in `C₀`, then
`f (x + d) ≤ f x + ⟪grad x, d⟫_ℝ + L / 2 * ‖d‖ ^ 2`. -/
theorem HasLipschitzGradOn.apply_add_le_add_inner_add_div_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {grad : E → E}
    {C₀ : Set E} (h : HasLipschitzGradOn L f grad C₀) (hC : Convex ℝ C₀) {x d : E}
    (hx : x ∈ C₀) (hxd : x + d ∈ C₀) :
    f (x + d) ≤ f x + ⟪grad x, d⟫_ℝ + L / 2 * ‖d‖ ^ 2 := by
  simpa only [add_sub_cancel_left] using h.apply_le_add_inner_add_div_norm_sq hC hx hxd

end GradientAndShift

/-! ### 2. Finite-Subset Average Bounds and Smoothness Preservation -/

section FinsetAveraging

/-- Uniform norm bound for a finite-subset average `(B.card : ℝ)⁻¹ • ∑ i ∈ B, v i`, including the
empty finset `B = ∅` (where the average is `0 ≤ C₂`). -/
theorem norm_finsetAvg_le {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Finset ι) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {v : ι → E} (hv : ∀ i ∈ B, ‖v i‖ ≤ C₂) :
    ‖(B.card : ℝ)⁻¹ • ∑ i ∈ B, v i‖ ≤ C₂ := by
  by_cases hB : B.Nonempty
  · have hcard : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcard.le)]
    calc (B.card : ℝ)⁻¹ * ‖∑ i ∈ B, v i‖
        ≤ (B.card : ℝ)⁻¹ * ∑ i ∈ B, ‖v i‖ := by
          gcongr
          exact norm_sum_le B v
      _ ≤ (B.card : ℝ)⁻¹ * ∑ _i ∈ B, C₂ := by
          gcongr with i hi
          exact hv i hi
      _ = C₂ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simpa using hC₂

/-- Uniform difference bound for finite-subset averages, including `B = ∅`. -/
theorem norm_finsetAvg_sub_le {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Finset ι) {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) {v w : ι → E}
    (hvw : ∀ i ∈ B, ‖v i - w i‖ ≤ L * d) :
    ‖(B.card : ℝ)⁻¹ • ∑ i ∈ B, v i - (B.card : ℝ)⁻¹ • ∑ i ∈ B, w i‖ ≤ L * d := by
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_finsetAvg_le B (mul_nonneg hL hd) hvw

/-- **Finite-subset average smoothness:** if `0 ≤ L` and each `(f i, grad i)` for `i ∈ B` has
`L`-Lipschitz gradient on `C₀`, then their uniform finite-subset average on `B` also has
`L`-Lipschitz gradient on `C₀` (including `B = ∅`). -/
theorem HasLipschitzGradOn.finset_avg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : Finset ι) {L : ℝ} {f : ι → E → ℝ} {grad : ι → E → E}
    {C₀ : Set E} (hL : 0 ≤ L) (hf : ∀ i ∈ B, HasLipschitzGradOn L (f i) (grad i) C₀) :
    HasLipschitzGradOn L (fun x ↦ (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i x)
      (fun x ↦ (B.card : ℝ)⁻¹ • ∑ i ∈ B, grad i x) C₀ := by
  rw [hasLipschitzGradOn_def]
  refine ⟨hL, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hsum0 : HasFDerivAt (∑ i ∈ B, f i) (∑ i ∈ B, innerSL ℝ (grad i x)) x :=
      HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt hx
    have hsum : HasFDerivAt (fun z ↦ ∑ i ∈ B, f i z) (∑ i ∈ B, innerSL ℝ (grad i x)) x :=
      hsum0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (Finset.sum_apply z B f).symm)
    have hsmul : HasFDerivAt (fun z ↦ (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i z)
        ((B.card : ℝ)⁻¹ • ∑ i ∈ B, innerSL ℝ (grad i x)) x :=
      hsum.const_smul (B.card : ℝ)⁻¹
    refine hsmul.congr_fderiv ?_
    ext v
    simp [Finset.mul_sum]
  · exact norm_finsetAvg_sub_le B hL (norm_nonneg (x - y)) fun i hi ↦ (hf i hi).grad_lip hx hy

end FinsetAveraging

/-! ### 3. Compact Closed-Ball $C^2$ Regularity on Proper Hilbert Spaces -/

section ProperSpaceC2

/-- On a proper real Hilbert space, every globally $C^2$ scalar function `f` has `L`-Lipschitz
gradient and `C₂`-bounded gradient on any closed ball `Metric.closedBall c R` for some
`L > 0` and `C₂ > 0`. -/
theorem exists_hasLipschitzGradOn_closedBall_of_contDiff_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : E) (R : ℝ) :
    ∃ L > 0, ∃ C₂ > 0,
      HasLipschitzGradOn L f (gradient f) (Metric.closedBall c R) ∧
        ∀ x ∈ Metric.closedBall c R, ‖gradient f x‖ ≤ C₂ := by
  have hK : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  have hg_c1 : ContDiff ℝ 1 (gradient f) :=
    hf.gradient_right (m := 1) (by rw [one_add_one_eq_two])
  have hg_diff : Differentiable ℝ (gradient f) := hg_c1.differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hhess_cont : Continuous (fun x ↦ ‖fderiv ℝ (gradient f) x‖) :=
    (hg_c1.continuous_fderiv one_ne_zero).norm
  have hgrad_cont : Continuous (fun x ↦ ‖gradient f x‖) :=
    (hf.continuous_gradient (by simp)).norm
  obtain ⟨L₀, hL₀⟩ := (hK.image hhess_cont).bddAbove
  obtain ⟨C₀, hC₀⟩ := (hK.image hgrad_cont).bddAbove
  refine ⟨max L₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1), max C₀ 1,
    lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1), ?_, fun x hx ↦ ?_⟩
  · refine hasLipschitzGradOn_of_differentiableAt (le_trans zero_le_one (le_max_right L₀ 1))
      (fun x _ ↦ hf_diff x) fun x hx y hy ↦ ?_
    have hbound : ∀ z ∈ Metric.closedBall c R, ‖fderiv ℝ (gradient f) z‖ ≤ max L₀ 1 :=
      fun z hz ↦ (hL₀ (mem_image_of_mem _ hz)).trans (le_max_left L₀ 1)
    have hmv := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg_diff z) hbound hy hx
    simpa only [norm_sub_rev] using hmv
  · exact (hC₀ (mem_image_of_mem _ hx)).trans (le_max_left C₀ 1)

/-- Uniform closed-ball $C^2$ regularity for a finite family `(f i)_{i : ι}` on a proper real
Hilbert space: there exist `L > 0` and `C₂ > 0` working simultaneously for all `i : ι` on
`Metric.closedBall c R` (and hence, via `HasLipschitzGradOn.finset_avg`, for every finite-subset
average). -/
theorem exists_family_hasLipschitzGradOn_closedBall_of_contDiff_two {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [Finite ι] {f : ι → E → ℝ} (hf : ∀ i : ι, ContDiff ℝ 2 (f i)) (c : E) (R : ℝ) :
    ∃ L > 0, ∃ C₂ > 0,
      (∀ i : ι, HasLipschitzGradOn L (f i) (gradient (f i)) (Metric.closedBall c R)) ∧
        (∀ i : ι, ∀ x ∈ Metric.closedBall c R, ‖gradient (f i) x‖ ≤ C₂) := by
  have := Fintype.ofFinite ι
  choose L_i hL_rest using
    fun i ↦ exists_hasLipschitzGradOn_closedBall_of_contDiff_two (hf i) c R
  have hL_pos : ∀ i : ι, 0 < L_i i := fun i ↦ (hL_rest i).1
  choose C_i hC_rest using fun i ↦ (hL_rest i).2
  have hC_pos : ∀ i : ι, 0 < C_i i := fun i ↦ (hC_rest i).1
  refine ⟨(∑ i : ι, L_i i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hL_pos i).le) zero_lt_one,
    (∑ i : ι, C_i i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hC_pos i).le) zero_lt_one,
    fun i ↦ ?_, fun i x hx ↦ ?_⟩
  · exact (hC_rest i).2.1.mono Subset.rfl
      ((Finset.single_le_sum (fun j _ ↦ (hL_pos j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one))
  · exact ((hC_rest i).2.2 x hx).trans
      ((Finset.single_le_sum (fun j _ ↦ (hC_pos j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one))

end ProperSpaceC2

/-! ### 4. Global Gradient-Norm Bounds for Lipschitz Functions -/

section LipschitzGradientBound

/-- If `f : E → ℝ` is globally `K`-Lipschitz, then `‖gradient f x‖ ≤ K` everywhere (without any
differentiability assumption, as `gradient f x = 0` outside points of differentiability). -/
theorem norm_gradient_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x : E) : ‖gradient f x‖ ≤ (K : ℝ) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hf

/-- Real-constant form of `Optimization.norm_gradient_le_of_lipschitzWith`: if `0 ≤ L` and
`|f x - f y| ≤ L * ‖x - y‖` for all `x, y : E`, then `‖gradient f x‖ ≤ L` for all `x : E`. -/
theorem norm_gradient_le_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    (hf : ∀ x y : E, |f x - f y| ≤ L * ‖x - y‖) (x : E) : ‖gradient f x‖ ≤ L := by
  have hlip : LipschitzWith (⟨L, hL⟩ : ℝ≥0) f :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hf a b
  exact norm_gradient_le_of_lipschitzWith hlip x

/-- The range of gradient norms `Set.range fun x ↦ ‖gradient f x‖` of any globally
`L`-Lipschitz scalar function is bounded above. -/
theorem bddAbove_range_norm_gradient_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    (hf : ∀ x y : E, |f x - f y| ≤ L * ‖x - y‖) :
    BddAbove (Set.range fun x ↦ ‖gradient f x‖) :=
  ⟨L, by rintro _ ⟨x, rfl⟩; exact norm_gradient_le_of_lipschitz hL hf x⟩

end LipschitzGradientBound

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Localized-vs-global smoothness witness:** on `ℝ`, the quartic `f x = x ^ 4` has `L`-Lipschitz
gradient on every nonempty closed ball `Metric.closedBall 0 R` (`R ≥ 0`) for some `L > 0`, yet
fails `TauCeti.HasLipschitzGrad L f (gradient f)` globally for every `L : ℝ`. -/
theorem exists_closedBall_hasLipschitzGradOn_quartic_witness {R : ℝ} (hR : 0 ≤ R) :
    let f : ℝ → ℝ := fun x ↦ x ^ 4
    (∃ L > 0, HasLipschitzGradOn L f (gradient f) (Metric.closedBall 0 R)) ∧
      (Metric.closedBall (0 : ℝ) R).Nonempty ∧
      ∀ L : ℝ, ¬ TauCeti.HasLipschitzGrad L f (gradient f) := by
  intro f
  have hf_c2 : ContDiff ℝ 2 f := contDiff_id.pow 4
  obtain ⟨L, hL_pos, _, _, hsmooth, _⟩ :=
    exists_hasLipschitzGradOn_closedBall_of_contDiff_two hf_c2 (0 : ℝ) R
  refine ⟨⟨L, hL_pos, hsmooth⟩, ⟨0, by simpa using hR⟩, fun M hM ↦ ?_⟩
  have hgrad : ∀ x : ℝ, gradient f x = 4 * x ^ 3 := fun x ↦ by
    have hd : HasDerivAt f (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have hg : HasGradientAt f (4 * x ^ 3) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext
      simp [mul_comm]
    exact hg.gradient
  let x : ℝ := max 1 M
  have hx_one : 1 ≤ x := le_max_left 1 M
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_one
  have hx_ge : M ≤ x := le_max_right 1 M
  have hlip := hM.lipschitz x 0
  rw [hgrad x, hgrad 0] at hlip
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos hx_pos, abs_of_pos (by positivity : (0 : ℝ) < 4),
    abs_pow] at hlip
  have hx_sq : x ≤ x ^ 2 := by nlinarith
  have h4x_sq : 4 * x ^ 2 ≤ M := by nlinarith
  linarith

/-- **Sharpness witness for Lipschitz gradient-norm bound:** for every `K : ℝ≥0`, the linear
function `f x = (K : ℝ) * x` on `ℝ` is `K`-Lipschitz and attains `‖gradient f 0‖ = K`. -/
theorem norm_gradient_lipschitzWith_tight (K : ℝ≥0) :
    ∃ (f : ℝ → ℝ) (x : ℝ), LipschitzWith K f ∧ ‖gradient f x‖ = (K : ℝ) := by
  refine ⟨fun x ↦ (K : ℝ) * x, 0, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
  · have hd : HasDerivAt (fun x : ℝ ↦ (K : ℝ) * x) (K : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (K : ℝ)
    have hg : HasGradientAt (fun x : ℝ ↦ (K : ℝ) * x) (K : ℝ) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext
      simp [mul_comm]
    rw [hg.gradient, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg]

end Witnesses

end Optimization

end
