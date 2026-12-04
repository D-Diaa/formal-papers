/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import PaperLib.Optimization.Fractional.DinkelbachFractional

/-!
# Quasiconcavity and Parametric Concavity for Concave-Convex Fractional Programs

Reusable optimization infrastructure establishing parametric concavity of Dinkelbach's subtractive
gap, convexity of nonnegative superlevel sets, and quasiconcavity of concave-over-convex
fractional ratios with nonnegative numerators and strictly positive denominators, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parametric concavity of the Dinkelbach gap**
   (`PaperLib.Optimization.Dinkelbach.concaveOn_dinkelbachGap_of_concave_convex`): when `num` is
   concave on a convex set `S`, `den` is convex on `S`, and `0 ≤ α`, the subtractive gap
   `dinkelbachGap num den α x = num x - α * den x` is concave on `S`.
2. **Convexity of nonnegative superlevel sets**
   (`PaperLib.Optimization.Dinkelbach.convex_superlevel_fractionalRatio`): when `0 < den x` across
   `S` and `0 ≤ α`, the superlevel set `{x ∈ S | α ≤ fractionalRatio num den x}` coincides with
   `{x ∈ S | 0 ≤ dinkelbachGap num den α x}` and is therefore convex.
3. **Quasiconcavity of concave-convex fractional ratios**
   (`PaperLib.Optimization.Dinkelbach.quasiconcaveOn_fractionalRatio_of_nonneg`): whenever `num` is
   concave and nonnegative on `S` and `den` is convex and strictly positive on `S`, the ratio
   `fractionalRatio num den` is quasiconcave on `S`.
4. **Sharpness of numerator nonnegativity**
   (`PaperLib.Optimization.Dinkelbach.not_quasiconcaveOn_neg_const_div_one_add_sq`): the ratio
   `(-1) / (1 + x ^ 2)` on `ℝ` has concave negative numerator and convex positive denominator,
   yet fails to be quasiconcave.

## Main results

* `PaperLib.Optimization.Dinkelbach.concaveOn_dinkelbachGap_of_concave_convex`
* `PaperLib.Optimization.Dinkelbach.convex_superlevel_fractionalRatio`
* `PaperLib.Optimization.Dinkelbach.quasiconcaveOn_fractionalRatio_of_nonneg`
* `PaperLib.Optimization.Dinkelbach.not_quasiconcaveOn_neg_const_div_one_add_sq`

## References

* W. Dinkelbach, *On Nonlinear Fractional Programming*, Management Science **13** (1967), no. 7,
  492–498.
* S. Schaible, *Fractional Programming*, Management Science **22** (1976), no. 8.

## Tags

nonlinear programming, fractional programming, Dinkelbach, quasiconcavity, concave-convex
-/

public section

namespace PaperLib.Optimization.Dinkelbach

/-! ### Section 1: Parametric Concavity and Superlevel Convexity -/

section ParametricConcavity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Parametric concavity of the Dinkelbach subtractive gap**: when `num` is concave on `S`,
`den` is convex on `S`, and `0 ≤ α`, the Dinkelbach gap `x ↦ num x - α * den x` is concave on
`S`. -/
theorem concaveOn_dinkelbachGap_of_concave_convex {S : Set E} {num den : E → ℝ}
    (hnum : ConcaveOn ℝ S num) (hden : ConvexOn ℝ S den) {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ S (dinkelbachGap num den α) := by
  have hsub : dinkelbachGap num den α = num + -(α • den) := by
    ext x
    simp only [dinkelbachGap_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      sub_eq_add_neg]
  rw [hsub]
  exact hnum.add (hden.smul hα).neg

/-- **Convexity of nonnegative superlevel sets**: when `num` is concave on `S`, `den` is convex
and strictly positive on `S`, and `0 ≤ α`, the superlevel set
`{x ∈ S | α ≤ fractionalRatio num den x}` is convex. -/
theorem convex_superlevel_fractionalRatio {S : Set E} {num den : E → ℝ}
    (hnum : ConcaveOn ℝ S num) (hden : ConvexOn ℝ S den)
    (hden_pos : ∀ x ∈ S, 0 < den x) {α : ℝ} (hα : 0 ≤ α) :
    Convex ℝ {x ∈ S | α ≤ fractionalRatio num den x} := by
  have hset :
      {x ∈ S | α ≤ fractionalRatio num den x} = {x ∈ S | 0 ≤ dinkelbachGap num den α x} := by
    ext x
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hx
    exact (dinkelbachGap_nonneg_iff_ratio_ge (hden_pos x hx)).symm
  rw [hset]
  exact (concaveOn_dinkelbachGap_of_concave_convex hnum hden hα).convex_ge 0

end ParametricConcavity

/-! ### Section 2: Quasiconcavity of Concave-Convex Fractional Ratios -/

section Quasiconcavity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Quasiconcavity of concave-convex fractional programs**: whenever `num` is concave and
nonnegative on `S` and `den` is convex and strictly positive on `S`, the fractional ratio
`fractionalRatio num den` is quasiconcave on `S`. -/
theorem quasiconcaveOn_fractionalRatio_of_nonneg {S : Set E} {num den : E → ℝ}
    (hnum : ConcaveOn ℝ S num) (hnum_nonneg : ∀ x ∈ S, 0 ≤ num x)
    (hden : ConvexOn ℝ S den) (hden_pos : ∀ x ∈ S, 0 < den x) :
    QuasiconcaveOn ℝ S (fractionalRatio num den) := by
  refine quasiconcaveOn_iff_min_le.mpr ⟨hnum.1, ?_⟩
  intro x hx y hy a b ha hb hab
  set α := min (fractionalRatio num den x) (fractionalRatio num den y)
  have hqx : 0 ≤ fractionalRatio num den x :=
    div_nonneg (hnum_nonneg x hx) (hden_pos x hx).le
  have hqy : 0 ≤ fractionalRatio num den y :=
    div_nonneg (hnum_nonneg y hy) (hden_pos y hy).le
  have hα : 0 ≤ α := le_min hqx hqy
  have hconv := convex_superlevel_fractionalRatio hnum hden hden_pos hα
  have hx_mem : x ∈ {z ∈ S | α ≤ fractionalRatio num den z} := ⟨hx, min_le_left _ _⟩
  have hy_mem : y ∈ {z ∈ S | α ≤ fractionalRatio num den z} := ⟨hy, min_le_right _ _⟩
  exact (hconv hx_mem hy_mem ha hb hab).2

end Quasiconcavity

/-! ### Section 3: Sharpness Counterexample -/

section Sharpness

/-- **Sharpness of numerator nonnegativity**: the ratio `(-1) / (1 + x ^ 2)` on `ℝ` has a
concave negative numerator and a convex strictly positive denominator, but is not quasiconcave
since its values at `-1` and `1` equal `-1 / 2` while its value at `0` is `-1`. -/
theorem not_quasiconcaveOn_neg_const_div_one_add_sq :
    ¬ QuasiconcaveOn ℝ (Set.univ : Set ℝ)
      (fractionalRatio (fun _ : ℝ ↦ (-1 : ℝ)) (fun x : ℝ ↦ 1 + x ^ 2)) := by
  intro hq
  have hmin :=
    (quasiconcaveOn_iff_min_le.mp hq).2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [fractionalRatio_apply, smul_eq_mul] at hmin
  norm_num at hmin

end Sharpness

end PaperLib.Optimization.Dinkelbach
