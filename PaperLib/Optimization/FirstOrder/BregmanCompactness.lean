/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanProximal

/-!
# Bregman Diameter Compactness and Proximal Well-Posedness

This module develops metric diameter bounds, boundedness, compactness, and constrained Bregman
proximal well-posedness for subsets `Q` of a real normed vector space `E` equipped with an
`m`-strongly convex potential `d : E → ℝ` (`0 < m`) whose Bregman divergence is uniformly bounded
above on `Q × Q`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Optimization.norm_sub_sq_le_of_bregmanDivergence_le`,
  `PaperLib.Optimization.norm_sub_le_of_bregmanDivergence_le`: squared and unsquared metric
  diameter bounds `‖y - x‖ ^ 2 ≤ 2 * B / m` and `‖y - x‖ ≤ √(2 * B / m)` on arbitrary real
  normed spaces.
- `PaperLib.Optimization.isBounded_of_bregmanDivergence_le`: metric boundedness of `Q` on
  arbitrary real normed spaces.
- `PaperLib.Optimization.isCompact_of_isClosed_bregmanDivergence_le_of_properSpace`,
  `PaperLib.Optimization.isCompact_of_isClosed_bregmanDivergence_le`: compactness of closed
  Bregman-bounded sets in proper and finite-dimensional real normed spaces.
- `PaperLib.Optimization.bregmanProx_mem_of_bregman_le`,
  `PaperLib.Optimization.isMinOn_bregmanProx_of_bregman_le`,
  `PaperLib.Optimization.existsUnique_isMinOn_bregmanProxObj_of_bregman_le`: feasibility,
  optimality, and uniqueness (`0 < α`) of the constrained Bregman proximal operator on closed
  nonempty domains without explicit compactness assumptions.

## References

- L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, *USSR Computational Mathematics
  and Mathematical Physics* (1967), `doi:10.1016/0041-5553(67)90040-7`.
- A. Beck and M. Teboulle, *Mirror descent and nonlinear projected subgradient methods for convex
  optimization*, *Operations Research Letters* (2003), `doi:10.1016/s0167-6377(02)00231-6`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2017), `doi:10.1007/978-3-319-48311-5`.

## Tags

Bregman divergence, strong convexity, compactness, proximal operator, mirror descent
-/

public section

open Optimization

namespace PaperLib.Optimization

section BregmanCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Squared norm diameter bound from strong convexity and a Bregman divergence upper bound. -/
theorem norm_sub_sq_le_of_bregmanDivergence_le {Q : Set E} {m B : ℝ} {d : E → ℝ}
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B) :
    ∀ x ∈ Q, ∀ y ∈ Q, ‖y - x‖ ^ 2 ≤ 2 * B / m := by
  intro x hx y hy
  have hquad := bregmanDivergence_ge_half_mul_norm_sq hd_sc hy hx (hdiff x hx)
  have hle : m / 2 * ‖y - x‖ ^ 2 ≤ B := hquad.trans (hB x hx y hy)
  rw [le_div_iff₀ hm]
  linarith

/-- Norm diameter bound from strong convexity and a Bregman divergence upper bound. -/
theorem norm_sub_le_of_bregmanDivergence_le {Q : Set E} {m B : ℝ} {d : E → ℝ}
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B) :
    ∀ x ∈ Q, ∀ y ∈ Q, ‖y - x‖ ≤ Real.sqrt (2 * B / m) :=
  fun x hx y hy ↦
    Real.le_sqrt_of_sq_le (norm_sub_sq_le_of_bregmanDivergence_le hd_sc hm hdiff hB x hx y hy)

/-- On an arbitrary real normed space, a subset admitting an `m`-strongly convex potential
(`0 < m`) with uniformly bounded Bregman divergence is metric-bounded. -/
theorem isBounded_of_bregmanDivergence_le {Q : Set E} {m B : ℝ} {d : E → ℝ}
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B) :
    Bornology.IsBounded Q := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Bornology.isBounded_empty
  · refine (Metric.isBounded_closedBall (x := x₀) (r := Real.sqrt (2 * B / m))).subset
      fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_bregmanDivergence_le hd_sc hm hdiff hB x₀ hx₀ y hy

/-- In a proper real normed space, a closed set admitting an `m`-strongly convex potential
(`0 < m`) with uniformly bounded Bregman divergence is compact. -/
theorem isCompact_of_isClosed_bregmanDivergence_le_of_properSpace [ProperSpace E]
    {Q : Set E} {m B : ℝ} {d : E → ℝ} (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q m d)
    (hm : 0 < m) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B) :
    IsCompact Q :=
  Metric.isCompact_of_isClosed_isBounded hQ_closed
    (isBounded_of_bregmanDivergence_le hd_sc hm hdiff hB)

/-- In a finite-dimensional real normed space, a closed set admitting an `m`-strongly convex
potential (`0 < m`) with uniformly bounded Bregman divergence is compact. -/
theorem isCompact_of_isClosed_bregmanDivergence_le [FiniteDimensional ℝ E] {Q : Set E} {m B : ℝ}
    {d : E → ℝ} (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q m d) (hm : 0 < m)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B) :
    IsCompact Q :=
  isCompact_of_isClosed_bregmanDivergence_le_of_properSpace hQ_closed hd_sc hm hdiff hB

/-- Feasibility of `bregmanProx` on a closed nonempty domain in finite dimensions under strong
convexity and bounded Bregman divergence. -/
theorem bregmanProx_mem_of_bregman_le [FiniteDimensional ℝ E] {Q : Set E} {m B : ℝ} {d : E → ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B)
    (p : StrongDual ℝ E) (α : ℝ) (x : E) :
    bregmanProx Q d p α x ∈ Q :=
  bregmanProx_mem p α x
    (isCompact_of_isClosed_bregmanDivergence_le hQ_closed hd_sc hm hdiff hB) hQ_ne hd_cont

/-- Optimality of `bregmanProx` on a closed nonempty domain in finite dimensions under strong
convexity and bounded Bregman divergence. -/
theorem isMinOn_bregmanProx_of_bregman_le [FiniteDimensional ℝ E] {Q : Set E} {m B : ℝ}
    {d : E → ℝ} (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B)
    (p : StrongDual ℝ E) (α : ℝ) (x : E) :
    IsMinOn (bregmanProxObj d p α x) Q (bregmanProx Q d p α x) :=
  isMinOn_bregmanProx p α x
    (isCompact_of_isClosed_bregmanDivergence_le hQ_closed hd_sc hm hdiff hB) hQ_ne hd_cont

/-- Existence and uniqueness of the Bregman proximal minimizer on a closed nonempty domain in a
proper real normed space under strong convexity (`0 < m`), positive proximal weight (`0 < α`),
and uniformly bounded Bregman divergence. -/
theorem existsUnique_isMinOn_bregmanProxObj_of_bregman_le [ProperSpace E]
    {Q : Set E} {m B : ℝ} {d : E → ℝ} (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty)
    (hd_sc : StrongConvexOn Q m d) (hm : 0 < m) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hB : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence d y x ≤ B)
    (p : StrongDual ℝ E) {α : ℝ} (hα : 0 < α) (x : E) :
    ∃! xStar, xStar ∈ Q ∧ IsMinOn (bregmanProxObj d p α x) Q xStar :=
  existsUnique_isMinOn_bregmanProxObj p x
    (isCompact_of_isClosed_bregmanDivergence_le_of_properSpace hQ_closed hd_sc hm hdiff hB)
    hQ_ne (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt) hd_sc hm hα

end BregmanCompactness

section Examples

example (p : StrongDual ℝ ℝ) (x : ℝ) :
    let Q : Set ℝ := Set.Icc 0 2
    let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    IsCompact Q ∧ bregmanProx Q d p 1 x ∈ Q ∧
      IsMinOn (bregmanProxObj d p 1 x) Q (bregmanProx Q d p 1 x) ∧
      ∃! xStar, xStar ∈ Q ∧ IsMinOn (bregmanProxObj d p 1 x) Q xStar := by
  intro Q d
  have hQ_closed : IsClosed Q := isClosed_Icc
  have hQ_ne : Q.Nonempty := ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩
  have hconv : Convex ℝ Q := convex_Icc 0 2
  have hd_sc : StrongConvexOn Q 1 d := strongConvexOn_half_norm_sq hconv
  have hd_cont : ContinuousOn d Q :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z :=
    fun z _ ↦ (hasFDerivAt_half_norm_sq z).differentiableAt
  have hB : ∀ u ∈ Q, ∀ v ∈ Q, bregmanDivergence d v u ≤ 2 := by
    intro u hu v hv
    rw [Set.mem_Icc] at hu hv
    rw [bregmanDivergence_half_norm_sq]
    have hnorm : ‖v - u‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    nlinarith [norm_nonneg (v - u)]
  exact ⟨isCompact_of_isClosed_bregmanDivergence_le hQ_closed hd_sc one_pos hdiff hB,
    bregmanProx_mem_of_bregman_le hQ_closed hQ_ne hd_cont hd_sc one_pos hdiff hB p 1 x,
    isMinOn_bregmanProx_of_bregman_le hQ_closed hQ_ne hd_cont hd_sc one_pos hdiff hB p 1 x,
    existsUnique_isMinOn_bregmanProxObj_of_bregman_le
      hQ_closed hQ_ne hd_sc one_pos hdiff hB p one_pos x⟩

example :
    ∃ (Q : Set ℝ) (d : ℝ → ℝ), IsClosed Q ∧ StrongConvexOn Q 0 d ∧
      (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, bregmanDivergence d v u ≤ 0) ∧ ¬ IsCompact Q := by
  have hzero : ∀ z : ℝ, HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) z :=
    fun z ↦ hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by simp)
  refine ⟨Set.univ, fun _ ↦ 0, isClosed_univ,
    strongConvexOn_zero.mpr (convexOn_const 0 convex_univ),
    fun z _ ↦ (hzero z).differentiableAt, fun u _ v _ ↦ ?_, ?_⟩
  · rw [(hzero u).bregmanDivergence_eq v]
    simp only [sub_zero, zero_apply, le_refl]
  · exact fun hc ↦ (not_compactSpace_iff.mpr instNoncompactSpaceReal) (isCompact_univ_iff.mp hc)

end Examples

end PaperLib.Optimization
