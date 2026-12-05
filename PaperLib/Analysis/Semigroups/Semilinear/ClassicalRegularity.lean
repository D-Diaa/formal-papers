/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.Analysis.Semigroups.C0Semigroup.Duhamel

import PaperLib.Analysis.Semigroups.NonautonomousPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Classical Regularity of Mild Solutions to Autonomous Semilinear Cauchy Problems

This module establishes Pazy's classical differentiability and local classical well-posedness
theorems for autonomous semilinear abstract Cauchy problems

$$u'(t) = A u(t) + F(u(t)) \quad (t \in [0, T]), \qquad u(0) = u_0,$$

driven by a strongly continuous one-parameter operator semigroup `T : C0Semigroup 𝕜 E` with
infinitesimal generator `(A, D(A))` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}` (compatible with its
real scalar structure), where `F : E → E` is continuously `ℝ`-Fréchet differentiable on an open
subset `U ⊆ E`, proved under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Semigroups.norm_sub_fderiv_le_of_isCompact`: uniform Fréchet remainder
  estimate on compact subsets `K ⊆ U`.
* `PaperLib.Analysis.Semigroups.hasDerivWithinAt_Icc_of_tendstoUniformlyOn_forwardQuotient`:
  differentiability on `[0, T]` from uniform convergence of forward difference quotients.
* `PaperLib.Analysis.Semigroups.eqOn_of_mildSolution_fderiv`: uniqueness of semilinear mild
  solutions on `[0, T]` taking values in `U`.
* `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_of_mildSolution_fderiv`: Pazy's classical
  differentiability theorem upgrading any mild solution in `U` from `u₀ ∈ D(A)` to a classical
  solution on `[0, T]`, with derivative solving the linearized Volterra integral equation.
* `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_of_mildSolution_contDiffOn`,
  `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_of_mildSolution_contDiff`: `ContDiffOn ℝ 1`
  and global `ContDiff ℝ 1` formulations.
* `PaperLib.Analysis.Semigroups.isClassicalSolutionOn_Ici_of_mildSolution_fderiv`: global-in-time
  classical regularity on `[0, ∞)`.
* `PaperLib.Analysis.Semigroups.exists_isClassicalSolutionOn_local_fderiv`: local classical
  well-posedness for initial data `u₀ ∈ D(A) ∩ U`.
* Private non-vacuity and sharpness witnesses verify the global `C¹`, open-domain singular, and
  `ℓ²` initial-domain regularity assumptions under standard Lean axioms.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, New York, 1983, Chapter 6, Theorem 1.6,
  doi:10.1007/978-1-4612-5561-1.
* T. Cazenave and A. Haraux, *An Introduction to Semilinear Evolution Equations*,
  Oxford University Press, 1998, doi:10.1093/oso/9780198502777.001.0001.

## Tags

C0-semigroup, semilinear Cauchy problem, classical regularity, mild solution, Pazy
-/

public section

noncomputable section

open Filter MeasureTheory Set OperatorSemigroup
open scoped NNReal Topology

namespace PaperLib.Analysis.Semigroups

universe u v

/-! ### 1. Uniform Fréchet Remainder and Uniform Forward Difference Quotients -/

section CalculusLemmas

/-- **Uniform Fréchet remainder estimate on compact subsets**: if `U ⊆ E` is open, `F : E → Y`
is `ℝ`-Fréchet differentiable on `U` with continuous derivative `DF : E → (E →L[ℝ] Y)` on `U`,
and `K ⊆ U` is compact, then for every `ε > 0` there exists `δ > 0` such that whenever `x ∈ K` and
`‖z - x‖ < δ`, one has `z ∈ U` and `‖F z - F x - DF x (z - x)‖ ≤ ε * ‖z - x‖`. -/
theorem norm_sub_fderiv_le_of_isCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set E} (hU : IsOpen U) {F : E → Y} {DF : E → E →L[ℝ] Y}
    (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ z : E, ‖z - x‖ < δ →
      z ∈ U ∧ ‖F z - F x - DF x (z - x)‖ ≤ ε * ‖z - x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  have hr : ∀ x : E, ∃ r > 0, x ∈ K →
      Metric.ball x (2 * r) ⊆ U ∧
        ∀ y ∈ Metric.ball x (2 * r), ‖DF y - DF x‖ ≤ ε / 2 := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      have hDF_x : ContinuousWithinAt DF U x := hDF x (hKU hx)
      rw [Metric.continuousWithinAt_iff] at hDF_x
      obtain ⟨ρ, hρ, hρ_bound⟩ := hDF_x (ε / 2) (half_pos hε)
      refine ⟨min η ρ / 2, by positivity, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro y hy
        rw [Metric.mem_ball, show 2 * (min η ρ / 2) = min η ρ by ring] at hy
        exact hηU (lt_of_lt_of_le hy (min_le_left _ _))
      · intro y hy
        rw [Metric.mem_ball, show 2 * (min η ρ / 2) = min η ρ by ring] at hy
        have hyU : y ∈ U := hηU (lt_of_lt_of_le hy (min_le_left _ _))
        rw [← dist_eq_norm]
        exact (hρ_bound hyU (lt_of_lt_of_le hy (min_le_right _ _))).le
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_prop using hr
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx ↦
    mem_biUnion hx (Metric.mem_ball_self (hr_pos x))
  obtain ⟨t, htK, ht_fin, htcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) hcov
  let tf : Finset E := ht_fin.toFinset
  have htf_ne : tf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨xi, hxi, _⟩ := mem_iUnion₂.mp (htcov hx₀)
    exact ⟨xi, ht_fin.mem_toFinset.mpr hxi⟩
  refine ⟨tf.inf' htf_ne r, (Finset.lt_inf'_iff htf_ne).2 fun x _ ↦
    hr_pos x, fun x hx z hz ↦ ?_⟩
  obtain ⟨xi, hxi_mem, hxi_ball⟩ := mem_iUnion₂.mp (htcov hx)
  have hxi_K : xi ∈ K := htK hxi_mem
  have hxi_tf : xi ∈ tf := ht_fin.mem_toFinset.mpr hxi_mem
  have hδ_le : tf.inf' htf_ne r ≤ r xi := Finset.inf'_le _ hxi_tf
  have hx_B : x ∈ Metric.ball xi (2 * r xi) := by
    rw [Metric.mem_ball] at hxi_ball ⊢
    linarith [hr_pos xi]
  have hz_B : z ∈ Metric.ball xi (2 * r xi) := by
    rw [Metric.mem_ball] at hxi_ball ⊢
    calc dist z xi ≤ dist z x + dist x xi := dist_triangle z x xi
      _ = ‖z - x‖ + dist x xi := by rw [dist_eq_norm]
      _ < tf.inf' htf_ne r + r xi := add_lt_add hz hxi_ball
      _ ≤ 2 * r xi := by linarith
  have hzU : z ∈ U := (hr_prop xi hxi_K).1 hz_B
  let Φ : E → Y := fun y ↦ F y - DF x (y - x)
  have hΦ_deriv : ∀ y ∈ Metric.ball xi (2 * r xi),
      HasFDerivWithinAt Φ (DF y - DF x) (Metric.ball xi (2 * r xi)) y := fun y hy ↦ by
    have hyU : y ∈ U := (hr_prop xi hxi_K).1 hy
    have hL : HasFDerivAt (fun w : E ↦ DF x (w - x)) (DF x) y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        (DF x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    exact ((hF y hyU).sub hL).hasFDerivWithinAt
  have hΦ_norm : ∀ y ∈ Metric.ball xi (2 * r xi), ‖DF y - DF x‖ ≤ ε := fun y hy ↦ by
    calc ‖DF y - DF x‖
        = ‖(DF y - DF xi) + (DF xi - DF x)‖ := by abel_nf
      _ ≤ ‖DF y - DF xi‖ + ‖DF xi - DF x‖ := norm_add_le _ _
      _ = ‖DF y - DF xi‖ + ‖DF x - DF xi‖ := by rw [norm_sub_rev (DF xi) (DF x)]
      _ ≤ ε / 2 + ε / 2 := add_le_add ((hr_prop xi hxi_K).2 y hy)
          ((hr_prop xi hxi_K).2 x hx_B)
      _ = ε := add_halves ε
  have hmvt := (convex_ball xi (2 * r xi)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hΦ_deriv hΦ_norm hx_B hz_B
  have hΦ_eq : Φ z - Φ x = F z - F x - DF x (z - x) := by
    simp only [Φ, sub_self, ContinuousLinearMap.map_zero, sub_zero]
    abel
  exact ⟨hzU, hΦ_eq ▸ hmvt⟩

/-- **Differentiability on `[0, T]` from uniform forward difference quotients**: if `T > 0`,
`v : ℝ → E` is continuous on `[0, T]`, and the forward quotients `h⁻¹ • (u (t + h) - u t)`
converge uniformly on `[0, T - h]` to `v t` as `h → 0⁺`, then `u` has derivative `v t` within
`[0, T]` for every `t ∈ [0, T]` and two-sided derivative `v t` for every `t ∈ (0, T)`. -/
theorem hasDerivWithinAt_Icc_of_tendstoUniformlyOn_forwardQuotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (_hT : 0 < T) {u v : ℝ → E}
    (hv : ContinuousOn v (Icc 0 T))
    (hquot : ∀ η > 0, ∃ h₀ ∈ Ioc 0 T, ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (T - h),
      ‖h⁻¹ • (u (t + h) - u t) - v t‖ ≤ η) :
    (∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t) := by
  have hwithin : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨h₀, hh₀_mem, hh₀⟩ := hquot (ε / 2) (half_pos hε)
    have hv_t : ContinuousWithinAt v (Icc 0 T) t := hv t ht
    rw [Metric.continuousWithinAt_iff] at hv_t
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hv_t (ε / 2) (half_pos hε)
    refine ⟨min h₀ δ₁, lt_min hh₀_mem.1 hδ₁, fun r hr_mem hr_dist ↦ ?_⟩
    rcases hr_mem with ⟨hr_Icc, hr_ne⟩
    rw [dist_eq_norm, Real.norm_eq_abs] at hr_dist
    rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
    · set h : ℝ := t - r
      have hh_pos : 0 < h := sub_pos.mpr hr_lt
      have hh_le : h ≤ h₀ := by
        have : |r - t| < h₀ := lt_of_lt_of_le hr_dist (min_le_left _ _)
        rw [abs_sub_comm, abs_of_pos hh_pos] at this
        exact this.le
      have hr_sub : r ∈ Icc 0 (T - h) := ⟨hr_Icc.1, by linarith [ht.2]⟩
      have h1 : ‖h⁻¹ • (u (r + h) - u r) - v r‖ ≤ ε / 2 :=
        hh₀ h ⟨hh_pos, hh_le⟩ r hr_sub
      have h2 : ‖v r - v t‖ < ε / 2 := by
        rw [← dist_eq_norm]
        exact hδ₁_bound hr_Icc (lt_of_lt_of_le hr_dist (min_le_right _ _))
      have hsl : slope u t r = h⁻¹ • (u (r + h) - u r) := by
        rw [slope_def_module, show r - t = -h by ring, show r + h = t by ring,
          inv_neg, neg_smul, ← smul_neg, neg_sub]
      rw [dist_eq_norm, hsl]
      calc ‖h⁻¹ • (u (r + h) - u r) - v t‖
          = ‖(h⁻¹ • (u (r + h) - u r) - v r) + (v r - v t)‖ := by abel_nf
        _ ≤ ‖h⁻¹ • (u (r + h) - u r) - v r‖ + ‖v r - v t‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
        _ = ε := add_halves ε
    · set h : ℝ := r - t
      have hh_pos : 0 < h := sub_pos.mpr hr_gt
      have hh_le : h ≤ h₀ := by
        have : |r - t| < h₀ := lt_of_lt_of_le hr_dist (min_le_left _ _)
        rw [abs_of_pos hh_pos] at this
        exact this.le
      have ht_sub : t ∈ Icc 0 (T - h) := ⟨ht.1, by linarith [hr_Icc.2]⟩
      have h1 : ‖h⁻¹ • (u (t + h) - u t) - v t‖ ≤ ε / 2 :=
        hh₀ h ⟨hh_pos, hh_le⟩ t ht_sub
      have hsl : slope u t r = h⁻¹ • (u (t + h) - u t) := by
        rw [slope_def_module, show t + h = r by ring]
      rw [dist_eq_norm, hsl]
      exact lt_of_le_of_lt h1 (half_lt_self hε)
  refine ⟨hwithin, fun t ht ↦ ?_⟩
  exact (hwithin t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end CalculusLemmas

/-! ### 2. Uniqueness and Pazy's Classical Regularity Theorem -/

section ClassicalRegularity

private lemma exists_closedBall_lipschitz_of_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {F : E → E} {DF : E → E →L[ℝ] E} (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x)
    (hDF : ContinuousOn DF U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > (0 : ℝ), Metric.closedBall x₀ r ⊆ U ∧
      ∀ y₁ ∈ Metric.closedBall x₀ r, ∀ y₂ ∈ Metric.closedBall x₀ r,
        ‖F y₁ - F y₂‖ ≤ (‖DF x₀‖ + 1) * ‖y₁ - y₂‖ := by
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousWithinAt_iff.mp (hDF x₀ hx₀) 1 zero_lt_one
  refine ⟨min r₁ r₂ / 2, by positivity, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_closedBall] at hy
    exact hr₁U (lt_of_le_of_lt hy
      (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)))
  · intro y₁ hy₁ y₂ hy₂
    have hr_sub : Metric.closedBall x₀ (min r₁ r₂ / 2) ⊆ U := fun y hy ↦ by
      rw [Metric.mem_closedBall] at hy
      exact hr₁U (lt_of_le_of_lt hy
        (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _)))
    have hderiv : ∀ y ∈ Metric.closedBall x₀ (min r₁ r₂ / 2),
        HasFDerivWithinAt F (DF y) (Metric.closedBall x₀ (min r₁ r₂ / 2)) y := fun y hy ↦
      (hF y (hr_sub hy)).hasFDerivWithinAt
    have hnorm : ∀ y ∈ Metric.closedBall x₀ (min r₁ r₂ / 2), ‖DF y‖ ≤ ‖DF x₀‖ + 1 :=
      fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy
        have hy_lt : dist y x₀ < r₂ := lt_of_le_of_lt hy
          (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _))
        have hdiff : ‖DF y - DF x₀‖ ≤ 1 := by
          rw [← dist_eq_norm]
          exact (hr₂_bd (hr_sub hy) hy_lt).le
        calc ‖DF y‖ = ‖(DF y - DF x₀) + DF x₀‖ := by abel_nf
          _ ≤ ‖DF y - DF x₀‖ + ‖DF x₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖DF x₀‖ := add_le_add hdiff le_rfl
          _ = ‖DF x₀‖ + 1 := add_comm _ _
    exact (convex_closedBall x₀ (min r₁ r₂ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv hnorm hy₂ hy₁

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Uniqueness

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniqueness of semilinear mild solutions in an open `C¹` domain**: if `U ⊆ E` is open,
`F : E → E` is `ℝ`-Fréchet differentiable on `U` with continuous derivative `DF`, and `u, v` are
continuous mild solutions on `[0, τ]` taking values in `U` with the same initial state `u₀`, then
`u` and `v` agree on `[0, τ]`. -/
theorem eqOn_of_mildSolution_fderiv (T : C0Semigroup 𝕜 E) {U : Set E} (hU : IsOpen U)
    {F : E → E} {DF : E → E →L[ℝ] E} (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x)
    (hDF : ContinuousOn DF U) {τ : ℝ} (hτ : 0 ≤ τ) {u₀ : E} {u v : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 τ)) (hv_cont : ContinuousOn v (Icc 0 τ))
    (hu_mem : MapsTo u (Icc 0 τ) U) (hv_mem : MapsTo v (Icc 0 τ) U)
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t)
    (hv : ∀ t ∈ Icc 0 τ, v t = T.mildSolution u₀ (fun s ↦ F (v s)) t) :
    EqOn u v (Icc 0 τ) := by
  obtain ⟨M, ω, hM1, hb⟩ := T.exists_growthBound
  set M_T : ℝ := M * Real.exp (max ω 0 * τ)
  have hM_nn : 0 ≤ M := by positivity
  have hMT_nn : 0 ≤ M_T := by positivity
  have hT_bound : ∀ r ∈ Icc 0 τ, ‖T.op r‖ ≤ M_T := fun r hr ↦
    hb.norm_op_le_on_Icc hr.1 hr.2
  let agreeSet : Set ℝ := {t ∈ Icc 0 τ | ∀ s ∈ Icc 0 t, u s = v s}
  have h0_mem : (0 : ℝ) ∈ agreeSet := by
    refine ⟨left_mem_Icc.mpr hτ, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hu 0 (left_mem_Icc.mpr hτ), hv 0 (left_mem_Icc.mpr hτ),
      T.mildSolution_zero_right, T.mildSolution_zero_right]
  have hbdd : BddAbove agreeSet := ⟨τ, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup agreeSet
  have ht₀_Icc : t₀ ∈ Icc 0 τ :=
    ⟨le_csSup hbdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
  have hagree_lt : ∀ s ∈ Ico 0 t₀, u s = v s := fun s hs ↦ by
    obtain ⟨t, ht_mem, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hs.2
    exact ht_mem.2 s ⟨hs.1, hst.le⟩
  have ht₀_eq : u t₀ = v t₀ := by
    rcases ht₀_Icc.1.eq_or_lt with h0 | hpos
    · have hu0 := hu 0 (left_mem_Icc.mpr hτ)
      have hv0 := hv 0 (left_mem_Icc.mpr hτ)
      rw [T.mildSolution_zero_right] at hu0 hv0
      rw [← h0, hu0, hv0]
    · have hcl : t₀ ∈ closure (Ico 0 t₀) := by
        rw [closure_Ico hpos.ne]
        exact right_mem_Icc.mpr hpos.le
      have : NeBot (𝓝[Ico 0 t₀] t₀) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have hsub : Ico 0 t₀ ⊆ Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩
      have hu_tend : Tendsto u (𝓝[Ico 0 t₀] t₀) (𝓝 (u t₀)) :=
        (hu_cont t₀ ht₀_Icc).mono_left (nhdsWithin_mono _ hsub)
      have hv_tend : Tendsto u (𝓝[Ico 0 t₀] t₀) (𝓝 (v t₀)) :=
        ((hv_cont t₀ ht₀_Icc).mono_left (nhdsWithin_mono _ hsub)).congr'
          (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hagree_lt s hs).symm)
      exact tendsto_nhds_unique hu_tend hv_tend
  have ht₀_mem : t₀ ∈ agreeSet := by
    refine ⟨ht₀_Icc, fun s hs ↦ ?_⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact ht₀_eq
    · exact hagree_lt s ⟨hs.1, hlt⟩
  have ht₀_eq_τ : t₀ = τ := by
    by_contra hne
    have ht₀_lt : t₀ < τ := lt_of_le_of_ne ht₀_Icc.2 hne
    set x₀ : E := u t₀
    have hx₀_U : x₀ ∈ U := hu_mem ht₀_Icc
    obtain ⟨r, hr_pos, hr_sub, hF_lip⟩ := exists_closedBall_lipschitz_of_fderiv hU hF hDF hx₀_U
    set L : ℝ := ‖DF x₀‖ + 1
    have hL_nn : 0 ≤ L := by positivity
    have hu_t₀ := Metric.continuousWithinAt_iff.mp (hu_cont t₀ ht₀_Icc) r hr_pos
    have hv_t₀ := Metric.continuousWithinAt_iff.mp (hv_cont t₀ ht₀_Icc) r hr_pos
    obtain ⟨δu, hδu, hδu_bd⟩ := hu_t₀
    obtain ⟨δv, hδv, hδv_bd⟩ := hv_t₀
    set δ : ℝ := min (τ - t₀) (min δu δv / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht₀_lt) (by positivity)
    have hu_ball : ∀ s ∈ Icc t₀ (t₀ + δ), u s ∈ Metric.closedBall x₀ r := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 τ :=
        ⟨ht₀_Icc.1.trans hs.1, by linarith [hs.2, min_le_left (τ - t₀) (min δu δv / 2)]⟩
      have hdist : dist s t₀ < δu := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right (τ - t₀) (min δu δv / 2), min_le_left δu δv]
      exact (hδu_bd hs_Icc hdist).le
    have hv_ball : ∀ s ∈ Icc t₀ (t₀ + δ), v s ∈ Metric.closedBall x₀ r := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 τ :=
        ⟨ht₀_Icc.1.trans hs.1, by linarith [hs.2, min_le_left (τ - t₀) (min δu δv / 2)]⟩
      have hdist : dist s t₀ < δv := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right (τ - t₀) (min δu δv / 2), min_le_right δu δv]
      have hsub := hδv_bd hs_Icc hdist
      rw [← ht₀_eq] at hsub
      exact hsub.le
    have hFu_cont : ContinuousOn (fun s ↦ F (u s)) (Icc 0 τ) := fun s hs ↦
      ((hF (u s) (hu_mem hs)).continuousAt.comp_continuousWithinAt (hu_cont s hs))
    have hFv_cont : ContinuousOn (fun s ↦ F (v s)) (Icc 0 τ) := fun s hs ↦
      ((hF (v s) (hv_mem hs)).continuousAt.comp_continuousWithinAt (hv_cont s hs))
    let φ : ℝ → ℝ := fun σ ↦ ‖u (t₀ + σ) - v (t₀ + σ)‖
    have hφ_cont : ContinuousOn φ (Icc 0 δ) := by
      have hshift : ContinuousOn (fun σ : ℝ ↦ t₀ + σ) (Icc 0 δ) :=
        (continuous_const_add t₀).continuousOn
      have hmaps : MapsTo (fun σ : ℝ ↦ t₀ + σ) (Icc 0 δ) (Icc 0 τ) := fun σ hσ ↦
        ⟨by linarith [ht₀_Icc.1, hσ.1], by linarith [hσ.2, min_le_left (τ - t₀) (min δu δv / 2)]⟩
      exact ((hu_cont.comp hshift hmaps).sub (hv_cont.comp hshift hmaps)).norm
    have hgron : ∀ ρ ∈ Icc 0 δ, φ ρ ≤ 0 + (M_T * L) * ∫ σ in (0 : ℝ)..ρ, φ σ := by
      intro ρ hρ
      set t : ℝ := t₀ + ρ
      have ht_Icc : t ∈ Icc 0 τ :=
        ⟨by linarith [ht₀_Icc.1, hρ.1], by linarith [hρ.2, min_le_left (τ - t₀) (min δu δv / 2)]⟩
      have ht₀_uIcc : t₀ ∈ uIcc 0 t := by
        rw [uIcc_of_le (by linarith [ht₀_Icc.1, hρ.1])]
        exact ⟨ht₀_Icc.1, by linarith [hρ.1]⟩
      have hi_u := T.intervalIntegrable_convolution_integrand hFu_cont ht_Icc
      have hi_v := T.intervalIntegrable_convolution_integrand hFv_cont ht_Icc
      have hi_u1 : IntervalIntegrable (fun s ↦ T.op (t - s) (F (u s))) volume 0 t₀ :=
        hi_u.mono_set (uIcc_subset_uIcc_left ht₀_uIcc)
      have hi_u2 : IntervalIntegrable (fun s ↦ T.op (t - s) (F (u s))) volume t₀ t :=
        hi_u.mono_set (uIcc_subset_uIcc ht₀_uIcc right_mem_uIcc)
      have hi_v1 : IntervalIntegrable (fun s ↦ T.op (t - s) (F (v s))) volume 0 t₀ :=
        hi_v.mono_set (uIcc_subset_uIcc_left ht₀_uIcc)
      have hi_v2 : IntervalIntegrable (fun s ↦ T.op (t - s) (F (v s))) volume t₀ t :=
        hi_v.mono_set (uIcc_subset_uIcc ht₀_uIcc right_mem_uIcc)
      have h0t₀ : (∫ s in (0 : ℝ)..t₀, T.op (t - s) (F (u s))) =
          ∫ s in (0 : ℝ)..t₀, T.op (t - s) (F (v s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht₀_Icc.1] at hs
        rw [ht₀_mem.2 s hs]
      have hdiff_int : u t - v t =
          ∫ s in t₀..t, T.op (t - s) (F (u s) - F (v s)) := by
        rw [hu t ht_Icc, hv t ht_Icc, T.mildSolution_apply, T.mildSolution_apply,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals hi_u1 hi_u2,
          ← intervalIntegral.integral_add_adjacent_intervals hi_v1 hi_v2, h0t₀,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi_u2 hi_v2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← (T.op (t - s)).map_sub]
      have hshift_int : (∫ s in t₀..t, T.op (t - s) (F (u s) - F (v s))) =
          ∫ σ in (0 : ℝ)..ρ, T.op (ρ - σ) (F (u (t₀ + σ)) - F (v (t₀ + σ))) := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun s ↦ T.op (t - s) (F (u s) - F (v s))) t₀ (a := (0 : ℝ)) (b := ρ)
        simpa [t, add_sub_add_left_eq_sub] using hcomp.symm
      have hrhs_int : IntervalIntegrable (fun σ ↦ M_T * L * φ σ) volume 0 ρ :=
        ((hφ_cont.mono (Icc_subset_Icc_right hρ.2)).const_mul (M_T * L)).intervalIntegrable_of_Icc
          hρ.1
      rw [show φ ρ = ‖u t - v t‖ from rfl, hdiff_int, hshift_int]
      refine (intervalIntegral.norm_integral_le_of_norm_le hρ.1
        (Eventually.of_forall fun σ hσ ↦ ?_) hrhs_int).trans ?_
      · have hσ_mem : t₀ + σ ∈ Icc t₀ (t₀ + δ) := ⟨by linarith [hσ.1], by linarith [hσ.2, hρ.2]⟩
        have hS_bd : ‖T.op (ρ - σ)‖ ≤ M_T := hT_bound (ρ - σ)
          ⟨sub_nonneg.mpr hσ.2,
            by linarith [hσ.1, hρ.2, min_le_left (τ - t₀) (min δu δv / 2), ht₀_Icc.1]⟩
        have hF_bd := hF_lip (u (t₀ + σ)) (hu_ball _ hσ_mem) (v (t₀ + σ)) (hv_ball _ hσ_mem)
        calc ‖T.op (ρ - σ) (F (u (t₀ + σ)) - F (v (t₀ + σ)))‖
            ≤ ‖T.op (ρ - σ)‖ * ‖F (u (t₀ + σ)) - F (v (t₀ + σ))‖ :=
              (T.op (ρ - σ)).le_opNorm _
          _ ≤ M_T * (L * φ σ) := mul_le_mul hS_bd hF_bd (norm_nonneg _) hMT_nn
          _ = M_T * L * φ σ := by ring
      · rw [intervalIntegral.integral_const_mul, zero_add]
    have hφ_zero : ∀ ρ ∈ Icc 0 δ, φ ρ = 0 := fun ρ hρ ↦ by
      have hbd := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hgron ρ hρ
      rw [zero_mul] at hbd
      exact le_antisymm hbd (norm_nonneg _)
    have ht₀δ_mem : t₀ + δ ∈ agreeSet := by
      refine ⟨⟨by linarith [ht₀_Icc.1, hδ_pos], by linarith [min_le_left (τ - t₀) (min δu δv / 2)]⟩,
        fun s hs ↦ ?_⟩
      rcases le_or_gt s t₀ with hle | hgt
      · exact ht₀_mem.2 s ⟨hs.1, hle⟩
      · have hσ_mem : s - t₀ ∈ Icc 0 δ := ⟨sub_nonneg.mpr hgt.le, by linarith [hs.2]⟩
        have h0 := hφ_zero (s - t₀) hσ_mem
        simpa [φ, sub_eq_zero] using h0
    have hle_sup : t₀ + δ ≤ t₀ := le_csSup hbdd ht₀δ_mem
    linarith
  intro t ht
  rw [← ht₀_eq_τ] at ht
  exact ht₀_mem.2 t ht

end Uniqueness

section PazyClassical

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Pazy's classical differentiability theorem for autonomous semilinear mild solutions**:
if `U ⊆ E` is open, `F : E → E` is `ℝ`-Fréchet differentiable on `U` with continuous derivative
`DF : E → (E →L[ℝ] E)` on `U`, `τ ≥ 0`, `u₀ ∈ T.genDomain`, and `u` is continuous on `[0, τ]`
with `u([0, τ]) ⊆ U` satisfying Duhamel's mild equation on `[0, τ]`, then `u` is a classical
solution of `u'(t) = A u(t) + F(u(t))`, `u(0) = u₀` on `[0, τ]`, and its derivative `v = u'` on
`[0, τ]` is the unique continuous solution on `[0, τ]` of the linearized Volterra equation
`v(t) = T(t)(A u₀ + F(u₀)) + ∫₀ᵗ T(t - s) DF(u(s)) v(s) ds`. -/
theorem isClassicalSolutionOn_of_mildSolution_fderiv (T : C0Semigroup 𝕜 E) {U : Set E}
    (hU : IsOpen U) {F : E → E} {DF : E → E →L[ℝ] E}
    (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF U)
    {τ : ℝ} (hτ : 0 ≤ τ) {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) {u : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 τ)) (hu_mem : MapsTo u (Icc 0 τ) U)
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t) :
    T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 τ) ∧
      ∃ v : ℝ → E, ContinuousOn v (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ, HasDerivWithinAt u (v t) (Icc 0 τ) t) ∧
        (∀ t ∈ Ioo 0 τ, HasDerivAt u (v t) t) ∧
        (∀ t ∈ Icc 0 τ,
          v t = T.mildSolution (T.generator ⟨u₀, hu₀⟩ + F u₀) (fun s ↦ DF (u s) (v s)) t) ∧
        (∀ w : ℝ → E, ContinuousOn w (Icc 0 τ) →
          (∀ t ∈ Icc 0 τ,
            w t = T.mildSolution (T.generator ⟨u₀, hu₀⟩ + F u₀) (fun s ↦ DF (u s) (w s)) t) →
          EqOn w v (Icc 0 τ)) := by
  set Au₀ : E := T.generator ⟨u₀, hu₀⟩
  set z₀ : E := Au₀ + F u₀
  let B : ℝ → E →L[ℝ] E := fun s ↦ DF (u s)
  have hB_cont : ContinuousOn B (Icc 0 τ) := hDF.comp hu_cont hu_mem
  have hS_mild : ∀ w : ℝ → E, ContinuousOn w (Icc 0 τ) →
      (∀ t ∈ Icc 0 τ, w t = T.mildSolution z₀ (fun s ↦ B s (w s)) t) →
      T.toStronglyContinuousSemigroup.IsMildSolution (fun t y ↦ B t y + 0) z₀ τ w := by
    intro w hw_cont hw_eq
    refine ⟨hτ, hw_cont, fun t ht ↦ ?_⟩
    have hi_c : ContinuousOn
        (fun s ↦ T.toStronglyContinuousSemigroup.realOperator (t - s) (B s (w s) + 0))
        (Icc 0 t) := by
      refine (T.continuousOn_convolution_integrand (hB_cont.clm_apply hw_cont) ht).congr
        fun s hs ↦ ?_
      rw [add_zero, T.toStronglyContinuousSemigroup_realOperator_apply (sub_nonneg.mpr hs.2)]
    refine ⟨hi_c.intervalIntegrable_of_Icc ht.1, ?_⟩
    rw [hw_eq t ht, T.mildSolution_apply,
      T.toStronglyContinuousSemigroup_realOperator_apply ht.1 z₀]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only
    rw [add_zero, T.toStronglyContinuousSemigroup_realOperator_apply (sub_nonneg.mpr hs.2)]
  obtain ⟨v, hv_mild, hv_uniq⟩ :=
    T.toStronglyContinuousSemigroup.existsUnique_isMildSolution_nonautonomous
      hτ hB_cont continuousOn_const z₀
  have hv_cont : ContinuousOn v (Icc 0 τ) := hv_mild.continuousOn
  have hv_eq : ∀ t ∈ Icc 0 τ, v t = T.mildSolution z₀ (fun s ↦ B s (v s)) t := by
    intro t ht
    have hdu := hv_mild.duhamel_eq ht
    rw [T.toStronglyContinuousSemigroup_realOperator_apply ht.1 z₀] at hdu
    rw [hdu, T.mildSolution_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [T.toStronglyContinuousSemigroup_realOperator_apply (sub_nonneg.mpr hs.2), add_zero]
  have hv_uniq' : ∀ w : ℝ → E, ContinuousOn w (Icc 0 τ) →
      (∀ t ∈ Icc 0 τ, w t = T.mildSolution z₀ (fun s ↦ B s (w s)) t) →
      EqOn w v (Icc 0 τ) := fun w hw_cont hw_eq ↦ hv_uniq w (hS_mild w hw_cont hw_eq)
  have hu0_eq : u 0 = u₀ := by
    rw [hu 0 (left_mem_Icc.mpr hτ), T.mildSolution_zero_right]
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · have hu_class : T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 0) := by
      rw [T.isClassicalSolutionOn_iff]
      refine ⟨hu0_eq, v, hv_cont, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have hdom0 : u 0 ∈ T.genDomain := hu0_eq.symm ▸ hu₀
      have hsing : HasDerivWithinAt u (v 0) (Icc 0 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Icc_self, Set.sdiff_self, nhdsWithin_empty]
        exact tendsto_bot
      have hv0 : v 0 = z₀ := by
        simpa only [T.mildSolution_zero_right] using hv_eq 0 (left_mem_Icc.mpr le_rfl)
      have hgen0 : T.generator ⟨u 0, hdom0⟩ = Au₀ := by
        congr 1
        exact Subtype.ext hu0_eq
      exact ⟨hdom0, hsing, by rw [hv0, hgen0, hu0_eq]⟩
    refine ⟨hu_class, v, hv_cont, fun t ht ↦ ?_, fun t ht ↦ ?_, hv_eq, hv_uniq'⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [hasDerivWithinAt_iff_tendsto_slope, Icc_self, Set.sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
    · exact absurd ht.1 (not_lt.mpr ht.2.le)
  -- Case `0 < τ`.
  obtain ⟨M, ω, hM1, hb⟩ := T.exists_growthBound
  set M_T : ℝ := M * Real.exp (max ω 0 * τ)
  have hMT_ge : 1 ≤ M_T :=
    one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_exp (by positivity))
  have hMT_pos : 0 < M_T := by positivity
  have hT_bound : ∀ r ∈ Icc 0 τ, ‖T.op r‖ ≤ M_T := fun r hr ↦
    hb.norm_op_le_on_Icc hr.1 hr.2
  obtain ⟨M_D0, hMD0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  obtain ⟨M_v0, hMv0⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  set M_D : ℝ := max M_D0 0
  set M_v : ℝ := max M_v0 0
  have hMD_nn : 0 ≤ M_D := le_max_right _ _
  have hMv_nn : 0 ≤ M_v := le_max_right _ _
  have hBD : ∀ s ∈ Icc 0 τ, ‖B s‖ ≤ M_D := fun s hs ↦ (hMD0 s hs).trans (le_max_left _ _)
  have hBv : ∀ s ∈ Icc 0 τ, ‖v s‖ ≤ M_v := fun s hs ↦ (hMv0 s hs).trans (le_max_left _ _)
  have hFu_cont : ContinuousOn (fun s ↦ F (u s)) (Icc 0 τ) := fun s hs ↦
    (hF (u s) (hu_mem hs)).continuousAt.comp_continuousWithinAt (hu_cont s hs)
  -- Step 1: Forward difference quotient identity on `[0, τ - h]`.
  have hdiff_id : ∀ h ∈ Ioc 0 τ, ∀ t ∈ Icc 0 (τ - h),
      h⁻¹ • (u (t + h) - u t) - v t =
        T.op t (h⁻¹ • (T.op h u₀ - u₀) - Au₀) +
          T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀)) +
          ∫ s in (0 : ℝ)..t,
            T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s)) := by
    intro h hh t ht
    have hh_pos : 0 < h := hh.1
    have hth_Icc : t + h ∈ Icc 0 τ := ⟨by linarith [ht.1, hh.1], by linarith [ht.2]⟩
    have ht_Icc : t ∈ Icc 0 τ := ⟨ht.1, by linarith [ht.2, hh.1]⟩
    have hh_Icc : h ∈ Icc 0 τ := ⟨hh.1.le, hh.2⟩
    have hu_th := hu (t + h) hth_Icc
    have hu_t := hu t ht_Icc
    have hv_t := hv_eq t ht_Icc
    rw [T.mildSolution_apply] at hu_th hu_t hv_t
    have hi_full := T.intervalIntegrable_convolution_integrand hFu_cont hth_Icc
    have hh_uIcc : h ∈ uIcc 0 (t + h) := by
      rw [uIcc_of_le hth_Icc.1]
      exact ⟨hh.1.le, by linarith [ht.1]⟩
    have hi1 : IntervalIntegrable (fun s ↦ T.op (t + h - s) (F (u s))) volume 0 h :=
      hi_full.mono_set (uIcc_subset_uIcc_left hh_uIcc)
    have hi2 : IntervalIntegrable (fun s ↦ T.op (t + h - s) (F (u s))) volume h (t + h) :=
      hi_full.mono_set (uIcc_subset_uIcc hh_uIcc right_mem_uIcc)
    have hsplit : (∫ s in (0 : ℝ)..(t + h), T.op (t + h - s) (F (u s))) =
        T.op t (∫ s in (0 : ℝ)..h, T.op (h - s) (F (u s))) +
          ∫ s in (0 : ℝ)..t, T.op (t - s) (F (u (s + h))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      congr 1
      · have hi_h := T.intervalIntegrable_convolution_integrand hFu_cont hh_Icc
        have hcomm : (T.op t) (∫ s in (0 : ℝ)..h, T.op (h - s) (F (u s))) =
            ∫ s in (0 : ℝ)..h, T.op t (T.op (h - s) (F (u s))) :=
          (((T.op t).restrictScalars ℝ).intervalIntegral_comp_comm hi_h).symm
        rw [hcomm]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hh.1.le] at hs
        have h_add : t + h - s = t + (h - s) := by ring
        rw [h_add, T.op_add_apply ht.1 (sub_nonneg.mpr hs.2)]
      · have hcomp := intervalIntegral.integral_comp_add_right
          (fun s ↦ T.op (t + h - s) (F (u s))) h (a := (0 : ℝ)) (b := t)
        simpa [zero_add, add_comm h t, add_sub_add_right_eq_sub] using hcomp.symm
    have h_op_th : T.op (t + h) u₀ = T.op t (T.op h u₀) :=
      T.op_add_apply ht.1 hh.1.le u₀
    have hi_h := T.intervalIntegrable_convolution_integrand hFu_cont hh_Icc
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ F u₀) volume 0 h :=
      intervalIntegrable_const
    have h_avg_eq : T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀)) =
        T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, T.op (h - s) (F (u s))) - T.op t (F u₀) := by
      rw [intervalIntegral.integral_sub hi_h hi_const, intervalIntegral.integral_const,
        sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul, (T.op t).map_sub]
    have hi_Fut := T.intervalIntegrable_convolution_integrand hFu_cont ht_Icc
    have hi_Fut_h : IntervalIntegrable (fun s ↦ T.op (t - s) (F (u (s + h)))) volume 0 t := by
      have hFu_shift : ContinuousOn (fun s ↦ F (u (s + h))) (Icc 0 t) := by
        have hmaps : MapsTo (fun s : ℝ ↦ s + h) (Icc 0 t) (Icc 0 τ) := fun s hs ↦
          ⟨by linarith [hs.1, hh.1], by linarith [hs.2, ht.2]⟩
        exact hFu_cont.comp (continuous_id.add continuous_const).continuousOn hmaps
      exact T.intervalIntegrable_convolution_integrand (τ := t)
        (fun s hs ↦ hFu_shift s hs) (right_mem_Icc.mpr ht.1)
    have hi_Bv := T.intervalIntegrable_convolution_integrand
      (hB_cont.clm_apply hv_cont) ht_Icc
    have h_tail_eq :
        (∫ s in (0 : ℝ)..t, T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))) =
          h⁻¹ • ((∫ s in (0 : ℝ)..t, T.op (t - s) (F (u (s + h)))) -
            ∫ s in (0 : ℝ)..t, T.op (t - s) (F (u s))) -
          ∫ s in (0 : ℝ)..t, T.op (t - s) (B s (v s)) := by
      have hi_diff : IntervalIntegrable
          (fun s ↦ h⁻¹ • (T.op (t - s) (F (u (s + h))) - T.op (t - s) (F (u s)))) volume 0 t :=
        (hi_Fut_h.sub hi_Fut).smul h⁻¹
      have hcongr : (∫ s in (0 : ℝ)..t,
            T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))) =
          ∫ s in (0 : ℝ)..t,
            (h⁻¹ • (T.op (t - s) (F (u (s + h))) - T.op (t - s) (F (u s))) -
              T.op (t - s) (B s (v s))) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [(T.op (t - s)).map_sub, (T.op (t - s)).map_smul_of_tower, (T.op (t - s)).map_sub]
      rw [hcongr, intervalIntegral.integral_sub hi_diff hi_Bv,
        intervalIntegral.integral_smul, intervalIntegral.integral_sub hi_Fut_h hi_Fut]
    rw [hu_th, hu_t, hv_t, hsplit, h_op_th, h_avg_eq, h_tail_eq]
    have h_op_smul : h⁻¹ • (T.op t (T.op h u₀) - T.op t u₀) =
        T.op t (h⁻¹ • (T.op h u₀ - u₀)) := by
      rw [← (T.op t).map_sub, ← (T.op t).map_smul_of_tower]
    have h_op_split : T.op t (h⁻¹ • (T.op h u₀ - u₀) - Au₀) =
        T.op t (h⁻¹ • (T.op h u₀ - u₀)) - T.op t Au₀ := (T.op t).map_sub _ _
    have h_z0 : T.op t z₀ = T.op t Au₀ + T.op t (F u₀) := (T.op t).map_add Au₀ (F u₀)
    have h_smul_add : h⁻¹ • (T.op t (T.op h u₀) +
        (T.op t (∫ s in (0 : ℝ)..h, T.op (h - s) (F (u s))) +
          ∫ s in (0 : ℝ)..t, T.op (t - s) (F (u (s + h)))) -
        (T.op t u₀ + ∫ s in (0 : ℝ)..t, T.op (t - s) (F (u s)))) =
        T.op t (h⁻¹ • (T.op h u₀ - u₀)) +
        T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, T.op (h - s) (F (u s))) +
        h⁻¹ • ((∫ s in (0 : ℝ)..t, T.op (t - s) (F (u (s + h)))) -
          ∫ s in (0 : ℝ)..t, T.op (t - s) (F (u s))) := by
      rw [← h_op_smul, (T.op t).map_smul_of_tower]
      simp only [smul_add, smul_sub]
      abel
    rw [h_smul_add, h_op_split, h_z0]
    abel
  -- Step 2: Uniform convergence of forward difference quotients on `[0, τ - h]`.
  have hquot : ∀ η > 0, ∃ h₀ ∈ Ioc 0 τ, ∀ h ∈ Ioc 0 h₀, ∀ t ∈ Icc 0 (τ - h),
      ‖h⁻¹ • (u (t + h) - u t) - v t‖ ≤ η := by
    intro η hη
    set expC : ℝ := Real.exp (M_T * (M_D + 1) * τ)
    have hexpC_pos : 0 < expC := Real.exp_pos _
    set C₀ : ℝ := τ * M_T * (M_v + 1) * expC
    have hC₀_pos : 0 < C₀ := by positivity
    set ε : ℝ := min 1 (η / (2 * C₀))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    set α : ℝ := η / (4 * expC)
    have hα_pos : 0 < α := by positivity
    -- (i) Uniform Fréchet remainder on `K = u '' [0, τ]` and uniform continuity of `u`.
    have hK_comp : IsCompact (u '' Icc 0 τ) := isCompact_Icc.image_of_continuousOn hu_cont
    obtain ⟨δ_F, hδF_pos, hδF⟩ := norm_sub_fderiv_le_of_isCompact hU hF hDF hK_comp
      hu_mem.image_subset hε_pos
    have hu_uc : UniformContinuousOn u (Icc 0 τ) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
    rw [Metric.uniformContinuousOn_iff] at hu_uc
    obtain ⟨h₁', hh₁'_pos, hh₁'⟩ := hu_uc δ_F hδF_pos
    set h₁ : ℝ := h₁' / 2
    have hh₁_pos : 0 < h₁ := half_pos hh₁'_pos
    -- (ii) Generator difference quotient bound at `u₀`.
    have hgen_t := T.generator_tendsto_real ⟨u₀, hu₀⟩
    rw [Metric.tendsto_nhdsWithin_nhds] at hgen_t
    obtain ⟨h₂', hh₂'_pos, hh₂'⟩ := hgen_t (α / M_T) (div_pos hα_pos hMT_pos)
    set h₂ : ℝ := h₂' / 2
    have hh₂_pos : 0 < h₂ := half_pos hh₂'_pos
    -- (iii) Continuity of `F ∘ u` and `T(r) (F u₀)` at `0`.
    have hFu_0 : ContinuousWithinAt (fun s ↦ F (u s)) (Icc 0 τ) 0 :=
      hFu_cont 0 (left_mem_Icc.mpr hτ_pos.le)
    rw [Metric.continuousWithinAt_iff] at hFu_0
    obtain ⟨h₃₁, hh₃₁_pos, hh₃₁⟩ := hFu_0 (α / (2 * M_T ^ 2)) (by positivity)
    have hT_0 := Metric.tendsto_nhdsWithin_nhds.mp (T.tendsto_zero (F u₀))
      (α / (2 * M_T)) (by positivity)
    obtain ⟨h₃₂, hh₃₂_pos, hh₃₂⟩ := hT_0
    set h₃ : ℝ := min τ (min h₃₁ h₃₂ / 2)
    have hh₃_pos : 0 < h₃ := lt_min hτ_pos (by positivity)
    set h₀ : ℝ := min τ (min h₁ (min h₂ h₃))
    have hh₀_pos : 0 < h₀ := lt_min hτ_pos (lt_min hh₁_pos (lt_min hh₂_pos hh₃_pos))
    have hh₀_le_τ : h₀ ≤ τ := min_le_left _ _
    refine ⟨h₀, ⟨hh₀_pos, hh₀_le_τ⟩, fun h hh ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have hh_le_τ : h ≤ τ := hh.2.trans hh₀_le_τ
    have hh_le_h₁ : h ≤ h₁ := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_le_h₂ : h ≤ h₂ :=
      hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh_le_h₃ : h ≤ h₃ :=
      hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h_gen_bd : M_T * ‖h⁻¹ • (T.op h u₀ - u₀) - Au₀‖ ≤ α := by
      have hh_dist : dist h 0 < h₂' := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        exact lt_of_le_of_lt hh_le_h₂ (half_lt_self hh₂'_pos)
      have hbd := (hh₂' hh_pos hh_dist).le
      rw [dist_eq_norm] at hbd
      calc M_T * ‖h⁻¹ • (T.op h u₀ - u₀) - Au₀‖
          ≤ M_T * (α / M_T) := mul_le_mul_of_nonneg_left hbd hMT_pos.le
        _ = α := mul_div_cancel₀ α hMT_pos.ne'
    have h_avg_bd : ∀ s ∈ Icc 0 h, ‖T.op (h - s) (F (u s)) - F u₀‖ ≤ α / M_T := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans hh_le_τ⟩
      have hhs_Icc : h - s ∈ Icc 0 τ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hh_le_τ]⟩
      have hs_lt : dist s 0 < h₃₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        calc s ≤ h := hs.2
          _ ≤ h₃ := hh_le_h₃
          _ ≤ min h₃₁ h₃₂ / 2 := min_le_right _ _
          _ < min h₃₁ h₃₂ := half_lt_self (lt_min hh₃₁_pos hh₃₂_pos)
          _ ≤ h₃₁ := min_le_left _ _
      have h1 : ‖F (u s) - F u₀‖ ≤ α / (2 * M_T ^ 2) := by
        rw [← hu0_eq, ← dist_eq_norm]
        exact (hh₃₁ hs_Icc hs_lt).le
      have h2 : ‖T.op (h - s) (F u₀) - F u₀‖ ≤ α / (2 * M_T) := by
        have hrs_lt : dist (h - s) 0 < h₃₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          calc h - s ≤ h := sub_le_self h hs.1
            _ ≤ h₃ := hh_le_h₃
            _ ≤ min h₃₁ h₃₂ / 2 := min_le_right _ _
            _ < min h₃₁ h₃₂ := half_lt_self (lt_min hh₃₁_pos hh₃₂_pos)
            _ ≤ h₃₂ := min_le_right _ _
        rw [← dist_eq_norm]
        exact (hh₃₂ (sub_nonneg.mpr hs.2) hrs_lt).le
      have hsplit_norm : T.op (h - s) (F (u s)) - F u₀ =
          T.op (h - s) (F (u s) - F u₀) + (T.op (h - s) (F u₀) - F u₀) := by
        rw [(T.op (h - s)).map_sub]
        abel
      rw [hsplit_norm]
      have h_op1 : ‖T.op (h - s) (F (u s) - F u₀)‖ ≤ α / (2 * M_T) := by
        calc ‖T.op (h - s) (F (u s) - F u₀)‖
            ≤ ‖T.op (h - s)‖ * ‖F (u s) - F u₀‖ := (T.op (h - s)).le_opNorm _
          _ ≤ M_T * (α / (2 * M_T ^ 2)) :=
            mul_le_mul (hT_bound (h - s) hhs_Icc) h1 (norm_nonneg _) hMT_pos.le
          _ = α / (2 * M_T) := by
            field_simp [hMT_pos.ne']
      calc ‖T.op (h - s) (F (u s) - F u₀) + (T.op (h - s) (F u₀) - F u₀)‖
          ≤ ‖T.op (h - s) (F (u s) - F u₀)‖ + ‖T.op (h - s) (F u₀) - F u₀‖ := norm_add_le _ _
        _ ≤ α / (2 * M_T) + α / (2 * M_T) := add_le_add h_op1 h2
        _ = α / M_T := by ring
    let ψ : ℝ → ℝ := fun t ↦ ‖h⁻¹ • (u (t + h) - u t) - v t‖
    have hψ_cont : ContinuousOn ψ (Icc 0 (τ - h)) := by
      have hshift : ContinuousOn (fun t : ℝ ↦ t + h) (Icc 0 (τ - h)) :=
        (continuous_id.add continuous_const).continuousOn
      have hmaps_sh : MapsTo (fun t : ℝ ↦ t + h) (Icc 0 (τ - h)) (Icc 0 τ) := fun t ht ↦
        ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
      have hmaps_id : MapsTo id (Icc 0 (τ - h)) (Icc 0 τ) := fun t ht ↦ by
        simp only [mem_Icc, id_eq] at ht ⊢
        exact ⟨ht.1, by linarith [ht.2, hh_pos]⟩
      have hv_sub : ContinuousOn v (Icc 0 (τ - h)) := hv_cont.mono hmaps_id
      exact ((((hu_cont.comp hshift hmaps_sh).sub (hu_cont.mono hmaps_id)).const_smul
        h⁻¹).sub hv_sub).norm
    have hgron : ∀ t ∈ Icc 0 (τ - h),
        ψ t ≤ (2 * α + τ * M_T * M_v * ε) + (M_T * (M_D + 1)) * ∫ s in (0 : ℝ)..t, ψ s := by
      intro t ht
      have ht_Icc : t ∈ Icc 0 τ := ⟨ht.1, by linarith [ht.2, hh_pos]⟩
      have h_id := hdiff_id h ⟨hh_pos, hh_le_τ⟩ t ht
      have h_term1 : ‖T.op t (h⁻¹ • (T.op h u₀ - u₀) - Au₀)‖ ≤ α :=
        ((T.op t).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right (hT_bound t ht_Icc) (norm_nonneg _)).trans h_gen_bd)
      have h_term2 : ‖T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀))‖ ≤
          α := by
        have hint_bd : ‖∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀)‖ ≤ h * (α / M_T) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
            (Eventually.of_forall fun s hs ↦ h_avg_bd s ⟨hs.1.le, hs.2⟩)
            intervalIntegrable_const |>.trans_eq ?_
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc ‖T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀))‖
            ≤ ‖T.op t‖ * ‖h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀)‖ :=
              (T.op t).le_opNorm _
          _ ≤ M_T * (h⁻¹ * (h * (α / M_T))) := by
              refine mul_le_mul (hT_bound t ht_Icc) ?_ (norm_nonneg _) hMT_pos.le
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
              exact mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hh_pos.le)
          _ = α := by field_simp [hh_pos.ne', hMT_pos.ne']
      have hrhs_int : IntervalIntegrable (fun s ↦ M_T * ((M_D + 1) * ψ s + ε * M_v))
          volume 0 t := by
        have hmaps : MapsTo id (Icc 0 t) (Icc 0 (τ - h)) := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
        have hψ_t : ContinuousOn ψ (Icc 0 t) := hψ_cont.mono hmaps
        exact (continuousOn_const.mul
          ((continuousOn_const.mul hψ_t).add continuousOn_const)).intervalIntegrable_of_Icc ht.1
      have h_term3 : ‖∫ s in (0 : ℝ)..t,
            T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))‖ ≤
          τ * M_T * M_v * ε + M_T * (M_D + 1) * ∫ s in (0 : ℝ)..t, ψ s := by
        have h_int_le : ‖∫ s in (0 : ℝ)..t,
              T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))‖ ≤
            ∫ s in (0 : ℝ)..t, M_T * ((M_D + 1) * ψ s + ε * M_v) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1
            (Eventually.of_forall fun s hs ↦ ?_) hrhs_int
          have hs_Icc : s ∈ Icc 0 τ := ⟨hs.1.le, by linarith [hs.2, ht.2, hh_pos]⟩
          have hsh_Icc : s + h ∈ Icc 0 τ := ⟨by linarith [hs.1, hh_pos], by linarith [hs.2, ht.2]⟩
          have hts_Icc : t - s ∈ Icc 0 τ := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht_Icc.2]⟩
          have hs_dist : dist (s + h) s < h₁' := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
            exact lt_of_le_of_lt hh_le_h₁ (half_lt_self hh₁'_pos)
          have hu_close : ‖u (s + h) - u s‖ < δ_F := by
            rw [← dist_eq_norm]
            exact hh₁' (s + h) hsh_Icc s hs_Icc hs_dist
          have hrem := (hδF (u s) (mem_image_of_mem u hs_Icc) (u (s + h)) hu_close).2
          have h_f_split : h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s) =
              B s (h⁻¹ • (u (s + h) - u s) - v s) +
                h⁻¹ • (F (u (s + h)) - F (u s) - B s (u (s + h) - u s)) := by
            simp only [(B s).map_sub, (B s).map_smul, smul_sub]
            abel
          have h_f_bd : ‖h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s)‖ ≤
              (M_D + 1) * ψ s + ε * M_v := by
            rw [h_f_split]
            have hb1 : ‖B s (h⁻¹ • (u (s + h) - u s) - v s)‖ ≤ M_D * ψ s :=
              ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBD s hs_Icc) (norm_nonneg _))
            have hb2 : ‖h⁻¹ • (F (u (s + h)) - F (u s) - B s (u (s + h) - u s))‖ ≤
                ε * ‖h⁻¹ • (u (s + h) - u s)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
              calc h⁻¹ * ‖F (u (s + h)) - F (u s) - B s (u (s + h) - u s)‖
                  ≤ h⁻¹ * (ε * ‖u (s + h) - u s‖) :=
                    mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hh_pos.le)
                _ = ε * (h⁻¹ * ‖u (s + h) - u s‖) := by ring
            have hb3 : ‖h⁻¹ • (u (s + h) - u s)‖ ≤ ψ s + M_v := by
              have htri : h⁻¹ • (u (s + h) - u s) = (h⁻¹ • (u (s + h) - u s) - v s) + v s := by
                abel
              rw [htri]
              exact (norm_add_le _ _).trans (add_le_add le_rfl (hBv s hs_Icc))
            calc ‖B s (h⁻¹ • (u (s + h) - u s) - v s) +
                  h⁻¹ • (F (u (s + h)) - F (u s) - B s (u (s + h) - u s))‖
                ≤ ‖B s (h⁻¹ • (u (s + h) - u s) - v s)‖ +
                  ‖h⁻¹ • (F (u (s + h)) - F (u s) - B s (u (s + h) - u s))‖ := norm_add_le _ _
              _ ≤ M_D * ψ s + ε * (ψ s + M_v) := add_le_add hb1
                  (hb2.trans (mul_le_mul_of_nonneg_left hb3 hε_pos.le))
              _ = (M_D + ε) * ψ s + ε * M_v := by ring
              _ ≤ (M_D + 1) * ψ s + ε * M_v := by gcongr
          exact ((T.op (t - s)).le_opNorm _).trans
            (mul_le_mul (hT_bound (t - s) hts_Icc) h_f_bd (norm_nonneg _) hMT_pos.le)
        refine h_int_le.trans ?_
        have hψ_int : IntervalIntegrable ψ volume 0 t := by
          have hmaps : MapsTo id (Icc 0 t) (Icc 0 (τ - h)) := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
          exact (hψ_cont.mono hmaps).intervalIntegrable_of_Icc ht.1
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hψ_int.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_add]
        have h_t_le : M_T * (t * (ε * M_v)) ≤ τ * M_T * M_v * ε := by
          calc M_T * (t * (ε * M_v)) = t * M_T * M_v * ε := by ring
            _ ≤ τ * M_T * M_v * ε := by gcongr; exact ht_Icc.2
        linarith
      calc ψ t = ‖h⁻¹ • (u (t + h) - u t) - v t‖ := rfl
        _ = ‖T.op t (h⁻¹ • (T.op h u₀ - u₀) - Au₀) +
              T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀)) +
              ∫ s in (0 : ℝ)..t,
                T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))‖ := by rw [h_id]
        _ ≤ ‖T.op t (h⁻¹ • (T.op h u₀ - u₀) - Au₀)‖ +
              ‖T.op t (h⁻¹ • ∫ s in (0 : ℝ)..h, (T.op (h - s) (F (u s)) - F u₀))‖ +
              ‖∫ s in (0 : ℝ)..t,
                T.op (t - s) (h⁻¹ • (F (u (s + h)) - F (u s)) - B s (v s))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ α + α + (τ * M_T * M_v * ε + M_T * (M_D + 1) * ∫ s in (0 : ℝ)..t, ψ s) :=
            add_le_add (add_le_add h_term1 h_term2) h_term3
        _ = (2 * α + τ * M_T * M_v * ε) + M_T * (M_D + 1) * ∫ s in (0 : ℝ)..t, ψ s := by ring
    intro t ht
    have hbd := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont (by positivity) hgron t ht
    rw [sub_zero] at hbd
    have hexp_le : Real.exp (M_T * (M_D + 1) * t) ≤ expC :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, hh_pos]) (by positivity))
    have h_part1 : 2 * α * Real.exp (M_T * (M_D + 1) * t) ≤ η / 2 := by
      calc 2 * α * Real.exp (M_T * (M_D + 1) * t)
          ≤ 2 * α * expC := by gcongr
        _ = η / 2 := by dsimp only [α]; field_simp [hexpC_pos.ne']; norm_num
    have h_part2 : τ * M_T * M_v * ε * Real.exp (M_T * (M_D + 1) * t) ≤ η / 2 := by
      have hC_ge : τ * M_T * M_v * expC ≤ C₀ := by
        dsimp only [C₀]
        gcongr
        linarith
      calc τ * M_T * M_v * ε * Real.exp (M_T * (M_D + 1) * t)
          ≤ τ * M_T * M_v * ε * expC := by gcongr
        _ = (τ * M_T * M_v * expC) * ε := by ring
        _ ≤ C₀ * (η / (2 * C₀)) := mul_le_mul hC_ge (min_le_right _ _) hε_pos.le hC₀_pos.le
        _ = η / 2 := by field_simp [hC₀_pos.ne']
    calc ψ t
        ≤ (2 * α + τ * M_T * M_v * ε) * Real.exp (M_T * (M_D + 1) * t) := hbd
      _ = 2 * α * Real.exp (M_T * (M_D + 1) * t) +
            τ * M_T * M_v * ε * Real.exp (M_T * (M_D + 1) * t) := by ring
      _ ≤ η / 2 + η / 2 := add_le_add h_part1 h_part2
      _ = η := add_halves η
  -- Step 3: Differentiability and inhomogeneous classical solvability.
  obtain ⟨hu_deriv, hu_deriv_Ioo⟩ :=
    hasDerivWithinAt_Icc_of_tendstoUniformlyOn_forwardQuotient hτ_pos hv_cont hquot
  let f : ℝ → E := fun t ↦ F (u t)
  let f' : ℝ → E := fun t ↦ DF (u t) (v t)
  have hf'_cont : ContinuousOn f' (Icc 0 τ) := hB_cont.clm_apply hv_cont
  have hf_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t := fun t ht ↦
    (hF (u t) (hu_mem ht)).comp_hasDerivWithinAt t (hu_deriv t ht)
  have hclass_mild := T.isClassicalSolutionOn_mildSolution hτ_pos.le hu₀ hf'_cont hf_deriv
  have hu_class : T.IsClassicalSolutionOn u₀ f u (Icc 0 τ) :=
    hclass_mild.congr (left_mem_Icc.mpr hτ_pos.le) (eqOn_refl _ _) fun t ht ↦ (hu t ht).symm
  exact ⟨hu_class, v, hv_cont, hu_deriv, hu_deriv_Ioo, hv_eq, hv_uniq'⟩

end PazyClassical

section Corollaries

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Open-domain `C¹` formulation of Pazy's classical regularity theorem**: if `U ⊆ E` is open,
`F : E → E` is `ContDiffOn ℝ 1 F U`, `τ ≥ 0`, `u₀ ∈ T.genDomain`, and `u` is a continuous mild
solution on `[0, τ]` taking values in `U`, then `u` is a classical solution on `[0, τ]`. -/
theorem isClassicalSolutionOn_of_mildSolution_contDiffOn (T : C0Semigroup 𝕜 E) {U : Set E}
    (hU : IsOpen U) {F : E → E} (hF : ContDiffOn ℝ 1 F U) {τ : ℝ} (hτ : 0 ≤ τ)
    {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) {u : ℝ → E} (hu_cont : ContinuousOn u (Icc 0 τ))
    (hu_mem : MapsTo u (Icc 0 τ) U)
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t) :
    T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 τ) := by
  have hF_diff : DifferentiableOn ℝ F U := hF.differentiableOn one_ne_zero
  have hF_has : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx ↦
    ((hF_diff x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hDF_cont : ContinuousOn (fderiv ℝ F) U := by
    refine (hF.continuousOn_fderivWithin (IsOpen.uniqueDiffOn hU) le_rfl).congr fun x hx ↦ ?_
    exact (((hF_diff x hx).differentiableAt (hU.mem_nhds hx)).fderivWithin
      (IsOpen.uniqueDiffWithinAt hU hx)).symm
  exact (isClassicalSolutionOn_of_mildSolution_fderiv T hU hF_has hDF_cont hτ hu₀
    hu_cont hu_mem hu).1

/-- **Global `C¹` formulation of Pazy's classical regularity theorem (Pazy, Ch. 6, Thm. 1.6)**:
if `F : E → E` is `ContDiff ℝ 1 F`, `τ ≥ 0`, `u₀ ∈ T.genDomain`, and `u` is a continuous mild
solution on `[0, τ]`, then `u` is a classical solution on `[0, τ]`. -/
theorem isClassicalSolutionOn_of_mildSolution_contDiff (T : C0Semigroup 𝕜 E) {F : E → E}
    (hF : ContDiff ℝ 1 F) {τ : ℝ} (hτ : 0 ≤ τ) {u₀ : E} (hu₀ : u₀ ∈ T.genDomain)
    {u : ℝ → E} (hu_cont : ContinuousOn u (Icc 0 τ))
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t) :
    T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 τ) :=
  isClassicalSolutionOn_of_mildSolution_contDiffOn T isOpen_univ hF.contDiffOn hτ hu₀
    hu_cont (mapsTo_univ _ _) hu

/-- **Global-in-time classical regularity on `[0, ∞)`**: under the `C¹` open-domain hypotheses
on `[0, ∞)`, every continuous mild solution `u` on `[0, ∞)` with `u₀ ∈ T.genDomain` and
`u([0, ∞)) ⊆ U` is a classical solution on `[0, ∞)` with two-sided derivative on `(0, ∞)`. -/
theorem isClassicalSolutionOn_Ici_of_mildSolution_fderiv (T : C0Semigroup 𝕜 E) {U : Set E}
    (hU : IsOpen U) {F : E → E} {DF : E → E →L[ℝ] E}
    (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF U)
    {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) {u : ℝ → E}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_mem : MapsTo u (Ici 0) U)
    (hu : ∀ t ∈ Ici 0, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t) :
    T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Ici 0) ∧
      ∀ t ∈ Ioi 0, ∃ ht : u t ∈ T.genDomain,
        HasDerivAt u (T.generator ⟨u t, ht⟩ + F (u t)) t := by
  have hloc : ∀ τ : ℝ, 0 ≤ τ →
      T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 τ) := fun τ hτ ↦
    (isClassicalSolutionOn_of_mildSolution_fderiv T hU hF hDF hτ hu₀
      (hu_cont.mono Icc_subset_Ici_self) (hu_mem.mono_left Icc_subset_Ici_self)
      fun t ht ↦ hu t ht.1).1
  have hu0 : u 0 = u₀ := (hloc 0 le_rfl).apply_zero
  have hdom : ∀ t ∈ Ici 0, u t ∈ T.genDomain := fun t ht ↦
    (hloc (t + 1) (by linarith [mem_Ici.mp ht])).mem_genDomain ⟨ht, by linarith⟩
  let u' : ℝ → E := fun t ↦
    if ht : 0 ≤ t then T.generator ⟨u t, hdom t ht⟩ + F (u t) else 0
  have hu'_cont : ContinuousOn u' (Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hc := hloc (t + 1) (by linarith)
    rw [T.isClassicalSolutionOn_iff] at hc
    obtain ⟨_, v, hv_cont, hv_eq⟩ := hc
    have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith)))
        Ico_subset_Icc_self
    have heq : ∀ s ∈ Icc 0 (t + 1), v s = u' s := fun s hs ↦ by
      obtain ⟨_, _, hvs⟩ := hv_eq s hs
      rw [hvs]; dsimp only [u']; split_ifs with h0
      · rfl
      · exact absurd hs.1 h0
    refine ((hv_cont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (Eventually.mono hnhds fun s hs ↦ (heq s hs).symm) (heq t ⟨ht, by linarith⟩).symm
  have hu_ici : T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Ici 0) := by
    rw [T.isClassicalSolutionOn_iff]
    refine ⟨hu0, u', hu'_cont, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hc := hloc (t + 1) (by linarith)
    have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith)))
        Ico_subset_Icc_self
    have h_eq : T.generator ⟨u t, hc.mem_genDomain ⟨ht, by linarith⟩⟩ + F (u t) = u' t := by
      dsimp only [u']; split_ifs; rfl
    refine ⟨hdom t ht, ?_, h_eq.symm⟩
    rw [← h_eq]
    exact (hc.hasDerivWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨hu_ici, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hc := hloc (t + 1) (by linarith)
  exact ⟨hc.mem_genDomain ⟨ht0.le, by linarith⟩,
    (hc.hasDerivWithinAt ⟨ht0.le, by linarith⟩).hasDerivAt (Icc_mem_nhds ht0 (by linarith))⟩

end Corollaries

end ClassicalRegularity

/-! ### 3. Local Classical Well-Posedness for `C¹` Autonomous Nonlinearities -/

section LocalWellPosedness

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Local classical well-posedness for `C¹` autonomous semilinear Cauchy problems**: if
`U ⊆ E` is open, `F : E → E` is `ℝ`-Fréchet differentiable on `U` with continuous derivative
`DF : U → (E →L[ℝ] E)`, and `u₀ ∈ D(A) ∩ U`, then there exist `T₀ > 0` and a classical solution
`u` of `u'(t) = A u(t) + F(u(t))`, `u(0) = u₀` on `[0, T₀]` taking values in `U`, and `u` is
unique on `[0, T₀]` among all continuous mild solutions taking values in `U`. -/
theorem exists_isClassicalSolutionOn_local_fderiv (T : C0Semigroup 𝕜 E) {U : Set E}
    (hU : IsOpen U) {F : E → E} {DF : E → E →L[ℝ] E}
    (hF : ∀ x ∈ U, HasFDerivAt F (DF x) x) (hDF : ContinuousOn DF U)
    {u₀ : E} (hu₀_dom : u₀ ∈ T.genDomain) (hu₀_mem : u₀ ∈ U) :
    ∃ T₀ > (0 : ℝ), ∃ u : ℝ → E,
      MapsTo u (Icc 0 T₀) U ∧
      T.IsClassicalSolutionOn u₀ (fun t ↦ F (u t)) u (Icc 0 T₀) ∧
      (∀ v : ℝ → E, ContinuousOn v (Icc 0 T₀) → MapsTo v (Icc 0 T₀) U →
        (∀ t ∈ Icc 0 T₀, v t = T.mildSolution u₀ (fun s ↦ F (v s)) t) →
        EqOn v u (Icc 0 T₀)) := by
  classical
  obtain ⟨r, hr_pos, hr_sub, hF_lip⟩ := exists_closedBall_lipschitz_of_fderiv hU hF hDF hu₀_mem
  set L : ℝ := ‖DF u₀‖ + 1
  have hL_pos : 0 < L := by positivity
  set B_F : ℝ := ‖F u₀‖ + L * r
  have hBF_nn : 0 ≤ B_F := by positivity
  have hF_bd : ∀ y ∈ Metric.closedBall u₀ r, ‖F y‖ ≤ B_F := fun y hy ↦ by
    have h1 := hF_lip y hy u₀ (Metric.mem_closedBall_self hr_pos.le)
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    calc ‖F y‖ = ‖(F y - F u₀) + F u₀‖ := by abel_nf
      _ ≤ ‖F y - F u₀‖ + ‖F u₀‖ := norm_add_le _ _
      _ ≤ L * ‖y - u₀‖ + ‖F u₀‖ := add_le_add h1 le_rfl
      _ ≤ L * r + ‖F u₀‖ := by gcongr
      _ = B_F := add_comm _ _
  obtain ⟨M, ω, hM1, hb⟩ := T.exists_growthBound
  set M₁ : ℝ := M * Real.exp (max ω 0)
  have hM1_ge : 1 ≤ M₁ :=
    one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_exp (le_max_right _ _))
  have hM1_pos : 0 < M₁ := by positivity
  have hT_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖T.op t‖ ≤ M₁ := fun t ht ↦ by
    simpa only [mul_one] using hb.norm_op_le_on_Icc (τ := 1) ht.1 ht.2
  obtain ⟨δ₀', hδ₀'_pos, hδ₀'⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (T.tendsto_zero u₀) (r / 2) (half_pos hr_pos)
  set δ₀ : ℝ := min 1 (δ₀' / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (half_pos hδ₀'_pos)
  set T₀ : ℝ := min δ₀ (min (r / (2 * M₁ * (B_F + 1))) (1 / (2 * M₁ * L)))
  have hT₀_pos : 0 < T₀ := lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  have hT₀_le_one : T₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hT₀_le_BF : T₀ ≤ r / (2 * M₁ * (B_F + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hT₀_le_L : T₀ ≤ 1 / (2 * M₁ * L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hT₀_orbit : ∀ t ∈ Icc 0 T₀, ‖T.op t u₀ - u₀‖ ≤ r / 2 := fun t ht ↦ by
    have hdist : dist t 0 < δ₀' := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      calc t ≤ T₀ := ht.2
        _ ≤ δ₀ := min_le_left _ _
        _ ≤ δ₀' / 2 := min_le_right _ _
        _ < δ₀' := half_lt_self hδ₀'_pos
    rw [← dist_eq_norm]
    exact (hδ₀' ht.1 hdist).le
  let C_sub : Set C(Icc 0 T₀, E) := {w | ∀ t : Icc 0 T₀, ‖w t - u₀‖ ≤ r}
  have hC_closed : IsClosed C_sub := by
    have heq : C_sub = ⋂ t : Icc 0 T₀, {w : C(Icc 0 T₀, E) | ‖w t - u₀‖ ≤ r} := by
      ext w; simp [C_sub]
    rw [heq]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    exact continuous_norm.comp ((by fun_prop : Continuous fun w : C(Icc 0 T₀, E) ↦ w t).sub
      continuous_const)
  have hC_comp : IsComplete C_sub := hC_closed.isComplete
  let extW : C(Icc 0 T₀, E) → (ℝ → E) := fun w t ↦ w (Set.projIcc 0 T₀ hT₀_pos.le t)
  have hextW_cont : ∀ w : C(Icc 0 T₀, E), Continuous (extW w) := fun w ↦
    w.continuous.comp continuous_projIcc
  have hextW_apply : ∀ (w : C(Icc 0 T₀, E)) {s : ℝ} (hs : s ∈ Icc 0 T₀),
      extW w s = w ⟨s, hs⟩ := fun w s hs ↦ by
    dsimp only [extW]
    rw [Set.projIcc_of_mem hT₀_pos.le hs]
  have hFw_cont : ∀ w ∈ C_sub, ContinuousOn (fun s ↦ F (extW w s)) (Icc 0 T₀) :=
    fun w hw s hs ↦ by
      have hmem_ball : extW w s ∈ Metric.closedBall u₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hextW_apply w hs]
        exact hw ⟨s, hs⟩
      exact ((hF (extW w s) (hr_sub hmem_ball)).continuousAt).comp_continuousWithinAt
        (hextW_cont w).continuousWithinAt
  let Φ : C(Icc 0 T₀, E) → C(Icc 0 T₀, E) := fun w ↦
    if hw : w ∈ C_sub then
      ⟨fun t ↦ T.mildSolution u₀ (fun s ↦ F (extW w s)) t.1,
        (T.continuousOn_mildSolution hT₀_pos.le (hFw_cont w hw) u₀).domRestrict⟩
    else ContinuousMap.const _ u₀
  have hΦ_apply : ∀ (w : C(Icc 0 T₀, E)) (hw : w ∈ C_sub) (t : Icc 0 T₀),
      Φ w t = T.mildSolution u₀ (fun s ↦ F (extW w s)) t.1 := fun w hw t ↦ by
    dsimp only [Φ]; split_ifs; rfl
  have hΦ_maps : MapsTo Φ C_sub C_sub := by
    intro w hw t
    rw [hΦ_apply w hw t, T.mildSolution_apply]
    have hsplit : T.op t.1 u₀ + (∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w s))) - u₀ =
        (T.op t.1 u₀ - u₀) + ∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w s)) := by abel
    rw [hsplit]
    have hint_bd : ‖∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w s))‖ ≤
        t.1 * (M₁ * B_F) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall fun s hs ↦ ?_)
        intervalIntegrable_const |>.trans_eq (by rw [intervalIntegral.integral_const, sub_zero,
          smul_eq_mul])
      have hts_1 : t.1 - s ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, t.2.2, hT₀_le_one]⟩
      have hs_T₀ : s ∈ Icc 0 T₀ := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hw_ball : extW w s ∈ Metric.closedBall u₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hextW_apply w hs_T₀]; exact hw ⟨s, hs_T₀⟩
      exact ((T.op (t.1 - s)).le_opNorm _).trans
        (mul_le_mul (hT_bd _ hts_1) (hF_bd _ hw_ball) (norm_nonneg _) hM1_pos.le)
    have ht_bd : t.1 * (M₁ * B_F) ≤ r / 2 := by
      have h_mul : M₁ * B_F ≤ M₁ * (B_F + 1) := by gcongr; linarith
      calc t.1 * (M₁ * B_F) ≤ T₀ * (M₁ * (B_F + 1)) :=
            mul_le_mul t.2.2 h_mul (by positivity) hT₀_pos.le
        _ ≤ (r / (2 * M₁ * (B_F + 1))) * (M₁ * (B_F + 1)) :=
            mul_le_mul_of_nonneg_right hT₀_le_BF (by positivity)
        _ = r / 2 := by field_simp [hM1_pos.ne', (show (0 : ℝ) < B_F + 1 by positivity).ne']
    calc ‖(T.op t.1 u₀ - u₀) + ∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w s))‖
        ≤ ‖T.op t.1 u₀ - u₀‖ + ‖∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w s))‖ :=
          norm_add_le _ _
      _ ≤ r / 2 + r / 2 := add_le_add (hT₀_orbit t.1 t.2) (hint_bd.trans ht_bd)
      _ = r := add_halves r
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (MapsTo.restrict Φ C_sub C_sub hΦ_maps) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Subtype.dist_eq, Subtype.dist_eq]
    refine (ContinuousMap.dist_le (by positivity)).2 fun t ↦ ?_
    change dist (Φ w₁.1 t) (Φ w₂.1 t) ≤ 1 / 2 * dist w₁.1 w₂.1
    rw [hΦ_apply w₁.1 w₁.2 t, hΦ_apply w₂.1 w₂.2 t, T.mildSolution_apply, T.mildSolution_apply,
      dist_eq_norm]
    have hdiff : (T.op t.1 u₀ + ∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w₁.1 s))) -
        (T.op t.1 u₀ + ∫ s in (0 : ℝ)..t.1, T.op (t.1 - s) (F (extW w₂.1 s))) =
        ∫ s in (0 : ℝ)..t.1, (T.op (t.1 - s) (F (extW w₁.1 s)) -
          T.op (t.1 - s) (F (extW w₂.1 s))) := by
      have hi₁ := T.intervalIntegrable_convolution_integrand (hFw_cont w₁.1 w₁.2) t.2
      have hi₂ := T.intervalIntegrable_convolution_integrand (hFw_cont w₂.1 w₂.2) t.2
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi₁ hi₂]
    rw [hdiff]
    have hint_bd : ‖∫ s in (0 : ℝ)..t.1, (T.op (t.1 - s) (F (extW w₁.1 s)) -
          T.op (t.1 - s) (F (extW w₂.1 s)))‖ ≤ t.1 * (M₁ * L * dist w₁.1 w₂.1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall fun s hs ↦ ?_)
        intervalIntegrable_const |>.trans_eq (by rw [intervalIntegral.integral_const, sub_zero,
          smul_eq_mul])
      have hts_1 : t.1 - s ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, t.2.2, hT₀_le_one]⟩
      have hs_T₀ : s ∈ Icc 0 T₀ := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hw₁_ball : extW w₁.1 s ∈ Metric.closedBall u₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hextW_apply w₁.1 hs_T₀]; exact w₁.2 ⟨s, hs_T₀⟩
      have hw₂_ball : extW w₂.1 s ∈ Metric.closedBall u₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hextW_apply w₂.1 hs_T₀]; exact w₂.2 ⟨s, hs_T₀⟩
      have hdist_s : ‖extW w₁.1 s - extW w₂.1 s‖ ≤ dist w₁.1 w₂.1 := by
        rw [hextW_apply w₁.1 hs_T₀, hextW_apply w₂.1 hs_T₀, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hs_T₀⟩ : Icc 0 T₀)
      rw [← (T.op (t.1 - s)).map_sub]
      calc ‖T.op (t.1 - s) (F (extW w₁.1 s) - F (extW w₂.1 s))‖
          ≤ ‖T.op (t.1 - s)‖ * ‖F (extW w₁.1 s) - F (extW w₂.1 s)‖ := (T.op (t.1 - s)).le_opNorm _
        _ ≤ M₁ * (L * ‖extW w₁.1 s - extW w₂.1 s‖) :=
            mul_le_mul (hT_bd _ hts_1) (hF_lip _ hw₁_ball _ hw₂_ball) (norm_nonneg _) hM1_pos.le
        _ ≤ M₁ * (L * dist w₁.1 w₂.1) := by gcongr
        _ = M₁ * L * dist w₁.1 w₂.1 := by ring
    calc ‖∫ s in (0 : ℝ)..t.1, (T.op (t.1 - s) (F (extW w₁.1 s)) -
          T.op (t.1 - s) (F (extW w₂.1 s)))‖
        ≤ t.1 * (M₁ * L * dist w₁.1 w₂.1) := hint_bd
      _ ≤ T₀ * (M₁ * L * dist w₁.1 w₂.1) := by gcongr; exact t.2.2
      _ ≤ (1 / (2 * M₁ * L)) * (M₁ * L * dist w₁.1 w₂.1) := by gcongr
      _ = 1 / 2 * dist w₁.1 w₂.1 := by field_simp [hM1_pos.ne', hL_pos.ne']
  let w₀ : C(Icc 0 T₀, E) := ContinuousMap.const _ u₀
  have hw₀_mem : w₀ ∈ C_sub := fun t ↦ by
    simp only [w₀, ContinuousMap.const_apply, sub_self, norm_zero]; exact hr_pos.le
  obtain ⟨w_star, hw_star_mem, hw_star_fix, _⟩ :=
    hΦ_contr.exists_fixedPoint' hC_comp hΦ_maps hw₀_mem (edist_ne_top w₀ (Φ w₀))
  let u : ℝ → E := extW w_star
  have hu_cont : ContinuousOn u (Icc 0 T₀) := (hextW_cont w_star).continuousOn
  have hu_ball : MapsTo u (Icc 0 T₀) (Metric.closedBall u₀ r) := fun t ht ↦ by
    dsimp only [u]; rw [Metric.mem_closedBall, dist_eq_norm, hextW_apply w_star ht]
    exact hw_star_mem ⟨t, ht⟩
  have hu_mem : MapsTo u (Icc 0 T₀) U := hu_ball.mono_right hr_sub
  have hu_mild : ∀ t ∈ Icc 0 T₀, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t := fun t ht ↦ by
    have hpt : Φ w_star ⟨t, ht⟩ = w_star ⟨t, ht⟩ := by rw [hw_star_fix]
    rw [hΦ_apply w_star hw_star_mem ⟨t, ht⟩] at hpt
    dsimp only [u]; rw [hextW_apply w_star ht, ← hpt]
  have hu_class :=
    (isClassicalSolutionOn_of_mildSolution_fderiv T hU hF hDF hT₀_pos.le hu₀_dom
      hu_cont hu_mem hu_mild).1
  refine ⟨T₀, hT₀_pos, u, hu_mem, hu_class, fun v hv_cont hv_mem hv_mild ↦ ?_⟩
  exact eqOn_of_mildSolution_fderiv T hU hF hDF hT₀_pos.le hv_cont hu_cont hv_mem hu_mem
    hv_mild hu_mild

end LocalWellPosedness

/-! ### 4. Concrete Regularity and Sharpness Witnesses -/

section Witnesses

private noncomputable def diagDecayL2LinOp (t : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun n ↦ Real.exp (-((n : ℝ) + 1) * max t 0) * x n, (lp.memℓp x).mono' fun n ↦ by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg (x n)) (Real.exp_le_one_iff.mpr ?_)
    have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    nlinarith⟩
  map_add' x y := lp.ext (funext fun n ↦ by simp [mul_add]; rfl)
  map_smul' c x := lp.ext (funext fun n ↦ by simp [smul_eq_mul]; ring)

private lemma diagDecayL2LinOp_norm_le (t : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖diagDecayL2LinOp t x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg (diagDecayL2LinOp t x)) (norm_nonneg x)]
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hto : (2 : ENNReal).toReal = 2 := by norm_num
  have h_lhs := lp.norm_rpow_eq_tsum hp2 (diagDecayL2LinOp t x)
  have h_rhs := lp.norm_rpow_eq_tsum hp2 x
  simp only [hto, Real.rpow_two] at h_lhs h_rhs
  rw [h_lhs, h_rhs]
  refine ((lp.memℓp (diagDecayL2LinOp t x)).summable hp2 |>.congr fun n ↦ by
      simp only [hto, Real.rpow_two]) |>.tsum_le_tsum (fun n ↦ ?_)
    ((lp.memℓp x).summable hp2 |>.congr fun n ↦ by simp only [hto, Real.rpow_two])
  have h_exp : Real.exp (-((n : ℝ) + 1) * max t 0) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_one_iff.mpr ?_
    simp only [Nat.cast_ofNat]
    have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    nlinarith
  change ‖Real.exp (-((n : ℝ) + 1) * max t 0) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  calc (Real.exp (-((n : ℝ) + 1) * max t 0) * x n) ^ 2
      = Real.exp (-((n : ℝ) + 1) * max t 0) ^ 2 * (x n) ^ 2 := by ring
    _ ≤ 1 * (x n) ^ 2 := mul_le_mul_of_nonneg_right h_exp (sq_nonneg _)
    _ = (x n) ^ 2 := one_mul _

private noncomputable def diagDecayL2Op (t : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous (diagDecayL2LinOp t) 1 (diagDecayL2LinOp_norm_le t)

private lemma diagDecayL2Op_apply (t : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (diagDecayL2Op t x) n = Real.exp (-((n : ℝ) + 1) * max t 0) * x n := rfl

private lemma diagDecayL2Op_norm_le (t : ℝ) : ‖diagDecayL2Op t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le (diagDecayL2LinOp t) zero_le_one (diagDecayL2LinOp_norm_le t)

private noncomputable def diagDecayL2Semigroup : C0Semigroup ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  op := diagDecayL2Op
  map_zero := by ext x n; simp [diagDecayL2Op_apply]
  map_add {s t} hs ht := by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, diagDecayL2Op_apply,
      max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  tendsto_zero x := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hto : (2 : ENNReal).toReal = 2 := by norm_num
    have hsum : Summable fun n : ℕ ↦ (x n) ^ 2 := by
      simpa only [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs] using (lp.memℓp x).summable hp2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat)
      (ε ^ 2 / 2) (by positivity)
    have htail_lt : ∑' k : ℕ, (x (k + N)) ^ 2 < ε ^ 2 / 2 := by
      have hsp := hsum.sum_add_tsum_nat_add N
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum (Finset.range N)
        fun _ _ ↦ sq_nonneg _)), neg_sub] at hdist
      linarith
    have hfin_tend : Tendsto (fun t : ℝ ↦
        ∑ n ∈ Finset.range N, (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero, neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero] using
        (by fun_prop : Continuous fun t : ℝ ↦ ∑ n ∈ Finset.range N,
          (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2).continuousAt (x := (0 : ℝ))
          |>.tendsto
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (Metric.tendsto_nhds_nhds.mp hfin_tend) (ε ^ 2 / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun {t} ht hdist ↦ ?_⟩
    have hfin_nn : 0 ≤ ∑ n ∈ Finset.range N,
        (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hfin_lt : ∑ n ∈ Finset.range N,
        (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2 < ε ^ 2 / 2 := by
      have h_abs := hδ hdist; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hfin_nn] at h_abs
    have hdiff_sum : Summable fun n : ℕ ↦
        (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2 := by
      refine ((lp.memℓp (diagDecayL2Op t x - x)).summable hp2).congr fun n ↦ ?_
      simp only [hto, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, diagDecayL2Op_apply,
        max_eq_left ht, Real.norm_eq_abs, sq_abs]; ring
    have htail_bd : ∑' k : ℕ,
        (Real.exp (-(((k + N : ℕ) : ℝ) + 1) * t) - 1) ^ 2 * (x (k + N)) ^ 2 ≤
        ∑' k : ℕ, (x (k + N)) ^ 2 := by
      refine ((summable_nat_add_iff N).mpr hdiff_sum).tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hsum)
      have hle1 : (Real.exp (-(((k + N : ℕ) : ℝ) + 1) * t) - 1) ^ 2 ≤ 1 := by
        have hp : 0 ≤ Real.exp (-(((k + N : ℕ) : ℝ) + 1) * t) := (Real.exp_pos _).le
        have h1 : Real.exp (-(((k + N : ℕ) : ℝ) + 1) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ t from ht])
        nlinarith
      exact (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)).trans_eq (one_mul _)
    have hnorm_sq : ‖diagDecayL2Op t x - x‖ ^ 2 < ε ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum hp2 (diagDecayL2Op t x - x)
      simp only [hto, Real.rpow_two] at hn
      have hn_eq : ‖diagDecayL2Op t x - x‖ ^ 2 =
          ∑' n : ℕ, (Real.exp (-((n : ℝ) + 1) * t) - 1) ^ 2 * (x n) ^ 2 := by
        rw [hn]; congr 1; ext n
        simp only [lp.coeFn_sub, Pi.sub_apply, diagDecayL2Op_apply, max_eq_left ht,
          Real.norm_eq_abs, sq_abs]; ring
      rw [hn_eq, ← hdiff_sum.sum_add_tsum_nat_add N]; linarith
    rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hnorm_sq

/-- **Witness (a): global `C¹` non-Lipschitz nonlinearity**: for `T(t) x = e^{-t} x` on `ℝ`,
`F(x) = -x²`, and `u₀ = 1`, `u(t) = (2 e^t - 1)⁻¹` is a classical and mild solution on `[0, τ]`
for every `τ ≥ 0`, and a classical solution on `[0, ∞)`. -/
private theorem witness_semilinear_classical_neg_sq :
    let T := C0Semigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    let F : ℝ → ℝ := fun x ↦ -x ^ 2
    let u : ℝ → ℝ := fun t ↦ (2 * Real.exp t - 1)⁻¹
    (∀ τ ≥ (0 : ℝ), T.IsClassicalSolutionOn 1 (fun t ↦ F (u t)) u (Icc 0 τ) ∧
      EqOn (T.mildSolution 1 (fun t ↦ F (u t))) u (Icc 0 τ)) ∧
    T.IsClassicalSolutionOn 1 (fun t ↦ F (u t)) u (Ici 0) := by
  intro T F u
  let A : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < 2 * Real.exp t - 1 := fun t ht ↦ by
    linarith [Real.one_le_exp ht]
  have hu0 : u 0 = 1 := by simp [u]; norm_num
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u
      (T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t)) t := by
    intro t ht
    have hden_ne : (2 * Real.exp t - 1) ≠ 0 := (hpos t ht).ne'
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s - 1) (2 * Real.exp t) t := by
      simpa only [sub_zero] using ((Real.hasDerivAt_exp t).const_mul 2).sub_const 1
    have h_eq : -(2 * Real.exp t) / (2 * Real.exp t - 1) ^ 2 =
        T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t) := by
      dsimp only [T]
      rw [C0Semigroup.generator_ofBounded A]
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        neg_mul, one_mul, F, u]
      field_simp [hden_ne]; ring
    exact h_eq ▸ hd_den.inv hden_ne
  have hu'_cont : ContinuousOn (fun t ↦
      T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t)) (Ici 0) := by
    have hden_cont : ContinuousOn (fun t : ℝ ↦ 2 * Real.exp t - 1) (Ici 0) :=
      ((continuous_const.mul Real.continuous_exp).sub continuous_const).continuousOn
    have hu_cont : ContinuousOn u (Ici 0) := hden_cont.inv₀ fun t ht ↦ (hpos t ht).ne'
    refine ContinuousOn.congr (f := fun t ↦ -u t + -u t ^ 2)
      (hu_cont.neg.add (hu_cont.pow 2).neg) fun t _ ↦ ?_
    dsimp only [T]; rw [C0Semigroup.generator_ofBounded A]; simp [A, F, u]
  have hici : T.IsClassicalSolutionOn 1 (fun t ↦ F (u t)) u (Ici 0) := by
    rw [T.isClassicalSolutionOn_iff]
    exact ⟨hu0, _, hu'_cont, fun t ht ↦ ⟨C0Semigroup.mem_genDomain_ofBounded A (u t),
      (hderiv t ht).hasDerivWithinAt, rfl⟩⟩
  refine ⟨fun τ _ ↦ ?_, hici⟩
  have hicc : T.IsClassicalSolutionOn 1 (fun t ↦ F (u t)) u (Icc 0 τ) :=
    hici.mono Icc_subset_Ici_self
  have hFu_cont : ContinuousOn (fun t ↦ F (u t)) (Icc 0 τ) := by
    have hden_cont : ContinuousOn (fun t : ℝ ↦ 2 * Real.exp t - 1) (Icc 0 τ) :=
      ((continuous_const.mul Real.continuous_exp).sub continuous_const).continuousOn
    exact (hden_cont.inv₀ fun t ht ↦ (hpos t ht.1).ne').pow 2 |>.neg
  exact ⟨hicc, fun t ht ↦ (hicc.eq_mildSolution hFu_cont ht).symm⟩

/-- **Witness (b): open-domain singular nonlinearity**: for `T(t) x = e^{-t} x` on `ℝ`,
`U = (0, ∞)`, `F(x) = x⁻¹`, and `u₀ = 2`, `u(t) = √(1 + 3 e^{-2t})` stays strictly above `1` in
`U` and is a classical and mild solution on `[0, τ]` for every `τ ≥ 0`. -/
private theorem witness_semilinear_classical_inv :
    let T := C0Semigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    let F : ℝ → ℝ := fun x ↦ x⁻¹
    let u : ℝ → ℝ := fun t ↦ Real.sqrt (1 + 3 * Real.exp (-2 * t))
    (∀ t ∈ Ici (0 : ℝ), 1 < u t ∧ u t ∈ Ioi (0 : ℝ)) ∧
    (∀ τ ≥ (0 : ℝ), T.IsClassicalSolutionOn 2 (fun t ↦ F (u t)) u (Icc 0 τ) ∧
      EqOn (T.mildSolution 2 (fun t ↦ F (u t))) u (Icc 0 τ)) := by
  intro T F u
  let A : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hgt1 : ∀ t ∈ Ici (0 : ℝ), 1 < 1 + 3 * Real.exp (-2 * t) := fun t _ ↦ by
    linarith [Real.exp_pos (-2 * t)]
  have hu_gt1 : ∀ t ∈ Ici (0 : ℝ), 1 < u t := fun t ht ↦
    Real.lt_sqrt_of_sq_lt (by simpa only [one_pow] using hgt1 t ht)
  have hu_pos : ∀ t ∈ Ici (0 : ℝ), u t ∈ Ioi (0 : ℝ) := fun t ht ↦
    lt_trans zero_lt_one (hu_gt1 t ht)
  have hu0 : u 0 = 2 := by
    dsimp only [u]; norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u
      (T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t)) t := by
    intro t ht
    have hinner_pos : 0 < 1 + 3 * Real.exp (-2 * t) := lt_trans zero_lt_one (hgt1 t ht)
    have hd_in : HasDerivAt (fun s : ℝ ↦ 1 + 3 * Real.exp (-2 * s))
        (3 * (Real.exp (-2 * t) * (-2))) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 : ℝ)
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
        (Real.hasDerivAt_exp (-2 * t)).comp t hm
      simpa only [zero_add] using (he.const_mul 3).const_add 1
    have hd_u : HasDerivAt u
        ((3 * (Real.exp (-2 * t) * (-2))) * (1 / 2 : ℝ) *
          (1 + 3 * Real.exp (-2 * t)) ^ ((1 / 2 : ℝ) - 1)) t :=
      (hd_in.rpow_const (Or.inl hinner_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Real.sqrt_eq_rpow _)
    have hu_sq : u t ^ 2 = 1 + 3 * Real.exp (-2 * t) := Real.sq_sqrt hinner_pos.le
    have h_eq : (3 * (Real.exp (-2 * t) * (-2))) * (1 / 2 : ℝ) *
        (1 + 3 * Real.exp (-2 * t)) ^ ((1 / 2 : ℝ) - 1) =
        T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t) := by
      dsimp only [T]
      rw [C0Semigroup.generator_ofBounded A, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hinner_pos.le, ← Real.sqrt_eq_rpow]
      rw [show √(1 + 3 * Real.exp (-2 * t)) = u t from rfl]
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        neg_mul, one_mul, F]
      have h_mul : 3 * (Real.exp (-(2 * t)) * (-2)) = 2 * (-u t ^ 2 + 1) := by
        have hsq : u t ^ 2 = 1 + 3 * Real.exp (-(2 * t)) := by simpa only [neg_mul] using hu_sq
        linarith
      rw [h_mul]; field_simp [(hu_pos t ht).ne']
    exact h_eq ▸ hd_u
  have hu_cont_ici : ContinuousOn u (Ici 0) :=
    ((continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sqrt).continuousOn
  have hu'_cont : ContinuousOn (fun t ↦
      T.generator ⟨u t, C0Semigroup.mem_genDomain_ofBounded A (u t)⟩ + F (u t)) (Ici 0) := by
    refine ContinuousOn.congr (f := fun t ↦ -u t + (u t)⁻¹)
      (hu_cont_ici.neg.add (hu_cont_ici.inv₀ fun t ht ↦ (hu_pos t ht).ne')) fun t _ ↦ ?_
    dsimp only [T]; rw [C0Semigroup.generator_ofBounded A]; simp [A, F]
  refine ⟨fun t ht ↦ ⟨hu_gt1 t ht, hu_pos t ht⟩, fun τ _ ↦ ?_⟩
  have hicc : T.IsClassicalSolutionOn 2 (fun t ↦ F (u t)) u (Icc 0 τ) := by
    rw [T.isClassicalSolutionOn_iff]
    exact ⟨hu0, _, hu'_cont.mono Icc_subset_Ici_self, fun t ht ↦
      ⟨C0Semigroup.mem_genDomain_ofBounded A (u t), (hderiv t ht.1).hasDerivWithinAt, rfl⟩⟩
  have hFu_cont : ContinuousOn (fun t ↦ F (u t)) (Icc 0 τ) :=
    (hu_cont_ici.mono Icc_subset_Ici_self).inv₀ fun t ht ↦ (hu_pos t ht.1).ne'
  exact ⟨hicc, fun t ht ↦ (hicc.eq_mildSolution hFu_cont ht).symm⟩

/-- **Witness (c): sharpness of `u₀ ∈ D(A)`**: on `ℓ²(ℕ; ℝ)` with the diagonal contraction
semigroup `(S(t) x)_n = e^{-(n + 1)t} x_n` and `F ≡ 0`, the datum `u₀ = ((n + 1)⁻¹)_n ∈ ℓ²(ℕ)`
does not belong to `D(A)`, so its mild solution `u(t) = S(t) u₀` on `[0, 1]` fails to be a
classical solution on `[0, 1]`. -/
private theorem witness_semilinear_l2_diag_not_classical :
    ∃ T : C0Semigroup ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      T.IsContraction ∧
      (∀ t ≥ (0 : ℝ), ∀ x n, (T.op t x) n = Real.exp (-((n : ℝ) + 1) * t) * x n) ∧
      ∃ u₀ : lp (fun _ : ℕ ↦ ℝ) 2,
        (∀ n : ℕ, u₀ n = ((n : ℝ) + 1)⁻¹) ∧
        u₀ ∉ T.genDomain ∧
        ContinuousOn (fun t ↦ T.op t u₀) (Icc 0 1) ∧
        (∀ t ∈ Icc 0 1, T.op t u₀ = T.mildSolution u₀ 0 t) ∧
        ¬ T.IsClassicalSolutionOn u₀ 0 (fun t ↦ T.op t u₀) (Icc 0 1) := by
  let u₀_mem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := memℓp_gen (by
    have h1 : Summable fun n : ℕ ↦ ((n.succ : ℝ) ^ (2 : ℕ))⁻¹ :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    simp only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs,
      sq_abs, Nat.cast_succ, inv_pow])
  let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, u₀_mem⟩
  have hcontr : diagDecayL2Semigroup.IsContraction := by
    rw [C0Semigroup.isContraction_iff]
    exact fun t _ ↦ diagDecayL2Op_norm_le t
  have hu₀_not : u₀ ∉ diagDecayL2Semigroup.genDomain := by
    intro hu₀_in
    rw [diagDecayL2Semigroup.mem_genDomain_iff_real] at hu₀_in
    obtain ⟨y, hy⟩ := hu₀_in
    have hy_coord : ∀ n : ℕ, y n = -1 := fun n ↦ by
      let π : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun x ↦ x n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 fun x ↦ by
          change ‖x n‖ ≤ 1 * ‖x‖
          simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num) x n
      have h1 : Tendsto (fun t : ℝ ↦ π (t⁻¹ • (diagDecayL2Semigroup.op t u₀ - u₀)))
          (𝓝[>] 0) (𝓝 (π y)) := (π.continuous.continuousAt.tendsto).comp hy
      have h1' : Tendsto (fun t : ℝ ↦
          t⁻¹ * (Real.exp (-((n : ℝ) + 1) * t) - 1) * ((n : ℝ) + 1)⁻¹)
          (𝓝[>] 0) (𝓝 (y n)) := by
        refine h1.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
        change t⁻¹ * (Real.exp (-((n : ℝ) + 1) * max t 0) * ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹) = _
        rw [max_eq_left ht.le]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-((n : ℝ) + 1) * t)) (-((n : ℝ) + 1)) 0 := by
        have hm : HasDerivAt (fun t : ℝ ↦ -((n : ℝ) + 1) * t) (-((n : ℝ) + 1)) 0 := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-((n : ℝ) + 1))
        simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul] using
          (Real.hasDerivAt_exp (-((n : ℝ) + 1) * 0)).comp 0 hm
      have h2 : Tendsto (fun t : ℝ ↦
          t⁻¹ * (Real.exp (-((n : ℝ) + 1) * t) - 1) * ((n : ℝ) + 1)⁻¹)
          (𝓝[>] 0) (𝓝 (-((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹)) := by
        simpa only [slope_def_field, zero_add, sub_zero, Real.exp_zero, mul_zero, smul_eq_mul,
          inv_mul_eq_div] using hd.tendsto_slope_zero_right.mul_const ((n : ℝ) + 1)⁻¹
      have h_eq := tendsto_nhds_unique h1' h2
      rw [neg_mul, mul_inv_cancel₀ (by positivity)] at h_eq; exact h_eq
    have hy_sum : Summable fun _ : ℕ ↦ (1 : ℝ) := by
      refine ((lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).congr
        fun n ↦ by simp only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two,
          hy_coord n, norm_neg, norm_one, one_pow]
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hy_sum.tendsto_atTop_zero) one_ne_zero
  refine ⟨diagDecayL2Semigroup, hcontr, fun t ht x n ↦ ?_, u₀, fun _ ↦ rfl, hu₀_not,
    (diagDecayL2Semigroup.continuousOn_orbit u₀).mono Icc_subset_Ici_self,
    fun t _ ↦ (diagDecayL2Semigroup.mildSolution_zero_forcing u₀ t).symm, fun hc ↦
    hu₀_not (hc.apply_zero ▸ hc.mem_genDomain (left_mem_Icc.mpr zero_le_one))⟩
  simp only [diagDecayL2Semigroup, diagDecayL2Op_apply, max_eq_left ht]

end Witnesses

end PaperLib.Analysis.Semigroups
