/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AnalyticComparisonKL
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constrained Real-Analytic Subgradient and Subdifferential Łojasiewicz Inequalities on Closed Balls

This module establishes the Bolte–Daniilidis–Lewis constrained real-analytic subgradient and
limiting-subdifferential Łojasiewicz inequalities on closed Euclidean balls
`Metric.closedBall (0 : E) B` (`B > 0`) in any finite-dimensional real inner product space `E`,
proved unconditionally under standard Lean axioms via o-minimal definability in
$\mathbb{R}_{\mathrm{an}}$ and Miller's power-law valuation theorem:

1. **Normal Cone and Projected Subdifferential on Closed Euclidean Balls**:
   We define `ballNormalCone B θ` and `ballSubdiff f B θ := gradient f θ + ballNormalCone B θ`,
   characterize interior (`‖θ‖ < B`) and boundary-sphere (`‖θ‖ = B`) normal cones, prove the
   exact closed-form minimum-norm projection formula `infDist_zero_ballSubdiff_eq`, and establish
   the Riesz identification `mem_limitingSubdiff_closedBall_indicator_iff` with
   `limitingSubdiff (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) θ`.
2. **Constrained Real-Analytic Subgradient and Subdifferential Łojasiewicz Theorems**:
   If `f : E → ℝ` is real-analytic at every point of `Θ = Metric.closedBall (0 : E) B` (`B > 0`),
   then at every `θ₀ ∈ Θ` there exist `U ∈ 𝓝 θ₀`, `c > 0`, and `ρ ∈ Set.Ico 0 1` such that
   `c * |f θ - f θ₀| ^ ρ ≤ Metric.infDist 0 (ballSubdiff f B θ)` (and `≤ ‖ξ‖` for every
   constrained limiting subgradient `ξ`) for all `θ ∈ U ∩ Θ` with `f θ ≠ f θ₀`. Consequently,
   the closed-ball indicator objective satisfies `HasTwoSidedLojasiewiczAt` at every `θ₀ ∈ Θ` and
   `IsSubdiffKLFun` globally on `E`.
3. **Boundary Minimizer Witness**:
   `exists_nontrivial_closedBall_lojasiewicz_boundary` constructs an explicit linear potential on
   `EuclideanSpace ℝ (Fin 2)` attaining its constrained minimum on the boundary circle with nonzero
   unconstrained gradient and constrained subgradient Łojasiewicz bound.

## Main declarations

- `VariationalAnalysis.ballNormalCone`, `VariationalAnalysis.ballNormalCone_def`,
  `VariationalAnalysis.mem_ballNormalCone_iff_forall`, `VariationalAnalysis.mem_ballNormalCone_iff`,
  `VariationalAnalysis.ballNormalCone_eq_singleton_zero_of_norm_lt`,
  `VariationalAnalysis.mem_ballNormalCone_iff_of_norm_eq`: normal cone geometry on closed balls.
- `VariationalAnalysis.ballSubdiff`, `VariationalAnalysis.ballSubdiff_def`,
  `VariationalAnalysis.mem_ballSubdiff_iff`, `VariationalAnalysis.gradient_mem_ballSubdiff`,
  `VariationalAnalysis.infDist_zero_ballSubdiff_eq`,
  `VariationalAnalysis.infDist_zero_ballSubdiff_of_lt_or_nonneg`,
  `VariationalAnalysis.infDist_zero_ballSubdiff_of_eq_of_neg`,
  `VariationalAnalysis.mem_limitingSubdiff_closedBall_indicator_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_closedBall_indicator_iff_of_analyticAt`: projected
  subdifferential, closed-form minimum-norm projection formula, and limiting subdifferential
  equivalence.
- `VariationalAnalysis.exists_closedBall_subgradient_lojasiewiczAt_of_analytic`,
  `VariationalAnalysis.exists_closedBall_subdiffLojasiewiczAt_of_analytic`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_closedBall_indicator_of_analytic`,
  `VariationalAnalysis.isSubdiffKLFun_closedBall_indicator_of_analytic`: constrained real-analytic
  subgradient and subdifferential Łojasiewicz inequalities and KL property on closed balls.
- `VariationalAnalysis.exists_nontrivial_closedBall_lojasiewicz_boundary`: boundary minimizer
  non-vacuity witness.
-/

@[expose] public section

open Filter Set Real.OMinimalStructure FirstOrder.Language MvPolynomial
open scoped Topology ContDiff RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Normal Cone and Projected Subdifferential on Closed Euclidean Balls -/

section BallSubdifferential

/-- The outward normal cone to the closed Euclidean ball `Metric.closedBall (0 : E) B` at
`θ : E`. -/
def ballNormalCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℝ) (θ : E) : Set E :=
  {v : E | ∀ ϑ ∈ Metric.closedBall (0 : E) B, ⟪v, ϑ - θ⟫ ≤ 0}

/-- Definitional unfolding of `VariationalAnalysis.ballNormalCone`. -/
theorem ballNormalCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℝ) (θ : E) :
    ballNormalCone B θ = {v : E | ∀ ϑ ∈ Metric.closedBall (0 : E) B, ⟪v, ϑ - θ⟫ ≤ 0} := rfl

/-- Membership characterization of `VariationalAnalysis.ballNormalCone` by variational
inequalities. -/
@[simp, grind =]
theorem mem_ballNormalCone_iff_forall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : ℝ} {θ v : E} :
    v ∈ ballNormalCone B θ ↔ ∀ ϑ ∈ Metric.closedBall (0 : E) B, ⟪v, ϑ - θ⟫ ≤ 0 := Iff.rfl

/-- Exact geometric characterization of `ballNormalCone B θ` at `θ ∈ Metric.closedBall (0 : E) B`
(`0 < B`): `ballNormalCone B θ = {0}` in the open interior `‖θ‖ < B`, and
`ballNormalCone B θ = {t • θ | t ≥ 0}` on the boundary sphere `‖θ‖ = B`. -/
theorem mem_ballNormalCone_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : ℝ} (hB : 0 < B) {θ : E} (hθ : θ ∈ Metric.closedBall (0 : E) B) {v : E} :
    v ∈ ballNormalCone B θ ↔
      (‖θ‖ < B ∧ v = 0) ∨ (‖θ‖ = B ∧ ∃ t ≥ (0 : ℝ), v = t • θ) := by
  have hle : ‖θ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hnot : ¬ (‖θ‖ = B) := hlt.ne
    simp only [hlt, true_and, hnot, false_and, or_false]
    constructor
    · intro hv
      by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      let r : ℝ := B - ‖θ‖
      have hr_pos : 0 < r := sub_pos.2 hlt
      let ϑ : E := θ + (r / ‖v‖) • v
      have hϑ_mem : ϑ ∈ Metric.closedBall (0 : E) B := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖θ + (r / ‖v‖) • v‖
            ≤ ‖θ‖ + ‖(r / ‖v‖) • v‖ := norm_add_le _ _
          _ = ‖θ‖ + (r / ‖v‖) * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hv_pos.le)]
          _ = ‖θ‖ + r := by rw [div_mul_cancel₀ _ hv_pos.ne']
          _ = B := by dsimp [r]; ring
      have hineq := hv ϑ hϑ_mem
      have hval : ⟪v, ϑ - θ⟫ = r * ‖v‖ := by
        dsimp [ϑ]
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      linarith [mul_pos hr_pos hv_pos]
    · rintro rfl ϑ _; simp
  · simp only [heq, lt_self_iff_false, false_and, true_and, false_or]
    constructor
    · intro hv
      have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) B := by
        simpa [Metric.mem_closedBall] using hB.le
      have hinner_nn : 0 ≤ ⟪v, θ⟫ := by
        have h0 := hv 0 h0_mem
        rw [zero_sub, inner_neg_right, neg_nonpos] at h0
        exact h0
      let t : ℝ := ⟪v, θ⟫ / B ^ 2
      have ht_nn : 0 ≤ t := div_nonneg hinner_nn (sq_nonneg B)
      refine ⟨t, ht_nn, ?_⟩
      let w : E := v - t • θ
      have hw_orth : ⟪w, θ⟫ = 0 := by
        dsimp [w, t]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, heq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hB.ne'), sub_self]
      by_contra hvw
      have hw_ne : w ≠ 0 := sub_ne_zero.2 hvw
      have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw_ne)
      let ε : ℝ := 1 / (2 * (t + 1))
      have hε_pos : 0 < ε := by positivity
      have htε_lt : t * ε < 1 / 2 := by
        dsimp [ε]
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
        linarith
      let u : E := θ + ε • w
      have hu_sq : ‖u‖ ^ 2 = B ^ 2 + ε ^ 2 * ‖w‖ ^ 2 := by
        dsimp [u]
        rw [norm_add_sq_real, heq, real_inner_smul_right, real_inner_comm, hw_orth, mul_zero,
          mul_zero, add_zero, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
      have hu_gt : B < ‖u‖ := by
        have hsq_lt : B ^ 2 < ‖u‖ ^ 2 :=
          by rw [hu_sq]; linarith [mul_pos (sq_pos_of_pos hε_pos) hw_sq_pos]
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u) hsq_lt
      have hu_pos : 0 < ‖u‖ := hB.trans hu_gt
      let ϑ : E := (B / ‖u‖) • u
      have hϑ_mem : ϑ ∈ Metric.closedBall (0 : E) B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hB.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
      have hineq := hv ϑ hϑ_mem
      have hv_decomp : v = t • θ + w := by dsimp [w]; abel
      have hϑ_sub : ϑ - θ = (B / ‖u‖ - 1) • θ + (B / ‖u‖ * ε) • w := by
        dsimp [ϑ, u]
        rw [smul_add, smul_smul, sub_smul, one_smul]
        abel
      have hwθ : ⟪θ, w⟫ = 0 := by rw [real_inner_comm, hw_orth]
      have hinner_val : ⟪v, ϑ - θ⟫ =
          t * (B / ‖u‖ - 1) * B ^ 2 + (B / ‖u‖ * ε) * ‖w‖ ^ 2 := by
        simp only [hv_decomp, hϑ_sub, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, heq,
          hwθ, hw_orth, mul_zero, add_zero, zero_add]
        ring
      have hden_pos : 0 < ‖u‖ * (‖u‖ + B) := mul_pos hu_pos (add_pos hu_pos hB)
      have hprod_le : (‖u‖ * (‖u‖ + B)) * ⟪v, ϑ - θ⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hden_pos.le hineq
      have hclear1 : (‖u‖ * (‖u‖ + B)) * (B / ‖u‖ - 1) = - (ε ^ 2 * ‖w‖ ^ 2) := by
        have h1 : (‖u‖ * (‖u‖ + B)) * (B / ‖u‖ - 1) = B ^ 2 - ‖u‖ ^ 2 := by
          field_simp [hu_pos.ne']; ring
        rw [h1, hu_sq]; ring
      have hclear2 : (‖u‖ * (‖u‖ + B)) * (B / ‖u‖ * ε) = B * ε * (‖u‖ + B) := by
        field_simp [hu_pos.ne']
      have hprod_eq : (‖u‖ * (‖u‖ + B)) * ⟪v, ϑ - θ⟫ =
          B * ε * ‖w‖ ^ 2 * (‖u‖ + B - t * B * ε) := by
        rw [hinner_val, mul_add]
        calc (‖u‖ * (‖u‖ + B)) * (t * (B / ‖u‖ - 1) * B ^ 2) +
              (‖u‖ * (‖u‖ + B)) * (B / ‖u‖ * ε * ‖w‖ ^ 2)
            = t * B ^ 2 * ((‖u‖ * (‖u‖ + B)) * (B / ‖u‖ - 1)) +
              ((‖u‖ * (‖u‖ + B)) * (B / ‖u‖ * ε)) * ‖w‖ ^ 2 := by ring
          _ = t * B ^ 2 * (- (ε ^ 2 * ‖w‖ ^ 2)) + (B * ε * (‖u‖ + B)) * ‖w‖ ^ 2 := by
              rw [hclear1, hclear2]
          _ = B * ε * ‖w‖ ^ 2 * (‖u‖ + B - t * B * ε) := by ring
      have hfac_pos : 0 < ‖u‖ + B - t * B * ε := by
        have htB : t * B * ε < B / 2 := by
          calc t * B * ε = (t * ε) * B := by ring
            _ < (1 / 2) * B := mul_lt_mul_of_pos_right htε_lt hB
            _ = B / 2 := by ring
        linarith
      have hprod_pos : 0 < (‖u‖ * (‖u‖ + B)) * ⟪v, ϑ - θ⟫ := by
        rw [hprod_eq]
        exact mul_pos (mul_pos (mul_pos hB hε_pos) hw_sq_pos) hfac_pos
      linarith
    · rintro ⟨t, ht, rfl⟩ ϑ hϑ
      have hϑ_norm : ‖ϑ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hϑ
      have hcs : ⟪θ, ϑ⟫ ≤ B ^ 2 := by
        calc ⟪θ, ϑ⟫ ≤ ‖θ‖ * ‖ϑ‖ := real_inner_le_norm θ ϑ
          _ ≤ B * B := mul_le_mul heq.le hϑ_norm (norm_nonneg ϑ) hB.le
          _ = B ^ 2 := (sq B).symm
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, heq]
      exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 hcs)

/-- On the open ball `‖θ‖ < B` (`0 < B`), `ballNormalCone B θ = {0}`. -/
theorem ballNormalCone_eq_singleton_zero_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : ℝ} (hB : 0 < B)
    {θ : E} (hθ : ‖θ‖ < B) :
    ballNormalCone B θ = {0} := by
  ext v
  have hmem : θ ∈ Metric.closedBall (0 : E) B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθ.le
  rw [mem_ballNormalCone_iff hB hmem, Set.mem_singleton_iff]
  simp [hθ, hθ.ne]

/-- On the boundary sphere `‖θ‖ = B` (`0 < B`), `ballNormalCone B θ = {t • θ | t ≥ 0}`. -/
theorem mem_ballNormalCone_iff_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : ℝ} (hB : 0 < B)
    {θ : E} (hθ : ‖θ‖ = B) {v : E} :
    v ∈ ballNormalCone B θ ↔ ∃ t ≥ (0 : ℝ), v = t • θ := by
  have hmem : θ ∈ Metric.closedBall (0 : E) B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθ.le
  rw [mem_ballNormalCone_iff hB hmem]
  simp [hθ]

/-- The projected (constrained) subdifferential of `f : E → ℝ` on `Metric.closedBall (0 : E) B`
at `θ : E`, defined as `gradient f θ + ballNormalCone B θ`. -/
def ballSubdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (B : ℝ) (θ : E) : Set E :=
  {gradient f θ + v | v ∈ ballNormalCone B θ}

/-- Definitional unfolding of `VariationalAnalysis.ballSubdiff`. -/
theorem ballSubdiff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (B : ℝ) (θ : E) :
    ballSubdiff f B θ = {gradient f θ + v | v ∈ ballNormalCone B θ} := rfl

/-- Membership characterization for `VariationalAnalysis.ballSubdiff`. -/
@[simp, grind =]
theorem mem_ballSubdiff_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {B : ℝ} {θ w : E} :
    w ∈ ballSubdiff f B θ ↔ ∃ v ∈ ballNormalCone B θ, gradient f θ + v = w := Iff.rfl

/-- The unconstrained Riesz gradient `gradient f θ` always belongs to `ballSubdiff f B θ`. -/
theorem gradient_mem_ballSubdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (B : ℝ) (θ : E) :
    gradient f θ ∈ ballSubdiff f B θ :=
  ⟨0, fun _ _ ↦ by simp, add_zero _⟩

/-- Exact closed-form formula for the minimum-norm projected subgradient
`Metric.infDist 0 (ballSubdiff f B θ)` at any point `θ ∈ Metric.closedBall (0 : E) B` (`0 < B`).
-/
theorem infDist_zero_ballSubdiff_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B) {θ : E} (hθ : θ ∈ Metric.closedBall (0 : E) B) :
    Metric.infDist (0 : E) (ballSubdiff f B θ) =
      if ‖θ‖ < B ∨ 0 ≤ ⟪gradient f θ, θ⟫ then ‖gradient f θ‖
      else Real.sqrt (‖gradient f θ‖ ^ 2 - (⟪gradient f θ, θ⟫ / B) ^ 2) := by
  have hne : (ballSubdiff f B θ).Nonempty := ⟨gradient f θ, gradient_mem_ballSubdiff f B θ⟩
  have hle : ‖θ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  split_ifs with hcond
  · refine le_antisymm ?_ ((Metric.le_infDist hne).2 ?_)
    · simpa [dist_zero_left] using
        Metric.infDist_le_dist_of_mem (x := (0 : E)) (gradient_mem_ballSubdiff f B θ)
    · rintro w ⟨v, hv, rfl⟩
      rw [dist_zero_left]
      rcases (mem_ballNormalCone_iff hB hθ).1 hv with ⟨_, rfl⟩ | ⟨hnorm_eq, t, ht, rfl⟩
      · rw [add_zero]
      · have hsq : ‖gradient f θ‖ ^ 2 ≤ ‖gradient f θ + t • θ‖ ^ 2 := by
          have hinner_nn : 0 ≤ ⟪gradient f θ, θ⟫ := hcond.resolve_left hnorm_eq.not_lt
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
          nlinarith [mul_nonneg ht hinner_nn, sq_nonneg (t * ‖θ‖)]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  · push Not at hcond
    have hnorm_eq : ‖θ‖ = B := le_antisymm hle hcond.1
    have hinner_neg : ⟪gradient f θ, θ⟫ < 0 := hcond.2
    let g : E := gradient f θ
    let rad : ℝ := ⟪g, θ⟫
    have hrad_neg : rad < 0 := hinner_neg
    have hsub_nn : 0 ≤ ‖g‖ ^ 2 - (rad / B) ^ 2 := by
      have hcs : |rad| ≤ ‖g‖ * B := by
        calc |⟪g, θ⟫| ≤ ‖g‖ * ‖θ‖ := abs_real_inner_le_norm g θ
          _ = ‖g‖ * B := by rw [hnorm_eq]
      have hdiv : |rad / B| ≤ ‖g‖ := by
        rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
        exact hcs
      have hsq : (rad / B) ^ 2 ≤ ‖g‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      linarith
    refine le_antisymm ?_ ((Metric.le_infDist hne).2 ?_)
    · let t₀ : ℝ := -rad / B ^ 2
      have ht₀_nn : 0 ≤ t₀ := div_nonneg (neg_nonneg.2 hrad_neg.le) (sq_nonneg B)
      have hw₀ : g + t₀ • θ ∈ ballSubdiff f B θ :=
        ⟨t₀ • θ, (mem_ballNormalCone_iff_of_norm_eq hB hnorm_eq).2 ⟨t₀, ht₀_nn, rfl⟩, rfl⟩
      have hnorm_w₀ : ‖g + t₀ • θ‖ = Real.sqrt (‖g‖ ^ 2 - (rad / B) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (g + t₀ • θ))]
        congr 1
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht₀_nn,
          hnorm_eq]
        dsimp [t₀, rad]
        field_simp [hB.ne']
        ring
      have hinf := Metric.infDist_le_dist_of_mem (x := (0 : E)) hw₀
      rwa [dist_zero_left, hnorm_w₀] at hinf
    · rintro w ⟨v, hv, rfl⟩
      rw [dist_zero_left]
      obtain ⟨t, ht, rfl⟩ := (mem_ballNormalCone_iff_of_norm_eq hB hnorm_eq).1 hv
      rw [← Real.sqrt_sq (norm_nonneg (g + t • θ))]
      refine Real.sqrt_le_sqrt ?_
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht, hnorm_eq]
      dsimp [g, rad]
      have hsq_nn : 0 ≤ (t * B + ⟪gradient f θ, θ⟫ / B) ^ 2 := sq_nonneg _
      have hid : ‖gradient f θ‖ ^ 2 + 2 * (t * ⟪gradient f θ, θ⟫) + (t * B) ^ 2 =
          (‖gradient f θ‖ ^ 2 - (⟪gradient f θ, θ⟫ / B) ^ 2) +
            (t * B + ⟪gradient f θ, θ⟫ / B) ^ 2 := by
        field_simp [hB.ne']; ring
      linarith

/-- Specialization of `infDist_zero_ballSubdiff_eq` when `‖θ‖ < B` or `0 ≤ ⟪gradient f θ, θ⟫`. -/
theorem infDist_zero_ballSubdiff_of_lt_or_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B) {θ : E} (hθ : θ ∈ Metric.closedBall (0 : E) B)
    (hcond : ‖θ‖ < B ∨ 0 ≤ ⟪gradient f θ, θ⟫) :
    Metric.infDist (0 : E) (ballSubdiff f B θ) = ‖gradient f θ‖ := by
  rw [infDist_zero_ballSubdiff_eq hB hθ]
  exact ite_eq_left hcond

/-- Specialization of `infDist_zero_ballSubdiff_eq` on the boundary sphere `‖θ‖ = B` when
`⟪gradient f θ, θ⟫ < 0`. -/
theorem infDist_zero_ballSubdiff_of_eq_of_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B) {θ : E} (hθ : ‖θ‖ = B)
    (hneg : ⟪gradient f θ, θ⟫ < 0) :
    Metric.infDist (0 : E) (ballSubdiff f B θ) =
      Real.sqrt (‖gradient f θ‖ ^ 2 - (⟪gradient f θ, θ⟫ / B) ^ 2) := by
  have hmem : θ ∈ Metric.closedBall (0 : E) B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθ.le
  rw [infDist_zero_ballSubdiff_eq hB hmem]
  exact ite_eq_right (not_or.2 ⟨hθ.not_lt, not_le.2 hneg⟩)

/-- Exact Riesz identification between the limiting subdifferential of the closed-ball indicator
objective `fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)` at
`θ ∈ Metric.closedBall (0 : E) B` and `ballSubdiff f B θ` for a `C¹` function `f`. -/
theorem mem_limitingSubdiff_closedBall_indicator_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {B : ℝ} {θ : E} (hθ : θ ∈ Metric.closedBall (0 : E) B)
    (hf : ContDiffAt ℝ 1 f θ) {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff
        (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) θ ↔
      (InnerProductSpace.toDual ℝ E).symm ξ ∈ ballSubdiff f B θ := by
  rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf,
    mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hθ,
    limitingNormalCone_eq_frechetNormalCone_of_convex (convex_closedBall (0 : E) B) hθ,
    mem_frechetNormalCone_iff_of_convex (convex_closedBall (0 : E) B) hθ]
  have hdual : InnerProductSpace.toDual ℝ E (gradient f θ) = fderiv ℝ f θ :=
    toDual_gradient
  constructor
  · intro h
    refine ⟨(InnerProductSpace.toDual ℝ E).symm ξ - gradient f θ, fun ϑ hϑ ↦ ?_,
      add_sub_cancel _ _⟩
    rw [inner_sub_left, InnerProductSpace.toDual_symm_apply,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hdual]
    exact h ϑ hϑ
  · rintro ⟨v, hv, hsum⟩ ϑ hϑ
    have hv_eq : (InnerProductSpace.toDual ℝ E).symm ξ - gradient f θ = v := by
      rw [← hsum, add_sub_cancel_left]
    have hinner := hv ϑ hϑ
    rw [← hv_eq, inner_sub_left, InnerProductSpace.toDual_symm_apply,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hdual] at hinner
    exact hinner

/-- Real-analytic specialization of `mem_limitingSubdiff_closedBall_indicator_iff`. -/
theorem mem_limitingSubdiff_closedBall_indicator_iff_of_analyticAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {B : ℝ} {θ : E} (hθ : θ ∈ Metric.closedBall (0 : E) B)
    (hf : AnalyticAt ℝ f θ) {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff
        (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) θ ↔
      (InnerProductSpace.toDual ℝ E).symm ξ ∈ ballSubdiff f B θ :=
  mem_limitingSubdiff_closedBall_indicator_iff hθ hf.contDiffAt

end BallSubdifferential

/-! ### Constrained Real-Analytic Subgradient and Subdifferential Łojasiewicz Theorems -/

section ClosedBallLojasiewicz

private lemma exists_one_sided_closedBall_subgradient_lojasiewicz_pi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E)
    (he_inner : ∀ x y : Fin (Module.finrank ℝ E) → ℝ, ⟪e x, e y⟫ = ∑ i, x i * y i)
    {f : E → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ θ ∈ Metric.closedBall (0 : E) B, AnalyticAt ℝ f θ)
    {x₀ : Fin (Module.finrank ℝ E) → ℝ} (hx₀ : e x₀ ∈ Metric.closedBall (0 : E) B)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ Metric.ball x₀ δ, e x ∈ Metric.closedBall (0 : E) B →
        0 < σ * (f (e x) - f (e x₀)) → σ * (f (e x) - f (e x₀)) < η →
        c * (σ * (f (e x) - f (e x₀))) ^ ρ ≤ Metric.infDist (0 : E) (ballSubdiff f B (e x)) := by
  let d : ℕ := Module.finrank ℝ E
  let D : Real.OMinimalStructure :=
    toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hPoly : D.IsPolynomiallyBounded := Real.isPolynomiallyBounded_restrictedAnalytic
  have he_norm_sq : ∀ x : Fin d → ℝ, ‖e x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, he_inner x x]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  let ballPi : Set (Fin d → ℝ) := {x | ∑ i : Fin d, (x i) ^ 2 ≤ B ^ 2}
  have hballPi_mem : ∀ x : Fin d → ℝ, x ∈ ballPi ↔ e x ∈ Metric.closedBall (0 : E) B := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      by_cases h0 : e x = 0
      · rw [h0, norm_zero]; exact hB.le
      · exact (sq_le_sq₀ (norm_nonneg _) hB.le).1 (by rwa [he_norm_sq])
    · intro hx
      change ∑ i : Fin d, (x i) ^ 2 ≤ B ^ 2
      rw [← he_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hballPi_closed : IsClosed ballPi :=
    isClosed_le (by fun_prop) continuous_const
  have hballPi_sub_box : ballPi ⊆ Metric.closedBall (0 : Fin d → ℝ) B := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff hB.le]
    intro i
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    have hsq : (x i) ^ 2 ≤ B ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq hB.le)
  have hballPi_comp : IsCompact ballPi :=
    (isCompact_closedBall (0 : Fin d → ℝ) B).of_isClosed_subset hballPi_closed hballPi_sub_box
  have hballPi_def : D.IsDefinable ballPi :=
    (IsDefinable.poly_le D (∑ i : Fin d, X i ^ 2) (C (B ^ 2))).of_eq (by
      ext x; simp [ballPi, map_sum, map_pow])
  let fPi : (Fin d → ℝ) → ℝ := f ∘ e
  have hfPi_an_ball : ∀ x ∈ ballPi, AnalyticAt ℝ fPi x := fun x hx ↦
    (hf (e x) ((hballPi_mem x).1 hx)).comp ((e : (Fin d → ℝ) →L[ℝ] E).analyticAt x)
  obtain ⟨V, hV_open, hballPi_V, hfPi_V⟩ := exists_open_analyticOnNhd_of_isCompact hfPi_an_ball
  let df : Fin d → (Fin d → ℝ) → ℝ := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ fPi
  have hdf_V : ∀ i : Fin d, AnalyticOnNhd ℝ (df i) V := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp_analyticOnNhd hfPi_V.fderiv
  have hfPi_def : D.IsDefinableFun ballPi fPi :=
    isDefinableFun_of_isCompact_of_analyticOnNhd hExp hballPi_comp hballPi_def hV_open hballPi_V
      hfPi_V
  have hdf_def : ∀ i : Fin d, D.IsDefinableFun ballPi (df i) := fun i ↦
    isDefinableFun_of_isCompact_of_analyticOnNhd hExp hballPi_comp hballPi_def hV_open hballPi_V
      (hdf_V i)
  have hgrad_coord : ∀ x ∈ ballPi, ∀ i : Fin d, e.symm (gradient f (e x)) i = df i x :=
    fun x hx i ↦ by
      let w : Fin d → ℝ := e.symm (gradient f (e x))
      let ei : Fin d → ℝ := Pi.single i (1 : ℝ)
      have hw_sum : w i = ∑ j : Fin d, w j * ei j := by
        simp [ei, Pi.single_apply]
      have hf_diff : DifferentiableAt ℝ f (e x) :=
        (hf (e x) ((hballPi_mem x).1 hx)).differentiableAt
      have hfPi_fderiv : fderiv ℝ fPi x =
          (fderiv ℝ f (e x)).comp (e : (Fin d → ℝ) →L[ℝ] E) :=
        (hf_diff.hasFDerivAt.comp x (e : (Fin d → ℝ) →L[ℝ] E).hasFDerivAt).fderiv
      calc w i = ∑ j : Fin d, w j * ei j := hw_sum
        _ = ⟪e w, e ei⟫ := (he_inner w ei).symm
        _ = ⟪gradient f (e x), e ei⟫ := by simp [w]
        _ = (InnerProductSpace.toDual ℝ E (gradient f (e x))) (e ei) := by
            rw [InnerProductSpace.toDual_apply_apply]
        _ = (fderiv ℝ f (e x)) (e ei) := by
            rw [_root_.toDual_gradient]
        _ = df i x := by simp [df, ei, hfPi_fderiv]
  have hnorm_sq_grad : ∀ x ∈ ballPi, ‖gradient f (e x)‖ ^ 2 = ∑ i : Fin d, (df i x) ^ 2 :=
    fun x hx ↦ by
      have hew : e (e.symm (gradient f (e x))) = gradient f (e x) := e.apply_symm_apply _
      conv_lhs => rw [← hew, he_norm_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_coord x hx i]
  have hinner_grad_e : ∀ x ∈ ballPi, ∀ y : Fin d → ℝ,
      ⟪gradient f (e x), e y⟫ = ∑ i : Fin d, y i * df i x := fun x hx y ↦ by
    have hew : e (e.symm (gradient f (e x))) = gradient f (e x) := e.apply_symm_apply _
    conv_lhs => rw [← hew, he_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_coord x hx i, mul_comm]
  let sqNorm : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, (x i) ^ 2
  let sqGrad : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, (df i x) ^ 2
  let radGrad : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, x i * df i x
  have hsqNorm_def : D.IsDefinableFun ballPi sqNorm := by
    have hsum : ∀ s : Finset (Fin d), D.IsDefinableFun ballPi (fun x ↦ ∑ i ∈ s, (x i) ^ 2) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const hballPi_def 0
      | insert a s ha ih =>
        exact (((IsDefinableFun.proj hballPi_def a).mul
          (IsDefinableFun.proj hballPi_def a)).add ih).congr
          fun x _ ↦ by simp [Finset.sum_insert ha, sq]
    exact hsum Finset.univ
  have hsqGrad_def : D.IsDefinableFun ballPi sqGrad := by
    have hsum : ∀ s : Finset (Fin d), D.IsDefinableFun ballPi (fun x ↦ ∑ i ∈ s, (df i x) ^ 2) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const hballPi_def 0
      | insert a s ha ih =>
        exact (((hdf_def a).mul (hdf_def a)).add ih).congr
          fun x _ ↦ by simp [Finset.sum_insert ha, sq]
    exact hsum Finset.univ
  have hradGrad_def : D.IsDefinableFun ballPi radGrad := by
    have hsum : ∀ s : Finset (Fin d), D.IsDefinableFun ballPi (fun x ↦ ∑ i ∈ s, x i * df i x) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const hballPi_def 0
      | insert a s ha ih =>
        exact (((IsDefinableFun.proj hballPi_def a).mul (hdf_def a)).add ih).congr
          fun x _ ↦ by simp [Finset.sum_insert ha]
    exact hsum Finset.univ
  let gProj : (Fin d → ℝ) → ℝ := fun x ↦
    if sqNorm x < B ^ 2 ∨ 0 ≤ radGrad x then Real.sqrt (sqGrad x)
    else Real.sqrt (sqGrad x - (radGrad x / B) ^ 2)
  have hgProj_eq : ∀ x ∈ ballPi, gProj x = Metric.infDist (0 : E) (ballSubdiff f B (e x)) :=
    fun x hx ↦ by
      have hex : e x ∈ Metric.closedBall (0 : E) B := (hballPi_mem x).1 hx
      have hlt_iff : ‖e x‖ < B ↔ sqNorm x < B ^ 2 := by
        constructor
        · intro h; change ∑ i : Fin d, (x i) ^ 2 < B ^ 2; rw [← he_norm_sq]
          exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
        · intro h
          by_contra! hge
          have hsq : B ^ 2 ≤ ∑ i : Fin d, (x i) ^ 2 := by
            rw [← he_norm_sq]; exact pow_le_pow_left₀ hB.le hge 2
          linarith
      have hinner_eq : ⟪gradient f (e x), e x⟫ = radGrad x := hinner_grad_e x hx x
      have hgrad_norm : ‖gradient f (e x)‖ = Real.sqrt (sqGrad x) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq_grad x hx]
      dsimp only [gProj]
      by_cases h1 : sqNorm x < B ^ 2
      · rw [infDist_zero_ballSubdiff_of_lt_or_nonneg hB hex (Or.inl (hlt_iff.2 h1)),
          ite_eq_left (Or.inl h1), hgrad_norm]
      · have h1' : ¬ (‖e x‖ < B) := fun h ↦ h1 (hlt_iff.1 h)
        by_cases h2 : 0 ≤ radGrad x
        · rw [infDist_zero_ballSubdiff_of_lt_or_nonneg hB hex (Or.inr (hinner_eq.symm ▸ h2)),
            ite_eq_left (Or.inr h2), hgrad_norm]
        · have hnorm_eq : ‖e x‖ = B := le_antisymm
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hex) (not_lt.1 h1')
          have hneg : ⟪gradient f (e x), e x⟫ < 0 := hinner_eq.symm ▸ lt_of_not_ge h2
          rw [infDist_zero_ballSubdiff_of_eq_of_neg hB hnorm_eq hneg,
            ite_eq_right (not_or.2 ⟨h1, h2⟩), hnorm_sq_grad x hx, hinner_eq]
  have hgProj_def : D.IsDefinableFun ballPi gProj := by
    let U₁ : Set (Fin d → ℝ) :=
      {x | x ∈ ballPi ∧ sqNorm x < B ^ 2} ∪ {x | x ∈ ballPi ∧ 0 ≤ radGrad x}
    have hU₁_def : D.IsDefinable U₁ :=
      (IsDefinable.lt_fun hsqNorm_def (IsDefinableFun.const hballPi_def (B ^ 2))).union
        (IsDefinable.le_fun (IsDefinableFun.const hballPi_def 0) hradGrad_def)
    have hU₁_sub : U₁ ⊆ ballPi := fun x hx ↦ by
      rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
    have hg₁_def : D.IsDefinableFun U₁ (fun x ↦ Real.sqrt (sqGrad x)) :=
      (hsqGrad_def.mono hU₁_def hU₁_sub).sqrt fun x _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (df i x)
    let U₂ : Set (Fin d → ℝ) := {x | x ∈ ballPi ∧ sqNorm x = B ^ 2}
    have hU₂_def : D.IsDefinable U₂ :=
      IsDefinable.eq_fun hsqNorm_def (IsDefinableFun.const hballPi_def (B ^ 2))
    have hU₂_sub : U₂ ⊆ ballPi := fun _ hx ↦ hx.1
    let diffGrad : (Fin d → ℝ) → ℝ := fun x ↦ sqGrad x - (radGrad x / B) ^ 2
    have hdiffGrad_def : D.IsDefinableFun U₂ diffGrad := by
      have hdiv : D.IsDefinableFun U₂ (fun x ↦ radGrad x / B) :=
        (hradGrad_def.mono hU₂_def hU₂_sub).div (IsDefinableFun.const hU₂_def B) (fun _ _ ↦ hB.ne')
      exact (hsqGrad_def.mono hU₂_def hU₂_sub).sub (hdiv.mul hdiv) |>.congr fun x _ ↦ by
        simp [diffGrad, sq]
    have hdiffGrad_nn : ∀ x ∈ U₂, 0 ≤ diffGrad x := fun x hx ↦ by
      have hcs : (radGrad x) ^ 2 ≤ sqNorm x * sqGrad x :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i ↦ df i x)
      have hsqB : sqNorm x = B ^ 2 := hx.2
      rw [hsqB] at hcs
      have hdiv_le : (radGrad x / B) ^ 2 ≤ sqGrad x := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hB), mul_comm]
        exact hcs
      dsimp [diffGrad]; linarith
    have hg₂_def : D.IsDefinableFun U₂ (fun x ↦ Real.sqrt (diffGrad x)) :=
      hdiffGrad_def.sqrt hdiffGrad_nn
    have hunion : U₁ ∪ U₂ = ballPi := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hU₁_sub hx
        · exact hU₂_sub hx
      · intro hx
        have hx_le : sqNorm x ≤ B ^ 2 := hx
        rcases lt_or_eq_of_le hx_le with hlt | heq
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
        · exact Or.inr ⟨hx, heq⟩
    rw [← hunion]
    refine hg₁_def.glue hg₂_def (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hcond : sqNorm x < B ^ 2 ∨ 0 ≤ radGrad x := by
        rcases hx with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      simp [gProj, hcond]
    · have hnot : ¬ (sqNorm x < B ^ 2 ∨ 0 ≤ radGrad x) := fun hcond ↦
        hx.2 (hcond.elim (fun h1 ↦ Or.inl ⟨hx.1.1, h1⟩) (fun h2 ↦ Or.inr ⟨hx.1.1, h2⟩))
      simp [gProj, diffGrad, hnot]
  have hgProj_nn : ∀ x ∈ ballPi, 0 ≤ gProj x := fun x hx ↦ by
    rw [hgProj_eq x hx]; exact Metric.infDist_nonneg
  have hx₀_ballPi : x₀ ∈ ballPi := (hballPi_mem x₀).2 hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (hV_open.mem_nhds (hballPi_V hx₀_ballPi))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let B' : Set (Fin d → ℝ) := Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ)
  have hB'_eq : B' = Metric.closedBall x₀ δ := (closedBall_eq_compactBox_pi x₀ hδ_pos.le).symm
  have hB'_def : D.IsDefinable B' := by
    rw [show B' = Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) from rfl,
      Real.compactBox_def]
    exact isDefinable_pi_Icc D _ _
  let K' : Set (Fin d → ℝ) := ballPi ∩ B'
  have hK'_def : D.IsDefinable K' := hballPi_def.inter hB'_def
  let W : Set (Fin (1 + d) → ℝ) := {w | splitRight w ∈ K'}
  have hW_def : D.IsDefinable W := hK'_def.preimage_splitRight
  have hsplitRight_map : D.IsDefinableMap W splitRight :=
    ⟨hW_def, fun j ↦ IsDefinableFun.proj hW_def (Fin.natAdd 1 j)⟩
  have hf_W : D.IsDefinableFun W (fun w ↦ σ * (fPi (splitRight w) - fPi x₀)) :=
    (IsDefinableFun.const hW_def σ).mul
      (((hfPi_def.mono hK'_def Set.inter_subset_left).comp_map hsplitRight_map
        (fun _ hw ↦ hw)).sub (IsDefinableFun.const hW_def (fPi x₀)))
  let A : Set (Fin (1 + d) → ℝ) :=
    {w | 0 < w 0 ∧ splitRight w ∈ K' ∧ σ * (fPi (splitRight w) - fPi x₀) = w 0}
  have hA_def : D.IsDefinable A :=
    ((IsDefinable.const_lt_coord D 0 0).inter
      (IsDefinable.eq_fun hf_W (IsDefinableFun.proj hW_def 0))).of_eq
      (by ext w; simp only [mem_inter_iff, mem_ofPred_eq, W, A])
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ x : Fin d → ℝ, Fin.append u x ∈ A}
  have hT_fupi := hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  obtain ⟨δ₀, hδ₀_mem, hsub | hdisj⟩ := hT_fupi.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  swap
  · refine ⟨δ, hδ_pos, δ₀, hδ₀_mem.1, 1, one_pos, 0, ⟨le_rfl, zero_lt_one⟩,
      fun x hx hx_ball hpos hlt ↦ ?_⟩
    have hxB' : x ∈ B' := hB'_eq ▸ Metric.ball_subset_closedBall hx
    have hxK' : x ∈ K' := ⟨(hballPi_mem x).2 hx_ball, hxB'⟩
    have hmemT : σ * (f (e x) - f (e x₀)) ∈ {t : ℝ | ![t] ∈ Tset} := ⟨x, by
      have h0 : Fin.append ![σ * (f (e x) - f (e x₀))] x 0 = σ * (f (e x) - f (e x₀)) := rfl
      exact ⟨by rw [h0]; exact hpos, by simpa [splitRight_append] using hxK',
        by rw [h0, splitRight_append]; rfl⟩⟩
    exact False.elim (Set.disjoint_left.1 hdisj ⟨hpos, hlt⟩ hmemT)
  have hδ₀ : 0 < δ₀ := hδ₀_mem.1
  let m : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ x : Fin d → ℝ,
    Fin.append ![t] x ∈ A ∧ r = gProj x}
  have hm_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ x : Fin d → ℝ,
      Fin.append ![t] x ∈ A ∧ r = gProj x}).Nonempty := fun t ht ↦ by
    obtain ⟨x, hx⟩ := hsub ht; exact ⟨gProj x, x, hx, rfl⟩
  have hm_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ x : Fin d → ℝ,
      Fin.append ![t] x ∈ A ∧ r = gProj x} := fun _ ↦ ⟨0, by
    rintro _ ⟨x, hxA, rfl⟩
    exact hgProj_nn x (by simpa [splitRight_append] using hxA.2.1.1)⟩
  have hm_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ m t := fun t ht ↦
    le_csInf (hm_ne t ht) (by
      rintro _ ⟨x, hxA, rfl⟩
      exact hgProj_nn x (by simpa [splitRight_append] using hxA.2.1.1))
  have hm_le : ∀ (t : ℝ) (x : Fin d → ℝ),
      Fin.append ![t] x ∈ A → m t ≤ gProj x := fun t x hx ↦ csInf_le (hm_bdd t) ⟨x, hx, rfl⟩
  have hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)) :=
    isDefinableFun_fiber_sInf_pi hA_def hballPi_def (fun _ hw ↦ hw.2.1.1) hgProj_def hgProj_nn hsub
  obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_curve_of_fiber_sInf_pi hA_def hballPi_def
    (fun _ hw ↦ hw.2.1.1) hgProj_def hm_def fun t ht ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hm_ne t ht)
        (lt_add_of_pos_right (m t) ht.1)
      exact ⟨x, hx, by linarith [hm_nonneg t ht]⟩
  let γ : ℝ → Fin d → ℝ := fun t ↦ s ![t]
  have hγ_spec : ∀ t ∈ Set.Ioo 0 δ₀,
      γ t ∈ K' ∧ σ * (fPi (γ t) - fPi x₀) = t ∧ gProj (γ t) ≤ 2 * m t + t := fun t ht ↦ by
    have hsel := hs_sel t ht
    have h1 : γ t ∈ K' := by simpa only [splitRight_append] using hsel.1.2.1
    have h2 : σ * (fPi (γ t) - fPi x₀) = t := by
      have h := hsel.1.2.2; rw [splitRight_append] at h; exact h
    exact ⟨h1, h2, hsel.2⟩
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hγ_coord : ∀ i : Fin d, ∃ δi ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
      Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hdef_i : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
      ((hs_map.2 i).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
        have hu : ![u 0] = u := by ext j; fin_cases j; rfl
        dsimp only [γ]; rw [hu]
    refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hPoly hδ₀ hdef_i ⟨|x₀ i| + δ, fun t ht ↦ ?_⟩
    have hmemBox : γ t ∈ Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) :=
      (hγ_spec t ht).1.2
    have hi := (Real.mem_compactBox_iff.1 hmemBox) i
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (x₀ i)], by linarith [le_abs_self (x₀ i)]⟩
  choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
  let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin d)).Nonempty
    then Finset.univ.inf' h δc else δ₀ / 2
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
    · exact half_pos hδ₀
  have hδ₂_le : ∀ i : Fin d, δ₂ ≤ δc i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ₂, hne, ↓reduceDIte]; exact Finset.inf'_le δc (Finset.mem_univ i)
  have hδ₂_lt : δ₂ < δ₀ := by
    dsimp [δ₂]; split_ifs with h
    · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
    · exact half_lt_self hδ₀
  let U₂ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₂}
  have hU₂ : D.IsDefinable U₂ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₂)
  have hγ_sqNorm_U₂ : D.IsDefinableFun U₂ (fun u ↦ sqNorm (γ (u 0))) := by
    have hsum : ∀ s' : Finset (Fin d),
        D.IsDefinableFun U₂ (fun u ↦ ∑ i ∈ s', (γ (u 0) i) ^ 2) := by
      classical
      intro s'
      induction s' using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const hU₂ 0
      | insert a s' ha ih =>
        have ha_def : D.IsDefinableFun U₂ (fun u ↦ γ (u 0) a) :=
          ((hs_map.2 a).mono hU₂ (subset_univ _)).congr fun u _ ↦ by
            have hu : ![u 0] = u := by ext j; fin_cases j; rfl
            dsimp only [γ]; rw [hu]
        exact ((ha_def.mul ha_def).add ih).congr fun u _ ↦ by simp [Finset.sum_insert ha, sq]
    exact hsum Finset.univ
  have hZ_def : D.IsDefinable {u : Fin 1 → ℝ | u ∈ U₂ ∧ sqNorm (γ (u 0)) = B ^ 2} :=
    IsDefinable.eq_fun hγ_sqNorm_U₂ (IsDefinableFun.const hU₂ (B ^ 2))
  obtain ⟨δ₃, hδ₃_mem, hZ_case⟩ :=
    hZ_def.isFiniteUnionOfPointsAndIntervals_fin_one.exists_Ioc_subset_or_disjoint_Ioo hδ₂_pos
  have hδ₃_pos : 0 < δ₃ := hδ₃_mem.1
  have hδ₃_lt : δ₃ < δ₀ := hδ₃_mem.2.trans_lt hδ₂_lt
  let N : ℝ → ℝ := fun t ↦ ‖e (deriv γ t)‖
  have hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₃, 1 ≤ (2 * m t + t) * N t := fun t ht ↦ by
    have ht₂ : t ∈ Set.Ioo 0 δ₂ := ⟨ht.1, ht.2.trans_le hδ₃_mem.2⟩
    have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₃_lt⟩
    have hγ_mem_ballPi : γ t ∈ ballPi := (hγ_spec t ht₀).1.1
    have hγ_mem_closedBall : e (γ t) ∈ Metric.closedBall (0 : E) B :=
      (hballPi_mem (γ t)).1 hγ_mem_ballPi
    have hγ_mem_V : γ t ∈ V := hr_sub (by
      have hmemB' : γ t ∈ Metric.closedBall x₀ δ := hB'_eq ▸ (hγ_spec t ht₀).1.2
      exact Metric.closedBall_subset_ball (half_lt_self hr_pos) hmemB')
    have hγ_at : HasDerivAt γ (deriv γ t) t := by
      have hpi := hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht₂.1, ht₂.2.trans_le (hδ₂_le i)⟩).hasDerivAt
      rw [hpi.deriv]; exact hpi
    have hfPi_at : HasFDerivAt fPi (fderiv ℝ fPi (γ t)) (γ t) :=
      (hfPi_V (γ t) hγ_mem_V).differentiableAt.hasFDerivAt
    have hcomp := hfPi_at.comp_hasDerivAt t hγ_at
    have hconst_deriv : HasDerivAt (fun r : ℝ ↦ fPi x₀ + σ * r) σ t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ fPi x₀ + σ * r) (0 + σ * 1) t :=
        (hasDerivAt_const t (fPi x₀)).add ((hasDerivAt_id t).const_mul σ)
      simpa using h1
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hfg_deriv : HasDerivAt (fPi ∘ γ) σ t := hconst_deriv.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with r hr
      dsimp only [Function.comp_apply]
      have hr2 := (hγ_spec r hr).2.1
      calc fPi (γ r) = fPi x₀ + 1 * (fPi (γ r) - fPi x₀) := by ring
        _ = fPi x₀ + (σ * σ) * (fPi (γ r) - fPi x₀) := by rw [hσ_sq]
        _ = fPi x₀ + σ * (σ * (fPi (γ r) - fPi x₀)) := by ring
        _ = fPi x₀ + σ * r := by rw [hr2])
    have hderiv_σ : fderiv ℝ fPi (γ t) (deriv γ t) = σ := hcomp.unique hfg_deriv
    have hinner_grad_deriv : ⟪gradient f (e (γ t)), e (deriv γ t)⟫ = σ := by
      have hf_diff : DifferentiableAt ℝ f (e (γ t)) :=
        (hf (e (γ t)) hγ_mem_closedBall).differentiableAt
      have hfPi_fderiv : fderiv ℝ fPi (γ t) =
          (fderiv ℝ f (e (γ t))).comp (e : (Fin d → ℝ) →L[ℝ] E) :=
        (hf_diff.hasFDerivAt.comp (γ t) (e : (Fin d → ℝ) →L[ℝ] E).hasFDerivAt).fderiv
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), _root_.toDual_gradient]
      change ((fderiv ℝ f (e (γ t))).comp (e : (Fin d → ℝ) →L[ℝ] E)) (deriv γ t) = σ
      rwa [← hfPi_fderiv]
    have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hgProj_ineq : 1 ≤ gProj (γ t) * N t := by
      rcases hZ_case with hsub_Z | hdisj_Z
      · have hsq_eq : ∀ r ∈ Set.Ioo 0 δ₃, sqNorm (γ r) = B ^ 2 := fun r hr ↦
          (hsub_Z hr).2
        have hderiv_sq : HasDerivAt (fun r ↦ ∑ i : Fin d, (γ r i) ^ 2)
            (∑ i : Fin d, 2 * γ t i * deriv γ t i) t := by
          have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
              HasDerivAt (fun r ↦ (γ r i) ^ 2) (2 * γ t i * deriv γ t i) t := fun i _ ↦ by
            have hderiv_i : deriv (fun r ↦ γ r i) t = deriv γ t i :=
              ((hasDerivAt_pi.1 hγ_at) i).deriv
            have hi := ((hδc_diff i t ⟨ht₂.1, ht₂.2.trans_le (hδ₂_le i)⟩).hasDerivAt).pow 2
            convert hi using 1
            rw [hderiv_i]
            ring
          exact HasDerivAt.fun_sum hterm
        have hderiv_const : HasDerivAt (fun r ↦ ∑ i : Fin d, (γ r i) ^ 2) 0 t :=
          (hasDerivAt_const t (B ^ 2)).congr_of_eventuallyEq (by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
            exact hsq_eq r hr)
        have hsum_zero : ∑ i : Fin d, γ t i * deriv γ t i = 0 := by
          have h2 : ∑ i : Fin d, 2 * γ t i * deriv γ t i = 0 := hderiv_sq.unique hderiv_const
          have hfactor : ∑ i : Fin d, 2 * γ t i * deriv γ t i =
              2 * ∑ i : Fin d, γ t i * deriv γ t i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          linarith
        have hinner_orth : ⟪e (γ t), e (deriv γ t)⟫ = 0 := by
          rw [he_inner]; exact hsum_zero
        have hnorm_eq : ‖e (γ t)‖ = B := by
          have hsq : ‖e (γ t)‖ ^ 2 = B ^ 2 := by
            rw [he_norm_sq]; exact hsq_eq t ht
          have hle1 : ‖e (γ t)‖ ≤ B :=
            (sq_le_sq₀ (norm_nonneg _) hB.le).1 (by rw [hsq])
          have hle2 : B ≤ ‖e (γ t)‖ :=
            (sq_le_sq₀ hB.le (norm_nonneg _)).1 (by rw [hsq])
          exact le_antisymm hle1 hle2
        have hball_lb : ∀ w ∈ ballSubdiff f B (e (γ t)), 1 ≤ ‖w‖ * N t := by
          rintro w ⟨v, hv, rfl⟩
          obtain ⟨s₀, _, rfl⟩ := (mem_ballNormalCone_iff_of_norm_eq hB hnorm_eq).1 hv
          have hv_orth : ⟪s₀ • e (γ t), e (deriv γ t)⟫ = 0 := by
            rw [real_inner_smul_left, hinner_orth, mul_zero]
          have hw_inner : ⟪gradient f (e (γ t)) + s₀ • e (γ t), e (deriv γ t)⟫ = σ := by
            rw [inner_add_left, hinner_grad_deriv, hv_orth, add_zero]
          calc (1 : ℝ) = |σ| := habs_σ.symm
            _ = |⟪gradient f (e (γ t)) + s₀ • e (γ t), e (deriv γ t)⟫| := by rw [hw_inner]
            _ ≤ ‖gradient f (e (γ t)) + s₀ • e (γ t)‖ * N t := abs_real_inner_le_norm _ _
        have hN_pos : 0 < N t := by
          have h1 := hball_lb (gradient f (e (γ t))) (gradient_mem_ballSubdiff f B (e (γ t)))
          have hN_ne : N t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; norm_num at h1
          exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN_ne)
        have hinf_lb : (N t)⁻¹ ≤ Metric.infDist (0 : E) (ballSubdiff f B (e (γ t))) := by
          refine (Metric.le_infDist
            ⟨gradient f (e (γ t)), gradient_mem_ballSubdiff f B (e (γ t))⟩).2 fun w hw ↦ ?_
          rw [dist_zero_left, inv_le_iff_one_le_mul₀ hN_pos]
          exact hball_lb w hw
        have h1_le : 1 ≤ Metric.infDist (0 : E) (ballSubdiff f B (e (γ t))) * N t := by
          have hmul := mul_le_mul_of_nonneg_right hinf_lb hN_pos.le
          rwa [inv_mul_cancel₀ hN_pos.ne'] at hmul
        rw [hgProj_eq (γ t) hγ_mem_ballPi]
        exact h1_le
      · have hsq_lt : sqNorm (γ t) < B ^ 2 := by
          refine lt_of_le_of_ne hγ_mem_ballPi fun heq ↦ ?_
          exact Set.disjoint_left.1 hdisj_Z ht ⟨ht₂, heq⟩
        have hlt_norm : ‖e (γ t)‖ < B := by
          by_contra! hge
          have hsq : B ^ 2 ≤ sqNorm (γ t) := by
            change B ^ 2 ≤ ∑ i : Fin d, (γ t i) ^ 2
            rw [← he_norm_sq]; exact pow_le_pow_left₀ hB.le hge 2
          linarith
        have hg_eq : gProj (γ t) = ‖gradient f (e (γ t))‖ := by
          rw [hgProj_eq (γ t) hγ_mem_ballPi, infDist_zero_ballSubdiff_of_lt_or_nonneg hB
            hγ_mem_closedBall (Or.inl hlt_norm)]
        rw [hg_eq]
        calc (1 : ℝ) = |σ| := habs_σ.symm
          _ = |⟪gradient f (e (γ t)), e (deriv γ t)⟫| := by rw [hinner_grad_deriv]
          _ ≤ ‖gradient f (e (γ t))‖ * N t := abs_real_inner_le_norm _ _
    exact hgProj_ineq.trans (mul_le_mul_of_nonneg_right (hγ_spec t ht₀).2.2 (norm_nonneg _))
  have ht_deriv_lim : Tendsto (fun t ↦ t * N t) (𝓝[>] 0) (𝓝 0) := by
    have hpi : Tendsto (fun t ↦ fun i : Fin d ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i
    have hnorm := (continuous_norm.tendsto (0 : Fin d → ℝ)).comp hpi
    rw [norm_zero] at hnorm
    have hgamma_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
      refine hnorm.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
      have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
        (hasDerivAt_pi.2 fun i ↦
          (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv
      change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
      rw [hderiv_pi, norm_smul, Real.norm_of_nonneg ht.1.le]
    let C : ℝ := ‖(e : (Fin d → ℝ) →L[ℝ] E)‖
    have hupper : Tendsto (fun t ↦ C * (t * ‖deriv γ t‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hgamma_lim.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
      exact mul_nonneg ht.1.le (norm_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
      calc t * N t ≤ t * (C * ‖deriv γ t‖) :=
            mul_le_mul_of_nonneg_left ((e : (Fin d → ℝ) →L[ℝ] E).le_opNorm _) ht.1.le
        _ = C * (t * ‖deriv γ t‖) := by ring
  obtain ⟨η₁, hη₁_pos, c₁, hc₁_pos, ρ₁, hρ₁_mem, hlb_all⟩ :=
    exists_rpow_lb_of_curve_ineq hPoly hδ₀ hδ₃_pos hδ₃_lt.le hm_def hm_nonneg hcurve_ineq
      ht_deriv_lim
  refine ⟨δ, hδ_pos, η₁, hη₁_pos, c₁, hc₁_pos, ρ₁, hρ₁_mem, fun x hx hx_ball hpos hlt ↦ ?_⟩
  have hxB' : x ∈ B' := hB'_eq ▸ Metric.ball_subset_closedBall hx
  have hx_ballPi : x ∈ ballPi := (hballPi_mem x).2 hx_ball
  have hxK' : x ∈ K' := ⟨hx_ballPi, hxB'⟩
  have hmemA : Fin.append ![σ * (f (e x) - f (e x₀))] x ∈ A :=
    ⟨hpos, by simpa only [splitRight_append] using hxK', by rw [splitRight_append]; rfl⟩
  rw [← hgProj_eq x hx_ballPi]
  exact (hlb_all _ ⟨hpos, hlt⟩).trans (hm_le _ x hmemA)

/-- **Constrained Real-Analytic Subgradient Łojasiewicz Inequality on Closed Euclidean Balls**:
if `f : E → ℝ` is real-analytic at every point of `Θ = Metric.closedBall (0 : E) B` (`B > 0`) in a
finite-dimensional real inner product space `E` and `θ₀ ∈ Θ`, then there exist a neighborhood
`U ∈ 𝓝 θ₀`, `c > 0`, and `ρ ∈ Set.Ico 0 1` such that for all `θ ∈ U ∩ Θ` with `f θ ≠ f θ₀`,
`c * |f θ - f θ₀| ^ ρ ≤ Metric.infDist 0 (ballSubdiff f B θ)`. -/
theorem exists_closedBall_subgradient_lojasiewiczAt_of_analytic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ θ ∈ Metric.closedBall (0 : E) B, AnalyticAt ℝ f θ)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Metric.closedBall (0 : E) B) :
    ∃ U ∈ 𝓝 θ₀, ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ θ ∈ U ∩ Metric.closedBall (0 : E) B, f θ ≠ f θ₀ →
        c * |f θ - f θ₀| ^ ρ ≤ Metric.infDist (0 : E) (ballSubdiff f B θ) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin d → ℝ) ≃L[ℝ] E :=
    ((b.repr.toContinuousLinearEquiv).trans (EuclideanSpace.equiv (Fin d) ℝ)).symm
  have he_inner : ∀ x y : Fin d → ℝ, ⟪e x, e y⟫ = ∑ i : Fin d, x i * y i := fun x y ↦ by
    let ux : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm x
    let uy : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
    have hex : e x = b.repr.symm ux := rfl
    have hey : e y = b.repr.symm uy := rfl
    rw [hex, hey, b.repr.symm.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change uy i * ux i = x i * y i
      rw [mul_comm]; rfl
  let x₀ : Fin d → ℝ := e.symm θ₀
  have hx₀ : e x₀ ∈ Metric.closedBall (0 : E) B := by simpa [x₀] using hθ₀
  obtain ⟨δ₁, hδ₁, η₁, hη₁, c₁, hc₁, ρ₁, hρ₁, hpos_bound⟩ :=
    exists_one_sided_closedBall_subgradient_lojasiewicz_pi e he_inner hB hf hx₀ (Or.inl rfl)
  obtain ⟨δ₂, hδ₂, η₂, hη₂, c₂, hc₂, ρ₂, hρ₂, hneg_bound⟩ :=
    exists_one_sided_closedBall_subgradient_lojasiewicz_pi e he_inner hB hf hx₀ (Or.inr rfl)
  let ρ : ℝ := max ρ₁ ρ₂
  have hρ_mem : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans hρ₁.1 (le_max_left _ _), max_lt hρ₁.2 hρ₂.2⟩
  let η : ℝ := min (min η₁ η₂) 1
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) one_pos
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let U_pi : Set (Fin d → ℝ) := Metric.ball x₀ (min δ₁ δ₂)
  have hU_pi : U_pi ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδ₂)
  have hf_cont : ContinuousAt f θ₀ := (hf θ₀ hθ₀).continuousAt
  have hW : {θ : E | |f θ - f θ₀| < η} ∈ 𝓝 θ₀ :=
    hf_cont.eventually (Metric.ball_mem_nhds (f θ₀) hη)
  have hU_e : e.symm ⁻¹' U_pi ∈ 𝓝 θ₀ :=
    (e.symm.continuous.continuousAt (x := θ₀)).preimage_mem_nhds (by simpa [x₀] using hU_pi)
  refine ⟨(e.symm ⁻¹' U_pi) ∩ {θ : E | |f θ - f θ₀| < η}, Filter.inter_mem hU_e hW,
    c, hc, ρ, hρ_mem, fun θ hθ hne ↦ ?_⟩
  let x : Fin d → ℝ := e.symm θ
  have hex : e x = θ := e.apply_symm_apply θ
  have hx₀_eq : e x₀ = θ₀ := e.apply_symm_apply θ₀
  have hx_ball : e x ∈ Metric.closedBall (0 : E) B := hex ▸ hθ.2
  have hx₁ : x ∈ Metric.ball x₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hθ.1.1
  have hx₂ : x ∈ Metric.ball x₀ δ₂ := Metric.ball_subset_ball (min_le_right _ _) hθ.1.1
  have hlt_η : |f θ - f θ₀| < η := hθ.1.2
  have hle1 : |f θ - f θ₀| ≤ 1 := (hlt_η.trans_le (min_le_right _ _)).le
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hneg | hpos
  · have hsub_pos : 0 < (-1 : ℝ) * (f (e x) - f (e x₀)) := by rw [hex, hx₀_eq]; linarith
    have habs : |f θ - f θ₀| = (-1 : ℝ) * (f (e x) - f (e x₀)) := by
      rw [abs_of_neg hneg, hex, hx₀_eq]; ring
    have hsub_lt : (-1 : ℝ) * (f (e x) - f (e x₀)) < η₂ :=
      habs ▸ hlt_η.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hbound := hneg_bound x hx₂ hx_ball hsub_pos hsub_lt
    have hrpow : ((-1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ ≤
        ((-1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ₂ :=
      Real.rpow_le_rpow_of_exponent_ge hsub_pos (habs ▸ hle1) (le_max_right ρ₁ ρ₂)
    rw [habs, ← hex]
    calc c * ((-1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ
        ≤ c₂ * ((-1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ₂ :=
          mul_le_mul (min_le_right c₁ c₂) hrpow (Real.rpow_nonneg hsub_pos.le _) hc₂.le
      _ ≤ Metric.infDist (0 : E) (ballSubdiff f B (e x)) := hbound
  · have hsub_pos : 0 < (1 : ℝ) * (f (e x) - f (e x₀)) := by rw [hex, hx₀_eq, one_mul]; exact hpos
    have habs : |f θ - f θ₀| = (1 : ℝ) * (f (e x) - f (e x₀)) := by
      rw [abs_of_pos hpos, hex, hx₀_eq, one_mul]
    have hsub_lt : (1 : ℝ) * (f (e x) - f (e x₀)) < η₁ :=
      habs ▸ hlt_η.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hbound := hpos_bound x hx₁ hx_ball hsub_pos hsub_lt
    have hrpow : ((1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ ≤
        ((1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ₁ :=
      Real.rpow_le_rpow_of_exponent_ge hsub_pos (habs ▸ hle1) (le_max_left ρ₁ ρ₂)
    rw [habs, ← hex]
    calc c * ((1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ
        ≤ c₁ * ((1 : ℝ) * (f (e x) - f (e x₀))) ^ ρ₁ :=
          mul_le_mul (min_le_left c₁ c₂) hrpow (Real.rpow_nonneg hsub_pos.le _) hc₁.le
      _ ≤ Metric.infDist (0 : E) (ballSubdiff f B (e x)) := hbound

/-- **Constrained Real-Analytic Limiting Subdifferential Łojasiewicz Inequality on Closed Balls**:
if `f : E → ℝ` is real-analytic at every point of `Θ = Metric.closedBall (0 : E) B` (`B > 0`) in a
finite-dimensional real inner product space `E` and `θ₀ ∈ Θ`, then there exist `U ∈ 𝓝 θ₀`,
`c > 0`, and `ρ ∈ Set.Ico 0 1` such that for all `θ ∈ U ∩ Θ` with `f θ ≠ f θ₀` and every
`ξ ∈ limitingSubdiff (fun x ↦ charIndicator Θ x + (f x : EReal)) θ`,
`c * |f θ - f θ₀| ^ ρ ≤ ‖ξ‖`. -/
theorem exists_closedBall_subdiffLojasiewiczAt_of_analytic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ θ ∈ Metric.closedBall (0 : E) B, AnalyticAt ℝ f θ)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Metric.closedBall (0 : E) B) :
    ∃ U ∈ 𝓝 θ₀, ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ θ ∈ U ∩ Metric.closedBall (0 : E) B, f θ ≠ f θ₀ →
        ∀ ξ ∈ limitingSubdiff
          (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) θ,
          c * |f θ - f θ₀| ^ ρ ≤ ‖ξ‖ := by
  obtain ⟨U, hU, c, hc, ρ, hρ, hbound⟩ :=
    exists_closedBall_subgradient_lojasiewiczAt_of_analytic hB hf hθ₀
  refine ⟨U, hU, c, hc, ρ, hρ, fun θ hθ hne ξ hξ ↦ ?_⟩
  have hmem : (InnerProductSpace.toDual ℝ E).symm ξ ∈ ballSubdiff f B θ :=
    (mem_limitingSubdiff_closedBall_indicator_iff_of_analyticAt hθ.2 (hf θ hθ.2)).1 hξ
  have hdist : Metric.infDist (0 : E) (ballSubdiff f B θ) ≤ ‖ξ‖ := by
    have h1 := Metric.infDist_le_dist_of_mem (x := (0 : E)) hmem
    rwa [dist_zero_left, LinearIsometryEquiv.norm_map] at h1
  exact (hbound θ hθ hne).trans hdist

/-- **Two-Sided Subdifferential Łojasiewicz Property for Closed-Ball Constrained Analytic
Objectives**: if `f : E → ℝ` is real-analytic on `Θ = Metric.closedBall (0 : E) B` (`B > 0`),
then `fun x ↦ charIndicator Θ x + (f x : EReal)` satisfies `HasTwoSidedLojasiewiczAt` at every
`θ₀ ∈ Θ` for some exponent `ρ ∈ Set.Ico 0 1`. -/
theorem hasTwoSidedLojasiewiczAt_closedBall_indicator_of_analytic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ θ ∈ Metric.closedBall (0 : E) B, AnalyticAt ℝ f θ)
    {θ₀ : E} (hθ₀ : θ₀ ∈ Metric.closedBall (0 : E) B) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      HasTwoSidedLojasiewiczAt
        (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) θ₀ ρ := by
  let Θ : Set E := Metric.closedBall (0 : E) B
  let φ : E → EReal := fun x ↦ charIndicator Θ x + (f x : EReal)
  obtain ⟨U, hU, c, hc, ρ, hρ, hbound⟩ :=
    exists_closedBall_subdiffLojasiewiczAt_of_analytic hB hf hθ₀
  refine ⟨ρ, hρ, hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.2
    ⟨hρ, by simp [hθ₀, EReal.coe_ne_bot], by simp [hθ₀, EReal.coe_ne_top],
      U, hU, 1, one_pos, c, hc, fun θ hθ _ htop hpos _ ξ hξ ↦ ?_⟩⟩
  have hθ_mem : θ ∈ Θ := by
    by_contra hnot
    have htop' : φ θ = ⊤ := by
      simp [φ, charIndicator_of_notMem hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact htop htop'
  have hval_θ : (φ θ).toReal = f θ := by simp [φ, Θ, hθ_mem]
  have hval_θ₀ : (φ θ₀).toReal = f θ₀ := by simp [φ, Θ, hθ₀]
  rw [hval_θ, hval_θ₀] at hpos ⊢
  exact hbound θ ⟨hθ, hθ_mem⟩ (sub_ne_zero.1 (abs_pos.1 hpos)) ξ hξ

/-- **Global Subdifferential Kurdyka–Łojasiewicz Property for Closed-Ball Constrained Analytic
Objectives**: if `f : E → ℝ` is real-analytic on `Θ = Metric.closedBall (0 : E) B` (`B > 0`),
then `fun x ↦ charIndicator Θ x + (f x : EReal)` satisfies `IsSubdiffKLFun` on `E`. -/
theorem isSubdiffKLFun_closedBall_indicator_of_analytic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ θ ∈ Metric.closedBall (0 : E) B, AnalyticAt ℝ f θ) :
    IsSubdiffKLFun
      (fun x ↦ charIndicator (Metric.closedBall (0 : E) B) x + (f x : EReal)) := by
  intro θ ⟨ξ, hξ⟩
  have hθ : θ ∈ Metric.closedBall (0 : E) B := by
    by_contra hnot
    exact (ne_top_of_mem_limitingSubdiff hξ)
      (by simp [charIndicator_of_notMem hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  obtain ⟨_, _, hloj⟩ := hasTwoSidedLojasiewiczAt_closedBall_indicator_of_analytic hB hf hθ
  exact hloj.hasLocalSubdiffKLAt

end ClosedBallLojasiewicz

/-! ### Boundary Minimizer Witness -/

section Witnesses

/-- `[Nontrivial]` boundary minimizer witness: on `EuclideanSpace ℝ (Fin 2)`, the linear functional
`f θ = -θ 0` minimized over the unit disk `Metric.closedBall 0 1` attains its constrained minimum at
the boundary point `θ₀ = (1, 0)` where `gradient f θ₀ = -θ₀ ≠ 0`,
`0 = gradient f θ₀ + (1 : ℝ) • θ₀ ∈ ballSubdiff f 1 θ₀`, and the constrained subgradient
Łojasiewicz inequality holds. -/
theorem exists_nontrivial_closedBall_lojasiewicz_boundary :
    let E := EuclideanSpace ℝ (Fin 2)
    let B : ℝ := 1
    let θ₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let f : E → ℝ := fun θ ↦ -θ 0
    θ₀ ∈ Metric.closedBall (0 : E) B ∧ ‖θ₀‖ = B ∧
      AnalyticOnNhd ℝ f Set.univ ∧
      (∀ θ ∈ Metric.closedBall (0 : E) B, f θ₀ ≤ f θ) ∧
      gradient f θ₀ = -θ₀ ∧ gradient f θ₀ ≠ 0 ∧
      (0 : E) = gradient f θ₀ + (1 : ℝ) • θ₀ ∧
      (0 : E) ∈ ballSubdiff f B θ₀ ∧
      (∃ U ∈ 𝓝 θ₀, ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
        ∀ θ ∈ U ∩ Metric.closedBall (0 : E) B, f θ ≠ f θ₀ →
          c * |f θ - f θ₀| ^ ρ ≤ Metric.infDist 0 (ballSubdiff f B θ)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let B : ℝ := 1
  let θ₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let fCLM : E →L[ℝ] ℝ := -InnerProductSpace.toDual ℝ E θ₀
  let f : E → ℝ := fun θ ↦ -θ 0
  have hf_eq : f = fun θ ↦ fCLM θ := funext fun θ ↦ by
    change -θ 0 = -(InnerProductSpace.toDual ℝ E θ₀ θ)
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hB : 0 < B := one_pos
  have hinner_θ₀ : ⟪θ₀, θ₀⟫ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [θ₀]
  have hnorm_θ₀ : ‖θ₀‖ = B := by
    have hsq : ‖θ₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner_θ₀]
    have hle1 : ‖θ₀‖ ≤ 1 := by nlinarith [norm_nonneg θ₀]
    have hge1 : 1 ≤ ‖θ₀‖ := by nlinarith [norm_nonneg θ₀]
    exact le_antisymm hle1 hge1
  have hθ₀_mem : θ₀ ∈ Metric.closedBall (0 : E) B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_θ₀.le
  have hf_an : AnalyticOnNhd ℝ f Set.univ := hf_eq ▸ fun θ _ ↦ fCLM.analyticAt θ
  have hmin : ∀ θ ∈ Metric.closedBall (0 : E) B, f θ₀ ≤ f θ := fun θ hθ ↦ by
    have hθ_norm : ‖θ‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hθ
    have habs0 : |θ 0| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
    have hcoord : θ 0 ≤ 1 := (le_abs_self (θ 0)).trans (habs0.trans hθ_norm)
    have hf0 : f θ₀ = -1 := by simp [f, θ₀]
    rw [hf0]
    dsimp only [f]
    linarith
  have hgrad_eq : gradient f θ₀ = -θ₀ := by
    rw [hf_eq, ← (InnerProductSpace.toDual ℝ E).injective.eq_iff, toDual_gradient, fCLM.fderiv,
      map_neg]
  have hgrad_ne : gradient f θ₀ ≠ 0 := by
    rw [hgrad_eq]
    intro h0
    have hnorm0 : ‖-θ₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_neg, hnorm_θ₀] at hnorm0
    linarith
  have h0_eq : (0 : E) = gradient f θ₀ + (1 : ℝ) • θ₀ := by
    rw [hgrad_eq, one_smul, neg_add_cancel]
  have h0_sub : (0 : E) ∈ ballSubdiff f B θ₀ := by
    refine ⟨θ₀,
      (mem_ballNormalCone_iff_of_norm_eq hB hnorm_θ₀).2 ⟨1, zero_le_one, (one_smul ℝ θ₀).symm⟩,
      ?_⟩
    rw [hgrad_eq, neg_add_cancel]
  exact ⟨hθ₀_mem, hnorm_θ₀, hf_an, hmin, hgrad_eq, hgrad_ne, h0_eq, h0_sub,
    exists_closedBall_subgradient_lojasiewiczAt_of_analytic hB (fun θ _ ↦ hf_an θ (Set.mem_univ θ))
      hθ₀_mem⟩

end Witnesses

end VariationalAnalysis
