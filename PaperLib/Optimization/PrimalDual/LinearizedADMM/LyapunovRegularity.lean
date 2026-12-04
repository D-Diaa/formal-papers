/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Optimization.PrimalDual.LinearizedADMM.SubproblemKKT
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pythagorean Lyapunov Descent, Asymptotic Regularity, and Stopping Termination

This module establishes the Lyapunov energy identity, iterate boundedness, $\ell^2$ summability,
asymptotic regularity, and finite-step stopping termination for two-block Gauss-Seidel linearized
alternating direction methods with monotone upper-bounded penalty sequences:

- the adaptive-penalty proximal-metric Lyapunov functional (`PaperLib.Optimization.ladmapLyapunov`)
  and its operator-norm coercivity and penalty-monotonicity bounds;
- the exact Pythagorean one-step identity (`PaperLib.Optimization.ladmapLyapunov_step_sub_eq`) and
  one-step descent inequality (`PaperLib.Optimization.ladmapLyapunov_one_step_descent`), requiring
  only `‖A‖ ^ 2 ≤ ηA` and `‖B‖ ^ 2 ≤ ηB` for monotonicity;
- iterate trajectories (`PaperLib.Optimization.ladmapTrajectory`), norm boundedness, $\ell^2$
  summability of successive primal-dual differences, asymptotic regularity (`‖y_{k+1} - y_k‖ → 0`,
  `‖A x_{k+1} + B y_{k+1} - c‖ → 0`, `‖λ_{k+1} - λ_k‖ → 0`, `‖x_{k+1} - x_k‖ → 0`, and subgradient
  inner-product dissipation `→ 0`), and finite-step satisfaction of relative primal-dual stopping
  criteria (`PaperLib.Optimization.ladmapStoppingHolds`).

## Main definitions

- `PaperLib.Optimization.ladmapLyapunov`: adaptive-penalty proximal-metric Lyapunov functional.
- `PaperLib.Optimization.ladmapSubgradTermX`, `PaperLib.Optimization.ladmapSubgradTermY`:
  subgradient monotonicity pairings for the primal block updates.
- `PaperLib.Optimization.ladmapTrajectory`: primal-dual iterate trajectory driven by a penalty
  sequence.
- `PaperLib.Optimization.ladmapStoppingHolds`: relative primal-dual stopping criterion.

## Main results

- `PaperLib.Optimization.ladmapLyapunov_lower_bound`,
  `PaperLib.Optimization.ladmapLyapunov_nonneg`,
  `PaperLib.Optimization.ladmapLyapunov_antitone_beta`: coercivity, nonnegativity, and penalty
  monotonicity of the Lyapunov functional.
- `PaperLib.Optimization.ladmapSubgradTermX_nonneg`,
  `PaperLib.Optimization.ladmapSubgradTermY_nonneg`,
  `PaperLib.Optimization.ladmapLyapunov_step_sub_eq`,
  `PaperLib.Optimization.ladmapLyapunov_one_step_descent`: exact Pythagorean one-step identity and
  monotone Lyapunov descent.
- `PaperLib.Optimization.ladmapTrajectory_succ_dlam`,
  `PaperLib.Optimization.ladmapAdaptiveRun_fst_eq_trajectory`,
  `PaperLib.Optimization.antitone_ladmapLyapunov_trajectory`,
  `PaperLib.Optimization.ladmapTrajectory_sum_le`: adaptive-run projection and telescoping
  dissipation bound.
- `PaperLib.Optimization.ladmapTrajectory_bounded_y_lam`,
  `PaperLib.Optimization.ladmapTrajectory_bounded_x`,
  `PaperLib.Optimization.ladmapTrajectory_bounded_x_of_id`: iterate norm boundedness in both fully
  linearized and identity-block regimes.
- `PaperLib.Optimization.ladmapTrajectory_tendsto_regularity_base`,
  `PaperLib.Optimization.ladmapTrajectory_tendsto_dx_zero`,
  `PaperLib.Optimization.ladmapTrajectory_tendsto_dx_zero_of_id`,
  `PaperLib.Optimization.eventually_ladmapStoppingHolds`,
  `PaperLib.Optimization.exists_step_ladmapStoppingHolds`: asymptotic regularity and finite-step
  stopping termination.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
- Z. Lin, R. Liu, and H. Li, *Linearized alternating direction method with parallel splitting and
  adaptive penalty for separable convex programs in machine learning*, Machine Learning **99**
  (2015), 287–325, doi:10.1007/s10994-014-5469-5.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace PaperLib.Optimization

/-! ### 1. Adaptive-penalty proximal-metric Lyapunov functional -/

section LyapunovBasic

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Adaptive-penalty proximal-metric Lyapunov functional
`ηA * ‖x - x*‖^2 - ‖A (x - x*)‖^2 + ηB * ‖y - y*‖^2 + β⁻¹^2 * ‖λ - λ*‖^2`. -/
def ladmapLyapunov (A : X₁ →L[ℝ] W) (ηA ηB β : ℝ) (w wStar : X₁ × X₂ × W) : ℝ :=
  ηA * ‖w.1 - wStar.1‖ ^ 2 - ‖A (w.1 - wStar.1)‖ ^ 2 +
    ηB * ‖w.2.1 - wStar.2.1‖ ^ 2 + β⁻¹ ^ 2 * ‖w.2.2 - wStar.2.2‖ ^ 2

/-- Definitional expansion of `PaperLib.Optimization.ladmapLyapunov`. -/
theorem ladmapLyapunov_def (A : X₁ →L[ℝ] W) (ηA ηB β : ℝ) (w wStar : X₁ × X₂ × W) :
    ladmapLyapunov A ηA ηB β w wStar =
      ηA * ‖w.1 - wStar.1‖ ^ 2 - ‖A (w.1 - wStar.1)‖ ^ 2 +
        ηB * ‖w.2.1 - wStar.2.1‖ ^ 2 + β⁻¹ ^ 2 * ‖w.2.2 - wStar.2.2‖ ^ 2 := by rfl

/-- Evaluating `ladmapLyapunov` at `w = wStar` gives `0`. -/
@[simp]
theorem ladmapLyapunov_self (A : X₁ →L[ℝ] W) (ηA ηB β : ℝ) (wStar : X₁ × X₂ × W) :
    ladmapLyapunov A ηA ηB β wStar wStar = 0 := by simp [ladmapLyapunov_def]

/-- Operator-norm coercivity lower bound on `ladmapLyapunov`. -/
theorem ladmapLyapunov_lower_bound (A : X₁ →L[ℝ] W) (ηA ηB β : ℝ) (w wStar : X₁ × X₂ × W) :
    (ηA - ‖A‖ ^ 2) * ‖w.1 - wStar.1‖ ^ 2 + ηB * ‖w.2.1 - wStar.2.1‖ ^ 2 +
        β⁻¹ ^ 2 * ‖w.2.2 - wStar.2.2‖ ^ 2 ≤
      ladmapLyapunov A ηA ηB β w wStar := by
  rw [ladmapLyapunov_def]
  have hle := A.le_opNorm (w.1 - wStar.1)
  have hsq : ‖A (w.1 - wStar.1)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w.1 - wStar.1‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow] at hp
  linarith

/-- Nonnegativity of `ladmapLyapunov` whenever `‖A‖ ^ 2 ≤ ηA` and `0 ≤ ηB`. -/
theorem ladmapLyapunov_nonneg (A : X₁ →L[ℝ] W) {ηA ηB : ℝ} (hηA : ‖A‖ ^ 2 ≤ ηA) (hηB : 0 ≤ ηB)
    (β : ℝ) (w wStar : X₁ × X₂ × W) :
    0 ≤ ladmapLyapunov A ηA ηB β w wStar := by
  have hlow := ladmapLyapunov_lower_bound A ηA ηB β w wStar
  have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖w.1 - wStar.1‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
  have h2 : 0 ≤ ηB * ‖w.2.1 - wStar.2.1‖ ^ 2 := mul_nonneg hηB (sq_nonneg _)
  have h3 : 0 ≤ β⁻¹ ^ 2 * ‖w.2.2 - wStar.2.2‖ ^ 2 := by positivity
  linarith

/-- Increasing a positive penalty `0 < β₁ ≤ β₂` never increases `ladmapLyapunov`. -/
theorem ladmapLyapunov_antitone_beta (A : X₁ →L[ℝ] W) (ηA ηB : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (w wStar : X₁ × X₂ × W) :
    ladmapLyapunov A ηA ηB β₂ w wStar ≤ ladmapLyapunov A ηA ηB β₁ w wStar := by
  rw [ladmapLyapunov_def, ladmapLyapunov_def]
  have hinv : β₂⁻¹ ≤ β₁⁻¹ := inv_anti₀ hβ₁ hβ
  have hsq : β₂⁻¹ ^ 2 ≤ β₁⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hβ₁.le.trans hβ)) hinv 2
  nlinarith [sq_nonneg ‖w.2.2 - wStar.2.2‖]

end LyapunovBasic

/-! ### 2. Exact Pythagorean one-step identity and Lyapunov descent -/

section OneStepDescent

/-- Subgradient monotonicity pairing `p_k` for the `x`-block update relative to `(xStar, lamStar)`.
-/
def ladmapSubgradTermX {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA β : ℝ)
    (x xNext xStar : X₁) (y : X₂) (lam lamStar : W) : ℝ :=
  ⟪xNext - xStar,
    -(β * ηA) • (xNext - x) - A.adjoint (ladmapTildeLam A B c β x y lam - lamStar)⟫_ℝ

/-- Definitional expansion of `PaperLib.Optimization.ladmapSubgradTermX`. -/
theorem ladmapSubgradTermX_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA β : ℝ)
    (x xNext xStar : X₁) (y : X₂) (lam lamStar : W) :
    ladmapSubgradTermX A B c ηA β x xNext xStar y lam lamStar =
      ⟪xNext - xStar,
        -(β * ηA) • (xNext - x) - A.adjoint (ladmapTildeLam A B c β x y lam - lamStar)⟫_ℝ := by
  rfl

/-- Subgradient monotonicity pairing `q_k` for the `y`-block update relative to `(yStar, lamStar)`.
-/
def ladmapSubgradTermY {X₁ X₂ W : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηB β : ℝ)
    (xNext : X₁) (y yNext yStar : X₂) (lam lamStar : W) : ℝ :=
  ⟪yNext - yStar,
    -(β * ηB) • (yNext - y) - B.adjoint (ladmapHatLam A B c β xNext y lam - lamStar)⟫_ℝ

/-- Definitional expansion of `PaperLib.Optimization.ladmapSubgradTermY`. -/
theorem ladmapSubgradTermY_def {X₁ X₂ W : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηB β : ℝ)
    (xNext : X₁) (y yNext yStar : X₂) (lam lamStar : W) :
    ladmapSubgradTermY A B c ηB β xNext y yNext yStar lam lamStar =
      ⟪yNext - yStar,
        -(β * ηB) • (yNext - y) - B.adjoint (ladmapHatLam A B c β xNext y lam - lamStar)⟫_ℝ := by
  rfl

private lemma inner_subgrad_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {z₁ z₂ u₁ u₂ : H} (h₁ : u₁ ∈ TauCeti.subdifferential (innerₗ H) φ z₁)
    (h₂ : u₂ ∈ TauCeti.subdifferential (innerₗ H) φ z₂) :
    0 ≤ ⟪z₁ - z₂, u₁ - u₂⟫_ℝ := by
  have hz₁_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₁
  have hz₂_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₂
  have ineq₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) h₁ hz₂_top
  have ineq₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) h₂ hz₁_top
  rw [innerₗ_apply_apply] at ineq₁ ineq₂
  have hsum : ⟪z₁ - z₂, u₁ - u₂⟫_ℝ = -⟪z₂ - z₁, u₁⟫_ℝ - ⟪z₁ - z₂, u₂⟫_ℝ := by
    rw [inner_sub_right, show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_left]
    ring
  linarith

/-- Nonnegativity of `ladmapSubgradTermX` along `xNext = ladmapStepX ...` when
`-A† lamStar ∈ ∂f(xStar)`. -/
theorem ladmapSubgradTermX_nonneg {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {f : X₁ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA β : ℝ} (hηA : 0 < ηA) (hβ : 0 < β) (x xStar : X₁) (y : X₂) (lam lamStar : W)
    (hxStar : -(A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ X₁) f xStar) :
    0 ≤ ladmapSubgradTermX A B c ηA β x (ladmapStepX f A B c ηA β x y lam) xStar y lam lamStar := by
  have hsub := ladmapStepX_subgrad_mem hf hf_conv hf_lsc A B c hηA hβ x y lam
  have hmono := inner_subgrad_mono hsub hxStar
  rw [ladmapSubgradTermX_def]
  have hvec : -(β * ηA) • (ladmapStepX f A B c ηA β x y lam - x) -
      A.adjoint (ladmapTildeLam A B c β x y lam - lamStar) =
      (-(β * ηA) • (ladmapStepX f A B c ηA β x y lam - x) -
        A.adjoint (ladmapTildeLam A B c β x y lam)) - -(A.adjoint lamStar) := by
    rw [map_sub]; abel
  rwa [hvec]

/-- Nonnegativity of `ladmapSubgradTermY` along `yNext = ladmapStepY ...` when
`-B† lamStar ∈ ∂g(yStar)`. -/
theorem ladmapSubgradTermY_nonneg {X₁ X₂ W : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {g : X₂ → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηB β : ℝ} (hηB : 0 < ηB) (hβ : 0 < β) (xNext : X₁) (y yStar : X₂) (lam lamStar : W)
    (hyStar : -(B.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ X₂) g yStar) :
    0 ≤ ladmapSubgradTermY A B c ηB β xNext y (ladmapStepY g A B c ηB β xNext y lam) yStar
      lam lamStar := by
  have hsub := ladmapStepY_subgrad_mem hg hg_conv hg_lsc A B c hηB hβ xNext y lam
  have hmono := inner_subgrad_mono hsub hyStar
  rw [ladmapSubgradTermY_def]
  have hvec : -(β * ηB) • (ladmapStepY g A B c ηB β xNext y lam - y) -
      B.adjoint (ladmapHatLam A B c β xNext y lam - lamStar) =
      (-(β * ηB) • (ladmapStepY g A B c ηB β xNext y lam - y) -
        B.adjoint (ladmapHatLam A B c β xNext y lam)) - -(B.adjoint lamStar) := by
    rw [map_sub]; abel
  rwa [hvec]

/-- **Exact Pythagorean one-step Lyapunov identity**: for any feasible reference triple `wStar`
(`A wStar.1 + B wStar.2.1 = c`), any `(xNext, yNext)`,
`lamNext = ladmapStepLam A B c β xNext yNext lam`,
and `β ≠ 0`, `ladmapLyapunov` decomposes into the exact sum of subgradient pairings and proximal
metric squares. -/
theorem ladmapLyapunov_step_sub_eq {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (x xNext : X₁) (y yNext : X₂) (lam : W) {wStar : X₁ × X₂ × W}
    (hfeas : A wStar.1 + B wStar.2.1 = c) :
    let lamNext := ladmapStepLam A B c β xNext yNext lam
    ladmapLyapunov A ηA ηB β (x, y, lam) wStar -
        ladmapLyapunov A ηA ηB β (xNext, yNext, lamNext) wStar =
      (2 / β) * (ladmapSubgradTermX A B c ηA β x xNext wStar.1 y lam wStar.2.2 +
          ladmapSubgradTermY A B c ηB β xNext y yNext wStar.2.1 lam wStar.2.2) +
        (ηA * ‖xNext - x‖ ^ 2 - ‖A (xNext - x)‖ ^ 2) +
        (ηB * ‖yNext - y‖ ^ 2 - ‖B (yNext - y)‖ ^ 2) +
        ‖β⁻¹ • (lamNext - lam) - B (yNext - y)‖ ^ 2 := by
  intro lamNext
  set ex := xNext - wStar.1
  set dx := xNext - x
  set ey := yNext - wStar.2.1
  set dy := yNext - y
  set elam := lamNext - wStar.2.2
  set dlam := lamNext - lam
  have hsq_x : ‖x - wStar.1‖ ^ 2 = ‖ex‖ ^ 2 - 2 * ⟪ex, dx⟫_ℝ + ‖dx‖ ^ 2 := by
    rw [show x - wStar.1 = ex - dx by dsimp only [ex, dx]; abel, norm_sub_sq_real]
  have hsq_Ax : ‖A (x - wStar.1)‖ ^ 2 = ‖A ex‖ ^ 2 - 2 * ⟪A ex, A dx⟫_ℝ + ‖A dx‖ ^ 2 := by
    rw [show A (x - wStar.1) = A ex - A dx by
      rw [← map_sub]; congr 1; dsimp only [ex, dx]; abel, norm_sub_sq_real]
  have hsq_y : ‖y - wStar.2.1‖ ^ 2 = ‖ey‖ ^ 2 - 2 * ⟪ey, dy⟫_ℝ + ‖dy‖ ^ 2 := by
    rw [show y - wStar.2.1 = ey - dy by dsimp only [ey, dy]; abel, norm_sub_sq_real]
  have hsq_lam : ‖lam - wStar.2.2‖ ^ 2 = ‖elam‖ ^ 2 - 2 * ⟪elam, dlam⟫_ℝ + ‖dlam‖ ^ 2 := by
    rw [show lam - wStar.2.2 = elam - dlam by dsimp only [elam, dlam]; abel, norm_sub_sq_real]
  have hsq_res :
      ‖β⁻¹ • dlam - B dy‖ ^ 2 =
        β⁻¹ ^ 2 * ‖dlam‖ ^ 2 - 2 * β⁻¹ * ⟪dlam, B dy⟫_ℝ + ‖B dy‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdlam_eq : A ex + B ey = β⁻¹ • dlam := by
    have hsub : dlam = β • (A ex + B ey) := by
      dsimp only [dlam, lamNext, ex, ey]
      rw [ladmapStepLam_sub_self, map_sub, map_sub, ← hfeas]
      congr 1; abel
    rw [hsub, inv_smul_smul₀ hβ]
  have hpair_elam : ⟪A ex, elam⟫_ℝ = β⁻¹ * ⟪elam, dlam⟫_ℝ - ⟪B ey, elam⟫_ℝ := by
    have h := congrArg (fun u ↦ ⟪u, elam⟫_ℝ) hdlam_eq
    rw [inner_add_left, real_inner_smul_left, real_inner_comm elam dlam] at h
    linarith
  have hpair_Bdy : ⟪A ex, B dy⟫_ℝ = β⁻¹ * ⟪dlam, B dy⟫_ℝ - ⟪B ey, B dy⟫_ℝ := by
    have h := congrArg (fun u ↦ ⟪u, B dy⟫_ℝ) hdlam_eq
    rw [inner_add_left, real_inner_smul_left] at h
    linarith
  have hp_eq : ladmapSubgradTermX A B c ηA β x xNext wStar.1 y lam wStar.2.2 =
      -(β * ηA) * ⟪ex, dx⟫_ℝ - ⟪A ex, elam⟫_ℝ + β * ⟪A ex, A dx⟫_ℝ + β * ⟪A ex, B dy⟫_ℝ := by
    rw [ladmapSubgradTermX_def]
    have h1 : xNext - wStar.1 = ex := rfl
    have h2 : xNext - x = dx := rfl
    have h3 : ladmapTildeLam A B c β x y lam - wStar.2.2 = elam - β • A dx - β • B dy := by
      rw [ladmapTildeLam_eq_stepLam_sub A B c β x xNext y yNext lam]
      dsimp only [elam, lamNext, dx, dy]
      abel
    rw [h1, h2, h3]
    simp only [inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hq_eq : ladmapSubgradTermY A B c ηB β xNext y yNext wStar.2.1 lam wStar.2.2 =
      -(β * ηB) * ⟪ey, dy⟫_ℝ - ⟪B ey, elam⟫_ℝ + β * ⟪B ey, B dy⟫_ℝ := by
    rw [ladmapSubgradTermY_def]
    have h1 : yNext - wStar.2.1 = ey := rfl
    have h2 : yNext - y = dy := rfl
    have h3 : ladmapHatLam A B c β xNext y lam - wStar.2.2 = elam - β • B dy := by
      rw [ladmapHatLam_eq_stepLam_sub A B c β xNext y yNext lam]
      dsimp only [elam, lamNext, dy]
      abel
    rw [h1, h2, h3]
    simp only [inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  rw [ladmapLyapunov_def, ladmapLyapunov_def]
  dsimp only
  rw [hsq_x, hsq_Ax, hsq_y, hsq_lam, hsq_res, hp_eq, hq_eq]
  change ηA * (‖ex‖ ^ 2 - 2 * ⟪ex, dx⟫_ℝ + ‖dx‖ ^ 2) -
      (‖A ex‖ ^ 2 - 2 * ⟪A ex, A dx⟫_ℝ + ‖A dx‖ ^ 2) +
      ηB * (‖ey‖ ^ 2 - 2 * ⟪ey, dy⟫_ℝ + ‖dy‖ ^ 2) +
      β⁻¹ ^ 2 * (‖elam‖ ^ 2 - 2 * ⟪elam, dlam⟫_ℝ + ‖dlam‖ ^ 2) -
      (ηA * ‖ex‖ ^ 2 - ‖A ex‖ ^ 2 + ηB * ‖ey‖ ^ 2 + β⁻¹ ^ 2 * ‖elam‖ ^ 2) =
    2 / β * (-(β * ηA) * ⟪ex, dx⟫_ℝ - ⟪A ex, elam⟫_ℝ + β * ⟪A ex, A dx⟫_ℝ +
        β * ⟪A ex, B dy⟫_ℝ + (-(β * ηB) * ⟪ey, dy⟫_ℝ - ⟪B ey, elam⟫_ℝ + β * ⟪B ey, B dy⟫_ℝ)) +
      (ηA * ‖dx‖ ^ 2 - ‖A dx‖ ^ 2) + (ηB * ‖dy‖ ^ 2 - ‖B dy‖ ^ 2) +
      (β⁻¹ ^ 2 * ‖dlam‖ ^ 2 - 2 * β⁻¹ * ⟪dlam, B dy⟫_ℝ + ‖B dy‖ ^ 2)
  rw [hpair_elam, hpair_Bdy]
  field_simp [hβ]
  ring

/-- **Monotone one-step Lyapunov descent inequality** across a penalty update `0 < β ≤ β'`. -/
theorem ladmapLyapunov_one_step_descent {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB β β' : ℝ} (hηA : 0 < ηA) (hηB : 0 < ηB) (hβ : 0 < β) (hβ' : β ≤ β')
    (w : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    let wNext := ladmapStep f g A B c ηA ηB β w
    let p := ladmapSubgradTermX A B c ηA β w.1 wNext.1 wStar.1 w.2.1 w.2.2 wStar.2.2
    let q := ladmapSubgradTermY A B c ηB β wNext.1 w.2.1 wNext.2.1 wStar.2.1 w.2.2 wStar.2.2
    0 ≤ p ∧ 0 ≤ q ∧ (2 / β) * (p + q) + (ηA - ‖A‖ ^ 2) * ‖wNext.1 - w.1‖ ^ 2 +
          (ηB - ‖B‖ ^ 2) * ‖wNext.2.1 - w.2.1‖ ^ 2 +
          ‖β⁻¹ • (wNext.2.2 - w.2.2) - B (wNext.2.1 - w.2.1)‖ ^ 2 ≤
        ladmapLyapunov A ηA ηB β w wStar - ladmapLyapunov A ηA ηB β' wNext wStar := by
  intro wNext p q
  obtain ⟨hfeas, hxStar, hyStar⟩ := (isTwoBlockKKT_def f g A B c wStar).mp hwStar
  have hp : 0 ≤ p := by
    dsimp only [p, wNext]
    rw [ladmapStep_fst]
    exact ladmapSubgradTermX_nonneg hf hf_conv hf_lsc A B c hηA hβ w.1 wStar.1 w.2.1 w.2.2
      wStar.2.2 hxStar
  have hq : 0 ≤ q := by
    dsimp only [q, wNext]
    rw [ladmapStep_fst, ladmapStep_snd_fst]
    exact ladmapSubgradTermY_nonneg hg hg_conv hg_lsc A B c hηB hβ _ w.2.1 wStar.2.1 w.2.2
      wStar.2.2 hyStar
  refine ⟨hp, hq, ?_⟩
  have hid := ladmapLyapunov_step_sub_eq A B c ηA ηB hβ.ne' w.1 wNext.1 w.2.1 wNext.2.1 w.2.2 hfeas
  have hwNext_eq : (wNext.1, wNext.2.1, ladmapStepLam A B c β wNext.1 wNext.2.1 w.2.2) = wNext := by
    dsimp only [wNext]
    rw [ladmapStep_def]
  have hlam_eq : ladmapStepLam A B c β wNext.1 wNext.2.1 w.2.2 = wNext.2.2 := by
    dsimp only [wNext]
    rw [ladmapStep_snd_snd, ladmapStep_fst, ladmapStep_snd_fst]
  have hw_eq : (w.1, w.2.1, w.2.2) = w := Prod.ext rfl (Prod.ext rfl rfl)
  dsimp only at hid
  rw [hw_eq, hwNext_eq, hlam_eq] at hid
  have hanti := ladmapLyapunov_antitone_beta A ηA ηB hβ hβ' wNext wStar
  have hAx : ‖A (wNext.1 - w.1)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖wNext.1 - w.1‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (wNext.1 - w.1)) 2
    rwa [mul_pow] at h
  have hBy : ‖B (wNext.2.1 - w.2.1)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖wNext.2.1 - w.2.1‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (wNext.2.1 - w.2.1)) 2
    rwa [mul_pow] at h
  dsimp only [p, q]
  linarith

end OneStepDescent

/-! ### 3. Trajectories, iterate boundedness, asymptotic regularity, and stopping termination -/

section TrajectoryRegularity

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Primal-dual trajectory `w_k = (x_k, y_k, λ_k)` driven by an arbitrary penalty sequence `β`. -/
def ladmapTrajectory (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ)
    (β : ℕ → ℝ) (w₀ : X₁ × X₂ × W) : ℕ → X₁ × X₂ × W
  | 0 => w₀
  | k + 1 => ladmapStep f g A B c ηA ηB (β k) (ladmapTrajectory f g A B c ηA ηB β w₀ k)

/-- Definitional recursion for `PaperLib.Optimization.ladmapTrajectory`. -/
theorem ladmapTrajectory_def (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ) (β : ℕ → ℝ) (w₀ : X₁ × X₂ × W) :
    ladmapTrajectory f g A B c ηA ηB β w₀ 0 = w₀ ∧
      ∀ k, ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1) =
        ladmapStep f g A B c ηA ηB (β k) (ladmapTrajectory f g A B c ηA ηB β w₀ k) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- Initial iterate of `PaperLib.Optimization.ladmapTrajectory`. -/
@[simp]
theorem ladmapTrajectory_zero (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ) (β : ℕ → ℝ) (w₀ : X₁ × X₂ × W) :
    ladmapTrajectory f g A B c ηA ηB β w₀ 0 = w₀ := by rfl

/-- Successor step of `PaperLib.Optimization.ladmapTrajectory`. -/
@[simp]
theorem ladmapTrajectory_succ (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ) (β : ℕ → ℝ) (w₀ : X₁ × X₂ × W) (k : ℕ) :
    ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1) =
      ladmapStep f g A B c ηA ηB (β k) (ladmapTrajectory f g A B c ηA ηB β w₀ k) := by rfl

/-- Dual difference formula along `ladmapTrajectory`:
`λ_{k+1} - λ_k = β_k • (A x_{k+1} + B y_{k+1} - c)`. -/
theorem ladmapTrajectory_succ_dlam (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ) (β : ℕ → ℝ) (w₀ : X₁ × X₂ × W) (k : ℕ) :
    let w := ladmapTrajectory f g A B c ηA ηB β w₀
    (w (k + 1)).2.2 - (w k).2.2 = β k • (A (w (k + 1)).1 + B (w (k + 1)).2.1 - c) := by
  intro w
  dsimp only [w]
  rw [ladmapTrajectory_succ, ladmapStep_snd_snd, ladmapStep_fst, ladmapStep_snd_fst,
    ladmapStepLam_sub_self]

/-- The primal-dual projection of `ladmapAdaptiveRun` coincides with `ladmapTrajectory` driven by
its generated penalty sequence `(fun k ↦ (ladmapAdaptiveRun ... k).2)`. -/
theorem ladmapAdaptiveRun_fst_eq_trajectory (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB βMax ρ₀ ε₂ β₀ : ℝ)
    (w₀ : X₁ × X₂ × W) (k : ℕ) :
    let run := ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀
    (run k).1 = ladmapTrajectory f g A B c ηA ηB (fun n ↦ (run n).2) w₀ k := by
  intro run
  induction k with
  | zero =>
      dsimp only [run]
      rw [(ladmapAdaptiveRun_def f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀).1, ladmapTrajectory_zero]
  | succ k ih =>
      have hrec := (ladmapAdaptiveRun_def f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀).2 k
      dsimp only [run] at hrec ih ⊢
      rw [hrec, ladmapTrajectory_succ, ← ih]

/-- **Lyapunov monotonicity along any monotone positive penalty schedule** under
`‖A‖ ^ 2 ≤ ηA` and `‖B‖ ^ 2 ≤ ηB`. -/
theorem antitone_ladmapLyapunov_trajectory
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA_pos : 0 < ηA) (hηB_pos : 0 < ηB) (hηA : ‖A‖ ^ 2 ≤ ηA) (hηB : ‖B‖ ^ 2 ≤ ηB)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    Antitone (fun k ↦
      ladmapLyapunov A ηA ηB (β k) (ladmapTrajectory f g A B c ηA ηB β w₀ k) wStar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set wk := ladmapTrajectory f g A B c ηA ηB β w₀ k
  obtain ⟨hp, hq, hdesc⟩ := ladmapLyapunov_one_step_descent hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos (hβ_pos k) (hβ_mono k) wk hwStar
  rw [ladmapTrajectory_succ]
  have h1 : 0 ≤ (2 / β k) * (ladmapSubgradTermX A B c ηA (β k) wk.1
      (ladmapStep f g A B c ηA ηB (β k) wk).1 wStar.1 wk.2.1 wk.2.2 wStar.2.2 +
      ladmapSubgradTermY A B c ηB (β k) (ladmapStep f g A B c ηA ηB (β k) wk).1
        wk.2.1 (ladmapStep f g A B c ηA ηB (β k) wk).2.1 wStar.2.1 wk.2.2 wStar.2.2) :=
    mul_nonneg (div_nonneg zero_le_two (hβ_pos k).le) (add_nonneg hp hq)
  have h2 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(ladmapStep f g A B c ηA ηB (β k) wk).1 - wk.1‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
  have h3 : 0 ≤ (ηB - ‖B‖ ^ 2) * ‖(ladmapStep f g A B c ηA ηB (β k) wk).2.1 - wk.2.1‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hηB) (sq_nonneg _)
  have h4 : 0 ≤ ‖(β k)⁻¹ • ((ladmapStep f g A B c ηA ηB (β k) wk).2.2 - wk.2.2) -
      B ((ladmapStep f g A B c ηA ηB (β k) wk).2.1 - wk.2.1)‖ ^ 2 := sq_nonneg _
  linarith

/-- **Finite-horizon telescoping dissipation bound** along `ladmapTrajectory`. -/
theorem ladmapTrajectory_sum_le
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA_pos : 0 < ηA) (hηB_pos : 0 < ηB) (hηA : ‖A‖ ^ 2 ≤ ηA)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) (N : ℕ) :
    let w := ladmapTrajectory f g A B c ηA ηB β w₀
    ∑ k ∈ Finset.range N,
      ((2 / βMax) * (ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
            (w k).2.1 (w k).2.2 wStar.2.2 +
          ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1 (w (k + 1)).2.1 wStar.2.1
            (w k).2.2 wStar.2.2) + (ηA - ‖A‖ ^ 2) * ‖(w (k + 1)).1 - (w k).1‖ ^ 2 +
        (ηB - ‖B‖ ^ 2) * ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2 +
        ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2) ≤
      ladmapLyapunov A ηA ηB (β 0) w₀ wStar := by
  intro w
  have hstep (k : ℕ) :
      (2 / βMax) * (ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
            (w k).2.1 (w k).2.2 wStar.2.2 +
          ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1 (w (k + 1)).2.1 wStar.2.1
            (w k).2.2 wStar.2.2) + (ηA - ‖A‖ ^ 2) * ‖(w (k + 1)).1 - (w k).1‖ ^ 2 +
        (ηB - ‖B‖ ^ 2) * ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2 +
        ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2 ≤
      ladmapLyapunov A ηA ηB (β k) (w k) wStar -
        ladmapLyapunov A ηA ηB (β (k + 1)) (w (k + 1)) wStar := by
    obtain ⟨hp, hq, hdesc⟩ := ladmapLyapunov_one_step_descent hf hf_conv hf_lsc hg hg_conv hg_lsc
      A B c hηA_pos hηB_pos (hβ_pos k) (hβ_mono k) (w k) hwStar
    have hw_succ : w (k + 1) = ladmapStep f g A B c ηA ηB (β k) (w k) := rfl
    rw [hw_succ]
    have hdiv : 2 / βMax ≤ 2 / β k :=
      div_le_div_of_nonneg_left zero_le_two (hβ_pos k) (hβ_max k)
    have hmul := mul_le_mul_of_nonneg_right hdiv (add_nonneg hp hq)
    linarith
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      (ladmapLyapunov A ηA ηB (β k) (w k) wStar -
        ladmapLyapunov A ηA ηB (β (k + 1)) (w (k + 1)) wStar) =
      ladmapLyapunov A ηA ηB (β 0) w₀ wStar -
        ladmapLyapunov A ηA ηB (β M) (w M) wStar := by
    intro M
    induction M with
    | zero => simp [w]
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k).trans_eq (htel N)
  have hnn := ladmapLyapunov_nonneg A hηA hηB_pos.le (β N) (w N) wStar
  linarith

/-- **Norm boundedness of `(y_k, λ_k)`** under `‖A‖ ^ 2 ≤ ηA`, `‖B‖ ^ 2 ≤ ηB`, and `0 < ηB`. -/
theorem ladmapTrajectory_bounded_y_lam
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA_pos : 0 < ηA) (hηB_pos : 0 < ηB) (hηA : ‖A‖ ^ 2 ≤ ηA) (hηB : ‖B‖ ^ 2 ≤ ηB)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    let w := ladmapTrajectory f g A B c ηA ηB β w₀
    ∃ My Mlam : ℝ, ∀ k, ‖(w k).2.1‖ ≤ My ∧ ‖(w k).2.2‖ ≤ Mlam := by
  intro w
  set V₀ := ladmapLyapunov A ηA ηB (β 0) w₀ wStar
  have hanti := antitone_ladmapLyapunov_trajectory hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hηA hηB hβ_pos hβ_mono w₀ hwStar
  have hβMax_pos : 0 < βMax := (hβ_pos 0).trans_le (hβ_max 0)
  refine ⟨‖wStar.2.1‖ + Real.sqrt (V₀ / ηB), ‖wStar.2.2‖ + βMax * Real.sqrt V₀, fun k ↦ ?_⟩
  have hVk : ladmapLyapunov A ηA ηB (β k) (w k) wStar ≤ V₀ := by
    simpa only [w, V₀, ladmapTrajectory_zero] using hanti (Nat.zero_le k)
  have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wStar
  have h1 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w k).1 - wStar.1‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
  have hy_sq : ‖(w k).2.1 - wStar.2.1‖ ^ 2 ≤ V₀ / ηB := by
    rw [le_div_iff₀ hηB_pos]
    have h3 : 0 ≤ (β k)⁻¹ ^ 2 * ‖(w k).2.2 - wStar.2.2‖ ^ 2 := by positivity
    linarith
  have hV₀_nn : 0 ≤ V₀ :=
    (ladmapLyapunov_nonneg A hηA hηB_pos.le (β k) (w k) wStar).trans hVk
  have hlam_sq : ‖(w k).2.2 - wStar.2.2‖ ^ 2 ≤ (βMax * Real.sqrt V₀) ^ 2 := by
    have hinv : βMax⁻¹ ≤ (β k)⁻¹ := inv_anti₀ (hβ_pos k) (hβ_max k)
    have hinv_sq : βMax⁻¹ ^ 2 ≤ (β k)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hβMax_pos.le) hinv 2
    have h2 : 0 ≤ ηB * ‖(w k).2.1 - wStar.2.1‖ ^ 2 := mul_nonneg hηB_pos.le (sq_nonneg _)
    have hmul : βMax⁻¹ ^ 2 * ‖(w k).2.2 - wStar.2.2‖ ^ 2 ≤ V₀ := by
      have := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg ‖(w k).2.2 - wStar.2.2‖)
      linarith
    rw [mul_pow, Real.sq_sqrt hV₀_nn]
    have hne : βMax ≠ 0 := hβMax_pos.ne'
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg βMax)
    have hsimp : βMax ^ 2 * (βMax⁻¹ ^ 2 * ‖(w k).2.2 - wStar.2.2‖ ^ 2) =
        ‖(w k).2.2 - wStar.2.2‖ ^ 2 := by field_simp [hne]
    linarith
  refine ⟨?_, ?_⟩
  · have hd : ‖(w k).2.1 - wStar.2.1‖ ≤ Real.sqrt (V₀ / ηB) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hy_sq
    linarith [norm_sub_norm_le (w k).2.1 wStar.2.1]
  · have hd : ‖(w k).2.2 - wStar.2.2‖ ≤ βMax * Real.sqrt V₀ :=
      le_of_sq_le_sq hlam_sq (mul_nonneg hβMax_pos.le (Real.sqrt_nonneg _))
    linarith [norm_sub_norm_le (w k).2.2 wStar.2.2]

/-- **Norm boundedness of `x_k`** in the fully linearized regime `‖A‖ ^ 2 < ηA`. -/
theorem ladmapTrajectory_bounded_x
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : ‖A‖ ^ 2 < ηA) (hηB_pos : 0 < ηB) (hηB : ‖B‖ ^ 2 ≤ ηB)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    ∃ Mx : ℝ, ∀ k, ‖(ladmapTrajectory f g A B c ηA ηB β w₀ k).1‖ ≤ Mx := by
  set w := ladmapTrajectory f g A B c ηA ηB β w₀
  set V₀ := ladmapLyapunov A ηA ηB (β 0) w₀ wStar
  have hηA_pos : 0 < ηA := (sq_nonneg ‖A‖).trans_lt hηA
  have hgap : 0 < ηA - ‖A‖ ^ 2 := sub_pos.mpr hηA
  have hanti := antitone_ladmapLyapunov_trajectory hf hf_conv hf_lsc hg hg_conv hg_lsc
    A B c hηA_pos hηB_pos hηA.le hηB hβ_pos hβ_mono w₀ hwStar
  refine ⟨‖wStar.1‖ + Real.sqrt (V₀ / (ηA - ‖A‖ ^ 2)), fun k ↦ ?_⟩
  have hVk : ladmapLyapunov A ηA ηB (β k) (w k) wStar ≤ V₀ := by
    simpa only [w, V₀, ladmapTrajectory_zero] using hanti (Nat.zero_le k)
  have hlow := ladmapLyapunov_lower_bound A ηA ηB (β k) (w k) wStar
  have h2 : 0 ≤ ηB * ‖(w k).2.1 - wStar.2.1‖ ^ 2 := mul_nonneg hηB_pos.le (sq_nonneg _)
  have h3 : 0 ≤ (β k)⁻¹ ^ 2 * ‖(w k).2.2 - wStar.2.2‖ ^ 2 := by positivity
  have hx_sq : ‖(w k).1 - wStar.1‖ ^ 2 ≤ V₀ / (ηA - ‖A‖ ^ 2) := by
    rw [le_div_iff₀ hgap]; linarith
  have hd : ‖(w k).1 - wStar.1‖ ≤ Real.sqrt (V₀ / (ηA - ‖A‖ ^ 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hx_sq
  linarith [norm_sub_norm_le (w k).1 wStar.1]

/-- **Norm boundedness of `x_k`** in the identity-block regime `A = id_W` and `1 ≤ ηA`. -/
theorem ladmapTrajectory_bounded_x_of_id
    {f : W → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : W × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : 1 ≤ ηA) (hηB_pos : 0 < ηB) (hηB : ‖B‖ ^ 2 ≤ ηB)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : W × X₂ × W) {wStar : W × X₂ × W}
    (hwStar : IsTwoBlockKKT f g (ContinuousLinearMap.id ℝ W) B c wStar) :
    ∃ Mx : ℝ, ∀ k,
      ‖(ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀ k).1‖ ≤ Mx := by
  have hηA_norm : ‖ContinuousLinearMap.id ℝ W‖ ^ 2 ≤ ηA := by
    have hid_le : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hid_le 2
    linarith
  have hηA_pos : 0 < ηA := zero_lt_one.trans_le hηA
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_lo k)
  obtain ⟨My, Mlam, hMyMlam⟩ := ladmapTrajectory_bounded_y_lam hf hf_conv hf_lsc hg hg_conv hg_lsc
    (ContinuousLinearMap.id ℝ W) B c hηA_pos hηB_pos hηA_norm hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  set w := ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀
  refine ⟨max ‖w₀.1‖ (‖c‖ + ‖B‖ * My + β₀⁻¹ * (2 * Mlam)), fun k ↦ ?_⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ n =>
      refine le_trans ?_ (le_max_right _ _)
      have hlam_diff := ladmapTrajectory_succ_dlam f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀ n
      dsimp only [ContinuousLinearMap.id_apply] at hlam_diff
      have hx_eq : (w (n + 1)).1 =
          c - B (w (n + 1)).2.1 + (β n)⁻¹ • ((w (n + 1)).2.2 - (w n).2.2) := by
        dsimp only [w]
        rw [hlam_diff, inv_smul_smul₀ (hβ_pos n).ne']
        abel
      rw [hx_eq]
      have htri₁ := norm_add_le (c - B (w (n + 1)).2.1) ((β n)⁻¹ • ((w (n + 1)).2.2 - (w n).2.2))
      have htri₂ := norm_sub_le c (B (w (n + 1)).2.1)
      have hB_le : ‖B (w (n + 1)).2.1‖ ≤ ‖B‖ * My :=
        (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMyMlam (n + 1)).1 (norm_nonneg B))
      have hlam_le : ‖(β n)⁻¹ • ((w (n + 1)).2.2 - (w n).2.2)‖ ≤ β₀⁻¹ * (2 * Mlam) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hβ_pos n).le)]
        have hinv : (β n)⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ₀ (hβ_lo n)
        have hsub_le : ‖(w (n + 1)).2.2 - (w n).2.2‖ ≤ 2 * Mlam := by
          linarith [norm_sub_le (w (n + 1)).2.2 (w n).2.2, (hMyMlam (n + 1)).2, (hMyMlam n).2]
        exact mul_le_mul hinv hsub_le (norm_nonneg _) (inv_nonneg.mpr hβ₀.le)
      linarith

/-- **Base asymptotic regularity** under `‖A‖ ^ 2 ≤ ηA` and `‖B‖ ^ 2 < ηB`: `y_{k+1} - y_k → 0`,
`A x_{k+1} + B y_{k+1} - c → 0`, `λ_{k+1} - λ_k → 0`, and subgradient pairings `p_k → 0`,
`q_k → 0`. -/
theorem ladmapTrajectory_tendsto_regularity_base
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA_pos : 0 < ηA) (hηA : ‖A‖ ^ 2 ≤ ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    let w := ladmapTrajectory f g A B c ηA ηB β w₀
    Tendsto (fun k ↦ ‖(w (k + 1)).2.1 - (w k).2.1‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖A (w (k + 1)).1 + B (w (k + 1)).2.1 - c‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(w (k + 1)).2.2 - (w k).2.2‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
        (w k).2.1 (w k).2.2 wStar.2.2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1 (w (k + 1)).2.1
        wStar.2.1 (w k).2.2 wStar.2.2) atTop (𝓝 0) := by
  intro w
  have hηB_pos : 0 < ηB := (sq_nonneg ‖B‖).trans_lt hηB
  have hgapB : 0 < ηB - ‖B‖ ^ 2 := sub_pos.mpr hηB
  have hβMax_pos : 0 < βMax := (hβ_pos 0).trans_le (hβ_max 0)
  set V₀ := ladmapLyapunov A ηA ηB (β 0) w₀ wStar
  obtain ⟨_, hxStar, hyStar⟩ := (isTwoBlockKKT_def f g A B c wStar).mp hwStar
  have hp_nn (k : ℕ) : 0 ≤ ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
      (w k).2.1 (w k).2.2 wStar.2.2 := by
    change 0 ≤ ladmapSubgradTermX A B c ηA (β k) (w k).1
      (ladmapStep f g A B c ηA ηB (β k) (w k)).1 wStar.1 (w k).2.1 (w k).2.2 wStar.2.2
    rw [ladmapStep_fst]
    exact ladmapSubgradTermX_nonneg hf hf_conv hf_lsc A B c hηA_pos (hβ_pos k) _ _ _ _ _ hxStar
  have hq_nn (k : ℕ) : 0 ≤ ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1
      (w (k + 1)).2.1 wStar.2.1 (w k).2.2 wStar.2.2 := by
    change 0 ≤ ladmapSubgradTermY A B c ηB (β k) (ladmapStep f g A B c ηA ηB (β k) (w k)).1
      (w k).2.1 (ladmapStep f g A B c ηA ηB (β k) (w k)).2.1 wStar.2.1 (w k).2.2 wStar.2.2
    rw [ladmapStep_fst, ladmapStep_snd_fst]
    exact ladmapSubgradTermY_nonneg hg hg_conv hg_lsc A B c hηB_pos (hβ_pos k) _ _ _ _ _ hyStar
  have hsum_N := ladmapTrajectory_sum_le hf hf_conv hf_lsc hg hg_conv hg_lsc A B c
    hηA_pos hηB_pos hηA hβ_pos hβ_mono hβ_max w₀ hwStar
  have hdy_sum : Summable (fun k ↦ ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2) := by
    refine summable_of_sum_range_le (c := V₀ / (ηB - ‖B‖ ^ 2)) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    rw [le_div_iff₀ hgapB, mul_comm, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hsum_N N)
    have h1 : 0 ≤ (2 / βMax) * (ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
        (w k).2.1 (w k).2.2 wStar.2.2 + ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1
        (w k).2.1 (w (k + 1)).2.1 wStar.2.1 (w k).2.2 wStar.2.2) :=
      mul_nonneg (div_nonneg zero_le_two hβMax_pos.le) (add_nonneg (hp_nn k) (hq_nn k))
    have h2 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w (k + 1)).1 - (w k).1‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
    have h4 : 0 ≤ ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2 :=
      sq_nonneg _
    linarith
  have hres_diff_sum :
      Summable (fun k ↦
        ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2) := by
    refine summable_of_sum_range_le (c := V₀) (fun _ ↦ sq_nonneg _) fun N ↦
      le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hsum_N N)
    have h1 : 0 ≤ (2 / βMax) * (ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
        (w k).2.1 (w k).2.2 wStar.2.2 + ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1
        (w k).2.1 (w (k + 1)).2.1 wStar.2.1 (w k).2.2 wStar.2.2) :=
      mul_nonneg (div_nonneg zero_le_two hβMax_pos.le) (add_nonneg (hp_nn k) (hq_nn k))
    have h2 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w (k + 1)).1 - (w k).1‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
    have h3 : 0 ≤ (ηB - ‖B‖ ^ 2) * ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2 :=
      mul_nonneg hgapB.le (sq_nonneg _)
    linarith
  have hpq_sum : Summable (fun k ↦
      ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1 (w k).2.1 (w k).2.2
        wStar.2.2 +
      ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1 (w (k + 1)).2.1 wStar.2.1
        (w k).2.2 wStar.2.2) := by
    have hc_pos : 0 < 2 / βMax := div_pos zero_lt_two hβMax_pos
    refine summable_of_sum_range_le (c := V₀ / (2 / βMax))
      (fun k ↦ add_nonneg (hp_nn k) (hq_nn k)) fun N ↦ ?_
    rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hsum_N N)
    have h2 : 0 ≤ (ηA - ‖A‖ ^ 2) * ‖(w (k + 1)).1 - (w k).1‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hηA) (sq_nonneg _)
    have h3 : 0 ≤ (ηB - ‖B‖ ^ 2) * ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2 :=
      mul_nonneg hgapB.le (sq_nonneg _)
    have h4 : 0 ≤ ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2 :=
      sq_nonneg _
    linarith
  have hdy_zero : Tendsto (fun k ↦ ‖(w (k + 1)).2.1 - (w k).2.1‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hdy_sum.tendsto_atTop_zero)
  have hres_diff_zero : Tendsto (fun k ↦
      ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hres_diff_sum.tendsto_atTop_zero)
  have hfeas_zero : Tendsto (fun k ↦ ‖A (w (k + 1)).1 + B (w (k + 1)).2.1 - c‖) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k ↦
        ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ +
          ‖B‖ * ‖(w (k + 1)).2.1 - (w k).2.1‖) atTop (𝓝 0) := by
      simpa using hres_diff_zero.add (hdy_zero.const_mul ‖B‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
    have hrel : (β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) =
        A (w (k + 1)).1 + B (w (k + 1)).2.1 - c := by
      have hd := ladmapTrajectory_succ_dlam f g A B c ηA ηB β w₀ k
      dsimp only [w] at hd ⊢
      rw [hd, inv_smul_smul₀ (hβ_pos k).ne']
    rw [← hrel]
    have htri : ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2)‖ ≤
        ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ +
          ‖B ((w (k + 1)).2.1 - (w k).2.1)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        ((β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1))
        (B ((w (k + 1)).2.1 - (w k).2.1))
    linarith [B.le_opNorm ((w (k + 1)).2.1 - (w k).2.1)]
  have hdlam_zero : Tendsto (fun k ↦ ‖(w (k + 1)).2.2 - (w k).2.2‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ βMax * ‖A (w (k + 1)).1 + B (w (k + 1)).2.1 - c‖)
        atTop (𝓝 0) := by simpa using hfeas_zero.const_mul βMax
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    have hdlam := ladmapTrajectory_succ_dlam f g A B c ηA ηB β w₀ k
    dsimp only [w] at hdlam ⊢
    rw [hdlam, norm_smul, Real.norm_of_nonneg (hβ_pos k).le]
    exact mul_le_mul_of_nonneg_right (hβ_max k) (norm_nonneg _)
  have hpq_zero := hpq_sum.tendsto_atTop_zero
  refine ⟨hdy_zero, hfeas_zero, hdlam_zero,
    squeeze_zero hp_nn (fun k ↦ le_add_of_nonneg_right (hq_nn k)) hpq_zero,
    squeeze_zero hq_nn (fun k ↦ le_add_of_nonneg_left (hp_nn k)) hpq_zero⟩

/-- **First-block asymptotic regularity `‖x_{k+1} - x_k‖ → 0`** when `‖A‖ ^ 2 < ηA`. -/
theorem ladmapTrajectory_tendsto_dx_zero
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : ‖A‖ ^ 2 < ηA) (hηB_pos : 0 < ηB) (hηB : ‖B‖ ^ 2 ≤ ηB)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    Tendsto (fun k ↦ ‖(ladmapTrajectory f g A B c ηA ηB β w₀ (k + 1)).1 -
      (ladmapTrajectory f g A B c ηA ηB β w₀ k).1‖) atTop (𝓝 0) := by
  set w := ladmapTrajectory f g A B c ηA ηB β w₀
  have hηA_pos : 0 < ηA := (sq_nonneg ‖A‖).trans_lt hηA
  have hgapA : 0 < ηA - ‖A‖ ^ 2 := sub_pos.mpr hηA
  have hβMax_pos : 0 < βMax := (hβ_pos 0).trans_le (hβ_max 0)
  set V₀ := ladmapLyapunov A ηA ηB (β 0) w₀ wStar
  obtain ⟨_, hxStar, hyStar⟩ := (isTwoBlockKKT_def f g A B c wStar).mp hwStar
  have hsum_N := ladmapTrajectory_sum_le hf hf_conv hf_lsc hg hg_conv hg_lsc A B c
    hηA_pos hηB_pos hηA.le hβ_pos hβ_mono hβ_max w₀ hwStar
  have hdx_sum : Summable (fun k ↦ ‖(w (k + 1)).1 - (w k).1‖ ^ 2) := by
    refine summable_of_sum_range_le (c := V₀ / (ηA - ‖A‖ ^ 2)) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    rw [le_div_iff₀ hgapA, mul_comm, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hsum_N N)
    have hp_nn : 0 ≤ ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
        (w k).2.1 (w k).2.2 wStar.2.2 := by
      change 0 ≤ ladmapSubgradTermX A B c ηA (β k) (w k).1
        (ladmapStep f g A B c ηA ηB (β k) (w k)).1 wStar.1 (w k).2.1 (w k).2.2 wStar.2.2
      rw [ladmapStep_fst]
      exact ladmapSubgradTermX_nonneg hf hf_conv hf_lsc A B c hηA_pos (hβ_pos k) _ _ _ _ _ hxStar
    have hq_nn : 0 ≤ ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1 (w k).2.1
        (w (k + 1)).2.1 wStar.2.1 (w k).2.2 wStar.2.2 := by
      change 0 ≤ ladmapSubgradTermY A B c ηB (β k) (ladmapStep f g A B c ηA ηB (β k) (w k)).1
        (w k).2.1 (ladmapStep f g A B c ηA ηB (β k) (w k)).2.1 wStar.2.1 (w k).2.2 wStar.2.2
      rw [ladmapStep_fst, ladmapStep_snd_fst]
      exact ladmapSubgradTermY_nonneg hg hg_conv hg_lsc A B c hηB_pos (hβ_pos k) _ _ _ _ _ hyStar
    have h1 : 0 ≤ (2 / βMax) * (ladmapSubgradTermX A B c ηA (β k) (w k).1 (w (k + 1)).1 wStar.1
        (w k).2.1 (w k).2.2 wStar.2.2 + ladmapSubgradTermY A B c ηB (β k) (w (k + 1)).1
        (w k).2.1 (w (k + 1)).2.1 wStar.2.1 (w k).2.2 wStar.2.2) :=
      mul_nonneg (div_nonneg zero_le_two hβMax_pos.le) (add_nonneg hp_nn hq_nn)
    have h3 : 0 ≤ (ηB - ‖B‖ ^ 2) * ‖(w (k + 1)).2.1 - (w k).2.1‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hηB) (sq_nonneg _)
    have h4 : 0 ≤ ‖(β k)⁻¹ • ((w (k + 1)).2.2 - (w k).2.2) - B ((w (k + 1)).2.1 - (w k).2.1)‖ ^ 2 :=
      sq_nonneg _
    linarith
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hdx_sum.tendsto_atTop_zero)

/-- **First-block asymptotic regularity `‖x_{k+1} - x_k‖ → 0`** in the identity-block regime
`A = id_W`, `1 ≤ ηA`, and `‖B‖ ^ 2 < ηB`. -/
theorem ladmapTrajectory_tendsto_dx_zero_of_id
    {f : W → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : W × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (B : X₂ →L[ℝ] W) (c : W)
    {ηA ηB : ℝ} (hηA : 1 ≤ ηA) (hηB : ‖B‖ ^ 2 < ηB)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax) (w₀ : W × X₂ × W) {wStar : W × X₂ × W}
    (hwStar : IsTwoBlockKKT f g (ContinuousLinearMap.id ℝ W) B c wStar) :
    Tendsto (fun k ↦
      ‖(ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀ (k + 1)).1 -
        (ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀ k).1‖)
      atTop (𝓝 0) := by
  have hηA_norm : ‖ContinuousLinearMap.id ℝ W‖ ^ 2 ≤ ηA := by
    have hid_le : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hid_le 2
    linarith
  obtain ⟨hdy, hfeas, _, _, _⟩ := ladmapTrajectory_tendsto_regularity_base
    hf hf_conv hf_lsc hg hg_conv hg_lsc (ContinuousLinearMap.id ℝ W) B c
    (zero_lt_one.trans_le hηA) hηA_norm hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  set w := ladmapTrajectory f g (ContinuousLinearMap.id ℝ W) B c ηA ηB β w₀
  have hshift : Tendsto (fun k ↦
      ‖(w (k + 2)).1 + B (w (k + 2)).2.1 - c‖ + ‖(w (k + 1)).1 + B (w (k + 1)).2.1 - c‖ +
        ‖(w (k + 2)).2.1 - (w (k + 1)).2.1‖ * ‖B‖) atTop (𝓝 0) := by
    have hf1 : Tendsto (fun k ↦ ‖(w (k + 2)).1 + B (w (k + 2)).2.1 - c‖) atTop (𝓝 0) :=
      hfeas.comp (tendsto_add_atTop_nat 1)
    have hf0 : Tendsto (fun k ↦ ‖(w (k + 1)).1 + B (w (k + 1)).2.1 - c‖) atTop (𝓝 0) := hfeas
    have hdy1 : Tendsto (fun k ↦ ‖(w (k + 2)).2.1 - (w (k + 1)).2.1‖) atTop (𝓝 0) :=
      hdy.comp (tendsto_add_atTop_nat 1)
    simpa using (hf1.add hf0).add (hdy1.mul_const ‖B‖)
  have htail : Tendsto (fun k ↦ ‖(w (k + 2)).1 - (w (k + 1)).1‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hshift
    have hid : (w (k + 2)).1 - (w (k + 1)).1 =
        ((w (k + 2)).1 + B (w (k + 2)).2.1 - c) - ((w (k + 1)).1 + B (w (k + 1)).2.1 - c) -
          B ((w (k + 2)).2.1 - (w (k + 1)).2.1) := by
      rw [map_sub]; abel
    rw [hid]
    have ht1 := norm_sub_le
      (((w (k + 2)).1 + B (w (k + 2)).2.1 - c) - ((w (k + 1)).1 + B (w (k + 1)).2.1 - c))
      (B ((w (k + 2)).2.1 - (w (k + 1)).2.1))
    have ht2 := norm_sub_le
      ((w (k + 2)).1 + B (w (k + 2)).2.1 - c) ((w (k + 1)).1 + B (w (k + 1)).2.1 - c)
    have hB := B.le_opNorm ((w (k + 2)).2.1 - (w (k + 1)).2.1)
    linarith
  exact (tendsto_add_atTop_iff_nat 1).mp htail

end TrajectoryRegularity

section StoppingCriteria

/-- Relative primal-dual stopping criterion
`‖A xNext + B yNext - c‖ < ε₁ * ‖c‖ ∧ ladmapDualProgress ηA ηB β x xNext y yNext < ε₂ * ‖c‖`. -/
def ladmapStoppingHolds {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB ε₁ ε₂ β : ℝ)
    (w wNext : X₁ × X₂ × W) : Prop :=
  ‖A wNext.1 + B wNext.2.1 - c‖ < ε₁ * ‖c‖ ∧
    ladmapDualProgress ηA ηB β w.1 wNext.1 w.2.1 wNext.2.1 < ε₂ * ‖c‖

/-- Definitional expansion of `PaperLib.Optimization.ladmapStoppingHolds`. -/
theorem ladmapStoppingHolds_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB ε₁ ε₂ β : ℝ) (w wNext : X₁ × X₂ × W) :
    ladmapStoppingHolds A B c ηA ηB ε₁ ε₂ β w wNext ↔
      ‖A wNext.1 + B wNext.2.1 - c‖ < ε₁ * ‖c‖ ∧
        ladmapDualProgress ηA ηB β w.1 wNext.1 w.2.1 wNext.2.1 < ε₂ * ‖c‖ := by rfl

/-- **Eventual stopping satisfaction**: whenever primal-dual residuals vanish along a sequence with
`0 ≤ β k ≤ βMax`, `c ≠ 0`, and `0 < ε₁, ε₂`, `ladmapStoppingHolds` holds for all sufficiently large
`k`. -/
theorem eventually_ladmapStoppingHolds {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) {c : W} (hc : c ≠ 0)
    (ηA ηB : ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_max : ∀ k, β k ≤ βMax) {w : ℕ → X₁ × X₂ × W}
    (hdx : Tendsto (fun k ↦ ‖(w (k + 1)).1 - (w k).1‖) atTop (𝓝 0))
    (hdy : Tendsto (fun k ↦ ‖(w (k + 1)).2.1 - (w k).2.1‖) atTop (𝓝 0))
    (hfeas : Tendsto (fun k ↦ ‖A (w (k + 1)).1 + B (w (k + 1)).2.1 - c‖) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ladmapStoppingHolds A B c ηA ηB ε₁ ε₂ (β k) (w k) (w (k + 1)) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hev₁ : ∀ᶠ k in atTop, ‖A (w (k + 1)).1 + B (w (k + 1)).2.1 - c‖ < ε₁ * ‖c‖ :=
    hfeas.eventually (gt_mem_nhds (mul_pos hε₁ hc_pos))
  have hprog_zero :
      Tendsto (fun k ↦ ladmapDualProgress ηA ηB (β k) (w k).1 (w (k + 1)).1
        (w k).2.1 (w (k + 1)).2.1) atTop (𝓝 0) := by
    have hmax_zero : Tendsto (fun k ↦
        max (Real.sqrt ηA * ‖(w (k + 1)).1 - (w k).1‖)
          (Real.sqrt ηB * ‖(w (k + 1)).2.1 - (w k).2.1‖)) atTop (𝓝 0) := by
      simpa using (hdx.const_mul (Real.sqrt ηA)).max (hdy.const_mul (Real.sqrt ηB))
    have hcap_zero : Tendsto (fun k ↦
        max βMax 0 * max (Real.sqrt ηA * ‖(w (k + 1)).1 - (w k).1‖)
          (Real.sqrt ηB * ‖(w (k + 1)).2.1 - (w k).2.1‖)) atTop (𝓝 0) := by
      simpa using hmax_zero.const_mul (max βMax 0)
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hcap_zero
    · rw [ladmapDualProgress_def]
      exact mul_nonneg (hβ_nn k) (le_trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (le_max_left _ _))
    · rw [ladmapDualProgress_def]
      have hm_nn : 0 ≤ max (Real.sqrt ηA * ‖(w (k + 1)).1 - (w k).1‖)
          (Real.sqrt ηB * ‖(w (k + 1)).2.1 - (w k).2.1‖) :=
        le_trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right ((hβ_max k).trans (le_max_left _ _)) hm_nn
  have hev₂ := hprog_zero.eventually (gt_mem_nhds (mul_pos hε₂ hc_pos))
  exact hev₁.and hev₂

/-- **Finite-step stopping termination**: for any `c ≠ 0` and positive tolerances `ε₁, ε₂ > 0`, a
fully linearized ADMM trajectory (`‖A‖ ^ 2 < ηA`, `‖B‖ ^ 2 < ηB`) admits an iteration `k : ℕ`
satisfying `ladmapStoppingHolds`. -/
theorem exists_step_ladmapStoppingHolds {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal} {g : X₂ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) {c : W} (hc : c ≠ 0)
    {ηA ηB ε₁ ε₂ : ℝ} (hηA : ‖A‖ ^ 2 < ηA) (hηB : ‖B‖ ^ 2 < ηB) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {β : ℕ → ℝ} {βMax : ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_mono : ∀ k, β k ≤ β (k + 1))
    (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : X₁ × X₂ × W) {wStar : X₁ × X₂ × W} (hwStar : IsTwoBlockKKT f g A B c wStar) :
    let w := ladmapTrajectory f g A B c ηA ηB β w₀
    ∃ k : ℕ, ladmapStoppingHolds A B c ηA ηB ε₁ ε₂ (β k) (w k) (w (k + 1)) := by
  intro w
  have hηA_pos : 0 < ηA := (sq_nonneg ‖A‖).trans_lt hηA
  have hηB_pos : 0 < ηB := (sq_nonneg ‖B‖).trans_lt hηB
  obtain ⟨hdy, hfeas, _, _, _⟩ := ladmapTrajectory_tendsto_regularity_base
    hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA_pos hηA.le hηB hβ_pos hβ_mono hβ_max w₀ hwStar
  have hdx := ladmapTrajectory_tendsto_dx_zero
    hf hf_conv hf_lsc hg hg_conv hg_lsc A B c hηA hηB_pos hηB.le hβ_pos hβ_mono hβ_max w₀ hwStar
  exact (eventually_ladmapStoppingHolds A B hc ηA ηB hε₁ hε₂
    (fun k ↦ (hβ_pos k).le) hβ_max hdx hdy hfeas).exists

/-- Non-vacuity witness for `ladmapLyapunov` strict positivity on `ℝ`. -/
theorem exists_nontrivial_ladmapLyapunov_pos :
    Nontrivial ℝ ∧
      ∃ w wStar : ℝ × ℝ × ℝ,
        0 < ladmapLyapunov (ContinuousLinearMap.id ℝ ℝ) 2 2 1 w wStar := by
  refine ⟨inferInstance, (1, 0, 0), (0, 0, 0), ?_⟩
  rw [ladmapLyapunov_def]
  simp only [sub_zero, ContinuousLinearMap.id_apply, norm_one, norm_zero]
  norm_num

end StoppingCriteria

end PaperLib.Optimization
