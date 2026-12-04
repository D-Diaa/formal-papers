module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit Spectral Deferred Correction on Collocation Nodes

Subinterval spectral quadrature weights, subinterval Lebesgue constants, explicit forward-Euler
spectral deferred correction (SDC) sweeps, Causley–Seal error-correction and Picard-defect
recursions, Banach-space Lagrange quadrature perturbation and truncation bounds, and single-sweep
and multi-sweep explicit SDC convergence estimates on general collocation nodes.

## Main declarations

* `SpectralDeferredCorrection.scaledNode`: affine collocation node `t₀ + dt * τ n`.
* `SpectralDeferredCorrection.quadWeight`: subinterval spectral quadrature weight
  `∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s`.
* `SpectralDeferredCorrection.subintervalLebesgue`,
  `SpectralDeferredCorrection.maxSubintervalLebesgue`: subinterval integrated Lebesgue constant
  and its maximum across all `M` subintervals, with nonnegativity, weight-norm bounds, and
  `sum_quadWeight_eq_sub`.
* `SpectralDeferredCorrection.intervalIntegral_nodalReconstruct_scaledNode_eq_sum_quadWeight`:
  exact spectral quadrature evaluation of Banach-valued nodal Lagrange reconstructions on scaled
  subintervals.
* `SpectralDeferredCorrection.explicitSweep`: explicit forward-Euler SDC sweep on `Fin (M + 1)`
  with `explicitSweep_zero`, `explicitSweep_succ`, `explicitSweep_sub_prev_succ` (error-correction
  equivalence), and `explicitSweep_error_recursion` (Causley–Seal Picard error recursion).
* `SpectralDeferredCorrection.norm_intervalIntegral_nodalReconstruct_sub_le`,
  `SpectralDeferredCorrection.norm_intervalIntegral_nodalReconstruct_sub_exact_le`: Banach-space
  subinterval perturbation and `O(dt^{M+2})` smooth truncation bounds for spectral quadrature.
* `SpectralDeferredCorrection.causleySeal_linear_recurrence_le`,
  `SpectralDeferredCorrection.norm_explicitSweep_error_le`,
  `SpectralDeferredCorrection.norm_explicitSweep_iterate_error_le`,
  `SpectralDeferredCorrection.norm_explicitSweep_iterate_error_le_of_lt_one`: discrete linear
  recurrence bound and single-sweep and multi-sweep explicit SDC error estimates.
* `SpectralDeferredCorrection.quadWeight_trapezoidal_zero`,
  `SpectralDeferredCorrection.quadWeight_trapezoidal_one`,
  `SpectralDeferredCorrection.subintervalLebesgue_trapezoidal`,
  `SpectralDeferredCorrection.maxSubintervalLebesgue_trapezoidal`,
  `SpectralDeferredCorrection.explicitSweep_zero_field`,
  `SpectralDeferredCorrection.explicitSweep_trapezoidal_zero_field_one_ne_zero`,
  `SpectralDeferredCorrection.explicitSweep_trapezoidal_zero_field_zero`: nontrivial concrete
  witnesses on the 2-node Lobatto (trapezoidal) grid `![0, 1]`.
-/

@[expose] public section

open scoped Polynomial

namespace SpectralDeferredCorrection

/-! ### Collocation scaling and subinterval spectral quadrature weights -/

section CollocationWeights

/-- The affine collocation node `t₀ + dt * τ n` associated with reference node `τ n`. -/
def scaledNode {M : ℕ} (t₀ dt : ℝ) (τ : Fin (M + 1) → ℝ) (n : Fin (M + 1)) : ℝ :=
  t₀ + dt * τ n

theorem scaledNode_def {M : ℕ} (t₀ dt : ℝ) (τ : Fin (M + 1) → ℝ) :
    scaledNode t₀ dt τ = fun n ↦ t₀ + dt * τ n := rfl

@[simp, grind =]
theorem scaledNode_apply {M : ℕ} (t₀ dt : ℝ) (τ : Fin (M + 1) → ℝ) (n : Fin (M + 1)) :
    scaledNode t₀ dt τ n = t₀ + dt * τ n := rfl

/-- Difference of two scaled collocation nodes factors as `dt * (τ n₁ - τ n₂)`. -/
theorem scaledNode_sub {M : ℕ} (t₀ dt : ℝ) (τ : Fin (M + 1) → ℝ) (n₁ n₂ : Fin (M + 1)) :
    scaledNode t₀ dt τ n₁ - scaledNode t₀ dt τ n₂ = dt * (τ n₁ - τ n₂) := by
  simp only [scaledNode_apply]
  ring

/-- Affine scaling by `dt ≠ 0` preserves injectivity of collocation nodes. -/
theorem injective_scaledNode {M : ℕ} {t₀ dt : ℝ} (hdt : dt ≠ 0) {τ : Fin (M + 1) → ℝ}
    (hτ : Function.Injective τ) : Function.Injective (scaledNode t₀ dt τ) := by
  intro i j hij
  apply hτ
  simp only [scaledNode_apply] at hij
  exact mul_left_cancel₀ hdt (add_left_cancel hij)

/-- Subinterval spectral quadrature weight
`∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s`
integrating the `n`-th Lagrange basis polynomial over the `m`-th reference subinterval. -/
noncomputable def quadWeight {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin M) (n : Fin (M + 1)) : ℝ :=
  ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s

theorem quadWeight_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    quadWeight τ = fun m n ↦
      ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s := rfl

@[simp, grind =]
theorem quadWeight_apply {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin M) (n : Fin (M + 1)) :
    quadWeight τ m n =
      ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s := rfl

/-- Subinterval integrated Lebesgue constant
`∑ n, ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s|`
for the `m`-th reference subinterval. -/
noncomputable def subintervalLebesgue {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin M) : ℝ :=
  ∑ n : Fin (M + 1), ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s|

theorem subintervalLebesgue_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    subintervalLebesgue τ = fun m ↦
      ∑ n : Fin (M + 1),
        ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| := rfl

@[simp, grind =]
theorem subintervalLebesgue_apply {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin M) :
    subintervalLebesgue τ m =
      ∑ n : Fin (M + 1),
        ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| := rfl

/-- Maximum subinterval integrated Lebesgue constant across all `M` subintervals (defined as `0`
when `M = 0`). -/
noncomputable def maxSubintervalLebesgue {M : ℕ} (τ : Fin (M + 1) → ℝ) : ℝ :=
  if h : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (subintervalLebesgue τ)
  else 0

theorem maxSubintervalLebesgue_def {M : ℕ} (τ : Fin (M + 1) → ℝ) :
    maxSubintervalLebesgue τ =
      if h : 0 < M then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (subintervalLebesgue τ)
      else 0 := rfl

@[simp, grind =]
theorem maxSubintervalLebesgue_zero (τ : Fin 1 → ℝ) : maxSubintervalLebesgue τ = 0 := by
  simp [maxSubintervalLebesgue_def]

/-- When `0 < M`, `maxSubintervalLebesgue τ` equals the `Finset.sup'` of `subintervalLebesgue τ`
over `Finset.univ`. -/
theorem maxSubintervalLebesgue_eq_sup' {M : ℕ} (h : 0 < M) (τ : Fin (M + 1) → ℝ) :
    maxSubintervalLebesgue τ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (subintervalLebesgue τ) := by
  simp [maxSubintervalLebesgue_def, h]

/-- Each subinterval Lebesgue constant is nonnegative whenever `τ m.castSucc ≤ τ m.succ`. -/
theorem subintervalLebesgue_nonneg {M : ℕ} {τ : Fin (M + 1) → ℝ} {m : Fin M}
    (hτ : τ m.castSucc ≤ τ m.succ) : 0 ≤ subintervalLebesgue τ m :=
  Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hτ fun _ _ ↦ abs_nonneg _

/-- Every subinterval Lebesgue constant is bounded above by `maxSubintervalLebesgue τ`. -/
theorem subintervalLebesgue_le_maxSubintervalLebesgue {M : ℕ} (τ : Fin (M + 1) → ℝ) (m : Fin M) :
    subintervalLebesgue τ m ≤ maxSubintervalLebesgue τ := by
  rw [maxSubintervalLebesgue_eq_sup' (Nat.pos_of_ne_zero (Fin.pos m).ne')]
  exact Finset.le_sup' (subintervalLebesgue τ) (Finset.mem_univ m)

/-- The maximum subinterval Lebesgue constant is nonnegative whenever all reference subintervals
are positively oriented (`τ m.castSucc ≤ τ m.succ`). -/
theorem maxSubintervalLebesgue_nonneg {M : ℕ} {τ : Fin (M + 1) → ℝ}
    (hτ : ∀ m : Fin M, τ m.castSucc ≤ τ m.succ) : 0 ≤ maxSubintervalLebesgue τ := by
  by_cases h : 0 < M
  · let m : Fin M := ⟨0, h⟩
    exact (subintervalLebesgue_nonneg (hτ m)).trans
      (subintervalLebesgue_le_maxSubintervalLebesgue τ m)
  · simp [maxSubintervalLebesgue_def, h]

/-- Each subinterval quadrature weight satisfies
`|quadWeight τ m n| ≤ ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s|`
when `τ m.castSucc ≤ τ m.succ`. -/
theorem abs_quadWeight_le_integral_abs {M : ℕ} {τ : Fin (M + 1) → ℝ} {m : Fin M}
    (hτ : τ m.castSucc ≤ τ m.succ) (n : Fin (M + 1)) :
    |quadWeight τ m n| ≤
      ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| := by
  rw [quadWeight_apply]
  exact intervalIntegral.abs_integral_le_integral_abs hτ

/-- The `ℓ¹` norm of the `m`-th row of spectral quadrature weights is bounded above by
`subintervalLebesgue τ m` when `τ m.castSucc ≤ τ m.succ`. -/
theorem sum_abs_quadWeight_le_subintervalLebesgue {M : ℕ} {τ : Fin (M + 1) → ℝ} {m : Fin M}
    (hτ : τ m.castSucc ≤ τ m.succ) :
    ∑ n : Fin (M + 1), |quadWeight τ m n| ≤ subintervalLebesgue τ m :=
  Finset.sum_le_sum fun n _ ↦ abs_quadWeight_le_integral_abs hτ n

/-- Partition of unity for spectral quadrature weights: for pairwise distinct nodes `τ`, the
weights on subinterval `m` sum to the subinterval length `τ m.succ - τ m.castSucc`. -/
theorem sum_quadWeight_eq_sub {M : ℕ} {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (m : Fin M) : ∑ n : Fin (M + 1), quadWeight τ m n = τ m.succ - τ m.castSucc := by
  simp_rw [quadWeight_apply]
  rw [← intervalIntegral.integral_finsetSum fun n _ ↦
    (Polynomial.continuous _).intervalIntegrable _ _]
  simp_rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hτ.injOn Finset.univ_nonempty,
    Polynomial.eval_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Exact spectral quadrature evaluation of a Banach-valued nodal Lagrange reconstruction on a
scaled subinterval `[t_m, t_{m+1}]` for `dt ≠ 0`. -/
theorem intervalIntegral_nodalReconstruct_scaledNode_eq_sum_quadWeight {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (m : Fin M) :
    ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        Lagrange.nodalReconstruct (scaledNode t₀ dt τ) v t =
      dt • ∑ n : Fin (M + 1), quadWeight τ m n • v n := by
  simp_rw [Lagrange.nodalReconstruct_apply]
  rw [intervalIntegral.integral_finsetSum (f := fun n t ↦
      (Lagrange.basis Finset.univ (scaledNode t₀ dt τ) n).eval t • v n)
    (fun n _ ↦ ((Polynomial.continuous _).smul continuous_const).intervalIntegrable _ _),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_smul_const, smul_smul]
  congr 1
  have hcomp := intervalIntegral.integral_comp_mul_add (a := τ m.castSucc) (b := τ m.succ)
    (f := fun t ↦ (Lagrange.basis Finset.univ (scaledNode t₀ dt τ) n).eval t) hdt t₀
  have haff : ∀ s : ℝ,
      (Lagrange.basis Finset.univ (scaledNode t₀ dt τ) n).eval (dt * s + t₀) =
        (Lagrange.basis Finset.univ τ n).eval s := fun s ↦ by
    rw [add_comm (dt * s) t₀]
    exact Lagrange.eval_basis_affine hdt n s
  simp_rw [haff] at hcomp
  rw [quadWeight_apply, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdt, one_mul,
    scaledNode_apply, scaledNode_apply, add_comm t₀, add_comm t₀]

end CollocationWeights

/-! ### Explicit Euler SDC sweep and Causley–Seal error recursions -/

section ExplicitSweep

/-- Explicit forward-Euler spectral deferred correction (SDC) sweep on `M + 1` collocation nodes
`τ`, advancing from initial state `x₀` using previous nodal approximation `prev`. -/
noncomputable def explicitSweep {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (f : ℝ → E → E) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E) :
    Fin (M + 1) → E :=
  Fin.induction x₀ fun m prevNode ↦
    prevNode +
      (scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc) •
        (f (scaledNode t₀ dt τ m.castSucc) prevNode -
          f (scaledNode t₀ dt τ m.castSucc) (prev m.castSucc)) +
      dt • ∑ n : Fin (M + 1), quadWeight τ m n • f (scaledNode t₀ dt τ n) (prev n)

theorem explicitSweep_def {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (f : ℝ → E → E) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E) :
    explicitSweep τ f t₀ dt x₀ prev =
      Fin.induction x₀ fun m prevNode ↦
        prevNode +
          (scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc) •
            (f (scaledNode t₀ dt τ m.castSucc) prevNode -
              f (scaledNode t₀ dt τ m.castSucc) (prev m.castSucc)) +
          dt • ∑ n : Fin (M + 1), quadWeight τ m n • f (scaledNode t₀ dt τ n) (prev n) := rfl

@[simp, grind =]
theorem explicitSweep_zero {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (f : ℝ → E → E) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E) :
    explicitSweep τ f t₀ dt x₀ prev 0 = x₀ := by
  rw [explicitSweep_def]
  exact Fin.induction_zero _ _

@[simp, grind =]
theorem explicitSweep_succ {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (f : ℝ → E → E) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E)
    (m : Fin M) :
    explicitSweep τ f t₀ dt x₀ prev m.succ =
      explicitSweep τ f t₀ dt x₀ prev m.castSucc +
        (scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc) •
          (f (scaledNode t₀ dt τ m.castSucc) (explicitSweep τ f t₀ dt x₀ prev m.castSucc) -
            f (scaledNode t₀ dt τ m.castSucc) (prev m.castSucc)) +
        dt • ∑ n : Fin (M + 1), quadWeight τ m n • f (scaledNode t₀ dt τ n) (prev n) := by
  rw [explicitSweep_def]
  exact Fin.induction_succ _ _ m

/-- Algebraic equivalence between the explicit SDC sweep update and the error-correction form for
the correction `δ_n = next n - prev n`. -/
theorem explicitSweep_sub_prev_succ {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (f : ℝ → E → E) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E)
    (m : Fin M) :
    explicitSweep τ f t₀ dt x₀ prev m.succ - prev m.succ =
      (explicitSweep τ f t₀ dt x₀ prev m.castSucc - prev m.castSucc) +
        (scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc) •
          (f (scaledNode t₀ dt τ m.castSucc)
              (prev m.castSucc +
                (explicitSweep τ f t₀ dt x₀ prev m.castSucc - prev m.castSucc)) -
            f (scaledNode t₀ dt τ m.castSucc) (prev m.castSucc)) +
        (dt • ∑ n : Fin (M + 1), quadWeight τ m n • f (scaledNode t₀ dt τ n) (prev n) -
          prev m.succ + prev m.castSucc) := by
  rw [explicitSweep_succ, add_sub_cancel]
  abel

/-- **Causley–Seal discrete error recursion**: subtracting the Picard integral equation
`x (t_{m+1}) - x (t_m) = ∫ t in t_m..t_{m+1}, f t (x t)` from `explicitSweep_succ` expresses the
next nodal error in terms of the previous nodal error, the forward-Euler correction increment, and
the subinterval integral defect between the Lagrange interpolant of `prev` and `f t (x t)`. -/
theorem explicitSweep_error_recursion {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ : Fin (M + 1) → ℝ} {f : ℝ → E → E} {t₀ dt : ℝ}
    (hdt : dt ≠ 0) (x₀ : E) (prev : Fin (M + 1) → E) {x : ℝ → E} {m : Fin M}
    (hpicard :
      x (scaledNode t₀ dt τ m.succ) - x (scaledNode t₀ dt τ m.castSucc) =
        ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ, f t (x t))
    (hint :
      IntervalIntegrable (fun t ↦ f t (x t)) MeasureTheory.volume
        (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ)) :
    explicitSweep τ f t₀ dt x₀ prev m.succ - x (scaledNode t₀ dt τ m.succ) =
      (explicitSweep τ f t₀ dt x₀ prev m.castSucc - x (scaledNode t₀ dt τ m.castSucc)) +
        (scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc) •
          (f (scaledNode t₀ dt τ m.castSucc) (explicitSweep τ f t₀ dt x₀ prev m.castSucc) -
            f (scaledNode t₀ dt τ m.castSucc) (prev m.castSucc)) +
        ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
          (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
              (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t - f t (x t)) := by
  have hint_recon :
      IntervalIntegrable
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
          (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)))
        MeasureTheory.volume (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ) :=
    (Lagrange.contDiff_nodalReconstruct _ _ 0).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint_recon hint,
    intervalIntegral_nodalReconstruct_scaledNode_eq_sum_quadWeight hdt, ← hpicard,
    explicitSweep_succ]
  abel

end ExplicitSweep

/-! ### Subinterval Lagrange perturbation and smooth remainder bounds -/

section SubintervalBounds

/-- Subinterval Lagrange quadrature perturbation bound: if `0 < dt`, `τ m.castSucc ≤ τ m.succ`,
and `‖v n - w n‖ ≤ C` for all nodes `n`, then the subinterval integral of the difference of nodal
Lagrange reconstructions has norm at most `dt * subintervalLebesgue τ m * C`. -/
theorem norm_intervalIntegral_nodalReconstruct_sub_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ dt C : ℝ} (hdt : 0 < dt) {τ : Fin (M + 1) → ℝ}
    {m : Fin M} (hτm : τ m.castSucc ≤ τ m.succ) {v w : Fin (M + 1) → E}
    (hvw : ∀ n : Fin (M + 1), ‖v n - w n‖ ≤ C) :
    ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ) v t -
          Lagrange.nodalReconstruct (scaledNode t₀ dt τ) w t)‖ ≤
      dt * subintervalLebesgue τ m * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hvw 0)
  have hsub :
      (fun t ↦ Lagrange.nodalReconstruct (scaledNode t₀ dt τ) v t -
          Lagrange.nodalReconstruct (scaledNode t₀ dt τ) w t) =
        Lagrange.nodalReconstruct (scaledNode t₀ dt τ) (fun n ↦ v n - w n) := by
    funext t
    simp only [Lagrange.nodalReconstruct_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hsub, intervalIntegral_nodalReconstruct_scaledNode_eq_sum_quadWeight hdt.ne',
    norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
  calc
    dt * ‖∑ n : Fin (M + 1), quadWeight τ m n • (v n - w n)‖
        ≤ dt * ∑ n : Fin (M + 1), ‖quadWeight τ m n • (v n - w n)‖ := by
          gcongr; exact norm_sum_le _ _
    _ = dt * ∑ n : Fin (M + 1), |quadWeight τ m n| * ‖v n - w n‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ dt * ∑ n : Fin (M + 1), |quadWeight τ m n| * C := by
          gcongr with n; exact hvw n
    _ = dt * (∑ n : Fin (M + 1), |quadWeight τ m n|) * C := by
          rw [← Finset.sum_mul, mul_assoc]
    _ ≤ dt * subintervalLebesgue τ m * C := by
          gcongr; exact sum_abs_quadWeight_le_subintervalLebesgue hτm

/-- Smooth subinterval Lagrange quadrature truncation bound: for `0 < dt`, injective reference
nodes `τ` in `[0, 1]` with `τ m.castSucc ≤ τ m.succ`, and a `C^{M+1}` integrand `g : ℝ → E` on
`[t₀, t₀ + dt]` with `‖g^{(M+1)}‖ ≤ B`, the subinterval quadrature error is at most
`B / (M + 1)! * dt ^ (M + 2)`. -/
theorem norm_intervalIntegral_nodalReconstruct_sub_exact_le {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ dt B : ℝ} (hdt : 0 < dt)
    {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
            (fun n ↦ g (scaledNode t₀ dt τ n)) t - g t)‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by
  have hab : t₀ < t₀ + dt := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hab.le))
  have hξ_inj : Function.Injective (scaledNode t₀ dt τ) := injective_scaledNode hdt.ne' hτ_inj
  have hξ_mem : ∀ n : Fin (M + 1), scaledNode t₀ dt τ n ∈ Set.Icc t₀ (t₀ + dt) := fun n ↦
    ⟨by simp only [scaledNode_apply]; nlinarith [(hτ_mem n).1],
     by simp only [scaledNode_apply]; nlinarith [(hτ_mem n).2]⟩
  have htm_le : scaledNode t₀ dt τ m.castSucc ≤ scaledNode t₀ dt τ m.succ := by
    simp only [scaledNode_apply]
    nlinarith
  have hpt : ∀ t ∈ Set.uIoc (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ),
      ‖Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
          (fun n ↦ g (scaledNode t₀ dt τ n)) t - g t‖ ≤
        B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) := by
    intro t ht
    rw [Set.uIoc_of_le htm_le] at ht
    have ht_Icc : t ∈ Set.Icc t₀ (t₀ + dt) :=
      ⟨(hξ_mem m.castSucc).1.trans ht.1.le, ht.2.trans (hξ_mem m.succ).2⟩
    rw [norm_sub_rev]
    simpa only [add_sub_cancel_left] using
      Lagrange.norm_sub_nodalReconstruct_le_pow hab hξ_inj hξ_mem hg hB ht_Icc
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hwidth : |scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc| ≤ dt := by
    rw [abs_of_nonneg (sub_nonneg.mpr htm_le), scaledNode_sub]
    have hdiff : τ m.succ - τ m.castSucc ≤ 1 := by
      linarith [(hτ_mem m.castSucc).1, (hτ_mem m.succ).2]
    nlinarith
  calc
    ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
            (fun n ↦ g (scaledNode t₀ dt τ n)) t - g t)‖
        ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) *
            |scaledNode t₀ dt τ m.succ - scaledNode t₀ dt τ m.castSucc| := hint_le
    _ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) * dt := by
          gcongr
    _ = B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by ring

end SubintervalBounds

/-! ### Causley–Seal discrete recurrence and explicit SDC convergence bounds -/

section ConvergenceBounds

/-- **Causley–Seal linear recurrence bound**: if `0 ≤ L`, `0 ≤ B`, and
`a (m + 1) ≤ (1 + L) * a m + B` for all `m < M`, then for every `m ≤ M`,
`a m ≤ (1 + L) ^ m * a 0 + m * (1 + L) ^ (m - 1) * B`. -/
theorem causleySeal_linear_recurrence_le {a : ℕ → ℝ} {L B : ℝ} {M : ℕ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hstep : ∀ m < M, a (m + 1) ≤ (1 + L) * a m + B)
    {m : ℕ} (hm : m ≤ M) :
    a m ≤ (1 + L) ^ m * a 0 + (m : ℝ) * (1 + L) ^ (m - 1) * B := by
  have hgron := discrete_gronwall_step_affine_pow (by linarith : 0 ≤ 1 + L) hstep m hm
  have hsum : ∑ j ∈ Finset.range m, (1 + L) ^ j ≤ (m : ℝ) * (1 + L) ^ (m - 1) := by
    calc
      ∑ j ∈ Finset.range m, (1 + L) ^ j
          ≤ ∑ _ ∈ Finset.range m, (1 + L) ^ (m - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      _ = (m : ℝ) * (1 + L) ^ (m - 1) := by simp [nsmul_eq_mul]
  calc
    a m ≤ (1 + L) ^ m * a 0 + B * ∑ j ∈ Finset.range m, (1 + L) ^ j := hgron
    _ ≤ (1 + L) ^ m * a 0 + B * ((m : ℝ) * (1 + L) ^ (m - 1)) := by gcongr
    _ = (1 + L) ^ m * a 0 + (m : ℝ) * (1 + L) ^ (m - 1) * B := by ring

/-- **Single-sweep explicit SDC error bound**: in a real Banach space `E`, under Lipschitz
continuity of `f` at the scaled collocation nodes, Picard exactness of `x`, and subinterval
quadrature truncation bound `R`, a single explicit Euler SDC sweep satisfies the Causley–Seal
nodal error bound at every collocation node `m : Fin (M + 1)`. -/
theorem norm_explicitSweep_error_le {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : Fin (M + 1) → ℝ} {f : ℝ → E → E} {t₀ dt L R : ℝ} {x₀ : E}
    {prev : Fin (M + 1) → E} {x : ℝ → E} (hdt : 0 < dt)
    (hτ : ∀ m : Fin M, τ m.castSucc ≤ τ m.succ ∧ τ m.succ - τ m.castSucc ≤ 1)
    (hL : 0 ≤ L)
    (hf : ∀ (n : Fin (M + 1)) (u v : E),
      ‖f (scaledNode t₀ dt τ n) u - f (scaledNode t₀ dt τ n) v‖ ≤ L * ‖u - v‖)
    (hpicard : ∀ m : Fin M,
      x (scaledNode t₀ dt τ m.succ) - x (scaledNode t₀ dt τ m.castSucc) =
        ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ, f t (x t))
    (hint : ∀ m : Fin M,
      IntervalIntegrable (fun t ↦ f t (x t)) MeasureTheory.volume
        (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ))
    (hR0 : 0 ≤ R)
    (hR : ∀ m : Fin M,
      ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
          (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t - f t (x t))‖ ≤ R)
    (m : Fin (M + 1)) :
    ‖explicitSweep τ f t₀ dt x₀ prev m - x (scaledNode t₀ dt τ m)‖ ≤
      (1 + dt * L) ^ (m : ℕ) * ‖x₀ - x (scaledNode t₀ dt τ 0)‖ +
        (m : ℝ) * (1 + dt * L) ^ ((m : ℕ) - 1) *
          (dt * L * (1 + maxSubintervalLebesgue τ) *
            ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + R) := by
  let next : Fin (M + 1) → E := explicitSweep τ f t₀ dt x₀ prev
  let Eprev : ℝ := ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖
  let Λ : ℝ := maxSubintervalLebesgue τ
  let a : ℕ → ℝ := fun k ↦
    if hk : k ≤ M then
      ‖next ⟨k, Nat.lt_succ_of_le hk⟩ - x (scaledNode t₀ dt τ ⟨k, Nat.lt_succ_of_le hk⟩)‖
    else 0
  have hΛ : 0 ≤ Λ := maxSubintervalLebesgue_nonneg fun j ↦ (hτ j).1
  have hEprev : 0 ≤ Eprev := norm_nonneg _
  have hstep : ∀ k < M,
      a (k + 1) ≤ (1 + dt * L) * a k + (dt * L * (1 + Λ) * Eprev + R) := by
    intro k hk
    let j : Fin M := ⟨k, hk⟩
    have hj_succ : a (k + 1) = ‖next j.succ - x (scaledNode t₀ dt τ j.succ)‖ := by
      simp [a, j, hk]
    have hj_cast : a k = ‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ := by
      simp [a, j, hk.le]
    rw [hj_succ, hj_cast]
    have hrec := explicitSweep_error_recursion hdt.ne' x₀ prev (hpicard j) (hint j)
    have hwidth : |scaledNode t₀ dt τ j.succ - scaledNode t₀ dt τ j.castSucc| ≤ dt := by
      rw [scaledNode_sub, abs_mul, abs_of_pos hdt, abs_of_nonneg (sub_nonneg.mpr (hτ j).1)]
      nlinarith [(hτ j).2]
    have heuler :
        ‖(scaledNode t₀ dt τ j.succ - scaledNode t₀ dt τ j.castSucc) •
          (f (scaledNode t₀ dt τ j.castSucc) (next j.castSucc) -
            f (scaledNode t₀ dt τ j.castSucc) (prev j.castSucc))‖ ≤
          dt * L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ + Eprev) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hlip :
          ‖f (scaledNode t₀ dt τ j.castSucc) (next j.castSucc) -
            f (scaledNode t₀ dt τ j.castSucc) (prev j.castSucc)‖ ≤
            L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ + Eprev) := by
        calc
          ‖f (scaledNode t₀ dt τ j.castSucc) (next j.castSucc) -
              f (scaledNode t₀ dt τ j.castSucc) (prev j.castSucc)‖
              ≤ L * ‖next j.castSucc - prev j.castSucc‖ := hf j.castSucc _ _
          _ ≤ L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ +
                ‖prev j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖) := by
                gcongr
                have htri : next j.castSucc - prev j.castSucc =
                    (next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)) -
                      (prev j.castSucc - x (scaledNode t₀ dt τ j.castSucc)) := by abel
                rw [htri]
                exact norm_sub_le _ _
          _ ≤ L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ + Eprev) := by
                gcongr
                exact norm_le_pi_norm (fun n ↦ prev n - x (scaledNode t₀ dt τ n)) j.castSucc
      calc
        |scaledNode t₀ dt τ j.succ - scaledNode t₀ dt τ j.castSucc| *
            ‖f (scaledNode t₀ dt τ j.castSucc) (next j.castSucc) -
              f (scaledNode t₀ dt τ j.castSucc) (prev j.castSucc)‖
            ≤ dt * (L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ + Eprev)) :=
              mul_le_mul hwidth hlip (norm_nonneg _) hdt.le
        _ = dt * L * (‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ + Eprev) := by ring
    have hint_split :
        ‖∫ t in scaledNode t₀ dt τ j.castSucc..scaledNode t₀ dt τ j.succ,
            (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t - f t (x t))‖ ≤
          dt * L * Λ * Eprev + R := by
      have hdecomp :
          (fun t ↦ Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
              (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t - f t (x t)) =
            fun t ↦
              (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t -
                Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t) +
              (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t - f t (x t)) := by
        funext t
        abel
      have hint1 :
          IntervalIntegrable
            (fun t ↦ Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t -
              Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t)
            MeasureTheory.volume (scaledNode t₀ dt τ j.castSucc) (scaledNode t₀ dt τ j.succ) :=
        ((Lagrange.contDiff_nodalReconstruct _ _ 0).continuous.sub
          (Lagrange.contDiff_nodalReconstruct _ _ 0).continuous).intervalIntegrable _ _
      have hint2 :
          IntervalIntegrable
            (fun t ↦ Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t - f t (x t))
            MeasureTheory.volume (scaledNode t₀ dt τ j.castSucc) (scaledNode t₀ dt τ j.succ) :=
        ((Lagrange.contDiff_nodalReconstruct _ _ 0).continuous.intervalIntegrable _ _).sub (hint j)
      rw [hdecomp, intervalIntegral.integral_add hint1 hint2]
      have hpert :
          ‖∫ t in scaledNode t₀ dt τ j.castSucc..scaledNode t₀ dt τ j.succ,
              (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t -
                Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t)‖ ≤
            dt * L * Λ * Eprev := by
        have hnode : ∀ n : Fin (M + 1),
            ‖f (scaledNode t₀ dt τ n) (prev n) -
              f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))‖ ≤ L * Eprev := fun n ↦
          (hf n _ _).trans (mul_le_mul_of_nonneg_left
            (norm_le_pi_norm (fun i ↦ prev i - x (scaledNode t₀ dt τ i)) n) hL)
        calc
          ‖∫ t in scaledNode t₀ dt τ j.castSucc..scaledNode t₀ dt τ j.succ,
              (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t -
                Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t)‖
              ≤ dt * subintervalLebesgue τ j * (L * Eprev) :=
                norm_intervalIntegral_nodalReconstruct_sub_le hdt (hτ j).1 hnode
          _ ≤ dt * Λ * (L * Eprev) := by
                gcongr
                exact subintervalLebesgue_le_maxSubintervalLebesgue τ j
          _ = dt * L * Λ * Eprev := by ring
      exact (norm_add_le _ _).trans (add_le_add hpert (hR j))
    have htri1 :
        ‖next j.succ - x (scaledNode t₀ dt τ j.succ)‖ ≤
          ‖next j.castSucc - x (scaledNode t₀ dt τ j.castSucc)‖ +
            ‖(scaledNode t₀ dt τ j.succ - scaledNode t₀ dt τ j.castSucc) •
              (f (scaledNode t₀ dt τ j.castSucc) (next j.castSucc) -
                f (scaledNode t₀ dt τ j.castSucc) (prev j.castSucc))‖ +
            ‖∫ t in scaledNode t₀ dt τ j.castSucc..scaledNode t₀ dt τ j.succ,
              (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
                  (fun n ↦ f (scaledNode t₀ dt τ n) (prev n)) t - f t (x t))‖ := by
      dsimp only [next]
      rw [hrec]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hgron := causleySeal_linear_recurrence_le (mul_nonneg hdt.le hL)
    (by positivity : 0 ≤ dt * L * (1 + Λ) * Eprev + R) hstep (Nat.le_of_lt_succ m.isLt)
  have ham : a (m : ℕ) = ‖next m - x (scaledNode t₀ dt τ m)‖ := by
    simp [a, Nat.le_of_lt_succ m.isLt]
  have ha0 : a 0 = ‖x₀ - x (scaledNode t₀ dt τ 0)‖ := by
    simp [a, next]
  rwa [ham, ha0] at hgron

/-- **Multi-sweep explicit SDC iteration error bound**: iterating `k` explicit Euler SDC sweeps
from an initial nodal profile `init` with exact initial value `x₀ = x (scaledNode t₀ dt τ 0)`
contracts the initial profile error by `q ^ k` plus the finite geometric accumulation of the
quadrature truncation error, where
`q = M * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))`. -/
theorem norm_explicitSweep_iterate_error_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ : Fin (M + 1) → ℝ} {f : ℝ → E → E} {t₀ dt L R : ℝ}
    {x₀ : E} {x : ℝ → E} (hdt : 0 < dt)
    (hτ : ∀ m : Fin M, τ m.castSucc ≤ τ m.succ ∧ τ m.succ - τ m.castSucc ≤ 1)
    (hL : 0 ≤ L)
    (hf : ∀ (n : Fin (M + 1)) (u v : E),
      ‖f (scaledNode t₀ dt τ n) u - f (scaledNode t₀ dt τ n) v‖ ≤ L * ‖u - v‖)
    (hpicard : ∀ m : Fin M,
      x (scaledNode t₀ dt τ m.succ) - x (scaledNode t₀ dt τ m.castSucc) =
        ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ, f t (x t))
    (hint : ∀ m : Fin M,
      IntervalIntegrable (fun t ↦ f t (x t)) MeasureTheory.volume
        (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ))
    (hR0 : 0 ≤ R)
    (hR : ∀ m : Fin M,
      ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
          (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t - f t (x t))‖ ≤ R)
    (hx₀ : x₀ = x (scaledNode t₀ dt τ 0)) (init : Fin (M + 1) → E) (k : ℕ) :
    ‖fun n ↦ (explicitSweep τ f t₀ dt x₀)^[k] init n - x (scaledNode t₀ dt τ n)‖ ≤
      ((M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))) ^ k *
        ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
      (M : ℝ) * (1 + dt * L) ^ (M - 1) * R *
        ∑ j ∈ Finset.range k,
          ((M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))) ^ j := by
  let C : ℝ := (M : ℝ) * (1 + dt * L) ^ (M - 1)
  let q : ℝ := C * (dt * L * (1 + maxSubintervalLebesgue τ))
  have hΛ : 0 ≤ maxSubintervalLebesgue τ := maxSubintervalLebesgue_nonneg fun m ↦ (hτ m).1
  have hC : 0 ≤ C := by positivity
  have hq : 0 ≤ q := by positivity
  have hstep : ∀ prev : Fin (M + 1) → E,
      ‖fun n ↦ explicitSweep τ f t₀ dt x₀ prev n - x (scaledNode t₀ dt τ n)‖ ≤
        q * ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + C * R := by
    intro prev
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
    have hm := norm_explicitSweep_error_le (x₀ := x₀) (prev := prev) hdt hτ hL hf hpicard hint
      hR0 hR m
    have hx₀_zero : ‖x₀ - x (scaledNode t₀ dt τ 0)‖ = 0 := by rw [hx₀, sub_self, norm_zero]
    rw [hx₀_zero, mul_zero, zero_add] at hm
    have hm_le : (m : ℝ) * (1 + dt * L) ^ ((m : ℕ) - 1) ≤ C := by
      have hmM : (m : ℕ) ≤ M := Nat.le_of_lt_succ m.isLt
      exact mul_le_mul (Nat.cast_le.mpr hmM)
        (pow_le_pow_right₀ (by nlinarith) (Nat.sub_le_sub_right hmM 1))
        (by positivity) (Nat.cast_nonneg M)
    have hfac : 0 ≤ dt * L * (1 + maxSubintervalLebesgue τ) *
        ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + R := by positivity
    calc
      ‖explicitSweep τ f t₀ dt x₀ prev m - x (scaledNode t₀ dt τ m)‖
          ≤ (m : ℝ) * (1 + dt * L) ^ ((m : ℕ) - 1) *
              (dt * L * (1 + maxSubintervalLebesgue τ) *
                ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + R) := hm
      _ ≤ C * (dt * L * (1 + maxSubintervalLebesgue τ) *
              ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + R) :=
            mul_le_mul_of_nonneg_right hm_le hfac
      _ = q * ‖fun n ↦ prev n - x (scaledNode t₀ dt τ n)‖ + C * R := by simp only [q]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hsum_step :
        q * (C * R * ∑ j ∈ Finset.range k, q ^ j) + C * R =
          C * R * ∑ j ∈ Finset.range (k + 1), q ^ j := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one,
        show ∑ j ∈ Finset.range k, q ^ (j + 1) = q * ∑ j ∈ Finset.range k, q ^ j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' q j]
      ring
    calc
      ‖fun n ↦ explicitSweep τ f t₀ dt x₀ ((explicitSweep τ f t₀ dt x₀)^[k] init) n -
          x (scaledNode t₀ dt τ n)‖
          ≤ q * ‖fun n ↦ (explicitSweep τ f t₀ dt x₀)^[k] init n -
              x (scaledNode t₀ dt τ n)‖ + C * R := hstep _
      _ ≤ q * (q ^ k * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
              C * R * ∑ j ∈ Finset.range k, q ^ j) + C * R := by gcongr
      _ = q ^ (k + 1) * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
            (q * (C * R * ∑ j ∈ Finset.range k, q ^ j) + C * R) := by rw [pow_succ']; ring
      _ = q ^ (k + 1) * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
            C * R * ∑ j ∈ Finset.range (k + 1), q ^ j := by rw [hsum_step]

/-- Closed-form multi-sweep explicit SDC contraction bound when the per-sweep amplification factor
`q = M * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))` satisfies `q < 1`. -/
theorem norm_explicitSweep_iterate_error_le_of_lt_one {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {τ : Fin (M + 1) → ℝ} {f : ℝ → E → E} {t₀ dt L R : ℝ}
    {x₀ : E} {x : ℝ → E} (hdt : 0 < dt)
    (hτ : ∀ m : Fin M, τ m.castSucc ≤ τ m.succ ∧ τ m.succ - τ m.castSucc ≤ 1)
    (hL : 0 ≤ L)
    (hf : ∀ (n : Fin (M + 1)) (u v : E),
      ‖f (scaledNode t₀ dt τ n) u - f (scaledNode t₀ dt τ n) v‖ ≤ L * ‖u - v‖)
    (hpicard : ∀ m : Fin M,
      x (scaledNode t₀ dt τ m.succ) - x (scaledNode t₀ dt τ m.castSucc) =
        ∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ, f t (x t))
    (hint : ∀ m : Fin M,
      IntervalIntegrable (fun t ↦ f t (x t)) MeasureTheory.volume
        (scaledNode t₀ dt τ m.castSucc) (scaledNode t₀ dt τ m.succ))
    (hR0 : 0 ≤ R)
    (hR : ∀ m : Fin M,
      ‖∫ t in scaledNode t₀ dt τ m.castSucc..scaledNode t₀ dt τ m.succ,
        (Lagrange.nodalReconstruct (scaledNode t₀ dt τ)
          (fun n ↦ f (scaledNode t₀ dt τ n) (x (scaledNode t₀ dt τ n))) t - f t (x t))‖ ≤ R)
    (hx₀ : x₀ = x (scaledNode t₀ dt τ 0))
    (hq : (M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ)) < 1)
    (init : Fin (M + 1) → E) (k : ℕ) :
    ‖fun n ↦ (explicitSweep τ f t₀ dt x₀)^[k] init n - x (scaledNode t₀ dt τ n)‖ ≤
      ((M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))) ^ k *
        ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
      (M : ℝ) * (1 + dt * L) ^ (M - 1) * R /
        (1 - (M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))) := by
  let q : ℝ := (M : ℝ) * (1 + dt * L) ^ (M - 1) * (dt * L * (1 + maxSubintervalLebesgue τ))
  have hΛ : 0 ≤ maxSubintervalLebesgue τ := maxSubintervalLebesgue_nonneg fun m ↦ (hτ m).1
  have hq0 : 0 ≤ q := by positivity
  have hsum : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    have h1q : 0 < 1 - q := sub_pos.mpr hq
    calc
      (1 - q ^ k) * (1 - q)⁻¹ ≤ 1 * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 k)) (inv_nonneg.mpr h1q.le)
      _ = (1 - q)⁻¹ := one_mul _
  have hiter := norm_explicitSweep_iterate_error_le hdt hτ hL hf hpicard hint hR0 hR hx₀ init k
  calc
    ‖fun n ↦ (explicitSweep τ f t₀ dt x₀)^[k] init n - x (scaledNode t₀ dt τ n)‖
        ≤ q ^ k * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
            (M : ℝ) * (1 + dt * L) ^ (M - 1) * R * ∑ j ∈ Finset.range k, q ^ j := hiter
    _ ≤ q ^ k * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
            (M : ℝ) * (1 + dt * L) ^ (M - 1) * R * (1 - q)⁻¹ := by gcongr
    _ = q ^ k * ‖fun n ↦ init n - x (scaledNode t₀ dt τ n)‖ +
            (M : ℝ) * (1 + dt * L) ^ (M - 1) * R / (1 - q) := by rw [div_eq_mul_inv]

end ConvergenceBounds

/-! ### Nontrivial concrete witnesses on the 2-node Lobatto (trapezoidal) grid -/

section Witnesses

private theorem eval_basis_trapezoidal_zero (s : ℝ) :
    (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval s = 1 - s := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp only [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  ring

private theorem eval_basis_trapezoidal_one (s : ℝ) :
    (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval s = s := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  ring

/-- The first trapezoidal quadrature weight on `![0, 1]` equals `1 / 2`. -/
theorem quadWeight_trapezoidal_zero : quadWeight ![(0 : ℝ), 1] 0 0 = 1 / 2 := by
  rw [quadWeight_apply]
  change ∫ s in (0 : ℝ)..1, (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval s = 1 / 2
  simp_rw [eval_basis_trapezoidal_zero]
  rw [intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- The second trapezoidal quadrature weight on `![0, 1]` equals `1 / 2`. -/
theorem quadWeight_trapezoidal_one : quadWeight ![(0 : ℝ), 1] 0 1 = 1 / 2 := by
  rw [quadWeight_apply]
  change ∫ s in (0 : ℝ)..1, (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval s = 1 / 2
  simp_rw [eval_basis_trapezoidal_one]
  rw [integral_id]
  norm_num

/-- The subinterval Lebesgue constant of the 2-node Lobatto grid `![0, 1]` equals `1`. -/
theorem subintervalLebesgue_trapezoidal : subintervalLebesgue ![(0 : ℝ), 1] 0 = 1 := by
  rw [subintervalLebesgue_apply, Fin.sum_univ_two]
  change (∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval s|) +
      (∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval s|) = 1
  have hint0 :
      ∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval s| = 1 / 2 := by
    have hcongr :
        ∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval s| =
          ∫ s in (0 : ℝ)..1, (1 - s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [eval_basis_trapezoidal_zero, abs_of_nonneg (by linarith [hs.2])]
    rw [hcongr, intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hint1 :
      ∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval s| = 1 / 2 := by
    have hcongr :
        ∫ s in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval s| =
          ∫ s in (0 : ℝ)..1, s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [eval_basis_trapezoidal_one, abs_of_nonneg hs.1]
    rw [hcongr, integral_id]
    norm_num
  rw [hint0, hint1]
  norm_num

/-- The maximum subinterval Lebesgue constant of the 2-node Lobatto grid `![0, 1]` equals `1`. -/
theorem maxSubintervalLebesgue_trapezoidal : maxSubintervalLebesgue ![(0 : ℝ), 1] = 1 := by
  rw [maxSubintervalLebesgue_eq_sup' Nat.zero_lt_one]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun m _ ↦ ?_
    fin_cases m
    exact subintervalLebesgue_trapezoidal.le
  · exact subintervalLebesgue_trapezoidal.symm.trans_le
      (Finset.le_sup' (subintervalLebesgue ![(0 : ℝ), 1]) (Finset.mem_univ 0))

/-- Under the identically zero vector field `f t y = 0`, an explicit SDC sweep propagates the
initial state `x₀` constantly across every collocation node regardless of `prev`. -/
theorem explicitSweep_zero_field {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : Fin (M + 1) → ℝ) (t₀ dt : ℝ) (x₀ : E) (prev : Fin (M + 1) → E) (n : Fin (M + 1)) :
    explicitSweep τ (fun _ _ ↦ (0 : E)) t₀ dt x₀ prev n = x₀ := by
  induction n using Fin.induction with
  | zero => exact explicitSweep_zero τ (fun _ _ ↦ 0) t₀ dt x₀ prev
  | succ m ih =>
    rw [explicitSweep_succ, ih]
    simp

/-- Nontrivial sweep witness on `ℝ`: with `f t y = 0` and initial value `x₀ = 1 ≠ 0`,
`explicitSweep` on `![0, 1]` propagates the nonzero initial error `1` to the final node. -/
theorem explicitSweep_trapezoidal_zero_field_one_ne_zero (t₀ dt : ℝ) (prev : Fin 2 → ℝ) :
    explicitSweep ![(0 : ℝ), 1] (fun _ _ ↦ (0 : ℝ)) t₀ dt 1 prev 1 ≠ 0 := by
  rw [explicitSweep_zero_field]
  exact one_ne_zero

/-- Exact zero witness on `ℝ`: with `f t y = 0` and exact initial value `x₀ = 0`, `explicitSweep`
on `![0, 1]` returns `0` at every node. -/
theorem explicitSweep_trapezoidal_zero_field_zero (t₀ dt : ℝ) (prev : Fin 2 → ℝ) (n : Fin 2) :
    explicitSweep ![(0 : ℝ), 1] (fun _ _ ↦ (0 : ℝ)) t₀ dt 0 prev n = 0 :=
  explicitSweep_zero_field ![(0 : ℝ), 1] t₀ dt 0 prev n

end Witnesses

end SpectralDeferredCorrection
