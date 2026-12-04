module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Kernel Contractions and Approximate-Solver Neumann Series

This module develops two closely related contraction principles for linear equations:

1. **Abstract approximate-solver Neumann series**: Given continuous linear operators
   `A = A₁ + A₂ : Y →L[𝕜] X`, an approximate right inverse `S₁ : X →L[𝕜] Y` satisfying
   `A₁ ∘ S₁ = id`, and residual `R = A₂ ∘ S₁ : X →L[𝕜] X` (or generally `A (S₁ g) = g + R g`),
   the alternating Neumann terms `approxNeumannTerm S₁ R f n = S₁ (((-R) ^ n) f)` telescope to
   `f - ((-R) ^ N) f` under `A`. Whenever `R` is a contraction (`‖R‖ < 1`, or `‖R g‖ ≤ k * ‖g‖`
   with `0 ≤ k < 1`) and `Y` is complete, the series converges to a solution `φ` of `A φ = f` with
   explicit norm bound `‖φ‖ ≤ ‖S₁‖ * (1 - k)⁻¹ * ‖f‖`.
2. **Weighted `L^∞` spaces and integral kernel contractions**: For a positive weight `θ : α → ℝ`
   on a measure space `(α, μ)` and a kernel operator `(kernelOp μ R f) y = ∫ x, R x y • f x ∂μ`,
   we establish unweighted `L^∞` and weighted `L^∞(θ)` kernel contraction bounds, together with
   existence and uniqueness of solutions to the second-kind integral equation
   `φ + kernelOp μ R φ = g` via dominated convergence for the alternating kernel Neumann series.
3. **Examples and sharpness remarks**: We verify the unweighted `L^∞` and weighted `L^∞(θ)`
   contraction bounds and existence of solutions on `ℝ` for the convolution kernel
   `R x y = (1 / 4) * exp (-|x - y|)` with exponential weight `θ x = exp (x / 2)`, show sharpness
   at the boundary `k = 1` where the kernel Neumann series diverges, and show that positive-sign
   iteration fails `A φ = f` for `A = A₁ + A₂`.
-/

public section

namespace IntegralEquation

open MeasureTheory Filter Topology

/-! ### Abstract Approximate-Solver Neumann Series -/

section ApproximateSolver

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The `n`-th term `S₁ (((-R) ^ n) f)` of the alternating Neumann series associated with an
approximate right inverse `S₁` and residual operator `R`. -/
def approxNeumannTerm (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (f : X) (n : ℕ) : Y :=
  S₁ (((-R) ^ n) f)

/-- Unfolding identity for `approxNeumannTerm`. -/
theorem approxNeumannTerm_def :
    @approxNeumannTerm 𝕜 _ X Y _ _ _ _ =
      fun S₁ R f n ↦ S₁ (((-R) ^ n) f) := by
  rfl

/-- Pointwise evaluation of `approxNeumannTerm`. -/
@[simp]
theorem approxNeumannTerm_apply (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (f : X) (n : ℕ) :
    approxNeumannTerm S₁ R f n = S₁ (((-R) ^ n) f) := by
  rfl

/-- The zeroth term of the alternating approximate-solver Neumann series is `S₁ f`. -/
theorem approxNeumannTerm_zero (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (f : X) :
    approxNeumannTerm S₁ R f 0 = S₁ f := by
  simp [approxNeumannTerm_apply]

/-- Recurrence for the `(n + 1)`-st term of the alternating approximate-solver Neumann series. -/
theorem approxNeumannTerm_succ (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (f : X) (n : ℕ) :
    approxNeumannTerm S₁ R f (n + 1) = S₁ (-R (((-R) ^ n) f)) := by
  simp [approxNeumannTerm_apply, pow_succ']

/-- Telescoping identity for partial sums of the alternating Neumann series whenever
`A (S₁ g) = g + R g` for all `g`. -/
theorem approxNeumann_partialSum_apply (A : Y →L[𝕜] X) (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X)
    (hAS : ∀ g : X, A (S₁ g) = g + R g) (f : X) (N : ℕ) :
    A (∑ n ∈ Finset.range N, approxNeumannTerm S₁ R f n) = f - ((-R) ^ N) f := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, approxNeumannTerm_apply, hAS]
    have hpow : ((-R) ^ (N + 1)) f = -R (((-R) ^ N) f) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    abel

/-- Telescoping identity for partial sums when `A = A₁ + A₂`, `A₁ ∘ S₁ = id`, and `R = A₂ ∘ S₁`. -/
theorem approxNeumann_partialSum_of_split (A A₁ A₂ : Y →L[𝕜] X) (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X)
    (hA : A = A₁ + A₂) (hA₁ : A₁.comp S₁ = ContinuousLinearMap.id 𝕜 X) (hR : A₂.comp S₁ = R)
    (f : X) (N : ℕ) :
    A (∑ n ∈ Finset.range N, approxNeumannTerm S₁ R f n) = f - ((-R) ^ N) f := by
  apply approxNeumann_partialSum_apply
  intro g
  have h1 : A₁ (S₁ g) = g := by
    have := DFunLike.congr_fun hA₁ g
    simpa using this
  have h2 : A₂ (S₁ g) = R g := by
    have := DFunLike.congr_fun hR g
    simpa using this
  simp [hA, h1, h2]

/-- Geometric norm bound on iterates `((-R) ^ n) f` from an operator bound `‖R g‖ ≤ k * ‖g‖`. -/
theorem norm_neg_pow_apply_le (R : X →L[𝕜] X) {k : ℝ} (hk0 : 0 ≤ k)
    (hR : ∀ g : X, ‖R g‖ ≤ k * ‖g‖) (f : X) (n : ℕ) :
    ‖((-R) ^ n) f‖ ≤ k ^ n * ‖f‖ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hpow : ((-R) ^ (n + 1)) f = -R (((-R) ^ n) f) := by
      rw [pow_succ']
      rfl
    rw [hpow, norm_neg, pow_succ']
    calc
      ‖R (((-R) ^ n) f)‖ ≤ k * ‖((-R) ^ n) f‖ := hR _
      _ ≤ k * (k ^ n * ‖f‖) := mul_le_mul_of_nonneg_left ih hk0
      _ = k * k ^ n * ‖f‖ := by ring

/-- Geometric norm bound on each term `approxNeumannTerm S₁ R f n`. -/
theorem norm_approxNeumannTerm_le (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) {k : ℝ} (hk0 : 0 ≤ k)
    (hR : ∀ g : X, ‖R g‖ ≤ k * ‖g‖) (f : X) (n : ℕ) :
    ‖approxNeumannTerm S₁ R f n‖ ≤ ‖S₁‖ * k ^ n * ‖f‖ := by
  rw [approxNeumannTerm_apply]
  calc
    ‖S₁ (((-R) ^ n) f)‖ ≤ ‖S₁‖ * ‖((-R) ^ n) f‖ := S₁.le_opNorm _
    _ ≤ ‖S₁‖ * (k ^ n * ‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_neg_pow_apply_le R hk0 hR f n) (norm_nonneg S₁)
    _ = ‖S₁‖ * k ^ n * ‖f‖ := by ring

/-- Summability of the alternating approximate-solver Neumann series under a contraction bound
`‖R g‖ ≤ k * ‖g‖` with `0 ≤ k < 1`. -/
theorem summable_approxNeumannTerm_of_bound [CompleteSpace Y] (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR : ∀ g : X, ‖R g‖ ≤ k * ‖g‖) (f : X) :
    Summable (approxNeumannTerm S₁ R f) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖S₁‖ * ‖f‖ * k ^ n) :=
    (summable_geometric_of_lt_one hk0 hk1).mul_left (‖S₁‖ * ‖f‖)
  refine Summable.of_norm_bounded hgeom (fun n ↦ ?_)
  calc
    ‖approxNeumannTerm S₁ R f n‖ ≤ ‖S₁‖ * k ^ n * ‖f‖ :=
      norm_approxNeumannTerm_le S₁ R hk0 hR f n
    _ = ‖S₁‖ * ‖f‖ * k ^ n := by ring

/-- Summability of the alternating approximate-solver Neumann series when `‖R‖ < 1`. -/
theorem summable_approxNeumannTerm [CompleteSpace Y] (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X)
    (hR : ‖R‖ < 1) (f : X) :
    Summable (approxNeumannTerm S₁ R f) :=
  summable_approxNeumannTerm_of_bound S₁ R (norm_nonneg R) hR (fun g ↦ R.le_opNorm g) f

/-- Convergence, exact solution identity `A φ = f`, and explicit norm estimate for the
alternating approximate-solver Neumann series whenever `A (S₁ g) = g + R g` and
`‖R g‖ ≤ k * ‖g‖` with `0 ≤ k < 1`. -/
theorem approxNeumann_solution_of_apply [CompleteSpace Y] (A : Y →L[𝕜] X)
    (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (hAS : ∀ g : X, A (S₁ g) = g + R g)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR : ∀ g : X, ‖R g‖ ≤ k * ‖g‖) (f : X) :
    let φ := ∑' n, approxNeumannTerm S₁ R f n
    Summable (approxNeumannTerm S₁ R f) ∧ A φ = f ∧ ‖φ‖ ≤ ‖S₁‖ * (1 - k)⁻¹ * ‖f‖ := by
  intro φ
  have hsum : Summable (approxNeumannTerm S₁ R f) :=
    summable_approxNeumannTerm_of_bound S₁ R hk0 hk1 hR f
  have hnorm_sum : Summable (fun n ↦ ‖approxNeumannTerm S₁ R f n‖) := by
    have hgeom : Summable (fun n : ℕ ↦ ‖S₁‖ * ‖f‖ * k ^ n) :=
      (summable_geometric_of_lt_one hk0 hk1).mul_left (‖S₁‖ * ‖f‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    calc
      ‖approxNeumannTerm S₁ R f n‖ ≤ ‖S₁‖ * k ^ n * ‖f‖ :=
        norm_approxNeumannTerm_le S₁ R hk0 hR f n
      _ = ‖S₁‖ * ‖f‖ * k ^ n := by ring
  have hAφ : A φ = f := by
    have hlim1 : Tendsto (fun N ↦ A (∑ n ∈ Finset.range N, approxNeumannTerm S₁ R f n))
        atTop (𝓝 (A φ)) :=
      (A.continuous.tendsto φ).comp hsum.hasSum.tendsto_sum_nat
    have hrem : Tendsto (fun N ↦ ((-R) ^ N) f) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ norm_neg_pow_apply_le R hk0 hR f N) ?_
      have hpow : Tendsto (fun N : ℕ ↦ k ^ N * ‖f‖) atTop (𝓝 (0 * ‖f‖)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const ‖f‖
      simpa using hpow
    have hlim2 : Tendsto (fun N ↦ A (∑ n ∈ Finset.range N, approxNeumannTerm S₁ R f n))
        atTop (𝓝 f) := by
      have heq : (fun N ↦ A (∑ n ∈ Finset.range N, approxNeumannTerm S₁ R f n)) =
          fun N ↦ f - ((-R) ^ N) f :=
        funext (approxNeumann_partialSum_apply A S₁ R hAS f)
      rw [heq]
      have hsub : Tendsto (fun N ↦ f - ((-R) ^ N) f) atTop (𝓝 (f - 0)) :=
        tendsto_const_nhds.sub hrem
      simpa using hsub
    exact tendsto_nhds_unique hlim1 hlim2
  have hbound : ‖φ‖ ≤ ‖S₁‖ * (1 - k)⁻¹ * ‖f‖ := by
    have hgeom : Summable (fun n : ℕ ↦ ‖S₁‖ * ‖f‖ * k ^ n) :=
      (summable_geometric_of_lt_one hk0 hk1).mul_left (‖S₁‖ * ‖f‖)
    calc
      ‖φ‖ ≤ ∑' n, ‖approxNeumannTerm S₁ R f n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n, ‖S₁‖ * ‖f‖ * k ^ n := by
        refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_) hgeom
        calc
          ‖approxNeumannTerm S₁ R f n‖ ≤ ‖S₁‖ * k ^ n * ‖f‖ :=
            norm_approxNeumannTerm_le S₁ R hk0 hR f n
          _ = ‖S₁‖ * ‖f‖ * k ^ n := by ring
      _ = ‖S₁‖ * ‖f‖ * ∑' n : ℕ, k ^ n := tsum_mul_left
      _ = ‖S₁‖ * ‖f‖ * (1 - k)⁻¹ := by rw [tsum_geometric_of_lt_one hk0 hk1]
      _ = ‖S₁‖ * (1 - k)⁻¹ * ‖f‖ := by ring
  exact ⟨hsum, hAφ, hbound⟩

/-- Convergence, exact solution identity `A φ = f`, and explicit norm estimate for the
alternating approximate-solver Neumann series under a contraction bound `‖R g‖ ≤ k * ‖g‖`. -/
theorem approxNeumann_solution_of_bound [CompleteSpace Y] (A A₁ A₂ : Y →L[𝕜] X)
    (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (hA : A = A₁ + A₂)
    (hA₁ : A₁.comp S₁ = ContinuousLinearMap.id 𝕜 X) (hR_eq : A₂.comp S₁ = R)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR : ∀ g : X, ‖R g‖ ≤ k * ‖g‖) (f : X) :
    let φ := ∑' n, approxNeumannTerm S₁ R f n
    Summable (approxNeumannTerm S₁ R f) ∧ A φ = f ∧ ‖φ‖ ≤ ‖S₁‖ * (1 - k)⁻¹ * ‖f‖ := by
  refine approxNeumann_solution_of_apply A S₁ R (fun g ↦ ?_) hk0 hk1 hR f
  have h1 : A₁ (S₁ g) = g := by
    have := DFunLike.congr_fun hA₁ g
    simpa using this
  have h2 : A₂ (S₁ g) = R g := by
    have := DFunLike.congr_fun hR_eq g
    simpa using this
  simp [hA, h1, h2]

/-- Convergence, exact solution identity `A φ = f`, and explicit norm estimate for the
alternating approximate-solver Neumann series when `‖R‖ < 1`. -/
theorem approxNeumann_solution [CompleteSpace Y] (A A₁ A₂ : Y →L[𝕜] X)
    (S₁ : X →L[𝕜] Y) (R : X →L[𝕜] X) (hA : A = A₁ + A₂)
    (hA₁ : A₁.comp S₁ = ContinuousLinearMap.id 𝕜 X) (hR_eq : A₂.comp S₁ = R)
    (hR : ‖R‖ < 1) (f : X) :
    let φ := ∑' n, approxNeumannTerm S₁ R f n
    Summable (approxNeumannTerm S₁ R f) ∧ A φ = f ∧ ‖φ‖ ≤ ‖S₁‖ * (1 - ‖R‖)⁻¹ * ‖f‖ :=
  approxNeumann_solution_of_bound A A₁ A₂ S₁ R hA hA₁ hR_eq (norm_nonneg R) hR
    (fun g ↦ R.le_opNorm g) f

end ApproximateSolver

/-! ### Weighted `L^∞` Spaces -/

section WeightedLinfty

variable {α : Type*} {E : Type*} [SeminormedAddCommGroup E]

/-- A function `f : α → E` belongs to the weighted `L^∞` space with weight `θ : α → ℝ` if there
exists `C : ℝ` such that `‖f x‖ ≤ C * θ x` for all `x`. -/
def MemWeightedLinfty (θ : α → ℝ) (f : α → E) : Prop :=
  ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C * θ x

/-- Unfolding identity for `MemWeightedLinfty`. -/
theorem memWeightedLinfty_def :
    @MemWeightedLinfty α E _ = fun θ f ↦ ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C * θ x := by
  rfl

/-- Characterization of `MemWeightedLinfty`. -/
theorem memWeightedLinfty_iff (θ : α → ℝ) (f : α → E) :
    MemWeightedLinfty θ f ↔ ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C * θ x :=
  Iff.rfl

/-- The zero function belongs to every weighted `L^∞` space. -/
theorem memWeightedLinfty_zero (θ : α → ℝ) : MemWeightedLinfty θ (0 : α → E) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Closure of `MemWeightedLinfty` under addition. -/
theorem MemWeightedLinfty.add {θ : α → ℝ} {f g : α → E}
    (hf : MemWeightedLinfty θ f) (hg : MemWeightedLinfty θ g) :
    MemWeightedLinfty θ (f + g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨Cf + Cg, fun x ↦ ?_⟩
  calc
    ‖(f + g) x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le (f x) (g x)
    _ ≤ Cf * θ x + Cg * θ x := add_le_add (hCf x) (hCg x)
    _ = (Cf + Cg) * θ x := by ring

/-- Closure of `MemWeightedLinfty` under negation. -/
theorem MemWeightedLinfty.neg {θ : α → ℝ} {f : α → E} (hf : MemWeightedLinfty θ f) :
    MemWeightedLinfty θ (-f) := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun x ↦ by simpa using hC x⟩

/-- Closure of `MemWeightedLinfty` under subtraction. -/
theorem MemWeightedLinfty.sub {θ : α → ℝ} {f g : α → E}
    (hf : MemWeightedLinfty θ f) (hg : MemWeightedLinfty θ g) :
    MemWeightedLinfty θ (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Closure of `MemWeightedLinfty` under scalar multiplication. -/
theorem MemWeightedLinfty.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {θ : α → ℝ} {f : α → E} (c : 𝕜) (hf : MemWeightedLinfty θ f) :
    MemWeightedLinfty θ (c • f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨‖c‖ * C, fun x ↦ ?_⟩
  calc
    ‖(c • f) x‖ = ‖c‖ * ‖f x‖ := norm_smul c (f x)
    _ ≤ ‖c‖ * (C * θ x) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
    _ = ‖c‖ * C * θ x := by ring

/-- Monotonicity of `MemWeightedLinfty` in the weight function. -/
theorem MemWeightedLinfty.mono_weight {θ₁ θ₂ : α → ℝ} {f : α → E}
    (hθ₁ : ∀ x, 0 ≤ θ₁ x) (hθ : ∀ x, θ₁ x ≤ θ₂ x) (hf : MemWeightedLinfty θ₁ f) :
    MemWeightedLinfty θ₂ f := by
  rcases hf with ⟨C, hC⟩
  refine ⟨max C 0, fun x ↦ ?_⟩
  calc
    ‖f x‖ ≤ C * θ₁ x := hC x
    _ ≤ max C 0 * θ₁ x := mul_le_mul_of_nonneg_right (le_max_left C 0) (hθ₁ x)
    _ ≤ max C 0 * θ₂ x := mul_le_mul_of_nonneg_left (hθ x) (le_max_right C 0)

/-- Monotonicity of `MemWeightedLinfty` under pointwise norm domination. -/
theorem MemWeightedLinfty.mono_norm {θ : α → ℝ} {f g : α → E}
    (hfg : ∀ x, ‖g x‖ ≤ ‖f x‖) (hf : MemWeightedLinfty θ f) :
    MemWeightedLinfty θ g := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun x ↦ (hfg x).trans (hC x)⟩

/-- The weighted `L^∞` seminorm `sup_x ‖f x‖ / θ x` (which equals `0` on empty domains by
`Real.sSup_empty`). -/
noncomputable def weightedLinftyNorm (θ : α → ℝ) (f : α → E) : ℝ :=
  sSup (Set.range fun x : α ↦ ‖f x‖ / θ x)

/-- Unfolding identity for `weightedLinftyNorm`. -/
theorem weightedLinftyNorm_def :
    @weightedLinftyNorm α E _ = fun θ f ↦ sSup (Set.range fun x : α ↦ ‖f x‖ / θ x) := by
  rfl

/-- Evaluation formula for `weightedLinftyNorm`. -/
theorem weightedLinftyNorm_apply (θ : α → ℝ) (f : α → E) :
    weightedLinftyNorm θ f = sSup (Set.range fun x : α ↦ ‖f x‖ / θ x) := by
  rfl

/-- Nonnegativity of `weightedLinftyNorm` for every nonnegative weight `θ`. -/
theorem weightedLinftyNorm_nonneg {θ : α → ℝ} (hθ : ∀ x, 0 ≤ θ x) (f : α → E) :
    0 ≤ weightedLinftyNorm θ f := by
  rw [weightedLinftyNorm_apply]
  apply Real.sSup_nonneg
  rintro _ ⟨x, rfl⟩
  exact div_nonneg (norm_nonneg _) (hθ x)

/-- Pointwise bound `‖f x‖ ≤ weightedLinftyNorm θ f * θ x` for `f ∈ L^∞(θ)`. -/
theorem norm_le_weightedLinftyNorm_mul {θ : α → ℝ} (hθ : ∀ x, 0 < θ x) {f : α → E}
    (hf : MemWeightedLinfty θ f) (x : α) :
    ‖f x‖ ≤ weightedLinftyNorm θ f * θ x := by
  rcases hf with ⟨C, hC⟩
  have hbdd : BddAbove (Set.range fun y : α ↦ ‖f y‖ / θ y) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (div_le_iff₀ (hθ y)).2 (hC y)
  have hle : ‖f x‖ / θ x ≤ weightedLinftyNorm θ f := by
    rw [weightedLinftyNorm_apply]
    exact le_csSup hbdd ⟨x, rfl⟩
  exact (div_le_iff₀ (hθ x)).1 hle

/-- Upper bound criterion for `weightedLinftyNorm`. -/
theorem weightedLinftyNorm_le {θ : α → ℝ} (hθ : ∀ x, 0 < θ x) {f : α → E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : α, ‖f x‖ ≤ C * θ x) :
    weightedLinftyNorm θ f ≤ C := by
  rw [weightedLinftyNorm_apply]
  apply Real.sSup_le _ hC
  rintro _ ⟨x, rfl⟩
  exact (div_le_iff₀ (hθ x)).2 (h x)

/-- The weighted `L^∞` norm of the zero function is zero. -/
@[simp]
theorem weightedLinftyNorm_zero (θ : α → ℝ) : weightedLinftyNorm θ (0 : α → E) = 0 := by
  rw [weightedLinftyNorm_apply]
  by_cases hα : Nonempty α
  · have hrange : (Set.range fun x : α ↦ ‖(0 : α → E) x‖ / θ x) = {0} := by
      ext r
      simp only [Set.mem_range, Pi.zero_apply, norm_zero, zero_div, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hr ↦ ⟨hα.some, hr.symm⟩⟩
    rw [hrange, csSup_singleton]
  · have hrange : (Set.range fun x : α ↦ ‖(0 : α → E) x‖ / θ x) = ∅ := by
      ext r
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact (hα ⟨x⟩).elim
    rw [hrange, Real.sSup_empty]

/-- Invariance of `weightedLinftyNorm` under negation. -/
@[simp]
theorem weightedLinftyNorm_neg (θ : α → ℝ) (f : α → E) :
    weightedLinftyNorm θ (-f) = weightedLinftyNorm θ f := by
  simp only [weightedLinftyNorm_apply, Pi.neg_apply, norm_neg]

/-- Triangle inequality for `weightedLinftyNorm`. -/
theorem weightedLinftyNorm_add_le {θ : α → ℝ} (hθ : ∀ x, 0 < θ x) {f g : α → E}
    (hf : MemWeightedLinfty θ f) (hg : MemWeightedLinfty θ g) :
    weightedLinftyNorm θ (f + g) ≤ weightedLinftyNorm θ f + weightedLinftyNorm θ g := by
  have hθ0 : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  refine weightedLinftyNorm_le hθ
    (add_nonneg (weightedLinftyNorm_nonneg hθ0 f) (weightedLinftyNorm_nonneg hθ0 g)) (fun x ↦ ?_)
  calc
    ‖(f + g) x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le (f x) (g x)
    _ ≤ weightedLinftyNorm θ f * θ x + weightedLinftyNorm θ g * θ x :=
      add_le_add (norm_le_weightedLinftyNorm_mul hθ hf x) (norm_le_weightedLinftyNorm_mul hθ hg x)
    _ = (weightedLinftyNorm θ f + weightedLinftyNorm θ g) * θ x := by ring

/-- Homogeneity of `weightedLinftyNorm` under scalar multiplication. -/
theorem weightedLinftyNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {θ : α → ℝ} (hθ : ∀ x, 0 < θ x) {f : α → E}
    (hf : MemWeightedLinfty θ f) (c : 𝕜) :
    weightedLinftyNorm θ (c • f) = ‖c‖ * weightedLinftyNorm θ f := by
  have hθ0 : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  by_cases hc : c = 0
  · subst hc
    simp
  · apply le_antisymm
    · refine weightedLinftyNorm_le hθ
        (mul_nonneg (norm_nonneg c) (weightedLinftyNorm_nonneg hθ0 f)) (fun x ↦ ?_)
      calc
        ‖(c • f) x‖ = ‖c‖ * ‖f x‖ := norm_smul c (f x)
        _ ≤ ‖c‖ * (weightedLinftyNorm θ f * θ x) :=
          mul_le_mul_of_nonneg_left (norm_le_weightedLinftyNorm_mul hθ hf x) (norm_nonneg c)
        _ = ‖c‖ * weightedLinftyNorm θ f * θ x := by ring
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
      rw [← le_div_iff₀' hcpos]
      refine weightedLinftyNorm_le hθ
        (div_nonneg (weightedLinftyNorm_nonneg hθ0 (c • f)) hcpos.le) (fun x ↦ ?_)
      have hcf : ‖c‖ * ‖f x‖ ≤ weightedLinftyNorm θ (c • f) * θ x := by
        simpa [norm_smul] using norm_le_weightedLinftyNorm_mul hθ (hf.smul c) x
      calc
        ‖f x‖ = ‖c‖⁻¹ * (‖c‖ * ‖f x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
        _ ≤ ‖c‖⁻¹ * (weightedLinftyNorm θ (c • f) * θ x) :=
          mul_le_mul_of_nonneg_left hcf (inv_nonneg.2 hcpos.le)
        _ = weightedLinftyNorm θ (c • f) / ‖c‖ * θ x := by ring

/-- Monotonicity of `weightedLinftyNorm` under pointwise norm domination. -/
theorem weightedLinftyNorm_mono_norm {θ : α → ℝ} (hθ : ∀ x, 0 < θ x) {f g : α → E}
    (hf : MemWeightedLinfty θ f) (hfg : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    weightedLinftyNorm θ g ≤ weightedLinftyNorm θ f := by
  refine weightedLinftyNorm_le hθ (weightedLinftyNorm_nonneg (fun x ↦ (hθ x).le) f) (fun x ↦ ?_)
  exact (hfg x).trans (norm_le_weightedLinftyNorm_mul hθ hf x)

end WeightedLinfty

/-! ### Integral Kernel Operator and Weighted Contraction Bounds -/

section KernelOperator

variable {α : Type*} [MeasurableSpace α]
variable {𝕜 : Type*} [NormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Integral kernel operator `(kernelOp μ R f) y = ∫ x, R x y • f x ∂μ`. -/
noncomputable def kernelOp (μ : Measure α) (R : α → α → 𝕜) (f : α → E) (y : α) : E :=
  ∫ x, R x y • f x ∂μ

/-- Unfolding identity for `kernelOp`. -/
theorem kernelOp_def :
    @kernelOp α _ 𝕜 _ E _ _ _ = fun μ R f y ↦ ∫ x, R x y • f x ∂μ := by
  rfl

/-- Pointwise evaluation of `kernelOp`. -/
@[simp]
theorem kernelOp_apply (μ : Measure α) (R : α → α → 𝕜) (f : α → E) (y : α) :
    kernelOp μ R f y = ∫ x, R x y • f x ∂μ := by
  rfl

/-- Scalar evaluation of `kernelOp` as an integral of a product. -/
theorem kernelOp_apply_mul [NormedSpace ℝ 𝕜] (μ : Measure α) (R : α → α → 𝕜) (f : α → 𝕜)
    (y : α) :
    kernelOp μ R f y = ∫ x, R x y * f x ∂μ := by
  rfl

/-- Action of `kernelOp` on the zero function. -/
@[simp]
theorem kernelOp_zero (μ : Measure α) (R : α → α → 𝕜) :
    kernelOp μ R (0 : α → E) = 0 := by
  ext y
  simp [kernelOp_apply]

/-- Negation linearity of `kernelOp` at a point. -/
theorem kernelOp_neg_apply (μ : Measure α) (R : α → α → 𝕜) (f : α → E) (y : α) :
    kernelOp μ R (-f) y = -kernelOp μ R f y := by
  simp [kernelOp_apply, integral_neg]

/-- Negation linearity of `kernelOp`. -/
theorem kernelOp_neg (μ : Measure α) (R : α → α → 𝕜) (f : α → E) :
    kernelOp μ R (-f) = -kernelOp μ R f := by
  ext y
  exact kernelOp_neg_apply μ R f y

/-- Product strong measurability of `R` implies strong measurability of `kernelOp μ R u`
for any `AEStronglyMeasurable` function `u` over an `SFinite` measure `μ`. -/
theorem stronglyMeasurable_kernelOp_of_prod {μ : Measure α} [SFinite μ] {R : α → α → 𝕜}
    (hR : StronglyMeasurable (Function.uncurry R)) {u : α → E}
    (hu : AEStronglyMeasurable u μ) :
    StronglyMeasurable (kernelOp μ R u) := by
  have hmk : StronglyMeasurable (fun p : α × α ↦ Function.uncurry R p • hu.mk u p.1) :=
    hR.smul (hu.stronglyMeasurable_mk.comp_measurable measurable_fst)
  have hint : StronglyMeasurable (fun y : α ↦ ∫ x, R x y • hu.mk u x ∂μ) :=
    hmk.integral_prod_left
  have heq : kernelOp μ R u = fun y : α ↦ ∫ x, R x y • hu.mk u x ∂μ := by
    ext y
    rw [kernelOp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hu.ae_eq_mk] with x hx
    rw [hx]
  rw [heq]
  exact hint

omit [NormedSpace ℝ E] in
/-- Integrability of `x ↦ R x y • f x` when `R · y` is integrable and `f` is bounded and
`AEStronglyMeasurable`. -/
theorem integrable_kernel_smul_of_bounded {μ : Measure α} {R : α → α → 𝕜} {f : α → E} {y : α}
    {C : ℝ} (hR : Integrable (fun x ↦ R x y) μ) (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x ↦ R x y • f x) μ := by
  refine (hR.norm.mul_const C).mono' (hR.aestronglyMeasurable.smul hf_meas) ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hf_bdd x) (norm_nonneg _)

/-- Unweighted `L^∞` contraction bound for `kernelOp`. -/
theorem norm_kernelOp_le_of_bounded {μ : Measure α} {R : α → α → 𝕜} {f : α → E}
    {k C : ℝ} (hC : 0 ≤ C) (hR_int : ∀ y, Integrable (fun x ↦ R x y) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ ∂μ ≤ k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∀ x, ‖f x‖ ≤ C) (y : α) :
    ‖kernelOp μ R f y‖ ≤ k * C := by
  have hint : Integrable (fun x ↦ R x y • f x) μ :=
    integrable_kernel_smul_of_bounded (hR_int y) hf_meas hf_bdd
  calc
    ‖kernelOp μ R f y‖ ≤ ∫ x, ‖R x y • f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖R x y‖ * C ∂μ := by
      refine integral_mono hint.norm ((hR_int y).norm.mul_const C) (fun x ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hf_bdd x) (norm_nonneg _)
    _ = (∫ x, ‖R x y‖ ∂μ) * C := integral_mul_const C _
    _ ≤ k * C := mul_le_mul_of_nonneg_right (hR_bound y) hC

omit [NormedSpace ℝ E] in
/-- Integrability of `x ↦ R x y • f x` under the weighted integrability condition on `R` and
`MemWeightedLinfty θ f`. -/
theorem integrable_kernel_smul_of_weighted {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {f : α → E} {y : α}
    (hR_meas : AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hf_meas : AEStronglyMeasurable f μ) (hf : MemWeightedLinfty θ f) :
    Integrable (fun x ↦ R x y • f x) μ := by
  refine (hR_int.const_mul (weightedLinftyNorm θ f)).mono' (hR_meas.smul hf_meas) ?_
  filter_upwards with x
  rw [norm_smul]
  calc
    ‖R x y‖ * ‖f x‖ ≤ ‖R x y‖ * (weightedLinftyNorm θ f * θ x) :=
      mul_le_mul_of_nonneg_left (norm_le_weightedLinftyNorm_mul hθ hf x) (norm_nonneg _)
    _ = weightedLinftyNorm θ f * (‖R x y‖ * θ x) := by ring

/-- Pointwise weighted norm estimate for `kernelOp μ R f` under a weighted `L^∞(θ)` kernel
bound. -/
theorem norm_kernelOp_le_of_weighted {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {f : α → E} {k : ℝ} {y : α}
    (hR_meas : AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hf_meas : AEStronglyMeasurable f μ) (hf : MemWeightedLinfty θ f) :
    ‖kernelOp μ R f y‖ ≤ k * weightedLinftyNorm θ f * θ y := by
  have hθ0 : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  have hint : Integrable (fun x ↦ R x y • f x) μ :=
    integrable_kernel_smul_of_weighted hθ hR_meas hR_int hf_meas hf
  have hC : 0 ≤ weightedLinftyNorm θ f := weightedLinftyNorm_nonneg hθ0 f
  calc
    ‖kernelOp μ R f y‖ ≤ ∫ x, ‖R x y • f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, weightedLinftyNorm θ f * (‖R x y‖ * θ x) ∂μ := by
      refine integral_mono hint.norm (hR_int.const_mul (weightedLinftyNorm θ f)) (fun x ↦ ?_)
      rw [norm_smul]
      calc
        ‖R x y‖ * ‖f x‖ ≤ ‖R x y‖ * (weightedLinftyNorm θ f * θ x) :=
          mul_le_mul_of_nonneg_left (norm_le_weightedLinftyNorm_mul hθ hf x) (norm_nonneg _)
        _ = weightedLinftyNorm θ f * (‖R x y‖ * θ x) := by ring
    _ = weightedLinftyNorm θ f * ∫ x, ‖R x y‖ * θ x ∂μ := integral_const_mul _ _
    _ ≤ weightedLinftyNorm θ f * (k * θ y) := mul_le_mul_of_nonneg_left hR_bound hC
    _ = k * weightedLinftyNorm θ f * θ y := by ring

/-- Under a weighted `L^∞(θ)` kernel bound, `kernelOp μ R` maps `MemWeightedLinfty θ` into
itself. -/
theorem memWeightedLinfty_kernelOp {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {f : α → E} {k : ℝ}
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hf_meas : AEStronglyMeasurable f μ) (hf : MemWeightedLinfty θ f) :
    MemWeightedLinfty θ (kernelOp μ R f) :=
  ⟨k * weightedLinftyNorm θ f, fun y ↦
    norm_kernelOp_le_of_weighted hθ (hR_meas y) (hR_int y) (hR_bound y) hf_meas hf⟩

/-- Weighted `L^∞(θ)` contraction bound for `kernelOp`. -/
theorem weightedLinftyNorm_kernelOp_le {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {f : α → E} {k : ℝ} (hk0 : 0 ≤ k)
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hf_meas : AEStronglyMeasurable f μ) (hf : MemWeightedLinfty θ f) :
    weightedLinftyNorm θ (kernelOp μ R f) ≤ k * weightedLinftyNorm θ f := by
  refine weightedLinftyNorm_le hθ
    (mul_nonneg hk0 (weightedLinftyNorm_nonneg (fun x ↦ (hθ x).le) f)) (fun y ↦ ?_)
  exact norm_kernelOp_le_of_weighted hθ (hR_meas y) (hR_int y) (hR_bound y) hf_meas hf

/-! ### Neumann Series Solution of Second-Kind Integral Equations -/

/-- The `n`-th iterate `(-kernelOp μ R)^[n] g` in the alternating Neumann series for the
second-kind integral equation `φ + kernelOp μ R φ = g`. -/
noncomputable def kernelNeumannTerm (μ : Measure α) (R : α → α → 𝕜) (g : α → E) (n : ℕ) :
    α → E :=
  (fun u ↦ -kernelOp μ R u)^[n] g

/-- Unfolding identity for `kernelNeumannTerm`. -/
theorem kernelNeumannTerm_def :
    @kernelNeumannTerm α _ 𝕜 _ E _ _ _ =
      fun μ R g n ↦ (fun u ↦ -kernelOp μ R u)^[n] g := by
  rfl

/-- Pointwise evaluation formula for `kernelNeumannTerm`. -/
theorem kernelNeumannTerm_apply (μ : Measure α) (R : α → α → 𝕜) (g : α → E) (n : ℕ) (y : α) :
    kernelNeumannTerm μ R g n y = ((fun u ↦ -kernelOp μ R u)^[n] g) y := by
  rfl

/-- The zeroth kernel Neumann iterate is `g`. -/
@[simp]
theorem kernelNeumannTerm_zero (μ : Measure α) (R : α → α → 𝕜) (g : α → E) :
    kernelNeumannTerm μ R g 0 = g := by
  rfl

/-- Successor recurrence for `kernelNeumannTerm`. -/
@[simp]
theorem kernelNeumannTerm_succ (μ : Measure α) (R : α → α → 𝕜) (g : α → E) (n : ℕ) :
    kernelNeumannTerm μ R g (n + 1) = -kernelOp μ R (kernelNeumannTerm μ R g n) :=
  Function.iterate_succ_apply' (fun u ↦ -kernelOp μ R u) n g

private theorem kernelNeumannTerm_spec {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {g : α → E} {k : ℝ} (hk0 : 0 ≤ k)
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hK_meas : ∀ u : α → E, AEStronglyMeasurable u μ → MemWeightedLinfty θ u →
      AEStronglyMeasurable (kernelOp μ R u) μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg : MemWeightedLinfty θ g) (n : ℕ) :
    AEStronglyMeasurable (kernelNeumannTerm μ R g n) μ ∧
      MemWeightedLinfty θ (kernelNeumannTerm μ R g n) ∧
      ∀ y : α, ‖kernelNeumannTerm μ R g n y‖ ≤ k ^ n * weightedLinftyNorm θ g * θ y := by
  induction n with
  | zero =>
    refine ⟨hg_meas, hg, fun y ↦ ?_⟩
    simpa using norm_le_weightedLinftyNorm_mul hθ hg y
  | succ n ih =>
    rcases ih with ⟨hmeas_n, hmem_n, hbound_n⟩
    have hK_n : AEStronglyMeasurable (kernelOp μ R (kernelNeumannTerm μ R g n)) μ :=
      hK_meas _ hmeas_n hmem_n
    have hwn_le : weightedLinftyNorm θ (kernelNeumannTerm μ R g n) ≤
        k ^ n * weightedLinftyNorm θ g :=
      weightedLinftyNorm_le hθ
        (mul_nonneg (pow_nonneg hk0 n) (weightedLinftyNorm_nonneg (fun x ↦ (hθ x).le) g)) hbound_n
    refine ⟨?_, ?_, fun y ↦ ?_⟩
    · rw [kernelNeumannTerm_succ]
      exact hK_n.neg
    · rw [kernelNeumannTerm_succ]
      exact (memWeightedLinfty_kernelOp hθ hR_meas hR_int hR_bound hmeas_n hmem_n).neg
    · rw [kernelNeumannTerm_succ, Pi.neg_apply, norm_neg]
      have hstep := norm_kernelOp_le_of_weighted hθ (hR_meas y) (hR_int y) (hR_bound y)
        hmeas_n hmem_n
      calc
        ‖kernelOp μ R (kernelNeumannTerm μ R g n) y‖
            ≤ k * weightedLinftyNorm θ (kernelNeumannTerm μ R g n) * θ y := hstep
        _ ≤ k * (k ^ n * weightedLinftyNorm θ g) * θ y := by
          have hθy : 0 ≤ θ y := (hθ y).le
          gcongr
        _ = k ^ (n + 1) * weightedLinftyNorm θ g * θ y := by
          rw [pow_succ']
          ring

/-- Geometric weighted decay of the kernel Neumann iterates under a weighted `L^∞(θ)` kernel
bound. -/
theorem norm_kernelNeumannTerm_le {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {g : α → E} {k : ℝ} (hk0 : 0 ≤ k)
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hK_meas : ∀ u : α → E, AEStronglyMeasurable u μ → MemWeightedLinfty θ u →
      AEStronglyMeasurable (kernelOp μ R u) μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg : MemWeightedLinfty θ g) (n : ℕ) (y : α) :
    ‖kernelNeumannTerm μ R g n y‖ ≤ k ^ n * weightedLinftyNorm θ g * θ y :=
  (kernelNeumannTerm_spec hθ hk0 hR_meas hR_int hR_bound hK_meas hg_meas hg n).2.2 y

/-- Existence and weighted `L^∞(θ)` norm bound for the Neumann series solution of
`φ + kernelOp μ R φ = g` under a weighted `L^∞(θ)` contraction bound. -/
theorem kernelNeumann_solution_weighted [CompleteSpace E] {μ : Measure α} {θ : α → ℝ}
    (hθ : ∀ x, 0 < θ x) {R : α → α → 𝕜} {g : α → E} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hK_meas : ∀ u : α → E, AEStronglyMeasurable u μ → MemWeightedLinfty θ u →
      AEStronglyMeasurable (kernelOp μ R u) μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg : MemWeightedLinfty θ g) :
    let φ : α → E := fun y ↦ ∑' n, kernelNeumannTerm μ R g n y
    (∀ y, Summable (fun n ↦ kernelNeumannTerm μ R g n y)) ∧
      MemWeightedLinfty θ φ ∧
      weightedLinftyNorm θ φ ≤ (1 - k)⁻¹ * weightedLinftyNorm θ g ∧
      ∀ y, φ y + kernelOp μ R φ y = g y := by
  intro φ
  have hspec := kernelNeumannTerm_spec hθ hk0 hR_meas hR_int hR_bound hK_meas hg_meas hg
  have hC : 0 ≤ weightedLinftyNorm θ g := weightedLinftyNorm_nonneg (fun x ↦ (hθ x).le) g
  have hnorm_sum : ∀ y, Summable (fun n ↦ ‖kernelNeumannTerm μ R g n y‖) := by
    intro y
    have hgeom : Summable (fun n : ℕ ↦ (weightedLinftyNorm θ g * θ y) * k ^ n) :=
      (summable_geometric_of_lt_one hk0 hk1).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    calc
      ‖kernelNeumannTerm μ R g n y‖ ≤ k ^ n * weightedLinftyNorm θ g * θ y := (hspec n).2.2 y
      _ = weightedLinftyNorm θ g * θ y * k ^ n := by ring
  have hsum : ∀ y, Summable (fun n ↦ kernelNeumannTerm μ R g n y) :=
    fun y ↦ (hnorm_sum y).of_norm
  have hφ_bound : ∀ y, ‖φ y‖ ≤ (1 - k)⁻¹ * weightedLinftyNorm θ g * θ y := by
    intro y
    have hgeom : Summable (fun n : ℕ ↦ (weightedLinftyNorm θ g * θ y) * k ^ n) :=
      (summable_geometric_of_lt_one hk0 hk1).mul_left _
    calc
      ‖φ y‖ ≤ ∑' n, ‖kernelNeumannTerm μ R g n y‖ := norm_tsum_le_tsum_norm (hnorm_sum y)
      _ ≤ ∑' n, weightedLinftyNorm θ g * θ y * k ^ n := by
        refine (hnorm_sum y).tsum_le_tsum (fun n ↦ ?_) hgeom
        calc
          ‖kernelNeumannTerm μ R g n y‖ ≤ k ^ n * weightedLinftyNorm θ g * θ y := (hspec n).2.2 y
          _ = weightedLinftyNorm θ g * θ y * k ^ n := by ring
      _ = weightedLinftyNorm θ g * θ y * ∑' n : ℕ, k ^ n := tsum_mul_left
      _ = weightedLinftyNorm θ g * θ y * (1 - k)⁻¹ := by rw [tsum_geometric_of_lt_one hk0 hk1]
      _ = (1 - k)⁻¹ * weightedLinftyNorm θ g * θ y := by ring
  have hφ_mem : MemWeightedLinfty θ φ :=
    ⟨(1 - k)⁻¹ * weightedLinftyNorm θ g, hφ_bound⟩
  have hφ_norm : weightedLinftyNorm θ φ ≤ (1 - k)⁻¹ * weightedLinftyNorm θ g :=
    weightedLinftyNorm_le hθ (mul_nonneg (inv_nonneg.2 (by linarith)) hC) hφ_bound
  have hsol : ∀ y, φ y + kernelOp μ R φ y = g y := by
    intro y
    let F : ℕ → α → E := fun n x ↦ R x y • kernelNeumannTerm μ R g n x
    have hF_int : ∀ n, Integrable (F n) μ := fun n ↦
      integrable_kernel_smul_of_weighted hθ (hR_meas y) (hR_int y) (hspec n).1 (hspec n).2.1
    have hF_sum : Summable (fun n ↦ ∫ x, ‖F n x‖ ∂μ) := by
      have hgeom : Summable (fun n : ℕ ↦ (k * weightedLinftyNorm θ g * θ y) * k ^ n) :=
        (summable_geometric_of_lt_one hk0 hk1).mul_left _
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
        (fun n ↦ ?_) hgeom
      calc
        ∫ x, ‖F n x‖ ∂μ ≤ ∫ x, (k ^ n * weightedLinftyNorm θ g) * (‖R x y‖ * θ x) ∂μ := by
          refine integral_mono (hF_int n).norm
            ((hR_int y).const_mul (k ^ n * weightedLinftyNorm θ g)) (fun x ↦ ?_)
          change ‖R x y • kernelNeumannTerm μ R g n x‖ ≤ _
          rw [norm_smul]
          calc
            ‖R x y‖ * ‖kernelNeumannTerm μ R g n x‖
                ≤ ‖R x y‖ * (k ^ n * weightedLinftyNorm θ g * θ x) :=
              mul_le_mul_of_nonneg_left ((hspec n).2.2 x) (norm_nonneg _)
            _ = k ^ n * weightedLinftyNorm θ g * (‖R x y‖ * θ x) := by ring
        _ = (k ^ n * weightedLinftyNorm θ g) * ∫ x, ‖R x y‖ * θ x ∂μ := integral_const_mul _ _
        _ ≤ (k ^ n * weightedLinftyNorm θ g) * (k * θ y) :=
          mul_le_mul_of_nonneg_left (hR_bound y) (mul_nonneg (pow_nonneg hk0 n) hC)
        _ = k * weightedLinftyNorm θ g * θ y * k ^ n := by ring
    have htsum_eq : ∑' n, ∫ x, F n x ∂μ = ∫ x, (∑' n, F n x) ∂μ :=
      MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hpoint : (fun x ↦ ∑' n, F n x) = fun x ↦ R x y • φ x := by
      ext x
      have hsmul : HasSum (fun n ↦ R x y • kernelNeumannTerm μ R g n x) (R x y • φ x) :=
        ((hsum x).hasSum).const_smul (R x y)
      exact hsmul.tsum_eq
    have hKφ : kernelOp μ R φ y = -(∑' n, kernelNeumannTerm μ R g (n + 1) y) := by
      rw [kernelOp_apply, ← hpoint, ← htsum_eq]
      have hterm : (fun n ↦ ∫ x, F n x ∂μ) = fun n ↦ -kernelNeumannTerm μ R g (n + 1) y := by
        ext n
        rw [kernelNeumannTerm_succ, Pi.neg_apply, neg_neg, kernelOp_apply]
      rw [hterm, tsum_neg]
    have hsplit : φ y = g y + ∑' n, kernelNeumannTerm μ R g (n + 1) y := by
      simpa [φ] using (hsum y).tsum_eq_zero_add
    rw [hsplit, hKφ]
    abel
  exact ⟨hsum, hφ_mem, hφ_norm, hsol⟩

/-- Uniqueness of weighted `L^∞(θ)` solutions to `φ + kernelOp μ R φ = g` under a weighted
`L^∞(θ)` contraction bound. -/
theorem kernelNeumann_unique_weighted {μ : Measure α} {θ : α → ℝ} (hθ : ∀ x, 0 < θ x)
    {R : α → α → 𝕜} {g φ₁ φ₂ : α → E} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hR_meas : ∀ y, AEStronglyMeasurable (fun x ↦ R x y) μ)
    (hR_int : ∀ y, Integrable (fun x ↦ ‖R x y‖ * θ x) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ * θ x ∂μ ≤ k * θ y)
    (hφ₁_meas : AEStronglyMeasurable φ₁ μ) (hφ₁_mem : MemWeightedLinfty θ φ₁)
    (hφ₁_sol : ∀ y, φ₁ y + kernelOp μ R φ₁ y = g y)
    (hφ₂_meas : AEStronglyMeasurable φ₂ μ) (hφ₂_mem : MemWeightedLinfty θ φ₂)
    (hφ₂_sol : ∀ y, φ₂ y + kernelOp μ R φ₂ y = g y) :
    φ₁ = φ₂ := by
  have hdiff_eq : φ₁ - φ₂ = -kernelOp μ R (φ₁ - φ₂) := by
    ext y
    have h1 := integrable_kernel_smul_of_weighted hθ (hR_meas y) (hR_int y) hφ₁_meas hφ₁_mem
    have h2 := integrable_kernel_smul_of_weighted hθ (hR_meas y) (hR_int y) hφ₂_meas hφ₂_mem
    have hsub : kernelOp μ R (φ₁ - φ₂) y = kernelOp μ R φ₁ y - kernelOp μ R φ₂ y := by
      simp only [kernelOp_apply, Pi.sub_apply, smul_sub]
      exact integral_sub h1 h2
    have hsol : (φ₁ y - φ₂ y) + (kernelOp μ R φ₁ y - kernelOp μ R φ₂ y) = 0 := by
      have h := congr_arg₂ (· - ·) (hφ₁_sol y) (hφ₂_sol y)
      simpa [sub_self, add_sub_add_comm] using h
    rw [Pi.sub_apply, Pi.neg_apply, hsub]
    exact eq_neg_of_add_eq_zero_left hsol
  have hnorm_le : weightedLinftyNorm θ (φ₁ - φ₂) ≤ k * weightedLinftyNorm θ (φ₁ - φ₂) := by
    calc
      weightedLinftyNorm θ (φ₁ - φ₂) = weightedLinftyNorm θ (-kernelOp μ R (φ₁ - φ₂)) := by
        conv_lhs => rw [hdiff_eq]
      _ = weightedLinftyNorm θ (kernelOp μ R (φ₁ - φ₂)) := weightedLinftyNorm_neg _ _
      _ ≤ k * weightedLinftyNorm θ (φ₁ - φ₂) :=
        weightedLinftyNorm_kernelOp_le hθ hk0 hR_meas hR_int hR_bound
          (hφ₁_meas.sub hφ₂_meas) (hφ₁_mem.sub hφ₂_mem)
  have hnorm_nonneg : 0 ≤ weightedLinftyNorm θ (φ₁ - φ₂) :=
    weightedLinftyNorm_nonneg (fun x ↦ (hθ x).le) _
  have hnorm_zero : weightedLinftyNorm θ (φ₁ - φ₂) = 0 := by
    nlinarith
  ext y
  have h0 : ‖(φ₁ - φ₂) y‖ ≤ 0 := by
    have := norm_le_weightedLinftyNorm_mul hθ (hφ₁_mem.sub hφ₂_mem) y
    simpa [hnorm_zero] using this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- Existence and unweighted `L^∞` bound for the Neumann series solution of
`φ + kernelOp μ R φ = g` under an unweighted `L^∞` contraction bound. -/
theorem kernelNeumann_solution_bounded [CompleteSpace E] {μ : Measure α} {R : α → α → 𝕜}
    {g : α → E} {k C : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hC : 0 ≤ C)
    (hR_int : ∀ y, Integrable (fun x ↦ R x y) μ)
    (hR_bound : ∀ y, ∫ x, ‖R x y‖ ∂μ ≤ k)
    (hK_meas : ∀ u : α → E, AEStronglyMeasurable u μ → (∃ M : ℝ, ∀ x, ‖u x‖ ≤ M) →
      AEStronglyMeasurable (kernelOp μ R u) μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∀ x, ‖g x‖ ≤ C) :
    let φ : α → E := fun y ↦ ∑' n, kernelNeumannTerm μ R g n y
    (∀ y, Summable (fun n ↦ kernelNeumannTerm μ R g n y)) ∧
      (∀ y, ‖φ y‖ ≤ (1 - k)⁻¹ * C) ∧
      ∀ y, φ y + kernelOp μ R φ y = g y := by
  intro φ
  let θ : α → ℝ := fun _ ↦ 1
  have hθ : ∀ x : α, 0 < θ x := fun _ ↦ zero_lt_one
  have hg_mem : MemWeightedLinfty θ g := ⟨C, fun x ↦ by simpa [θ] using hg_bdd x⟩
  have hmain := kernelNeumann_solution_weighted hθ hk0 hk1
    (fun y ↦ (hR_int y).aestronglyMeasurable)
    (fun y ↦ by simpa [θ] using (hR_int y).norm)
    (fun y ↦ by simpa [θ] using hR_bound y)
    (fun u hu hmem ↦ hK_meas u hu (by simpa [MemWeightedLinfty, θ] using hmem))
    hg_meas hg_mem
  rcases hmain with ⟨hsum, hφ_mem, hφ_norm, hsol⟩
  have hgw : weightedLinftyNorm θ g ≤ C :=
    weightedLinftyNorm_le hθ hC (fun x ↦ by simpa [θ] using hg_bdd x)
  refine ⟨hsum, fun y ↦ ?_, hsol⟩
  calc
    ‖φ y‖ ≤ weightedLinftyNorm θ φ * θ y := norm_le_weightedLinftyNorm_mul hθ hφ_mem y
    _ = weightedLinftyNorm θ φ := by simp [θ]
    _ ≤ (1 - k)⁻¹ * weightedLinftyNorm θ g := hφ_norm
    _ ≤ (1 - k)⁻¹ * C := mul_le_mul_of_nonneg_left hgw (inv_nonneg.2 (by linarith))

end KernelOperator

/-! ### Concrete Examples and Sharpness Remarks -/

section Witnesses

private theorem integral_exp_neg_abs_mul_exp (c : ℝ) (hc1 : -1 < c) (hc2 : c < 1) :
    Integrable (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u)) volume ∧
      ∫ u : ℝ, Real.exp (-|u|) * Real.exp (c * u) = (1 - c)⁻¹ + (1 + c)⁻¹ := by
  have hpos_int : IntegrableOn (fun u : ℝ ↦ Real.exp ((c - 1) * u)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hneg_int : IntegrableOn (fun u : ℝ ↦ Real.exp ((c + 1) * u)) (Set.Iic (0 : ℝ)) volume :=
    integrableOn_exp_mul_Iic (by linarith) 0
  have hpos_eq : Set.EqOn (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u))
      (fun u : ℝ ↦ Real.exp ((c - 1) * u)) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    rw [abs_of_pos hu, ← Real.exp_add]
    congr 1
    ring
  have hneg_eq : Set.EqOn (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u))
      (fun u : ℝ ↦ Real.exp ((c + 1) * u)) (Set.Iic (0 : ℝ)) := by
    intro u hu
    dsimp only
    rw [abs_of_nonpos hu, neg_neg, ← Real.exp_add]
    congr 1
    ring
  have hint_pos : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u))
      (Set.Ioi (0 : ℝ)) volume :=
    hpos_int.congr_fun hpos_eq.symm measurableSet_Ioi
  have hint_neg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u))
      (Set.Iic (0 : ℝ)) volume :=
    hneg_int.congr_fun hneg_eq.symm measurableSet_Iic
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp (c * u)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_neg.union hint_pos
  have hval_pos : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-|u|) * Real.exp (c * u) = (1 - c)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpos_eq, integral_exp_mul_Ioi (by linarith) 0,
      mul_zero, Real.exp_zero]
    have hne : c - 1 ≠ 0 := by linarith
    have hne' : 1 - c ≠ 0 := by linarith
    field_simp
    ring
  have hval_neg : ∫ u in Set.Iic (0 : ℝ), Real.exp (-|u|) * Real.exp (c * u) = (1 + c)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Iic hneg_eq, integral_exp_mul_Iic (by linarith) 0,
      mul_zero, Real.exp_zero, one_div, add_comm]
  refine ⟨hint, ?_⟩
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
  rw [hcompl, hval_pos, hval_neg] at hsplit
  exact hsplit.symm

/-- Explicit convolution kernel `R x y = (1 / 4) * exp (-|x - y|)` on `ℝ`. -/
noncomputable def expDiffKernel (x y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-|x - y|)

/-- Unfolding identity for `expDiffKernel`. -/
theorem expDiffKernel_def :
    expDiffKernel = fun x y : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-|x - y|) := by
  rfl

/-- Pointwise evaluation of `expDiffKernel`. -/
@[simp]
theorem expDiffKernel_apply (x y : ℝ) :
    expDiffKernel x y = (1 / 4 : ℝ) * Real.exp (-|x - y|) := by
  rfl

/-- Example of an unweighted `L^∞` kernel contraction: `expDiffKernel` has uniform `L^1` norm
`1 / 2 < 1` on `ℝ`, and the Neumann series solves `φ + kernelOp volume expDiffKernel φ = 1`. -/
theorem witness_expDiffKernel_A1 :
    (∀ y : ℝ, Integrable (fun x ↦ expDiffKernel x y) volume ∧
      ∫ x : ℝ, ‖expDiffKernel x y‖ = 1 / 2) ∧
    ∃ φ : ℝ → ℝ, (∀ y, ‖φ y‖ ≤ 2) ∧
      ∀ y, φ y + kernelOp volume expDiffKernel φ y = 1 := by
  have h0 := integral_exp_neg_abs_mul_exp 0 (by norm_num) (by norm_num)
  have hint_u : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
    simpa using h0.1
  have hval_u : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
    have := h0.2
    norm_num at this
    exact this
  have hkernel : ∀ y : ℝ, Integrable (fun x ↦ expDiffKernel x y) volume ∧
      ∫ x : ℝ, ‖expDiffKernel x y‖ = 1 / 2 := by
    intro y
    have hshift : Integrable (fun x : ℝ ↦ Real.exp (-|x - y|)) volume :=
      hint_u.comp_sub_right y
    have hpos : ∀ x : ℝ, 0 ≤ expDiffKernel x y := fun x ↦ by
      rw [expDiffKernel_apply]
      positivity
    refine ⟨hshift.const_mul (1 / 4), ?_⟩
    have hnorm :
        (fun x : ℝ ↦ ‖expDiffKernel x y‖) = fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-|x - y|) := by
      ext x
      rw [Real.norm_of_nonneg (hpos x), expDiffKernel_apply]
    rw [hnorm, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-|u|)) y,
      hval_u]
    norm_num
  have hprod : StronglyMeasurable (Function.uncurry expDiffKernel) := by
    have hcont : Continuous (Function.uncurry expDiffKernel) := by
      unfold Function.uncurry
      simp only [expDiffKernel_apply]
      fun_prop
    exact hcont.stronglyMeasurable
  have hsol := kernelNeumann_solution_bounded (μ := volume) (R := expDiffKernel)
    (g := fun _ : ℝ ↦ (1 : ℝ)) (k := 1 / 2) (C := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun y ↦ (hkernel y).1) (fun y ↦ (hkernel y).2.le)
    (fun u hu _ ↦ (stronglyMeasurable_kernelOp_of_prod hprod hu).aestronglyMeasurable)
    aestronglyMeasurable_const (fun _ ↦ by norm_num)
  refine ⟨hkernel, fun y ↦ ∑' n, kernelNeumannTerm volume expDiffKernel (fun _ ↦ (1 : ℝ)) n y,
    ?_, hsol.2.2⟩
  intro y
  have hb := hsol.2.1 y
  norm_num at hb
  exact hb

/-- Example of a weighted `L^∞(θ)` kernel contraction: for the unbounded exponential weight
`θ x = exp (x / 2)`, `expDiffKernel` contracts `L^∞(θ)` with constant `2 / 3 < 1` and solves
`φ + kernelOp volume expDiffKernel φ = θ`. -/
theorem witness_expDiffKernel_A2 :
    let θ : ℝ → ℝ := fun x ↦ Real.exp (x / 2)
    (∀ y : ℝ, Integrable (fun x ↦ ‖expDiffKernel x y‖ * θ x) volume ∧
      ∫ x : ℝ, ‖expDiffKernel x y‖ * θ x = (2 / 3 : ℝ) * θ y) ∧
    ∃ φ : ℝ → ℝ, MemWeightedLinfty θ φ ∧ weightedLinftyNorm θ φ ≤ 3 ∧
      ∀ y, φ y + kernelOp volume expDiffKernel φ y = θ y := by
  intro θ
  have hhalf := integral_exp_neg_abs_mul_exp (1 / 2) (by norm_num) (by norm_num)
  have hval_half : ∫ u : ℝ, Real.exp (-|u|) * Real.exp ((1 / 2 : ℝ) * u) = 8 / 3 := by
    rw [hhalf.2]
    norm_num
  have hkernel : ∀ y : ℝ, Integrable (fun x ↦ ‖expDiffKernel x y‖ * θ x) volume ∧
      ∫ x : ℝ, ‖expDiffKernel x y‖ * θ x = (2 / 3 : ℝ) * θ y := by
    intro y
    have heq : (fun x : ℝ ↦ ‖expDiffKernel x y‖ * θ x) =
        fun x : ℝ ↦
          ((1 / 4 : ℝ) * θ y) * (Real.exp (-|x - y|) * Real.exp ((1 / 2 : ℝ) * (x - y))) := by
      ext x
      have hpos : 0 ≤ expDiffKernel x y := by
        rw [expDiffKernel_apply]
        positivity
      rw [Real.norm_of_nonneg hpos, expDiffKernel_apply]
      have hexp : θ x = θ y * Real.exp ((1 / 2 : ℝ) * (x - y)) := by
        dsimp only [θ]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [heq]
    have hshift : Integrable
        (fun x : ℝ ↦ Real.exp (-|x - y|) * Real.exp ((1 / 2 : ℝ) * (x - y))) volume :=
      hhalf.1.comp_sub_right y
    refine ⟨hshift.const_mul ((1 / 4 : ℝ) * θ y), ?_⟩
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-|u|) * Real.exp ((1 / 2 : ℝ) * u)) y,
      hval_half]
    ring
  have hprod : StronglyMeasurable (Function.uncurry expDiffKernel) := by
    have hcont : Continuous (Function.uncurry expDiffKernel) := by
      unfold Function.uncurry
      simp only [expDiffKernel_apply]
      fun_prop
    exact hcont.stronglyMeasurable
  have hR_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ expDiffKernel x y) volume := fun y ↦ by
    have hcont : Continuous (fun x : ℝ ↦ expDiffKernel x y) := by
      unfold expDiffKernel
      fun_prop
    exact hcont.aestronglyMeasurable
  have hθ_pos : ∀ x : ℝ, 0 < θ x := fun x ↦ Real.exp_pos _
  have hθ_meas : AEStronglyMeasurable θ volume := by
    have hcont : Continuous θ := by fun_prop
    exact hcont.aestronglyMeasurable
  have hθ_mem : MemWeightedLinfty θ θ := ⟨1, fun x ↦ by
    rw [Real.norm_of_nonneg (hθ_pos x).le, one_mul]⟩
  have hθ_norm : weightedLinftyNorm θ θ ≤ 1 :=
    weightedLinftyNorm_le hθ_pos zero_le_one (fun x ↦ by
      rw [Real.norm_of_nonneg (hθ_pos x).le, one_mul])
  have hsol := kernelNeumann_solution_weighted (μ := volume) (θ := θ) hθ_pos
    (R := expDiffKernel) (g := θ) (k := 2 / 3) (by norm_num) (by norm_num)
    hR_meas (fun y ↦ (hkernel y).1) (fun y ↦ (hkernel y).2.le)
    (fun u hu _ ↦ (stronglyMeasurable_kernelOp_of_prod hprod hu).aestronglyMeasurable)
    hθ_meas hθ_mem
  refine ⟨hkernel, fun y ↦ ∑' n, kernelNeumannTerm volume expDiffKernel θ n y,
    hsol.2.1, ?_, hsol.2.2.2⟩
  calc
    weightedLinftyNorm θ (fun y ↦ ∑' n, kernelNeumannTerm volume expDiffKernel θ n y)
        ≤ (1 - (2 / 3 : ℝ))⁻¹ * weightedLinftyNorm θ θ := hsol.2.2.1
    _ ≤ (1 - (2 / 3 : ℝ))⁻¹ * 1 := by gcongr
    _ = 3 := by norm_num

/-- Sharpness remark: at the boundary kernel `R x y = (1 / 2) * exp (-|x - y|)` where
`∫ ‖R x y‖ = 1` (failing `< 1`), the Neumann series for `g = 1` does not converge. -/
theorem witness_boundary_kernel_not_contraction :
    let R : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * Real.exp (-|x - y|)
    (∀ y : ℝ, ∫ x : ℝ, ‖R x y‖ = 1) ∧
    ¬ Summable (fun n : ℕ ↦ kernelNeumannTerm volume R (fun _ : ℝ ↦ (1 : ℝ)) n 0) := by
  intro R
  have h0 := integral_exp_neg_abs_mul_exp 0 (by norm_num) (by norm_num)
  have hval_u : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
    have := h0.2
    norm_num at this
    exact this
  have hnorm : ∀ y : ℝ, ∫ x : ℝ, ‖R x y‖ = 1 := by
    intro y
    have heq : (fun x : ℝ ↦ ‖R x y‖) = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|x - y|) := by
      ext x
      have hpos : 0 ≤ R x y := by
        dsimp only [R]
        positivity
      rw [Real.norm_of_nonneg hpos]
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-|u|)) y, hval_u]
    norm_num
  have hKconst : ∀ c : ℝ, kernelOp volume R (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ c := by
    intro c
    ext y
    rw [kernelOp_apply]
    have heq : (fun x : ℝ ↦ R x y • c) = fun x : ℝ ↦ ((1 / 2 : ℝ) * c) * Real.exp (-|x - y|) := by
      ext x
      simp only [R, smul_eq_mul]
      ring
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-|u|)) y, hval_u]
    ring
  have hterm : ∀ n : ℕ,
      kernelNeumannTerm volume R (fun _ : ℝ ↦ (1 : ℝ)) n = fun _ : ℝ ↦ (-1 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [kernelNeumannTerm_succ, ih, hKconst]
      ext y
      simp [pow_succ']
  refine ⟨hnorm, ?_⟩
  intro hsum
  have hlim : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := hsum.tendsto_atTop_zero
    simp only [hterm] at h
    exact h
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n‖) atTop (𝓝 ‖(0 : ℝ)‖) :=
    hlim.norm
  have hconst : (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    simp
  rw [hconst, norm_zero] at hnorm_lim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_lim
  norm_num at h10

/-- Sign-necessity remark: for `A = A₁ + A₂` on `ℝ` with `A₁ = id`, `A₂ = (1 / 2) • id`,
`S₁ = id`, and `R = (1 / 2) • id`, the alternating series solves `A φ = 1`, whereas the
positive-sign series `∑' n, S₁ ((R ^ n) 1)` sums to `2` and satisfies `A φ_pos ≠ 1`. -/
theorem witness_positive_sign_fails :
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A : ℝ →L[ℝ] ℝ := A₁ + A₂
    let S₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let R : ℝ →L[ℝ] ℝ := A₂.comp S₁
    A (∑' n, approxNeumannTerm S₁ R 1 n) = 1 ∧
      A (∑' n, S₁ ((R ^ n) 1)) ≠ 1 := by
  intro A₁ A₂ A S₁ R
  have hR_eq : R = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [R, A₂, S₁]
  have hR_norm : ‖R‖ < 1 := by
    rw [hR_eq, norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  have halt : A (∑' n, approxNeumannTerm S₁ R 1 n) = 1 :=
    (approxNeumann_solution A A₁ A₂ S₁ R rfl (by ext; simp [A₁, S₁]) rfl hR_norm 1).2.1
  have hpow : ∀ n : ℕ, S₁ ((R ^ n) (1 : ℝ)) = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp [S₁]
    | succ n ih =>
      have h1 : ((R ^ (n + 1)) (1 : ℝ)) = R ((R ^ n) 1) := by
        rw [pow_succ']
        rfl
      have h2 : R ((R ^ n) 1) = (1 / 2 : ℝ) * (R ^ n) 1 := by
        simp [hR_eq]
      simp only [S₁, ContinuousLinearMap.id_apply] at ih ⊢
      rw [h1, h2, ih, pow_succ']
  have hpos_sum : (∑' n : ℕ, S₁ ((R ^ n) (1 : ℝ))) = 2 := by
    have heq : (fun n : ℕ ↦ S₁ ((R ^ n) (1 : ℝ))) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
      funext hpow
    rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hA_val : A 2 = 3 := by
    simp [A, A₁, A₂]
    norm_num
  refine ⟨halt, ?_⟩
  rw [hpos_sum, hA_val]
  norm_num

end Witnesses

end IntegralEquation
