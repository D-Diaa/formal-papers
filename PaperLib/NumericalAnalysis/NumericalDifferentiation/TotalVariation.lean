/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Discrete Finite Differences, Quadrature Inversion, and Total Variation Regularization

Discrete calculus of uniform-grid numerical differentiation on finite snapshot vectors,
anti-differentiation by cumulative Euler and trapezoidal quadrature, discrete total variation
seminorms, and Euclidean-fidelity discrete total variation regularization, proved under standard
Lean axioms:

1. **First-order and iterated uniform-step forward differences** (`forwardDiff`,
   `iterForwardDiff`): linearity, explicit binomial stencils for orders `r = 0, 1, 2, 3`,
   annihilation of grid monomials of degree `< r`, exact `r!`-scaling of the degree-`r` grid
   monomial, exact discrete polynomial kernels for orders `1, 2, 3`, and unbiasedness with exact
   `2 σ² / h²` variance amplification under uncorrelated zero-mean `L²` observation noise.
2. **Discrete total variation seminorms** (`discreteTV`, `meanDiscreteTV`): nonnegativity,
   subadditivity, absolute homogeneity, shift invariance, convexity on `EuclideanSpace ℝ (Fin n)`,
   and exact constant-vector kernel characterizations.
3. **Cumulative Euler and trapezoidal grid integration** (`discreteEulerInt`, `discreteTrapzInt`):
   one-step recurrences, discrete fundamental theorem of calculus for Euler integration,
   midpoint-average forward difference of trapezoidal integration, exact 1D Nyquist alternating
   kernel `v_k = (-1)^k v_0`, and sharp composite Peano error bounds (`M₂ k h³ / 12` for `C²`
   integrands, `M₃ k h³ / 12` for `C³` trajectories, and `M₂ k h² / 4` for `C²` trajectories).
4. **Discrete total variation regularization** (`tvRegObj`): continuity, convexity, coercivity,
   global minimizer attainment on `EuclideanSpace ℝ (Fin (n + r))`, unique exact recovery at
   `γ = 0`, Pareto regularization monotonicity in `γ`, and four-point sawtooth benchmarks.

## Main definitions

* `PaperLib.NumericalDifferentiation.forwardDiff`,
  `PaperLib.NumericalDifferentiation.iterForwardDiff`
* `PaperLib.NumericalDifferentiation.discreteTV`,
  `PaperLib.NumericalDifferentiation.meanDiscreteTV`
* `PaperLib.NumericalDifferentiation.discreteEulerInt`,
  `PaperLib.NumericalDifferentiation.discreteTrapzInt`
* `PaperLib.NumericalDifferentiation.tvRegObj`,
  `PaperLib.NumericalDifferentiation.sawtoothFin4`

## Main results

* `PaperLib.NumericalDifferentiation.forwardDiff_affine`,
  `PaperLib.NumericalDifferentiation.forwardDiff_eq_zero_iff`,
  `PaperLib.NumericalDifferentiation.integral_forwardDiff_add_noise`,
  `PaperLib.NumericalDifferentiation.variance_forwardDiff_add_noise`,
  `PaperLib.NumericalDifferentiation.integral_and_variance_forwardDiff_add_noise`
* `PaperLib.NumericalDifferentiation.iterForwardDiff_pow_eq_zero_of_lt`,
  `PaperLib.NumericalDifferentiation.iterForwardDiff_pow_self`,
  `PaperLib.NumericalDifferentiation.iterForwardDiff_one_eq_zero_iff`,
  `PaperLib.NumericalDifferentiation.iterForwardDiff_two_eq_zero_iff`,
  `PaperLib.NumericalDifferentiation.iterForwardDiff_three_eq_zero_iff`
* `PaperLib.NumericalDifferentiation.discreteTV_succ`,
  `PaperLib.NumericalDifferentiation.discreteTV_add_le`,
  `PaperLib.NumericalDifferentiation.discreteTV_smul`,
  `PaperLib.NumericalDifferentiation.convexOn_discreteTV`,
  `PaperLib.NumericalDifferentiation.convexOn_meanDiscreteTV`,
  `PaperLib.NumericalDifferentiation.discreteTV_eq_zero_iff`,
  `PaperLib.NumericalDifferentiation.meanDiscreteTV_eq_zero_iff`
* `PaperLib.NumericalDifferentiation.forwardDiff_discreteEulerInt`,
  `PaperLib.NumericalDifferentiation.discreteEulerInt_forwardDiff`,
  `PaperLib.NumericalDifferentiation.forwardDiff_discreteTrapzInt`,
  `PaperLib.NumericalDifferentiation.discreteTrapzInt_eq_zero_iff`,
  `PaperLib.NumericalDifferentiation.abs_discreteTrapzInt_sub_integral_le`,
  `PaperLib.NumericalDifferentiation.abs_add_discreteTrapzInt_deriv_sub_le_of_contDiff_three`,
  `PaperLib.NumericalDifferentiation.abs_add_discreteTrapzInt_deriv_sub_le_of_contDiff_two`
* `PaperLib.NumericalDifferentiation.convexOn_tvRegObj`,
  `PaperLib.NumericalDifferentiation.exists_isMinOn_tvRegObj`,
  `PaperLib.NumericalDifferentiation.isMinOn_tvRegObj_zero_iff`,
  `PaperLib.NumericalDifferentiation.meanDiscreteTV_le_and_norm_sub_le_of_isMinOn_tvRegObj`,
  `PaperLib.NumericalDifferentiation.exists_ne_and_meanDiscreteTV_lt_sawtoothFin4`

## References

* R. Chartrand, *Numerical Differentiation of Noisy, Nonsmooth Data*, ISRN Applied Mathematics
  (2011), doi:10.5402/2011/164564.
* L. I. Rudin, S. Osher, and E. Fatemi, *Nonlinear total variation based noise removal algorithms*,
  Physica D: Nonlinear Phenomena 60 (1992), 259–268, doi:10.1016/0167-2789(92)90242-F.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM (2007), doi:10.1137/1.9780898717839.
-/

public section

open MeasureTheory Set WithLp
open scoped Interval ProbabilityTheory Topology

namespace PaperLib.NumericalDifferentiation

/-! ### 1. First-Order Uniform-Step Forward Difference and Noise Amplification -/

section ForwardDiff

/-- Uniform-step forward first difference `(x (k + 1) - x k) / h` of `x : Fin (n + 1) → ℝ`. -/
noncomputable def forwardDiff (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun k ↦ (x k.succ - x k.castSucc) / h

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.forwardDiff`. -/
theorem forwardDiff_def (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    forwardDiff h x = fun k ↦ (x k.succ - x k.castSucc) / h := by
  rfl

/-- Coordinatewise evaluation of `forwardDiff`. -/
@[simp, grind =] theorem forwardDiff_apply (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin n) :
    forwardDiff h x k = (x k.succ - x k.castSucc) / h := by
  rfl

/-- The forward difference of the zero vector vanishes. -/
@[simp, grind =] theorem forwardDiff_zero (h : ℝ) (n : ℕ) :
    forwardDiff h (0 : Fin (n + 1) → ℝ) = 0 := by ext k; simp [forwardDiff]

/-- At zero step size `h = 0`, `forwardDiff` vanishes by real zero-division convention. -/
@[simp, grind =] theorem forwardDiff_zero_step {n : ℕ} (x : Fin (n + 1) → ℝ) :
    forwardDiff 0 x = 0 := by ext k; simp [forwardDiff]

/-- Linearity of `forwardDiff` with respect to vector addition. -/
@[simp] theorem forwardDiff_add (h : ℝ) {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    forwardDiff h (x + y) = forwardDiff h x + forwardDiff h y := by
  ext k; simp only [forwardDiff_apply, Pi.add_apply]; ring

/-- Linearity of `forwardDiff` with respect to vector subtraction. -/
@[simp] theorem forwardDiff_sub (h : ℝ) {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    forwardDiff h (x - y) = forwardDiff h x - forwardDiff h y := by
  ext k; simp only [forwardDiff_apply, Pi.sub_apply]; ring

/-- Homogeneity of `forwardDiff` with respect to scalar multiplication. -/
@[simp] theorem forwardDiff_smul (h c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    forwardDiff h (c • x) = c • forwardDiff h x := by
  ext k; simp only [forwardDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Commutation of `forwardDiff` with negation. -/
@[simp] theorem forwardDiff_neg (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    forwardDiff h (-x) = -forwardDiff h x := by
  ext k; simp only [forwardDiff_apply, Pi.neg_apply]; ring

/-- Distribution of `forwardDiff` over finite sums. -/
@[simp] theorem forwardDiff_sum {ι : Type*} (s : Finset ι) (h : ℝ) {n : ℕ}
    (f : ι → Fin (n + 1) → ℝ) :
    forwardDiff h (∑ i ∈ s, f i) = ∑ i ∈ s, forwardDiff h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, forwardDiff_add, ih, Finset.sum_insert ha]

/-- The forward difference of any constant snapshot vector vanishes. -/
@[simp] theorem forwardDiff_const (h c : ℝ) (n : ℕ) :
    forwardDiff h (fun _ : Fin (n + 1) ↦ c) = 0 := by ext k; simp [forwardDiff]

/-- Exactness of `forwardDiff` on affine grid profiles `i ↦ a + b * (i * h)` when `h ≠ 0`. -/
theorem forwardDiff_affine {h : ℝ} (hh : h ≠ 0) (a b : ℝ) {n : ℕ} (k : Fin n) :
    forwardDiff h (fun i : Fin (n + 1) ↦ a + b * ((i.val : ℝ) * h)) k = b := by
  simp only [forwardDiff_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp; ring

private lemma eq_zero_idx_of_sub_succ_eq_zero {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hstep : ∀ k : Fin n, x k.succ = x k.castSucc) (i : Fin (n + 1)) : x i = x 0 := by
  suffices ∀ m : ℕ, (hm : m < n + 1) → x ⟨m, hm⟩ = x 0 from this i.val i.isLt
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hs : (⟨m, by omega⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
    have hc : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := rfl
    rw [← hs, hstep ⟨m, by omega⟩, hc]; exact ih (by omega)

/-- For `h ≠ 0`, `forwardDiff h x = 0` if and only if all entries of `x` are equal. -/
theorem forwardDiff_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    forwardDiff h x = 0 ↔ ∀ i j : Fin (n + 1), x i = x j := by
  refine ⟨fun h0 ↦ ?_, fun hconst ↦ ?_⟩
  · have hstep : ∀ k : Fin n, x k.succ = x k.castSucc := fun k ↦
      sub_eq_zero.mp ((div_eq_zero_iff.mp (congr_fun h0 k)).resolve_right hh)
    exact fun i j ↦ (eq_zero_idx_of_sub_succ_eq_zero hstep i).trans
      (eq_zero_idx_of_sub_succ_eq_zero hstep j).symm
  · ext k
    simp only [Pi.zero_apply, forwardDiff_apply, hconst k.succ k.castSucc, sub_self, zero_div]

/-- Expectation unbiasedness of `forwardDiff` under additive zero-mean `L²` observation noise on a
probability space. -/
theorem integral_forwardDiff_add_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (η : Fin (n + 1) → Ω → ℝ) (hL2 : ∀ i, MemLp (η i) 2 μ)
    (hmean : ∀ i, ∫ ω, η i ω ∂μ = 0) (k : Fin n) :
    ∫ ω, forwardDiff h (fun i ↦ x i + η i ω) k ∂μ = forwardDiff h x k := by
  have hdecomp : (fun ω ↦ forwardDiff h (fun i ↦ x i + η i ω) k) =
      fun ω ↦ forwardDiff h x k + h⁻¹ * (η k.succ ω - η k.castSucc ω) := by
    ext ω; simp only [forwardDiff_apply, div_eq_inv_mul]; ring
  have hs : Integrable (η k.succ) μ := (hL2 k.succ).integrable one_le_two
  have hc : Integrable (η k.castSucc) μ := (hL2 k.castSucc).integrable one_le_two
  have hdiff : Integrable (fun ω ↦ η k.succ ω - η k.castSucc ω) μ := hs.sub hc
  rw [hdecomp, integral_add (integrable_const _) (hdiff.const_mul h⁻¹), integral_const,
    integral_const_mul, integral_sub hs hc, hmean k.succ, hmean k.castSucc, probReal_univ,
    smul_eq_mul]; ring

/-- Exact `2 * σSq / h ^ 2` variance amplification of `forwardDiff` under additive `L²`
observation noise with coordinate variance `σSq` and uncorrelated adjacent innovations at `k`. -/
theorem variance_forwardDiff_add_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h σSq : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (η : Fin (n + 1) → Ω → ℝ) (k : Fin n) (hL2 : ∀ i, MemLp (η i) 2 μ)
    (hvar : ∀ i, ProbabilityTheory.variance (η i) μ = σSq)
    (hcov : ProbabilityTheory.covariance (η k.succ) (η k.castSucc) μ = 0) :
    ProbabilityTheory.variance (fun ω ↦ forwardDiff h (fun i ↦ x i + η i ω) k) μ =
      2 * σSq / h ^ 2 := by
  have hdecomp : (fun ω ↦ forwardDiff h (fun i ↦ x i + η i ω) k) =
      fun ω ↦ forwardDiff h x k + h⁻¹ * (η k.succ ω - η k.castSucc ω) := by
    ext ω; simp only [forwardDiff_apply, div_eq_inv_mul]; ring
  have hdiff_L2 : MemLp (fun ω ↦ η k.succ ω - η k.castSucc ω) 2 μ :=
    (hL2 k.succ).sub (hL2 k.castSucc)
  rw [hdecomp,
    ProbabilityTheory.variance_const_add (hdiff_L2.const_mul h⁻¹).aestronglyMeasurable
      (forwardDiff h x k),
    ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_fun_sub (hL2 k.succ) (hL2 k.castSucc),
    hvar k.succ, hvar k.castSucc, hcov, inv_pow, div_eq_mul_inv]; ring

/-- Combined unbiasedness and `2 * σSq / h ^ 2` variance amplification of `forwardDiff` under
uncorrelated zero-mean `L²` observation noise on a probability space. -/
theorem integral_and_variance_forwardDiff_add_noise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h σSq : ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) (η : Fin (n + 1) → Ω → ℝ) (k : Fin n)
    (hL2 : ∀ i, MemLp (η i) 2 μ) (hmean : ∀ i, ∫ ω, η i ω ∂μ = 0)
    (hvar : ∀ i, ProbabilityTheory.variance (η i) μ = σSq)
    (hcov : ProbabilityTheory.covariance (η k.succ) (η k.castSucc) μ = 0) :
    (∫ ω, forwardDiff h (fun i ↦ x i + η i ω) k ∂μ = forwardDiff h x k) ∧
      ProbabilityTheory.variance (fun ω ↦ forwardDiff h (fun i ↦ x i + η i ω) k) μ =
        2 * σSq / h ^ 2 :=
  ⟨integral_forwardDiff_add_noise μ h x η hL2 hmean k,
    variance_forwardDiff_add_noise μ h σSq x η k hL2 hvar hcov⟩

end ForwardDiff

/-! ### 2. Iterated Forward Differences and Discrete Polynomial Kernels -/

section IterForwardDiff

/-- The `r`-th iterated uniform-step forward difference mapping `Fin (n + r) → ℝ` to `Fin n → ℝ`. -/
noncomputable def iterForwardDiff : (r : ℕ) → ℝ → {n : ℕ} → (Fin (n + r) → ℝ) → Fin n → ℝ
  | 0, _, _, x => x
  | r + 1, h, _, x => iterForwardDiff r h (forwardDiff h x)

/-- Base-case unfolding of `iterForwardDiff` at order `r = 0`. -/
theorem iterForwardDiff_zero_def (h : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    iterForwardDiff 0 h x = x := by
  rfl

/-- Recursive unfolding of `iterForwardDiff` at order `r + 1`. -/
theorem iterForwardDiff_succ_def (r : ℕ) (h : ℝ) {n : ℕ} (x : Fin (n + (r + 1)) → ℝ) :
    iterForwardDiff (r + 1) h x = iterForwardDiff r h (forwardDiff h x) := by
  rfl

/-- Order-`0` iterated forward difference acts as the identity. -/
@[simp, grind =] theorem iterForwardDiff_zero (h : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    iterForwardDiff 0 h x = x := by
  rfl

/-- First-order `iterForwardDiff 1` coincides with `forwardDiff`. -/
theorem iterForwardDiff_one (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    iterForwardDiff 1 h x = forwardDiff h x := by
  rfl

/-- Explicit stencil evaluation of `iterForwardDiff 1`. -/
@[simp, grind =] theorem iterForwardDiff_one_apply (h : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (k : Fin n) : iterForwardDiff 1 h x k = (x k.succ - x k.castSucc) / h := by
  rfl

/-- Explicit stencil evaluation of the second iterated forward difference `iterForwardDiff 2`. -/
@[simp, grind =] theorem iterForwardDiff_two_apply (h : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (k : Fin n) :
    iterForwardDiff 2 h x k =
      (x ⟨k.val + 2, by omega⟩ - 2 * x ⟨k.val + 1, by omega⟩ + x ⟨k.val, by omega⟩) / h ^ 2 := by
  change ((x k.succ.succ - x k.succ.castSucc) / h -
      (x k.castSucc.succ - x k.castSucc.castSucc) / h) / h = _
  have h2 : k.succ.succ = ⟨k.val + 2, by omega⟩ := by ext; simp [Nat.add_assoc]
  have h1a : k.succ.castSucc = ⟨k.val + 1, by omega⟩ := by ext; simp
  have h1b : k.castSucc.succ = ⟨k.val + 1, by omega⟩ := by ext; simp
  have h0 : k.castSucc.castSucc = ⟨k.val, by omega⟩ := by ext; simp
  rw [h2, h1a, h1b, h0]; simp only [div_eq_mul_inv, show h ^ 2 = h * h by ring, mul_inv]; ring

/-- Explicit stencil evaluation of the third iterated forward difference `iterForwardDiff 3`. -/
@[simp, grind =] theorem iterForwardDiff_three_apply (h : ℝ) {n : ℕ} (x : Fin (n + 3) → ℝ)
    (k : Fin n) :
    iterForwardDiff 3 h x k =
      (x ⟨k.val + 3, by omega⟩ - 3 * x ⟨k.val + 2, by omega⟩ +
        3 * x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) / h ^ 3 := by
  change iterForwardDiff 2 h (forwardDiff h x) k = _
  rw [iterForwardDiff_two_apply]; simp only [forwardDiff_apply]
  have h3 : (⟨k.val + 2, by omega⟩ : Fin (n + 2)).succ = ⟨k.val + 3, by omega⟩ := by
    ext; simp [Nat.add_assoc]
  have h2a : (⟨k.val + 2, by omega⟩ : Fin (n + 2)).castSucc = ⟨k.val + 2, by omega⟩ := by ext; simp
  have h2b : (⟨k.val + 1, by omega⟩ : Fin (n + 2)).succ = ⟨k.val + 2, by omega⟩ := by
    ext; simp [Nat.add_assoc]
  have h1a : (⟨k.val + 1, by omega⟩ : Fin (n + 2)).castSucc = ⟨k.val + 1, by omega⟩ := by ext; simp
  have h1b : (⟨k.val, by omega⟩ : Fin (n + 2)).succ = ⟨k.val + 1, by omega⟩ := by ext; simp
  have h0 : (⟨k.val, by omega⟩ : Fin (n + 2)).castSucc = ⟨k.val, by omega⟩ := by ext; simp
  rw [h3, h2a, h2b, h1a, h1b, h0]
  simp only [div_eq_mul_inv, show h ^ 3 = h * h ^ 2 by ring, mul_inv]; ring

/-- Outer-`forwardDiff` recursion for `iterForwardDiff (r + 1)`. -/
theorem iterForwardDiff_succ_eq_forwardDiff (r : ℕ) (h : ℝ) {n : ℕ}
    (x : Fin (n + (r + 1)) → ℝ) :
    iterForwardDiff (r + 1) h x =
      forwardDiff h
        (iterForwardDiff r h (n := n + 1) (fun j : Fin (n + 1 + r) ↦ x ⟨j.val, by omega⟩)) := by
  induction r generalizing n with
  | zero => ext k; rfl
  | succ r ih => rw [iterForwardDiff_succ_def, ih (forwardDiff h x)]; congr 1

/-- `iterForwardDiff` maps the zero vector to zero. -/
@[simp, grind =] theorem iterForwardDiff_zero_vec (r : ℕ) (h : ℝ) (n : ℕ) :
    iterForwardDiff r h (0 : Fin (n + r) → ℝ) = 0 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => rw [iterForwardDiff_succ_def, forwardDiff_zero, ih]

/-- Additivity of `iterForwardDiff r h`. -/
@[simp] theorem iterForwardDiff_add (r : ℕ) (h : ℝ) {n : ℕ} (x y : Fin (n + r) → ℝ) :
    iterForwardDiff r h (x + y) = iterForwardDiff r h x + iterForwardDiff r h y := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp only [iterForwardDiff_succ_def, forwardDiff_add, ih]

/-- Scalar homogeneity of `iterForwardDiff r h`. -/
@[simp] theorem iterForwardDiff_smul (r : ℕ) (h c : ℝ) {n : ℕ} (x : Fin (n + r) → ℝ) :
    iterForwardDiff r h (c • x) = c • iterForwardDiff r h x := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp only [iterForwardDiff_succ_def, forwardDiff_smul, ih]

/-- Negation commutation for `iterForwardDiff r h`. -/
@[simp] theorem iterForwardDiff_neg (r : ℕ) (h : ℝ) {n : ℕ} (x : Fin (n + r) → ℝ) :
    iterForwardDiff r h (-x) = -iterForwardDiff r h x := by
  simpa only [neg_one_smul] using iterForwardDiff_smul r h (-1) x

/-- Subtraction linearity of `iterForwardDiff r h`. -/
@[simp] theorem iterForwardDiff_sub (r : ℕ) (h : ℝ) {n : ℕ} (x y : Fin (n + r) → ℝ) :
    iterForwardDiff r h (x - y) = iterForwardDiff r h x - iterForwardDiff r h y := by
  rw [sub_eq_add_neg, iterForwardDiff_add, iterForwardDiff_neg, sub_eq_add_neg]

/-- Distribution of `iterForwardDiff r h` over finite sums. -/
@[simp] theorem iterForwardDiff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (h : ℝ) {n : ℕ}
    (f : ι → Fin (n + r) → ℝ) :
    iterForwardDiff r h (∑ i ∈ s, f i) = ∑ i ∈ s, iterForwardDiff r h (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, iterForwardDiff_add, ih, Finset.sum_insert ha]

private lemma forwardDiff_grid_pow {h : ℝ} (hh : h ≠ 0) (m d : ℕ) :
    forwardDiff h (fun i : Fin (m + 1) ↦ ((i.val : ℝ) * h) ^ d) =
      ∑ j ∈ Finset.range d,
        ((d.choose j : ℝ) * h ^ (d - 1 - j)) • (fun i : Fin m ↦ ((i.val : ℝ) * h) ^ j) := by
  rcases d with _ | d
  · simp
  · ext k; rw [forwardDiff_apply, Finset.sum_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Pi.smul_apply,
      smul_eq_mul, Nat.add_sub_cancel]
    have hexpand : (((k.val : ℝ) + 1) * h) ^ (d + 1) = ((k.val : ℝ) * h) ^ (d + 1) +
        ∑ j ∈ Finset.range (d + 1),
          ((d + 1).choose j : ℝ) * h ^ (d - j) * h * ((k.val : ℝ) * h) ^ j := by
      rw [show ((k.val : ℝ) + 1) * h = (k.val : ℝ) * h + h by ring,
        add_pow ((k.val : ℝ) * h) h (d + 1), Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j < d + 1 := Finset.mem_range.mp hj
      rw [show d + 1 - j = d - j + 1 by omega, pow_succ]; ring
    rw [hexpand, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp

/-- Annihilation of grid monomials of degree `d < r` by `iterForwardDiff r h` (`h ≠ 0`). -/
theorem iterForwardDiff_pow_eq_zero_of_lt {h : ℝ} (hh : h ≠ 0) {r d n : ℕ} (hd : d < r) :
    iterForwardDiff r h (fun i : Fin (n + r) ↦ ((i.val : ℝ) * h) ^ d) = 0 := by
  induction r generalizing n d with
  | zero => omega
  | succ r ih =>
    have hpow := forwardDiff_grid_pow hh (n + r) d
    change iterForwardDiff r h
      (forwardDiff h (fun i : Fin ((n + r) + 1) ↦ ((i.val : ℝ) * h) ^ d)) = 0
    rw [hpow, iterForwardDiff_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjd : j < d := Finset.mem_range.mp hj
    rw [iterForwardDiff_smul, ih (by omega), smul_zero]

/-- Exact evaluation `iterForwardDiff r h (i ↦ (i * h) ^ r) k = r!` for `h ≠ 0`. -/
theorem iterForwardDiff_pow_self {h : ℝ} (hh : h ≠ 0) (r : ℕ) {n : ℕ} (k : Fin n) :
    iterForwardDiff r h (fun i : Fin (n + r) ↦ ((i.val : ℝ) * h) ^ r) k = (r.factorial : ℝ) := by
  induction r generalizing n with
  | zero => simp [Nat.factorial_zero]
  | succ r ih =>
    have hpow := forwardDiff_grid_pow hh (n + r) (r + 1)
    change iterForwardDiff r h
      (forwardDiff h (fun i : Fin ((n + r) + 1) ↦ ((i.val : ℝ) * h) ^ (r + 1))) k = _
    rw [hpow, iterForwardDiff_sum, Finset.sum_range_succ, Pi.add_apply, Finset.sum_apply]
    simp only [Nat.add_sub_cancel]
    have hlow : (∑ j ∈ Finset.range r,
        iterForwardDiff r h (((r + 1).choose j * h ^ (r - j)) •
          fun i : Fin (n + r) ↦ ((i.val : ℝ) * h) ^ j) k) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [iterForwardDiff_smul, iterForwardDiff_pow_eq_zero_of_lt hh (Finset.mem_range.mp hj)]
        simp
    rw [hlow, zero_add, iterForwardDiff_smul, Pi.smul_apply, smul_eq_mul, ih k, Nat.sub_self,
      pow_zero, mul_one, Nat.choose_succ_self_right, Nat.factorial_succ]
    push_cast; ring

/-- Kernel characterization of `iterForwardDiff 1 h` (`h ≠ 0`): constant vectors. -/
theorem iterForwardDiff_one_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    iterForwardDiff 1 h x = 0 ↔ ∀ i j : Fin (n + 1), x i = x j :=
  forwardDiff_eq_zero_iff hh x

/-- Kernel characterization of `iterForwardDiff 2 h` (`h ≠ 0`): discrete affine vectors
`x i = x 0 + i * (x 1 - x 0)`. -/
theorem iterForwardDiff_two_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    iterForwardDiff 2 h x = 0 ↔
      ∀ i : Fin (n + 2), x i = x 0 + (i.val : ℝ) * (x ⟨1, by omega⟩ - x 0) := by
  refine ⟨fun h0 ↦ ?_, fun haff ↦ ?_⟩
  · have h1 := (forwardDiff_eq_zero_iff hh (forwardDiff h x)).mp h0
    have hstep : ∀ p : Fin (n + 1), x p.succ - x p.castSucc = x ⟨1, by omega⟩ - x 0 := fun p ↦ by
      have hp := h1 p 0; simp only [forwardDiff_apply] at hp
      have h0s : (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ := rfl
      have h0c : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [h0s, h0c, div_eq_div_iff hh hh] at hp; exact mul_right_cancel₀ hh hp
    suffices ∀ m : ℕ, (hm : m < n + 2) →
        x ⟨m, hm⟩ = x 0 + (m : ℝ) * (x ⟨1, by omega⟩ - x 0) from fun i ↦ this i.val i.isLt
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hp := hstep ⟨m, by omega⟩
      have hs : (⟨m, by omega⟩ : Fin (n + 1)).succ = ⟨m + 1, hm⟩ := rfl
      have hc : (⟨m, by omega⟩ : Fin (n + 1)).castSucc = ⟨m, by omega⟩ := rfl
      rw [hs, hc] at hp; have hprev := ih (by omega); push_cast; linarith
  · ext k
    simp only [Pi.zero_apply, iterForwardDiff_two_apply, haff ⟨k.val + 2, by omega⟩,
      haff ⟨k.val + 1, by omega⟩, haff ⟨k.val, by omega⟩]; push_cast; ring

/-- Kernel characterization of `iterForwardDiff 3 h` (`h ≠ 0`): discrete quadratic vectors
`x i = x 0 + i * (x 1 - x 0) + (i * (i - 1) / 2) * (x 2 - 2 * x 1 + x 0)`. -/
theorem iterForwardDiff_three_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {n : ℕ} (x : Fin (n + 3) → ℝ) :
    iterForwardDiff 3 h x = 0 ↔
      ∀ i : Fin (n + 3),
        x i = x 0 + (i.val : ℝ) * (x ⟨1, by omega⟩ - x 0) +
          (i.val : ℝ) * ((i.val : ℝ) - 1) / 2 *
            (x ⟨2, by omega⟩ - 2 * x ⟨1, by omega⟩ + x 0) := by
  refine ⟨fun h0 ↦ ?_, fun hquad ↦ ?_⟩
  · have hy := (iterForwardDiff_two_eq_zero_iff hh (forwardDiff h x)).mp h0
    have hstep : ∀ p : Fin (n + 2),
        x p.succ - x p.castSucc = (x ⟨1, by omega⟩ - x 0) +
          (p.val : ℝ) * (x ⟨2, by omega⟩ - 2 * x ⟨1, by omega⟩ + x 0) := fun p ↦ by
      have hp := congr_arg (· * h) (hy p); simp only [forwardDiff_apply] at hp
      have h0s : (0 : Fin (n + 2)).succ = ⟨1, by omega⟩ := rfl
      have h0c : (0 : Fin (n + 2)).castSucc = 0 := rfl
      have h1s : (⟨1, by omega⟩ : Fin (n + 2)).succ = ⟨2, by omega⟩ := rfl
      have h1c : (⟨1, by omega⟩ : Fin (n + 2)).castSucc = ⟨1, by omega⟩ := rfl
      rw [h0s, h0c, h1s, h1c] at hp; field_simp at hp; linarith
    suffices ∀ m : ℕ, (hm : m < n + 3) →
        x ⟨m, hm⟩ = x 0 + (m : ℝ) * (x ⟨1, by omega⟩ - x 0) +
          (m : ℝ) * ((m : ℝ) - 1) / 2 *
            (x ⟨2, by omega⟩ - 2 * x ⟨1, by omega⟩ + x 0) from fun i ↦ this i.val i.isLt
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hp := hstep ⟨m, by omega⟩
      have hs : (⟨m, by omega⟩ : Fin (n + 2)).succ = ⟨m + 1, hm⟩ := rfl
      have hc : (⟨m, by omega⟩ : Fin (n + 2)).castSucc = ⟨m, by omega⟩ := rfl
      rw [hs, hc] at hp; have hprev := ih (by omega); push_cast; linarith
  · ext k
    simp only [Pi.zero_apply, iterForwardDiff_three_apply, hquad ⟨k.val + 3, by omega⟩,
      hquad ⟨k.val + 2, by omega⟩, hquad ⟨k.val + 1, by omega⟩, hquad ⟨k.val, by omega⟩]
    push_cast; ring

end IterForwardDiff

/-! ### 3. Discrete Total Variation Seminorms and Convexity -/

section DiscreteTV

/-- Unnormalized discrete total variation `∑_{k + 1 < n} |v k - v (k + 1)|` on `Fin n → ℝ`. -/
def discreteTV {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, if hk : k.val + 1 < n then |v k - v ⟨k.val + 1, hk⟩| else 0

/-- Sample-mean normalized discrete total variation `discreteTV v / n` on `Fin n → ℝ`. -/
noncomputable def meanDiscreteTV {n : ℕ} (v : Fin n → ℝ) : ℝ := discreteTV v / (n : ℝ)

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.discreteTV`. -/
theorem discreteTV_def {n : ℕ} (v : Fin n → ℝ) :
    discreteTV v = ∑ k : Fin n, if hk : k.val + 1 < n then |v k - v ⟨k.val + 1, hk⟩| else 0 := by
  rfl

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.meanDiscreteTV`. -/
theorem meanDiscreteTV_def {n : ℕ} (v : Fin n → ℝ) : meanDiscreteTV v = discreteTV v / (n : ℝ) := by
  rfl

/-- `discreteTV` vanishes on the empty grid `Fin 0`. -/
@[simp, grind =] theorem discreteTV_fin_zero (v : Fin 0 → ℝ) : discreteTV v = 0 := by
  simp [discreteTV]

/-- `meanDiscreteTV` vanishes on the empty grid `Fin 0`. -/
@[simp, grind =] theorem meanDiscreteTV_fin_zero (v : Fin 0 → ℝ) : meanDiscreteTV v = 0 := by
  simp [meanDiscreteTV]

/-- Sum-over-pairs representation of `discreteTV` on `Fin (m + 1) → ℝ`. -/
@[simp] theorem discreteTV_succ {m : ℕ} (v : Fin (m + 1) → ℝ) :
    discreteTV v = ∑ k : Fin m, |v k.castSucc - v k.succ| := by
  rw [discreteTV_def, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
  simp only [hlast, ↓reduceDIte, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.castSucc.val + 1 < m + 1 := by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ k.isLt
  simp only [hk, ↓reduceDIte]; rfl

/-- Nonnegativity of `discreteTV`. -/
theorem discreteTV_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ discreteTV v := by
  refine Finset.sum_nonneg fun k _ ↦ ?_; split_ifs; exacts [abs_nonneg _, le_rfl]

/-- Nonnegativity of `meanDiscreteTV`. -/
theorem meanDiscreteTV_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ meanDiscreteTV v :=
  div_nonneg (discreteTV_nonneg v) (Nat.cast_nonneg n)

/-- `discreteTV` of the zero vector vanishes. -/
@[simp, grind =] theorem discreteTV_zero (n : ℕ) : discreteTV (0 : Fin n → ℝ) = 0 := by
  rcases n with _ | m <;> simp

/-- `meanDiscreteTV` of the zero vector vanishes. -/
@[simp, grind =] theorem meanDiscreteTV_zero (n : ℕ) : meanDiscreteTV (0 : Fin n → ℝ) = 0 := by
  simp [meanDiscreteTV]

/-- Triangle inequality (subadditivity) for `discreteTV`. -/
theorem discreteTV_add_le {n : ℕ} (v w : Fin n → ℝ) :
    discreteTV (v + w) ≤ discreteTV v + discreteTV w := by
  rcases n with _ | m
  · simp
  · simp only [discreteTV_succ, Pi.add_apply]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show v k.castSucc + w k.castSucc - (v k.succ + w k.succ) =
        (v k.castSucc - v k.succ) + (w k.castSucc - w k.succ) by ring]
    exact abs_add_le _ _

/-- Triangle inequality (subadditivity) for `meanDiscreteTV`. -/
theorem meanDiscreteTV_add_le {n : ℕ} (v w : Fin n → ℝ) :
    meanDiscreteTV (v + w) ≤ meanDiscreteTV v + meanDiscreteTV w := by
  rw [meanDiscreteTV_def, meanDiscreteTV_def, meanDiscreteTV_def, ← add_div]
  exact div_le_div_of_nonneg_right (discreteTV_add_le v w) (Nat.cast_nonneg n)

/-- Absolute scalar homogeneity of `discreteTV`. -/
theorem discreteTV_smul (c : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteTV (c • v) = |c| * discreteTV v := by
  rcases n with _ | m
  · simp
  · simp only [discreteTV_succ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← mul_sub, abs_mul]

/-- Absolute scalar homogeneity of `meanDiscreteTV`. -/
theorem meanDiscreteTV_smul (c : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    meanDiscreteTV (c • v) = |c| * meanDiscreteTV v := by
  rw [meanDiscreteTV_def, discreteTV_smul, mul_div_assoc, ← meanDiscreteTV_def]

/-- Symmetry of `discreteTV` under negation. -/
@[simp] theorem discreteTV_neg {n : ℕ} (v : Fin n → ℝ) : discreteTV (-v) = discreteTV v := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using discreteTV_smul (-1) v

/-- Symmetry of `meanDiscreteTV` under negation. -/
@[simp] theorem meanDiscreteTV_neg {n : ℕ} (v : Fin n → ℝ) :
    meanDiscreteTV (-v) = meanDiscreteTV v := by
  rw [meanDiscreteTV_def, discreteTV_neg, ← meanDiscreteTV_def]

/-- Invariance of `discreteTV` under adding a constant shift. -/
@[simp] theorem discreteTV_add_const {n : ℕ} (v : Fin n → ℝ) (c : ℝ) :
    discreteTV (fun k ↦ v k + c) = discreteTV v := by
  rcases n with _ | m <;> simp [add_sub_add_right_eq_sub]

/-- Invariance of `discreteTV` under left constant shift. -/
@[simp] theorem discreteTV_const_add {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    discreteTV (fun k ↦ c + v k) = discreteTV v := by
  simpa only [add_comm c] using discreteTV_add_const v c

/-- Invariance of `meanDiscreteTV` under adding a constant shift. -/
@[simp] theorem meanDiscreteTV_add_const {n : ℕ} (v : Fin n → ℝ) (c : ℝ) :
    meanDiscreteTV (fun k ↦ v k + c) = meanDiscreteTV v := by
  rw [meanDiscreteTV_def, discreteTV_add_const, ← meanDiscreteTV_def]

/-- Invariance of `meanDiscreteTV` under left constant shift. -/
@[simp] theorem meanDiscreteTV_const_add {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    meanDiscreteTV (fun k ↦ c + v k) = meanDiscreteTV v := by
  simpa only [add_comm c] using meanDiscreteTV_add_const v c

/-- Convexity of `discreteTV` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_discreteTV (n : ℕ) :
    ConvexOn ℝ univ (fun v : EuclideanSpace ℝ (Fin n) ↦ discreteTV v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; dsimp only
  have hcoe : (⇑(a • x + b • y) : Fin n → ℝ) = a • ⇑x + b • ⇑y := rfl
  rw [hcoe]; refine (discreteTV_add_le _ _).trans_eq ?_
  rw [discreteTV_smul, discreteTV_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul,
    smul_eq_mul]

/-- Convexity of `meanDiscreteTV` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_meanDiscreteTV (n : ℕ) :
    ConvexOn ℝ univ (fun v : EuclideanSpace ℝ (Fin n) ↦ meanDiscreteTV v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; dsimp only
  have hcoe : (⇑(a • x + b • y) : Fin n → ℝ) = a • ⇑x + b • ⇑y := rfl
  rw [hcoe]; refine (meanDiscreteTV_add_le _ _).trans_eq ?_
  rw [meanDiscreteTV_smul, meanDiscreteTV_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul,
    smul_eq_mul]

/-- Constant-vector kernel characterization of `discreteTV` for any `n : ℕ`. -/
theorem discreteTV_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    discreteTV v = 0 ↔ ∀ i j : Fin n, v i = v j := by
  rcases n with _ | m
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ discreteTV_fin_zero v⟩
  · rw [discreteTV_succ, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg _),
      ← forwardDiff_eq_zero_iff one_ne_zero v]
    refine ⟨fun h0 ↦ ?_, fun hfd k _ ↦ ?_⟩
    · ext k; have hk := sub_eq_zero.mp (abs_eq_zero.mp (h0 k (Finset.mem_univ k)))
      simp only [Pi.zero_apply, forwardDiff_apply, hk, sub_self, zero_div]
    · have hk : (v k.succ - v k.castSucc) / 1 = 0 := congr_fun hfd k
      rw [div_one] at hk; rw [abs_eq_zero]; linarith

/-- Constant-vector kernel characterization of `meanDiscreteTV` for any `n : ℕ`. -/
theorem meanDiscreteTV_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    meanDiscreteTV v = 0 ↔ ∀ i j : Fin n, v i = v j := by
  rcases n with _ | m
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ meanDiscreteTV_fin_zero v⟩
  · have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [meanDiscreteTV_def, div_eq_zero_iff, or_iff_left hm, discreteTV_eq_zero_iff]

end DiscreteTV

/-! ### 4. Cumulative Euler and Trapezoidal Integration and Quadrature Bounds -/

section DiscreteIntegrals

/-- Cumulative left-endpoint Euler integral `h * ∑_{j < k} v j` on a uniform grid. -/
def discreteEulerInt (h : ℝ) {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ h * ∑ j : Fin n, if j.val < k.val then v j else 0

/-- Cumulative trapezoidal integral `(h / 2) * ∑_{j + 1 ≤ k} (v j + v (j + 1))` on a uniform
grid. -/
noncomputable def discreteTrapzInt (h : ℝ) {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ (h / 2) * ∑ j : Fin n,
    if hj : j.val + 1 ≤ k.val ∧ j.val + 1 < n then v j + v ⟨j.val + 1, hj.2⟩ else 0

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.discreteEulerInt`. -/
theorem discreteEulerInt_def (h : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteEulerInt h v = fun k ↦ h * ∑ j : Fin n, if j.val < k.val then v j else 0 := by
  rfl

/-- Coordinatewise evaluation of `discreteEulerInt`. -/
@[simp, grind =] theorem discreteEulerInt_apply (h : ℝ) {n : ℕ} (v : Fin n → ℝ)
    (k : Fin (n + 1)) :
    discreteEulerInt h v k = h * ∑ j : Fin n, if j.val < k.val then v j else 0 := by
  rfl

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.discreteTrapzInt`. -/
theorem discreteTrapzInt_def (h : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteTrapzInt h v = fun k ↦ (h / 2) * ∑ j : Fin n,
      if hj : j.val + 1 ≤ k.val ∧ j.val + 1 < n then v j + v ⟨j.val + 1, hj.2⟩ else 0 := by
  rfl

/-- Coordinatewise evaluation of `discreteTrapzInt`. -/
@[simp, grind =] theorem discreteTrapzInt_apply (h : ℝ) {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    discreteTrapzInt h v k = (h / 2) * ∑ j : Fin n,
      if hj : j.val + 1 ≤ k.val ∧ j.val + 1 < n then v j + v ⟨j.val + 1, hj.2⟩ else 0 := by
  rfl

/-- `discreteEulerInt` vanishes at initial index `0`. -/
@[grind =] theorem discreteEulerInt_zero_idx (h : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteEulerInt h v 0 = 0 := by simp [discreteEulerInt]

/-- `discreteTrapzInt` vanishes at initial index `0`. -/
@[grind =] theorem discreteTrapzInt_zero_idx (h : ℝ) {m : ℕ} (v : Fin (m + 1) → ℝ) :
    discreteTrapzInt h v 0 = 0 := by simp [discreteTrapzInt]

/-- One-step recurrence for `discreteEulerInt`. -/
theorem discreteEulerInt_succ_sub_castSucc (h : ℝ) {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    discreteEulerInt h v k.succ - discreteEulerInt h v k.castSucc = h * v k := by
  simp only [discreteEulerInt_apply, Fin.val_succ, Fin.val_castSucc, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hjv : j.val ≠ k.val := Fin.val_ne_of_ne hjk
    have heq : (j.val < k.val + 1) ↔ (j.val < k.val) := by omega
    simp [heq]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- One-step recurrence for `discreteTrapzInt`. -/
theorem discreteTrapzInt_succ_sub_castSucc (h : ℝ) {m : ℕ} (v : Fin (m + 1) → ℝ) (k : Fin m) :
    discreteTrapzInt h v k.succ - discreteTrapzInt h v k.castSucc =
      (h / 2) * (v k.castSucc + v k.succ) := by
  simp only [discreteTrapzInt_apply, Fin.val_succ, Fin.val_castSucc, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; rw [Finset.sum_eq_single k.castSucc]
  · split_ifs with hp hn hn
    · exfalso; simp only [Fin.val_castSucc] at hn; omega
    · rw [sub_zero]; rfl
    · exfalso; exact hp ⟨by simp, by simp⟩
    · exfalso; exact hp ⟨by simp, by simp⟩
  · intro j _ hjk
    have hjv : j.val ≠ k.val := fun heq ↦ hjk (Fin.ext (by simpa [Fin.val_castSucc] using heq))
    split_ifs with h1 h2 h2
    · exact sub_self _
    · exfalso; exact h2 ⟨by omega, h1.2⟩
    · exfalso; exact h1 ⟨by omega, h2.2⟩
    · exact sub_self 0
  · intro hk; exact absurd (Finset.mem_univ k.castSucc) hk

/-- `discreteEulerInt` maps the zero vector to zero. -/
@[simp, grind =] theorem discreteEulerInt_zero (h : ℝ) (n : ℕ) :
    discreteEulerInt h (0 : Fin n → ℝ) = 0 := by ext k; simp [discreteEulerInt]

/-- Additivity of `discreteEulerInt`. -/
@[simp] theorem discreteEulerInt_add (h : ℝ) {n : ℕ} (v w : Fin n → ℝ) :
    discreteEulerInt h (v + w) = discreteEulerInt h v + discreteEulerInt h w := by
  ext k; simp only [discreteEulerInt_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Scalar homogeneity of `discreteEulerInt`. -/
@[simp] theorem discreteEulerInt_smul (h c : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteEulerInt h (c • v) = c • discreteEulerInt h v := by
  ext k; simp only [discreteEulerInt_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Negation commutation for `discreteEulerInt`. -/
@[simp] theorem discreteEulerInt_neg (h : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteEulerInt h (-v) = -discreteEulerInt h v := by
  simpa only [neg_one_smul] using discreteEulerInt_smul h (-1) v

/-- Subtraction linearity of `discreteEulerInt`. -/
@[simp] theorem discreteEulerInt_sub (h : ℝ) {n : ℕ} (v w : Fin n → ℝ) :
    discreteEulerInt h (v - w) = discreteEulerInt h v - discreteEulerInt h w := by
  rw [sub_eq_add_neg, discreteEulerInt_add, discreteEulerInt_neg, sub_eq_add_neg]

/-- `discreteTrapzInt` maps the zero vector to zero. -/
@[simp, grind =] theorem discreteTrapzInt_zero (h : ℝ) (n : ℕ) :
    discreteTrapzInt h (0 : Fin n → ℝ) = 0 := by ext k; simp [discreteTrapzInt]

/-- Additivity of `discreteTrapzInt`. -/
@[simp] theorem discreteTrapzInt_add (h : ℝ) {n : ℕ} (v w : Fin n → ℝ) :
    discreteTrapzInt h (v + w) = discreteTrapzInt h v + discreteTrapzInt h w := by
  ext k; simp only [discreteTrapzInt_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Scalar homogeneity of `discreteTrapzInt`. -/
@[simp] theorem discreteTrapzInt_smul (h c : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteTrapzInt h (c • v) = c • discreteTrapzInt h v := by
  ext k; simp only [discreteTrapzInt_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- Negation commutation for `discreteTrapzInt`. -/
@[simp] theorem discreteTrapzInt_neg (h : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    discreteTrapzInt h (-v) = -discreteTrapzInt h v := by
  simpa only [neg_one_smul] using discreteTrapzInt_smul h (-1) v

/-- Subtraction linearity of `discreteTrapzInt`. -/
@[simp] theorem discreteTrapzInt_sub (h : ℝ) {n : ℕ} (v w : Fin n → ℝ) :
    discreteTrapzInt h (v - w) = discreteTrapzInt h v - discreteTrapzInt h w := by
  rw [sub_eq_add_neg, discreteTrapzInt_add, discreteTrapzInt_neg, sub_eq_add_neg]

/-- First part of the discrete fundamental theorem of calculus for `discreteEulerInt`:
`forwardDiff h (discreteEulerInt h v) = v` for `h ≠ 0`. -/
theorem forwardDiff_discreteEulerInt {h : ℝ} (hh : h ≠ 0) {n : ℕ} (v : Fin n → ℝ) :
    forwardDiff h (discreteEulerInt h v) = v := by
  ext k; rw [forwardDiff_apply, discreteEulerInt_succ_sub_castSucc, mul_div_cancel_left₀ _ hh]

/-- Second part of the discrete fundamental theorem of calculus for `discreteEulerInt`:
`discreteEulerInt h (forwardDiff h x) k = x k - x 0` for `h ≠ 0`. -/
theorem discreteEulerInt_forwardDiff {h : ℝ} (hh : h ≠ 0) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : discreteEulerInt h (forwardDiff h x) k = x k - x 0 := by
  suffices ∀ r : ℕ, (hr : r < n + 1) →
      discreteEulerInt h (forwardDiff h x) ⟨r, hr⟩ = x ⟨r, hr⟩ - x 0 from this k.val k.isLt
  intro r; induction r with
  | zero => intro hr; rw [show (⟨0, hr⟩ : Fin (n + 1)) = 0 from rfl, discreteEulerInt_zero_idx,
      sub_self]
  | succ r ih =>
    intro hr; let j : Fin n := ⟨r, by omega⟩
    have hstep := discreteEulerInt_succ_sub_castSucc h (forwardDiff h x) j
    have hprev := ih (by omega)
    have hjs : j.succ = ⟨r + 1, hr⟩ := rfl
    have hjc : j.castSucc = ⟨r, by omega⟩ := rfl
    rw [hjs, hjc] at hstep
    have hfd : h * forwardDiff h x j = x ⟨r + 1, hr⟩ - x ⟨r, by omega⟩ := by
      rw [forwardDiff_apply, hjs, hjc, mul_div_cancel₀ _ hh]
    linarith

/-- Midpoint-average identity for the forward difference of `discreteTrapzInt` (`h ≠ 0`). -/
theorem forwardDiff_discreteTrapzInt {h : ℝ} (hh : h ≠ 0) {m : ℕ} (v : Fin (m + 1) → ℝ)
    (k : Fin m) : forwardDiff h (discreteTrapzInt h v) k = (v k.castSucc + v k.succ) / 2 := by
  rw [forwardDiff_apply, discreteTrapzInt_succ_sub_castSucc]; field_simp

/-- Exact one-dimensional Nyquist alternating kernel of `discreteTrapzInt` (`h ≠ 0`):
`discreteTrapzInt h v = 0 ↔ ∀ k, v k = (-1) ^ k * v 0`. -/
theorem discreteTrapzInt_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {m : ℕ} (v : Fin (m + 1) → ℝ) :
    discreteTrapzInt h v = 0 ↔ ∀ k : Fin (m + 1), v k = (-1 : ℝ) ^ k.val * v 0 := by
  refine ⟨fun h0 ↦ ?_, fun halt ↦ ?_⟩
  · have hstep : ∀ j : Fin m, v j.succ = -v j.castSucc := fun j ↦ by
      have hj : forwardDiff h (discreteTrapzInt h v) j = 0 := by rw [h0, forwardDiff_zero]; rfl
      rw [forwardDiff_discreteTrapzInt hh] at hj; linarith
    suffices ∀ r : ℕ, (hr : r < m + 1) → v ⟨r, hr⟩ = (-1 : ℝ) ^ r * v 0 from
      fun k ↦ this k.val k.isLt
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; have hj := hstep ⟨r, by omega⟩
      have hs : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hr⟩ := rfl
      have hc : (⟨r, by omega⟩ : Fin m).castSucc = ⟨r, by omega⟩ := rfl
      rw [hs, hc] at hj; rw [hj, ih (by omega), pow_succ']; ring
  · have hfd : forwardDiff h (discreteTrapzInt h v) = 0 := by
      ext j
      simp only [Pi.zero_apply, forwardDiff_discreteTrapzInt hh, halt j.castSucc, halt j.succ,
        Fin.val_castSucc, Fin.val_succ, pow_succ']; ring
    have hconst := (forwardDiff_eq_zero_iff hh (discreteTrapzInt h v)).mp hfd
    ext k; rw [hconst k 0, discreteTrapzInt_zero_idx]; rfl

private lemma discreteTrapzInt_eq_sum_trapezoidalRule (h : ℝ) {m : ℕ} (v : ℝ → ℝ)
    (k : Fin (m + 1)) :
    discreteTrapzInt h (fun i : Fin (m + 1) ↦ v ((i.val : ℝ) * h)) k =
      ∑ j ∈ Finset.range k.val,
        intervalIntegral.trapezoidalRule v ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) := by
  suffices ∀ r : ℕ, (hr : r < m + 1) →
      discreteTrapzInt h (fun i : Fin (m + 1) ↦ v ((i.val : ℝ) * h)) ⟨r, hr⟩ =
        ∑ j ∈ Finset.range r,
          intervalIntegral.trapezoidalRule v ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) from
    this k.val k.isLt
  intro r; induction r with
  | zero => intro hr; rw [show (⟨0, hr⟩ : Fin (m + 1)) = 0 from rfl, discreteTrapzInt_zero_idx,
      Finset.sum_range_zero]
  | succ r ih =>
    intro hr; let q : Fin m := ⟨r, by omega⟩
    have hstep :=
      discreteTrapzInt_succ_sub_castSucc h (fun i : Fin (m + 1) ↦ v ((i.val : ℝ) * h)) q
    have hqs : q.succ = ⟨r + 1, hr⟩ := rfl
    have hqc : q.castSucc = ⟨r, by omega⟩ := rfl
    rw [hqs, hqc] at hstep
    rw [Finset.sum_range_succ, ← ih (by omega), intervalIntegral.trapezoidalRule_def]
    have hpan : ((((r + 1 : ℕ) : ℝ) * h - (r : ℝ) * h) / 2) *
        (v ((r : ℝ) * h) + v (((r + 1 : ℕ) : ℝ) * h)) =
        (h / 2) * (v ((r : ℝ) * h) + v (((r + 1 : ℕ) : ℝ) * h)) := by push_cast; ring
    linarith

private lemma panel_Icc_subset {h : ℝ} (hh : 0 ≤ h) {m k j : ℕ} (hk : k ≤ m) (hj : j < k) :
    Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 ((m : ℝ) * h) :=
  Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg j) hh)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh)

private lemma sum_panel_integrals {h : ℝ} (hh : 0 ≤ h) {m : ℕ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 ((m : ℝ) * h))) (k : Fin (m + 1)) :
    ∫ t in (0 : ℝ)..((k.val : ℝ) * h), v t =
      ∑ j ∈ Finset.range k.val, ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), v t := by
  have hk_le : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hint : ∀ j < k.val,
      IntervalIntegrable v volume ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) := fun j hj ↦
    (hv_cont.mono (panel_Icc_subset hh hk_le hj)).intervalIntegrable_of_Icc
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh)
  simpa only [Nat.cast_zero, zero_mul] using
    (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ) * h) (n := k.val) hint).symm

private lemma hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have hf' : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]; exact hf.differentiable_iteratedDeriv 1 (by norm_num)
  have heq : deriv (deriv f) t = iteratedDeriv 2 f t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact heq ▸ (hf' t).hasDerivAt

/-- **Composite `O(h³ k)` / `O(h²)` error bound** for `discreteTrapzInt` on a `C²` integrand `v`:
if `0 ≤ h` and `‖iteratedDeriv 2 v t‖ ≤ M₂` on `Icc 0 (m * h)`, then at every grid index
`k : Fin (m + 1)`,
`|discreteTrapzInt h (fun i ↦ v (i * h)) k - ∫ t in 0..(k * h), v t| ≤ M₂ * k * h ^ 3 / 12`. -/
theorem abs_discreteTrapzInt_sub_integral_le {h M₂ : ℝ} (hh : 0 ≤ h) {m : ℕ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hM : ∀ t ∈ Icc 0 ((m : ℝ) * h), ‖iteratedDeriv 2 v t‖ ≤ M₂)
    (k : Fin (m + 1)) :
    |discreteTrapzInt h (fun i : Fin (m + 1) ↦ v ((i.val : ℝ) * h)) k -
        ∫ t in (0 : ℝ)..((k.val : ℝ) * h), v t| ≤ M₂ * (k.val : ℝ) * h ^ 3 / 12 := by
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hv''_cont : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 le_rfl
  have hk_le : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  rw [discreteTrapzInt_eq_sum_trapezoidalRule,
    sum_panel_integrals hh hv_diff.continuous.continuousOn k, ← Finset.sum_sub_distrib]
  have hpanel : ∀ j ∈ Finset.range k.val,
      |intervalIntegral.trapezoidalRule v ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) -
          ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), v t| ≤ M₂ * h ^ 3 / 12 := fun j hj ↦ by
    have hsub := panel_Icc_subset hh hk_le (Finset.mem_range.mp hj)
    have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh
    have hstep : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
    rw [abs_sub_comm]
    simpa only [hstep] using
      intervalIntegral.abs_integral_sub_trapezoidalRule_le hle
        (fun t _ ↦ (hv_diff t).hasDerivAt) (fun t _ ↦ hasDerivAt_deriv_of_contDiff_two hv t)
        (hv''_cont.intervalIntegrable _ _)
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t (hsub ht))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpanel).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Composite `O(h³ k)` / `O(h²)` trajectory reconstruction bound** for a `C³` signal `x`
reconstructed from exact derivative samples `deriv x (i * h)`. -/
theorem abs_add_discreteTrapzInt_deriv_sub_le_of_contDiff_three {h M₃ : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {x : ℝ → ℝ} (hx : ContDiff ℝ 3 x)
    (hM : ∀ t ∈ Icc 0 ((m : ℝ) * h), ‖iteratedDeriv 3 x t‖ ≤ M₃) (k : Fin (m + 1)) :
    |x 0 + discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
        x ((k.val : ℝ) * h)| ≤ M₃ * (k.val : ℝ) * h ^ 3 / 12 := by
  have hx3 : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) x := hx
  have hx' : ContDiff ℝ 2 (deriv x) := (contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hx3 |>.2.2
  have hM' : ∀ t ∈ Icc 0 ((m : ℝ) * h), ‖iteratedDeriv 2 (deriv x) t‖ ≤ M₃ := fun t ht ↦ by
    rw [← iteratedDeriv_succ']; exact hM t ht
  have hx_diff : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hftc : ∫ t in (0 : ℝ)..((k.val : ℝ) * h), deriv x t = x ((k.val : ℝ) * h) - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hx_diff t).hasDerivAt) (hx'.continuous.intervalIntegrable _ _)
  rw [show x 0 + discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
      x ((k.val : ℝ) * h) =
      discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
        ∫ t in (0 : ℝ)..((k.val : ℝ) * h), deriv x t by rw [hftc]; ring]
  exact abs_discreteTrapzInt_sub_integral_le hh hx' hM' k

private lemma integral_abs_sub_midpoint {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, |t - (a + b) / 2| = (b - a) ^ 2 / 4 := by
  let c : ℝ := (a + b) / 2
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hc_abs : Continuous (fun t : ℝ ↦ |t - c|) := (continuous_id.sub continuous_const).abs
  have hleft : ∫ t in a..c, |t - c| = (b - a) ^ 2 / 8 := by
    have hcongr : EqOn (fun t : ℝ ↦ |t - c|) (fun t : ℝ ↦ c - t) [[a, c]] := by
      rw [uIcc_of_le hac]; intro t ht; dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ t ∈ uIcc a c, HasDerivAt (fun s : ℝ ↦ c * s - s ^ 2 / 2) (c - t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.sub continuous_id).intervalIntegrable a c)]; dsimp [c]; ring
  have hright : ∫ t in c..b, |t - c| = (b - a) ^ 2 / 8 := by
    have hcongr : EqOn (fun t : ℝ ↦ |t - c|) (fun t : ℝ ↦ t - c) [[c, b]] := by
      rw [uIcc_of_le hcb]; intro t ht; dsimp only; exact abs_of_nonneg (sub_nonneg.mpr ht.1)
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ t ∈ uIcc c b, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - c * s) (t - c) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_id.sub continuous_const).intervalIntegrable c b)]; dsimp [c]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc_abs.intervalIntegrable a c) (hc_abs.intervalIntegrable c b), hleft, hright]; ring

private lemma abs_trapezoidalRule_deriv_sub_le_quarter {x : ℝ → ℝ} {a b M₂ : ℝ} (hab : a ≤ b)
    (hx : ContDiff ℝ 2 x) (hM : ∀ t ∈ Icc a b, ‖iteratedDeriv 2 x t‖ ≤ M₂) :
    |intervalIntegral.trapezoidalRule (deriv x) a b - (x b - x a)| ≤ M₂ * (b - a) ^ 2 / 4 := by
  let c : ℝ := (a + b) / 2
  have hx_diff : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hx'_cont : Continuous (deriv x) := by
    rw [← iteratedDeriv_one]; exact hx.continuous_iteratedDeriv 1 (by norm_num)
  have hx''_cont : Continuous (iteratedDeriv 2 x) := hx.continuous_iteratedDeriv 2 le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ [[a, b]]) ↦ (hasDerivAt_id' t).sub_const c)
    (fun t (_ : t ∈ [[a, b]]) ↦ hasDerivAt_deriv_of_contDiff_two hx t)
    intervalIntegrable_const (hx''_cont.intervalIntegrable a b)
  have hftc : ∫ t in a..b, (1 : ℝ) * deriv x t = x b - x a := by
    simp only [one_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hx_diff t).hasDerivAt) (hx'_cont.intervalIntegrable a b)
  have hpeano : intervalIntegral.trapezoidalRule (deriv x) a b - (x b - x a) =
      ∫ t in a..b, (t - c) * iteratedDeriv 2 x t := by
    rw [hibp, hftc, intervalIntegral.trapezoidalRule_def]; dsimp [c]; ring
  rw [hpeano]
  calc
    |∫ t in a..b, (t - c) * iteratedDeriv 2 x t|
        ≤ ∫ t in a..b, |(t - c) * iteratedDeriv 2 x t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, M₂ * |t - c| := by
          refine intervalIntegral.integral_mono_on hab
            (((continuous_id.sub continuous_const).mul hx''_cont).abs.intervalIntegrable a b)
            ((continuous_const.mul
              (continuous_id.sub continuous_const).abs).intervalIntegrable a b) fun t ht ↦ ?_
          rw [abs_mul, mul_comm M₂]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using hM t ht) (abs_nonneg _)
    _ = M₂ * (b - a) ^ 2 / 4 := by
          rw [intervalIntegral.integral_const_mul, integral_abs_sub_midpoint hab]; ring

/-- **First-order Peano `O(h² k)` / `O(h)` trajectory bound** for a `C²` signal `x`
reconstructed from exact derivative samples `deriv x (i * h)`:
`|x 0 + discreteTrapzInt h (fun i ↦ deriv x (i * h)) k - x (k * h)| ≤ M₂ * k * h ^ 2 / 4`. -/
theorem abs_add_discreteTrapzInt_deriv_sub_le_of_contDiff_two {h M₂ : ℝ} (hh : 0 ≤ h) {m : ℕ}
    {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hM : ∀ t ∈ Icc 0 ((m : ℝ) * h), ‖iteratedDeriv 2 x t‖ ≤ M₂) (k : Fin (m + 1)) :
    |x 0 + discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
        x ((k.val : ℝ) * h)| ≤ M₂ * (k.val : ℝ) * h ^ 2 / 4 := by
  have hx_diff : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hx'_cont : Continuous (deriv x) := by
    rw [← iteratedDeriv_one]; exact hx.continuous_iteratedDeriv 1 (by norm_num)
  have hftc_full : x ((k.val : ℝ) * h) - x 0 =
      ∑ j ∈ Finset.range k.val, (x (((j + 1 : ℕ) : ℝ) * h) - x ((j : ℝ) * h)) := by
    have hsum := sum_panel_integrals hh hx'_cont.continuousOn k
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hx_diff t).hasDerivAt) (hx'_cont.intervalIntegrable _ _)] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hx_diff t).hasDerivAt) (hx'_cont.intervalIntegrable _ _)
  have hk_le : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  rw [show x 0 + discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
        x ((k.val : ℝ) * h) =
        discreteTrapzInt h (fun i : Fin (m + 1) ↦ deriv x ((i.val : ℝ) * h)) k -
          (x ((k.val : ℝ) * h) - x 0) by ring,
    discreteTrapzInt_eq_sum_trapezoidalRule, hftc_full, ← Finset.sum_sub_distrib]
  have hpanel : ∀ j ∈ Finset.range k.val,
      |intervalIntegral.trapezoidalRule (deriv x) ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) -
          (x (((j + 1 : ℕ) : ℝ) * h) - x ((j : ℝ) * h))| ≤ M₂ * h ^ 2 / 4 := fun j hj ↦ by
    have hsub := panel_Icc_subset hh hk_le (Finset.mem_range.mp hj)
    have hle : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh
    have hstep : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
    simpa only [hstep] using
      abs_trapezoidalRule_deriv_sub_le_quarter hle hx (fun t ht ↦ hM t (hsub ht))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpanel).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Sharpness witness separating `C²` from `C³` derivative bounds: for `x(t) = t ^ 3` on `[0, 1/10]`
(`m = 1`, `h = 1/10`, `M₂ = 3/5`), `‖iteratedDeriv 2 x t‖ ≤ M₂` holds on `[0, 1/10]`, yet the
single-step trapezoidal reconstruction error `1 / 2000` strictly exceeds `M₂ * 1 * h ^ 3 / 12 =
1 / 20000`. -/
theorem exists_contDiff_two_cubic_trapz_gt_twelfth :
    ∃ (x : ℝ → ℝ) (h M₂ : ℝ),
      0 < h ∧ ContDiff ℝ 2 x ∧
        (∀ t ∈ Icc 0 ((1 : ℝ) * h), ‖iteratedDeriv 2 x t‖ ≤ M₂) ∧
        M₂ * ((1 : Fin 2).val : ℝ) * h ^ 3 / 12 <
          |x 0 + discreteTrapzInt h (fun i : Fin 2 ↦ deriv x ((i.val : ℝ) * h)) 1 -
            x (((1 : Fin 2).val : ℝ) * h)| := by
  have hd1 : deriv (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ 3 * s ^ 2 := by
    ext s; rw [(hasDerivAt_pow 3 s).deriv]; ring
  refine ⟨fun t : ℝ ↦ t ^ 3, 1 / 10, 3 / 5, by norm_num,
    (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).pow 3, fun t ht ↦ ?_, ?_⟩
  · have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3) t = 6 * t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul 3
      rw [hd.deriv]; ring
    rw [hd2, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  · have hstep := discreteTrapzInt_succ_sub_castSucc (1 / 10)
      (fun i : Fin 2 ↦ deriv (fun s : ℝ ↦ s ^ 3) ((i.val : ℝ) * (1 / 10))) 0
    have h0s : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [h0s, h0c, discreteTrapzInt_zero_idx, sub_zero] at hstep; rw [hstep, hd1]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul]; norm_num

end DiscreteIntegrals

/-! ### 5. Discrete Total Variation Regularization Functional -/

section TVRegularization

/-- The `r`-th order Euclidean-fidelity discrete total variation regularization objective
`‖y - xHat‖ + γ * meanDiscreteTV (iterForwardDiff r h xHat)` on `EuclideanSpace ℝ (Fin (n + r))`.
-/
noncomputable def tvRegObj (h γ : ℝ) (r : ℕ) {n : ℕ}
    (y xHat : EuclideanSpace ℝ (Fin (n + r))) : ℝ :=
  ‖y - xHat‖ + γ * meanDiscreteTV (iterForwardDiff r h xHat)

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.tvRegObj`. -/
theorem tvRegObj_def (h γ : ℝ) (r : ℕ) {n : ℕ}
    (y xHat : EuclideanSpace ℝ (Fin (n + r))) :
    tvRegObj h γ r y xHat = ‖y - xHat‖ + γ * meanDiscreteTV (iterForwardDiff r h xHat) := by
  rfl

/-- At zero regularization weight `γ = 0`, `tvRegObj` reduces to `‖y - xHat‖`. -/
@[simp, grind =] theorem tvRegObj_zero_reg (h : ℝ) (r : ℕ) {n : ℕ}
    (y xHat : EuclideanSpace ℝ (Fin (n + r))) : tvRegObj h 0 r y xHat = ‖y - xHat‖ := by
  simp [tvRegObj]

/-- Evaluating `tvRegObj` at `xHat = y` leaves only the regularization penalty. -/
@[simp] theorem tvRegObj_self (h γ : ℝ) (r : ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + r))) :
    tvRegObj h γ r y y = γ * meanDiscreteTV (iterForwardDiff r h y) := by simp [tvRegObj]

/-- The residual fidelity norm `‖y - xHat‖` lower-bounds `tvRegObj` whenever `0 ≤ γ`. -/
theorem norm_sub_le_tvRegObj (h : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) {n : ℕ}
    (y xHat : EuclideanSpace ℝ (Fin (n + r))) : ‖y - xHat‖ ≤ tvRegObj h γ r y xHat := by
  rw [tvRegObj_def]; exact le_add_of_nonneg_right (mul_nonneg hγ (meanDiscreteTV_nonneg _))

/-- Nonnegativity of `tvRegObj` whenever `0 ≤ γ`. -/
theorem tvRegObj_nonneg (h : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) {n : ℕ}
    (y xHat : EuclideanSpace ℝ (Fin (n + r))) : 0 ≤ tvRegObj h γ r y xHat :=
  (norm_nonneg _).trans (norm_sub_le_tvRegObj h hγ r y xHat)

private lemma continuous_forwardDiff (h : ℝ) (n : ℕ) :
    Continuous (fun x : Fin (n + 1) → ℝ ↦ forwardDiff h x) :=
  continuous_pi fun k ↦
    ((continuous_apply (A := fun _ ↦ ℝ) k.succ).sub
      (continuous_apply (A := fun _ ↦ ℝ) k.castSucc)).div_const h

private lemma continuous_iterForwardDiff (r : ℕ) (h : ℝ) (n : ℕ) :
    Continuous (fun x : Fin (n + r) → ℝ ↦ iterForwardDiff r h x) := by
  induction r generalizing n with
  | zero => exact continuous_id
  | succ r ih => exact (ih n).comp (continuous_forwardDiff h (n + r))

private lemma continuous_discreteTV (n : ℕ) :
    Continuous (fun v : Fin n → ℝ ↦ discreteTV v) := by
  rcases n with _ | m
  · simp only [discreteTV_fin_zero]; exact continuous_const
  · simp only [discreteTV_succ]
    suffices ∀ s : Finset (Fin m),
        Continuous (fun v : Fin (m + 1) → ℝ ↦ ∑ k ∈ s, |v k.castSucc - v k.succ|) from
      this Finset.univ
    intro s; induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (((continuous_apply (A := fun _ ↦ ℝ) k.castSucc).sub
        (continuous_apply (A := fun _ ↦ ℝ) k.succ)).abs).add ih

/-- Continuity of `xHat ↦ tvRegObj h γ r y xHat` on `EuclideanSpace ℝ (Fin (n + r))`. -/
theorem continuous_tvRegObj (h γ : ℝ) (r : ℕ) {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + r))) :
    Continuous (tvRegObj h γ r y) := by
  have htv : Continuous (fun xHat : EuclideanSpace ℝ (Fin (n + r)) ↦
      meanDiscreteTV (iterForwardDiff r h xHat)) :=
    (((continuous_discreteTV n).div_const (n : ℝ)).comp (continuous_iterForwardDiff r h n)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin (n + r) ↦ ℝ))
  exact (continuous_const.sub continuous_id).norm.add (continuous_const.mul htv)

/-- Convexity of `tvRegObj h γ r y` on `EuclideanSpace ℝ (Fin (n + r))` for `0 ≤ γ`. -/
theorem convexOn_tvRegObj (h : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) {n : ℕ}
    (y : EuclideanSpace ℝ (Fin (n + r))) : ConvexOn ℝ univ (tvRegObj h γ r y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hsplit : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    calc
      y - (a • x₁ + b • x₂) = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (y - x₁) + b • (y - x₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖y - (a • x₁ + b • x₂)‖ ≤ a * ‖y - x₁‖ + b * ‖y - x₂‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hcoe : (⇑(a • x₁ + b • x₂) : Fin (n + r) → ℝ) = a • ⇑x₁ + b • ⇑x₂ := rfl
  have htv : meanDiscreteTV (iterForwardDiff r h (a • x₁ + b • x₂)) ≤
      a * meanDiscreteTV (iterForwardDiff r h x₁) +
        b * meanDiscreteTV (iterForwardDiff r h x₂) := by
    rw [hcoe, iterForwardDiff_add, iterForwardDiff_smul, iterForwardDiff_smul]
    refine (meanDiscreteTV_add_le _ _).trans ?_
    rw [meanDiscreteTV_smul, meanDiscreteTV_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hγtv := mul_le_mul_of_nonneg_left htv hγ
  simp only [tvRegObj_def, smul_eq_mul]; linarith

/-- Coercivity and global minimizer existence for `tvRegObj` on `EuclideanSpace ℝ (Fin (n + r))`
when `0 ≤ γ`. -/
theorem exists_isMinOn_tvRegObj (h : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) {n : ℕ}
    (y : EuclideanSpace ℝ (Fin (n + r))) :
    ∃ xStar : EuclideanSpace ℝ (Fin (n + r)), IsMinOn (tvRegObj h γ r y) univ xStar := by
  let R : ℝ := tvRegObj h γ r y y
  have hy_mem : y ∈ Metric.closedBall y R :=
    Metric.mem_closedBall_self (tvRegObj_nonneg h hγ r y y)
  obtain ⟨xStar, _, hxStar⟩ :=
    (isCompact_closedBall y R).exists_isMinOn ⟨y, hy_mem⟩
      (continuous_tvRegObj h γ r y).continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall y R
  · exact hxStar hx
  · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hx
    exact (hxStar hy_mem).trans (hx.le.trans (norm_sub_le_tvRegObj h hγ r y x))

/-- At zero regularization (`γ = 0`), `xStar` globally minimizes `tvRegObj h 0 r y` if and only if
`xStar = y`. -/
theorem isMinOn_tvRegObj_zero_iff (h : ℝ) (r : ℕ) {n : ℕ}
    (y xStar : EuclideanSpace ℝ (Fin (n + r))) :
    IsMinOn (tvRegObj h 0 r y) univ xStar ↔ xStar = y := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : tvRegObj h 0 r y xStar ≤ tvRegObj h 0 r y y := hmin (mem_univ y)
    simp only [tvRegObj_zero_reg, sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm
  · rintro rfl x _
    simp only [Set.mem_ofPred_eq, tvRegObj_zero_reg, sub_self, norm_zero, norm_nonneg]

/-- **Pareto regularization monotonicity**: if `0 ≤ γ₁ < γ₂` and `x₁`, `x₂` globally minimize
`tvRegObj h γ₁ r y` and `tvRegObj h γ₂ r y`, then `x₂` has smaller-or-equal derivative total
variation and larger-or-equal data residual norm than `x₁`. -/
theorem meanDiscreteTV_le_and_norm_sub_le_of_isMinOn_tvRegObj (h : ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (r : ℕ) {n : ℕ}
    (y x₁ x₂ : EuclideanSpace ℝ (Fin (n + r)))
    (hmin₁ : IsMinOn (tvRegObj h γ₁ r y) univ x₁)
    (hmin₂ : IsMinOn (tvRegObj h γ₂ r y) univ x₂) :
    meanDiscreteTV (iterForwardDiff r h x₂) ≤ meanDiscreteTV (iterForwardDiff r h x₁) ∧
      ‖y - x₁‖ ≤ ‖y - x₂‖ := by
  have h1 : tvRegObj h γ₁ r y x₁ ≤ tvRegObj h γ₁ r y x₂ := hmin₁ (mem_univ x₂)
  have h2 : tvRegObj h γ₂ r y x₂ ≤ tvRegObj h γ₂ r y x₁ := hmin₂ (mem_univ x₁)
  rw [tvRegObj_def, tvRegObj_def] at h1 h2
  have htv : meanDiscreteTV (iterForwardDiff r h x₂) ≤
      meanDiscreteTV (iterForwardDiff r h x₁) := by
    have hdiff : (γ₂ - γ₁) *
        (meanDiscreteTV (iterForwardDiff r h x₂) -
          meanDiscreteTV (iterForwardDiff r h x₁)) ≤ 0 := by linarith
    have hpos : 0 < γ₂ - γ₁ := sub_pos.mpr hγ
    nlinarith
  have hγ₁_tv := mul_le_mul_of_nonneg_left htv hγ₁
  exact ⟨htv, by linarith⟩

/-! ### 6. Concrete Nondegenerate Four-Point Benchmarks -/

/-- Alternating four-point sawtooth vector `(1, -1, 1, -1)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def sawtoothFin4 : EuclideanSpace ℝ (Fin (3 + 1)) :=
  toLp 2 fun i : Fin (3 + 1) ↦ (-1 : ℝ) ^ i.val

/-- Definitional unfolding of `PaperLib.NumericalDifferentiation.sawtoothFin4`. -/
theorem sawtoothFin4_def :
    sawtoothFin4 = toLp 2 fun i : Fin (3 + 1) ↦ (-1 : ℝ) ^ i.val := by
  rfl

/-- Coordinatewise evaluation of `sawtoothFin4`. -/
@[simp, grind =] theorem sawtoothFin4_apply (i : Fin (3 + 1)) :
    sawtoothFin4 i = (-1 : ℝ) ^ i.val := by
  rfl

/-- Euclidean norm `‖sawtoothFin4‖ = 2` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem norm_sawtoothFin4 : ‖sawtoothFin4‖ = 2 := by
  have hsq : ‖sawtoothFin4‖ ^ 2 = (2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [sawtoothFin4_apply, Fin.val_zero, Fin.val_succ, Real.norm_eq_abs]; norm_num
  nlinarith [norm_nonneg sawtoothFin4]

/-- Exact sample-mean total variation `8 / 3` of the unit-step first difference of
`sawtoothFin4`. -/
theorem meanDiscreteTV_forwardDiff_sawtoothFin4 :
    meanDiscreteTV (iterForwardDiff 1 1 sawtoothFin4) = 8 / 3 := by
  rw [meanDiscreteTV_def, discreteTV_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [iterForwardDiff_one_apply, sawtoothFin4_apply, Fin.val_succ, Fin.val_castSucc,
    Fin.val_zero]; norm_num

/-- Whenever `3 / 4 < γ`, the constant zero candidate achieves strictly smaller `tvRegObj` on
`sawtoothFin4` than the unsmoothed observation `sawtoothFin4` itself. -/
theorem tvRegObj_zero_lt_self_sawtoothFin4 {γ : ℝ} (hγ : 3 / 4 < γ) :
    tvRegObj 1 γ 1 sawtoothFin4 0 < tvRegObj 1 γ 1 sawtoothFin4 sawtoothFin4 := by
  have hz : tvRegObj 1 γ 1 sawtoothFin4 0 = 2 := by
    have hcoe0 : (⇑(0 : EuclideanSpace ℝ (Fin (3 + 1))) : Fin (3 + 1) → ℝ) = 0 := rfl
    rw [tvRegObj_def, sub_zero, norm_sawtoothFin4, hcoe0, iterForwardDiff_zero_vec,
      meanDiscreteTV_zero, mul_zero, add_zero]
  rw [hz, tvRegObj_self, meanDiscreteTV_forwardDiff_sawtoothFin4]; linarith

/-- Nondegenerate four-point total-variation regularization witness: for every `γ > 3 / 4`,
`tvRegObj 1 γ 1 sawtoothFin4` attains a global minimum `xStar ≠ sawtoothFin4` whose derivative
has strictly smaller `meanDiscreteTV` than `sawtoothFin4`. -/
theorem exists_ne_and_meanDiscreteTV_lt_sawtoothFin4 {γ : ℝ} (hγ : 3 / 4 < γ) :
    ∃ xStar : EuclideanSpace ℝ (Fin (3 + 1)),
      IsMinOn (tvRegObj 1 γ 1 sawtoothFin4) univ xStar ∧
        xStar ≠ sawtoothFin4 ∧
        meanDiscreteTV (iterForwardDiff 1 1 xStar) <
          meanDiscreteTV (iterForwardDiff 1 1 sawtoothFin4) := by
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨xStar, hxStar⟩ := exists_isMinOn_tvRegObj 1 hγ0 1 sawtoothFin4
  have hlt : tvRegObj 1 γ 1 sawtoothFin4 xStar < tvRegObj 1 γ 1 sawtoothFin4 sawtoothFin4 :=
    (hxStar (mem_univ 0)).trans_lt (tvRegObj_zero_lt_self_sawtoothFin4 hγ)
  have hne : xStar ≠ sawtoothFin4 := by rintro rfl; exact lt_irrefl _ hlt
  have htv_lt : meanDiscreteTV (iterForwardDiff 1 1 xStar) <
      meanDiscreteTV (iterForwardDiff 1 1 sawtoothFin4) := by
    rw [tvRegObj_def, tvRegObj_self] at hlt
    have hnorm : 0 ≤ ‖sawtoothFin4 - xStar‖ := norm_nonneg _
    have hmul : γ * meanDiscreteTV (iterForwardDiff 1 1 xStar) <
        γ * meanDiscreteTV (iterForwardDiff 1 1 sawtoothFin4) := by linarith
    exact lt_of_mul_lt_mul_left hmul hγ0
  exact ⟨xStar, hxStar, hne, htv_lt⟩

end TVRegularization

end PaperLib.NumericalDifferentiation
