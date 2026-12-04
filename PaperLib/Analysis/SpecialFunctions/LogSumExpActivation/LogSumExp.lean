/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Softmax
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Temperature-Scaled LogSumExp, Softmax, Hessian Geometry, and Gibbs Duality

This module develops the finite-index log-sum-exp activation family
`LSE_β(x) = β⁻¹ log ∑_{i ∈ s} exp(β x_i)` and its associated inverse-temperature softmax weights
`tempSoftmax β s x i = exp(β x_i) / ∑_{j ∈ s} exp(β x_j)`, bridging directly to
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp` and
`PaperLib.Analysis.SpecialFunctions.Softmax` under standard Lean axioms:

1. **Core definitions and algebraic API**: `PaperLib.SpecialActivation.finsetLogSumExp`,
   `PaperLib.SpecialActivation.tempLogSumExp`, `PaperLib.SpecialActivation.tempSoftmax`,
   `PaperLib.SpecialActivation.finsetEntropy`, and `PaperLib.SpecialActivation.tempHessianMatrix`,
   together with shift equivariance/invariance, monotonicity, simplex weight properties, and
   entropy bounds.
2. **Sharp sandwich bounds and uniform tropical convergence**: for `β > 0` and nonempty `s`,
   `max_{i ∈ s} x_i ≤ tempLogSumExp β s x ≤ max_{i ∈ s} x_i + log |s| / β`, yielding pointwise
   and uniform `O(β⁻¹)` convergence to the tropical maximum `s.sup' hs x` as `β → ∞`.
3. **Smoothness, gradient, Hessian, convexity, and Lipschitz regularity**: `C^∞` regularity of
   `tempLogSumExp` and `tempSoftmax`, exact Fréchet derivative and Euclidean gradient
   `∇ LSE_β = tempSoftmax β`, positive semidefiniteness and variance representation of the
   Hessian `β (diag(p) - p pᵀ)`, sharp quadratic upper bound `uᵀ H u ≤ (β / 2) ∑_{i ∈ s} u_i²`,
   Euclidean operator norm bound `‖H‖ ≤ β`, `1`-Lipschitz continuity of `tempLogSumExp` in `ℓ_∞`,
   `β`-Lipschitz continuity of `tempSoftmax` in `ℓ₂`, the quadratic `β`-smoothness upper bound
   for `tempLogSumExp` on `EuclideanSpace ℝ ι`, and global convexity.
4. **Gibbs–Donsker–Varadhan variational duality**: exact KL divergence gap identity via
   `InformationTheory.klFun`, maximization over the simplex with `β⁻¹`-scaled Shannon entropy,
   and unique attainment at `tempSoftmax β s x`.
5. **Two-dimensional sharpness examples**: strict sandwich bounds, constant-vector attainment,
   Hessian positive semidefiniteness and sharpness, and strict variational duality gap on `Fin 2`.

## Main definitions

* `PaperLib.SpecialActivation.finsetLogSumExp`: unit-temperature finite log-sum-exp functional.
* `PaperLib.SpecialActivation.tempLogSumExp`: inverse-temperature `β` log-sum-exp functional.
* `PaperLib.SpecialActivation.tempSoftmax`: inverse-temperature `β` softmax weights.
* `PaperLib.SpecialActivation.finsetEntropy`: discrete Shannon entropy on a finite index set.
* `PaperLib.SpecialActivation.tempHessianMatrix`: Hessian matrix `β • (diag(p_s) - p_s p_sᵀ)`.

## Main results

* `PaperLib.SpecialActivation.sup'_le_tempLogSumExp`,
  `PaperLib.SpecialActivation.tempLogSumExp_le_sup'_add_log_card_div`,
  `PaperLib.SpecialActivation.tempLogSumExp_sandwich`,
  `PaperLib.SpecialActivation.abs_tempLogSumExp_sub_sup'_le`,
  `PaperLib.SpecialActivation.tendsto_tempLogSumExp_atTop`,
  `PaperLib.SpecialActivation.tendstoUniformly_tempLogSumExp_atTop`: sharp tropical sandwich
  bounds and uniform convergence as `β → ∞`.
* `PaperLib.SpecialActivation.contDiff_tempLogSumExp`,
  `PaperLib.SpecialActivation.contDiff_tempSoftmax`,
  `PaperLib.SpecialActivation.hasFDerivAt_tempLogSumExp`,
  `PaperLib.SpecialActivation.hasGradientAt_tempLogSumExp_univ`,
  `PaperLib.SpecialActivation.hasFDerivAt_tempSoftmax`,
  `PaperLib.SpecialActivation.hasFDerivAt_tempSoftmax_euclidean_univ`: `C^∞` smoothness,
  Fréchet derivatives, and Euclidean gradient/Hessian identification.
* `PaperLib.SpecialActivation.isHermitian_tempHessianMatrix`,
  `PaperLib.SpecialActivation.posSemidef_tempHessianMatrix`,
  `PaperLib.SpecialActivation.dotProduct_tempHessianMatrix_mulVec_self`,
  `PaperLib.SpecialActivation.dotProduct_tempHessianMatrix_mulVec_le`,
  `PaperLib.SpecialActivation.norm_tempHessianMatrix_mulVec_euclidean_le`,
  `PaperLib.SpecialActivation.norm_tempHessianMatrix_toEuclideanCLM_le`: Hessian symmetry,
  positive semidefiniteness, variance form, sharp `β / 2` quadratic bound, and spectral norm
  bound.
* `PaperLib.SpecialActivation.lipschitzWith_one_tempLogSumExp`,
  `PaperLib.SpecialActivation.lipschitzWith_tempSoftmax_euclidean`,
  `PaperLib.SpecialActivation.tempLogSumExp_smooth_upper_bound`,
  `PaperLib.SpecialActivation.convexOn_univ_tempLogSumExp`: Lipschitz continuity, `β`-smoothness
  quadratic upper bound, and global convexity.
* `PaperLib.SpecialActivation.tempLogSumExp_sub_gibbs_eq_inv_mul_kl`,
  `PaperLib.SpecialActivation.gibbs_le_tempLogSumExp`,
  `PaperLib.SpecialActivation.gibbs_eq_tempLogSumExp_iff`,
  `PaperLib.SpecialActivation.tempLogSumExp_gibbs_duality`: exact Gibbs–Donsker–Varadhan KL gap
  identity and unique simplex maximization.

## References

* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, §3.1.5 (Example 3.14) and §3.2.5, ISBN 978-0-521-83378-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Ch. 2.
* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. **36** (1983), 183–212.
* Yu. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Applied
  Optimization **87**, Springer / Kluwer Academic Publishers, §2.1.

## Tags

log-sum-exp, softmax, Shannon entropy, Hessian, Gibbs duality, smoothness, Lipschitz
-/

public section

namespace PaperLib.SpecialActivation

open scoped InnerProductSpace Matrix NNReal Topology

universe u

variable {ι : Type u}

/-! ### 1. Core Definitions and Basic API -/

/-- The finite-index log-sum-exp functional `log (∑ i ∈ s, exp (x i))`. -/
noncomputable def finsetLogSumExp (s : Finset ι) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i ∈ s, Real.exp (x i))

/-- Definitional expansion of `finsetLogSumExp`. -/
theorem finsetLogSumExp_def (s : Finset ι) (x : ι → ℝ) :
    finsetLogSumExp s x = Real.log (∑ i ∈ s, Real.exp (x i)) := by rfl

/-- `finsetLogSumExp` coincides with `Finset.logSumExp`. -/
theorem finsetLogSumExp_eq_logSumExp (s : Finset ι) (x : ι → ℝ) :
    finsetLogSumExp s x = s.logSumExp x := by
  rw [finsetLogSumExp_def, Finset.logSumExp_def]

/-- `finsetLogSumExp` vanishes on the empty index set. -/
@[simp, grind =]
theorem finsetLogSumExp_empty (x : ι → ℝ) : finsetLogSumExp (∅ : Finset ι) x = 0 := by
  rw [finsetLogSumExp_eq_logSumExp, Finset.logSumExp_empty]

/-- On a singleton `{a}`, `finsetLogSumExp` evaluates to `x a`. -/
@[simp, grind =]
theorem finsetLogSumExp_singleton (a : ι) (x : ι → ℝ) :
    finsetLogSumExp ({a} : Finset ι) x = x a := by
  rw [finsetLogSumExp_eq_logSumExp, Finset.logSumExp_singleton]

/-- Exponentiating `finsetLogSumExp` recovers the partition sum `∑ i ∈ s, exp (x i)`. -/
theorem exp_finsetLogSumExp {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Real.exp (finsetLogSumExp s x) = ∑ i ∈ s, Real.exp (x i) := by
  rw [finsetLogSumExp_eq_logSumExp, Finset.exp_logSumExp hs]

/-- On a constant vector, `finsetLogSumExp s (fun _ ↦ c) = c + log |s|`. -/
theorem finsetLogSumExp_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    finsetLogSumExp s (fun _ ↦ c) = c + Real.log s.card := by
  rw [finsetLogSumExp_eq_logSumExp, Finset.logSumExp_const hs]

/-- Shift equivariance: adding a constant `c` shifts `finsetLogSumExp` by `c`. -/
theorem finsetLogSumExp_add_const {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (c : ℝ) :
    finsetLogSumExp s (fun i ↦ x i + c) = finsetLogSumExp s x + c := by
  rw [finsetLogSumExp_eq_logSumExp, Finset.logSumExp_add_const hs,
    ← finsetLogSumExp_eq_logSumExp]

/-- Pointwise monotonicity of `finsetLogSumExp` on a nonempty finite index set. -/
@[gcongr]
theorem finsetLogSumExp_mono {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hxy : ∀ i ∈ s, x i ≤ y i) : finsetLogSumExp s x ≤ finsetLogSumExp s y := by
  rw [finsetLogSumExp_eq_logSumExp, finsetLogSumExp_eq_logSumExp]
  exact Finset.logSumExp_mono hs hxy

/-- `finsetLogSumExp s` is convex on `Set.univ` for every nonempty finite set `s`. -/
theorem convexOn_univ_finsetLogSumExp {s : Finset ι} (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ (finsetLogSumExp s) := by
  have heq : finsetLogSumExp s = s.logSumExp := funext (finsetLogSumExp_eq_logSumExp s)
  rw [heq]
  exact Finset.convexOn_univ_logSumExp hs

/-- The inverse-temperature log-sum-exp functional
`LSE_β(x) = β⁻¹ * log (∑ i ∈ s, exp (β * x i))`. -/
noncomputable def tempLogSumExp (β : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ i ∈ s, Real.exp (β * x i))

/-- Definitional expansion of `tempLogSumExp`. -/
theorem tempLogSumExp_def (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp β s x = β⁻¹ * Real.log (∑ i ∈ s, Real.exp (β * x i)) := by rfl

/-- `tempLogSumExp` expressed in terms of `Finset.logSumExp`. -/
theorem tempLogSumExp_eq_inv_mul_logSumExp (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp β s x = β⁻¹ * s.logSumExp (fun i ↦ β * x i) := by
  rw [tempLogSumExp_def, Finset.logSumExp_def]

/-- `tempLogSumExp` equals the negated softmin free energy on `-x`. -/
theorem tempLogSumExp_eq_neg_softmin (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp β s x = -s.softmin β (fun i ↦ -x i) := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, Finset.softmin_def]
  have hfun : (fun i ↦ -(β * -x i)) = (fun i ↦ β * x i) := funext fun _ ↦ by ring
  rw [hfun]
  ring

/-- At unit inverse temperature `β = 1`, `tempLogSumExp` reduces to `finsetLogSumExp`. -/
@[simp, grind =]
theorem tempLogSumExp_one (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp 1 s x = finsetLogSumExp s x := by
  simp [tempLogSumExp_def, finsetLogSumExp_def]

/-- At `β = 0`, `tempLogSumExp` evaluates to `0` (under totalized `0⁻¹ = 0`). -/
@[simp, grind =]
theorem tempLogSumExp_zero_temp (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp 0 s x = 0 := by
  simp [tempLogSumExp_def]

/-- `tempLogSumExp` vanishes on the empty index set. -/
@[simp, grind =]
theorem tempLogSumExp_empty (β : ℝ) (x : ι → ℝ) :
    tempLogSumExp β (∅ : Finset ι) x = 0 := by
  simp [tempLogSumExp_def]

/-- On a singleton `{a}`, `tempLogSumExp β {a} x = x a` for every `β ≠ 0`. -/
theorem tempLogSumExp_singleton {β : ℝ} (hβ : β ≠ 0) (a : ι) (x : ι → ℝ) :
    tempLogSumExp β ({a} : Finset ι) x = x a := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, Finset.logSumExp_singleton, inv_mul_cancel_left₀ hβ]

/-- On a constant vector, `tempLogSumExp β s (fun _ ↦ c) = c + log |s| / β` for `β ≠ 0`. -/
theorem tempLogSumExp_const {β : ℝ} (hβ : β ≠ 0) {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    tempLogSumExp β s (fun _ ↦ c) = c + Real.log s.card / β := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, Finset.logSumExp_const hs]
  field_simp [hβ]

/-- Shift equivariance: `tempLogSumExp β s (x + c) = tempLogSumExp β s x + c` for `β ≠ 0`. -/
theorem tempLogSumExp_add_const {β : ℝ} (hβ : β ≠ 0) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    tempLogSumExp β s (fun i ↦ x i + c) = tempLogSumExp β s x + c := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, tempLogSumExp_eq_inv_mul_logSumExp]
  have hfun : (fun i ↦ β * (x i + c)) = (fun i ↦ β * x i + β * c) := funext fun _ ↦ by ring
  rw [hfun, Finset.logSumExp_add_const hs]
  field_simp [hβ]

/-- Pointwise monotonicity of `tempLogSumExp` for `β > 0`. -/
@[gcongr]
theorem tempLogSumExp_mono {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → ℝ} (hxy : ∀ i ∈ s, x i ≤ y i) :
    tempLogSumExp β s x ≤ tempLogSumExp β s y := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp, tempLogSumExp_eq_inv_mul_logSumExp]
  exact mul_le_mul_of_nonneg_left
    (Finset.logSumExp_mono hs fun i hi ↦ mul_le_mul_of_nonneg_left (hxy i hi) hβ.le)
    (inv_nonneg.mpr hβ.le)

/-- Negating the inverse temperature negates both the input and output of `tempLogSumExp`. -/
theorem tempLogSumExp_neg_temp (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempLogSumExp (-β) s x = -tempLogSumExp β s (fun i ↦ -x i) := by
  rw [tempLogSumExp_def, tempLogSumExp_def, inv_neg, neg_mul]
  simp_rw [neg_mul, ← mul_neg]

/-- The inverse-temperature softmax probability weights
`exp(β * x i) / ∑ j ∈ s, exp(β * x j)`. -/
noncomputable def tempSoftmax (β : ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * x i) / ∑ j ∈ s, Real.exp (β * x j)

/-- Unapplied definitional expansion of `tempSoftmax`. -/
theorem tempSoftmax_def (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempSoftmax β s x = fun i ↦ Real.exp (β * x i) / ∑ j ∈ s, Real.exp (β * x j) := by rfl

/-- Pointwise definitional expansion of `tempSoftmax`. -/
theorem tempSoftmax_apply (β : ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) :
    tempSoftmax β s x i = Real.exp (β * x i) / ∑ j ∈ s, Real.exp (β * x j) := by rfl

/-- `tempSoftmax` coincides with `Finset.softmax` evaluated on the scaled vector `β • x`. -/
theorem tempSoftmax_eq_softmax (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempSoftmax β s x = s.softmax (fun j ↦ β * x j) :=
  funext fun i ↦ by rw [tempSoftmax_apply, Finset.softmax_apply]

/-- At unit inverse temperature `β = 1`, `tempSoftmax` coincides with `Finset.softmax`. -/
@[simp, grind =]
theorem tempSoftmax_one (s : Finset ι) (x : ι → ℝ) :
    tempSoftmax 1 s x = s.softmax x := by
  simp [tempSoftmax_eq_softmax]

/-- On the empty index set, `tempSoftmax` vanishes identically. -/
@[simp, grind =]
theorem tempSoftmax_empty (β : ℝ) (x : ι → ℝ) :
    tempSoftmax β (∅ : Finset ι) x = 0 := by
  rw [tempSoftmax_eq_softmax, Finset.softmax_empty]

/-- On a singleton `{a}`, `tempSoftmax` assigns weight `1` to `a`. -/
@[simp, grind =]
theorem tempSoftmax_singleton_self (β : ℝ) (a : ι) (x : ι → ℝ) :
    tempSoftmax β ({a} : Finset ι) x a = 1 := by
  rw [tempSoftmax_eq_softmax, Finset.softmax_singleton_self]

/-- Every `tempSoftmax` weight is nonnegative. -/
theorem tempSoftmax_nonneg (β : ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) :
    0 ≤ tempSoftmax β s x i := by
  rw [tempSoftmax_eq_softmax]
  exact Finset.softmax_nonneg s (fun j ↦ β * x j) i

/-- On a nonempty finite index set, every `tempSoftmax` weight is strictly positive. -/
theorem tempSoftmax_pos (β : ℝ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (i : ι) :
    0 < tempSoftmax β s x i := by
  rw [tempSoftmax_eq_softmax]
  exact Finset.softmax_pos hs (fun j ↦ β * x j) i

/-- For `i ∈ s`, `tempSoftmax β s x i ≤ 1`. -/
theorem tempSoftmax_le_one (β : ℝ) {s : Finset ι} (x : ι → ℝ) {i : ι} (hi : i ∈ s) :
    tempSoftmax β s x i ≤ 1 := by
  rw [tempSoftmax_eq_softmax]
  exact Finset.softmax_le_one (fun j ↦ β * x j) hi

/-- The `tempSoftmax` weights sum to `1` over any nonempty finite index set `s`. -/
@[simp, grind =]
theorem sum_tempSoftmax (β : ℝ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    ∑ i ∈ s, tempSoftmax β s x i = 1 := by
  simp_rw [tempSoftmax_eq_softmax]
  exact Finset.sum_softmax hs (fun j ↦ β * x j)

/-- On any nonempty finite index set `s`, `tempSoftmax β s x` is a simplex weight on `s`. -/
theorem isSimplexWeightOn_tempSoftmax (β : ℝ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    s.IsSimplexWeightOn (tempSoftmax β s x) := by
  rw [tempSoftmax_eq_softmax]
  exact Finset.isSimplexWeightOn_softmax hs (fun j ↦ β * x j)

/-- Shift invariance: adding a constant `c` to every coordinate leaves `tempSoftmax` unchanged. -/
@[simp]
theorem tempSoftmax_add_const (β : ℝ) (s : Finset ι) (x : ι → ℝ) (c : ℝ) :
    tempSoftmax β s (fun j ↦ x j + c) = tempSoftmax β s x := by
  rw [tempSoftmax_eq_softmax, tempSoftmax_eq_softmax]
  have hfun : (fun j ↦ β * (x j + c)) = (fun j ↦ β * x j + β * c) := funext fun _ ↦ by ring
  rw [hfun, Finset.softmax_add_const]

/-- On a constant vector, `tempSoftmax` produces the uniform distribution `(s.card : ℝ)⁻¹`. -/
theorem tempSoftmax_const (β : ℝ) {s : Finset ι} (hs : s.Nonempty) (c : ℝ) (i : ι) :
    tempSoftmax β s (fun _ ↦ c) i = (s.card : ℝ)⁻¹ := by
  rw [tempSoftmax_eq_softmax]
  exact Finset.softmax_const hs (β * c) i

/-- Exact log-weight formula: `log (tempSoftmax β s x i) = β * (x i - tempLogSumExp β s x)`
for `β ≠ 0` and nonempty `s`. -/
theorem log_tempSoftmax {β : ℝ} (hβ : β ≠ 0) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) (i : ι) :
    Real.log (tempSoftmax β s x i) = β * (x i - tempLogSumExp β s x) := by
  rw [tempSoftmax_eq_softmax, Finset.log_softmax hs, tempLogSumExp_eq_inv_mul_logSumExp]
  field_simp [hβ]

/-- Discrete Shannon entropy `-∑ i ∈ s, p i * log (p i)` of a weight vector `p` on `s`. -/
noncomputable def finsetEntropy (s : Finset ι) (p : ι → ℝ) : ℝ :=
  -∑ i ∈ s, p i * Real.log (p i)

/-- Definitional expansion of `finsetEntropy`. -/
theorem finsetEntropy_def (s : Finset ι) (p : ι → ℝ) :
    finsetEntropy s p = -∑ i ∈ s, p i * Real.log (p i) := by rfl

/-- Shannon entropy vanishes on the empty index set. -/
@[simp, grind =]
theorem finsetEntropy_empty (p : ι → ℝ) : finsetEntropy (∅ : Finset ι) p = 0 := by
  simp [finsetEntropy_def]

/-- Shannon entropy is nonnegative on every simplex weight `p` on `s`. -/
theorem finsetEntropy_nonneg {s : Finset ι} {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) :
    0 ≤ finsetEntropy s p := by
  rw [finsetEntropy_def, neg_nonneg]
  rcases Finset.isSimplexWeightOn_iff.mp hp with ⟨hp_nonneg, hp_sum⟩
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hpi_le_one : p i ≤ 1 := (Finset.single_le_sum hp_nonneg hi).trans hp_sum.le
  rcases eq_or_lt_of_le (hp_nonneg i hi) with hzero | hpos
  · simp [← hzero]
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hpi_le_one)

/-- Shannon entropy of any simplex weight on `s` is at most `log |s|`. -/
theorem finsetEntropy_le_log_card {s : Finset ι} {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) :
    finsetEntropy s p ≤ Real.log s.card := by
  have h := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp (fun _ ↦ (0 : ℝ))
  rw [Finset.logSumExp_const hp.nonempty] at h
  rw [finsetEntropy_def]
  simpa using h

/-- The Hessian matrix of `tempLogSumExp β s` at `x`:
`β • (diag(p_s) - p_s p_sᵀ)` where `p_s i = tempSoftmax β s x i` for `i ∈ s` and `0` otherwise. -/
noncomputable def tempHessianMatrix [DecidableEq ι] (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  let q : ι → ℝ := fun i ↦ if i ∈ s then tempSoftmax β s x i else 0
  β • (Matrix.diagonal q - Matrix.vecMulVec q q)

/-- Definitional expansion of `tempHessianMatrix`. -/
theorem tempHessianMatrix_def [DecidableEq ι] (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    tempHessianMatrix β s x =
      β • (Matrix.diagonal (fun i ↦ if i ∈ s then tempSoftmax β s x i else 0) -
        Matrix.vecMulVec (fun i ↦ if i ∈ s then tempSoftmax β s x i else 0)
          (fun i ↦ if i ∈ s then tempSoftmax β s x i else 0)) := by rfl

/-- Over `Finset.univ`, `tempHessianMatrix` simplifies to `β • (diag(p) - p pᵀ)`. -/
theorem tempHessianMatrix_univ [Fintype ι] [DecidableEq ι] (β : ℝ) (x : ι → ℝ) :
    tempHessianMatrix β Finset.univ x =
      β • (Matrix.diagonal (tempSoftmax β Finset.univ x) -
        Matrix.vecMulVec (tempSoftmax β Finset.univ x) (tempSoftmax β Finset.univ x)) := by
  simp [tempHessianMatrix_def]

/-! ### 2. Sharp Sandwich Bounds and Uniform Tropical Convergence -/

private lemma sup'_mul_pos {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    s.sup' hs (fun i ↦ β * x i) = β * s.sup' hs x := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' x hi) hβ.le) ?_
  obtain ⟨i₀, hi₀, hx₀⟩ := Finset.exists_mem_eq_sup' hs x
  rw [hx₀]
  exact Finset.le_sup' (fun i ↦ β * x i) hi₀

/-- Lower sandwich bound: `max_{i ∈ s} x_i ≤ tempLogSumExp β s x` for `β > 0`. -/
theorem sup'_le_tempLogSumExp {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) : s.sup' hs x ≤ tempLogSumExp β s x := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp]
  have hsup : β * s.sup' hs x ≤ s.logSumExp (fun i ↦ β * x i) := by
    rw [← sup'_mul_pos hβ hs x]
    exact Finset.sup'_le_logSumExp hs (fun i ↦ β * x i)
  calc
    s.sup' hs x = β⁻¹ * (β * s.sup' hs x) := by field_simp [hβ.ne']
    _ ≤ β⁻¹ * s.logSumExp (fun i ↦ β * x i) :=
      mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hβ.le)

/-- Upper sandwich bound: `tempLogSumExp β s x ≤ max_{i ∈ s} x_i + log |s| / β` for `β > 0`. -/
theorem tempLogSumExp_le_sup'_add_log_card_div {β : ℝ} (hβ : 0 < β) {s : Finset ι}
    (hs : s.Nonempty) (x : ι → ℝ) :
    tempLogSumExp β s x ≤ s.sup' hs x + Real.log s.card / β := by
  rw [tempLogSumExp_eq_inv_mul_logSumExp]
  have hsup : s.logSumExp (fun i ↦ β * x i) ≤ β * s.sup' hs x + Real.log s.card := by
    rw [← sup'_mul_pos hβ hs x]
    exact Finset.logSumExp_le_sup'_add_log_card hs (fun i ↦ β * x i)
  calc
    β⁻¹ * s.logSumExp (fun i ↦ β * x i)
      ≤ β⁻¹ * (β * s.sup' hs x + Real.log s.card) :=
        mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hβ.le)
    _ = s.sup' hs x + Real.log s.card / β := by field_simp [hβ.ne']

/-- Combined sharp sandwich bounds for `tempLogSumExp β s x` around `s.sup' hs x`. -/
theorem tempLogSumExp_sandwich {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) :
    s.sup' hs x ≤ tempLogSumExp β s x ∧
      tempLogSumExp β s x ≤ s.sup' hs x + Real.log s.card / β :=
  ⟨sup'_le_tempLogSumExp hβ hs x, tempLogSumExp_le_sup'_add_log_card_div hβ hs x⟩

/-- Quantitative tropical approximation error:
`|tempLogSumExp β s x - s.sup' hs x| ≤ Real.log s.card / β` for `β > 0`. -/
theorem abs_tempLogSumExp_sub_sup'_le {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) : |tempLogSumExp β s x - s.sup' hs x| ≤ Real.log s.card / β := by
  have ⟨hlo, hhi⟩ := tempLogSumExp_sandwich hβ hs x
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Pointwise tropical convergence: `tempLogSumExp β s x → max_{i ∈ s} x_i` as `β → ∞`. -/
theorem tendsto_tempLogSumExp_atTop {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Filter.Tendsto (fun β ↦ tempLogSumExp β s x) Filter.atTop (nhds (s.sup' hs x)) := by
  have hzero : Filter.Tendsto (fun β : ℝ ↦ s.sup' hs x + Real.log s.card / β)
      Filter.atTop (nhds (s.sup' hs x)) := by
    have hdiv : Filter.Tendsto (fun β : ℝ ↦ Real.log s.card / β) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact sup'_le_tempLogSumExp hβ hs x
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    exact tempLogSumExp_le_sup'_add_log_card_div hβ hs x

/-- Uniform `O(β⁻¹)` tropical convergence of `tempLogSumExp β s` to `s.sup' hs` over all
`x : ι → ℝ` as `β → ∞`. -/
theorem tendstoUniformly_tempLogSumExp_atTop {s : Finset ι} (hs : s.Nonempty) :
    TendstoUniformly (fun β (x : ι → ℝ) ↦ tempLogSumExp β s x) (fun x ↦ s.sup' hs x)
      Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hev : ∀ᶠ β : ℝ in Filter.atTop, Real.log s.card / β < ε :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).eventually (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hev] with β hβ hlt x
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_tempLogSumExp_sub_sup'_le hβ hs x) hlt

/-! ### 3. Smoothness, Gradient, Hessian, Convexity, and Lipschitz Regularity -/

/-- `tempLogSumExp β s` is `C^n` (including `C^∞`) on `ι → ℝ` for every finite type `ι`,
nonempty `s`, and `β ∈ ℝ`. -/
@[fun_prop]
theorem contDiff_tempLogSumExp [Fintype ι] {s : Finset ι} (hs : s.Nonempty) (β : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (tempLogSumExp β s) := by
  have heq : tempLogSumExp β s =
      fun x ↦ β⁻¹ * s.logSumExp ((β • ContinuousLinearMap.id ℝ (ι → ℝ)) x) :=
    funext fun x ↦ by rw [tempLogSumExp_eq_inv_mul_logSumExp]; rfl
  rw [heq]
  exact contDiff_const.mul ((Finset.contDiff_logSumExp (s := s) hs).comp
    (β • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff)

/-- `tempSoftmax β s` is `C^n` (including `C^∞`) on `ι → ℝ` for every finite type `ι`,
nonempty `s`, and `β ∈ ℝ`. -/
@[fun_prop]
theorem contDiff_tempSoftmax [Fintype ι] {s : Finset ι} (hs : s.Nonempty) (β : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (tempSoftmax β s) := by
  have heq : tempSoftmax β s =
      fun x ↦ s.softmax ((β • ContinuousLinearMap.id ℝ (ι → ℝ)) x) :=
    funext fun x ↦ by rw [tempSoftmax_eq_softmax]; rfl
  rw [heq]
  exact (Finset.contDiff_softmax (s := s) hs).comp
    (β • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff

/-- Exact Fréchet derivative of `tempLogSumExp β s` for `β ≠ 0`:
`D(LSE_β)(x)(h) = ∑ i ∈ s, tempSoftmax β s x i * h i`. -/
theorem hasFDerivAt_tempLogSumExp [Finite ι] {s : Finset ι} (hs : s.Nonempty)
    {β : ℝ} (hβ : β ≠ 0) (x : ι → ℝ) :
    HasFDerivAt (tempLogSumExp β s)
      (∑ i ∈ s, tempSoftmax β s x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have : Fintype ι := Fintype.ofFinite ι
  let S : (ι → ℝ) →L[ℝ] (ι → ℝ) := β • ContinuousLinearMap.id ℝ (ι → ℝ)
  have hcomp : HasFDerivAt (fun y : ι → ℝ ↦ β⁻¹ * s.logSumExp (S y))
      (β⁻¹ • ((∑ i ∈ s, s.softmax (S x) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp S)) x :=
    ((Finset.hasFDerivAt_logSumExp hs (S x)).comp x S.hasFDerivAt).const_mul β⁻¹
  have hfun : (fun y : ι → ℝ ↦ β⁻¹ * s.logSumExp (S y)) = tempLogSumExp β s :=
    funext fun y ↦ by rw [tempLogSumExp_eq_inv_mul_logSumExp]; rfl
  have hlin : β⁻¹ • ((∑ i ∈ s, s.softmax (S x) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp S) =
      ∑ i ∈ s, tempSoftmax β s x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.smul_apply, S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tempSoftmax_eq_softmax]
    have hSx : (fun j ↦ β * x j) = β • x := rfl
    rw [hSx]
    field_simp [hβ]
  rwa [hfun, hlin] at hcomp

private lemma sum_tempSoftmax_proj_apply [Fintype ι] (β : ℝ) (z v : EuclideanSpace ℝ ι) :
    (∑ i ∈ (Finset.univ : Finset ι), tempSoftmax β Finset.univ z.ofLp i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) v.ofLp =
      ⟪WithLp.toLp 2 (tempSoftmax β Finset.univ z.ofLp), v⟫_ℝ := by
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact Euclidean gradient of `tempLogSumExp β univ`: `∇ LSE_β(x) = tempSoftmax β univ x`. -/
theorem hasGradientAt_tempLogSumExp_univ [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ tempLogSumExp β Finset.univ y.ofLp)
      (WithLp.toLp 2 (tempSoftmax β Finset.univ x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let ofL : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
  have hcomp := (hasFDerivAt_tempLogSumExp Finset.univ_nonempty hβ x.ofLp).comp x ofL.hasFDerivAt
  have hlin : (∑ i ∈ (Finset.univ : Finset ι), tempSoftmax β Finset.univ x.ofLp i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp ofL =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        (WithLp.toLp 2 (tempSoftmax β Finset.univ x.ofLp)) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact sum_tempSoftmax_proj_apply β x v
  rw [← hlin]
  exact hcomp

/-- Exact Fréchet derivative of `tempSoftmax β s`:
`D(tempSoftmax β s)(x) = β • s.softmaxJacobian (fun i ↦ β * x i)`. -/
theorem hasFDerivAt_tempSoftmax [Finite ι] {s : Finset ι} (hs : s.Nonempty) (β : ℝ)
    (x : ι → ℝ) :
    HasFDerivAt (tempSoftmax β s) (β • s.softmaxJacobian (fun i ↦ β * x i)) x := by
  have : Fintype ι := Fintype.ofFinite ι
  let S : (ι → ℝ) →L[ℝ] (ι → ℝ) := β • ContinuousLinearMap.id ℝ (ι → ℝ)
  have hcomp := (Finset.hasFDerivAt_softmax hs (S x)).comp x S.hasFDerivAt
  have hfun : s.softmax ∘ S = tempSoftmax β s :=
    funext fun y ↦ by change s.softmax (S y) = tempSoftmax β s y; rw [tempSoftmax_eq_softmax]; rfl
  have hlin : (s.softmaxJacobian (S x)).comp S = β • s.softmaxJacobian (fun i ↦ β * x i) := by
    ext h i
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, S]
    have hSx : (β • x) = (fun j ↦ β * x j) := rfl
    rw [hSx, Finset.softmaxJacobian_apply, Finset.softmaxJacobian_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j ∈ s, s.softmax (fun k ↦ β * x k) j * (β * h j) =
        β * ∑ j ∈ s, s.softmax (fun k ↦ β * x k) j * h j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  rwa [hfun, hlin] at hcomp

/-- Action of `tempHessianMatrix β s x` on a vector `u`:
for `i ∈ s`, `(H u)_i = β p_i (u_i - ∑_{j ∈ s} p_j u_j)`, and `0` for `i ∉ s`. -/
theorem tempHessianMatrix_mulVec_apply [Fintype ι] [DecidableEq ι] (β : ℝ) (s : Finset ι)
    (x u : ι → ℝ) (i : ι) :
    (tempHessianMatrix β s x *ᵥ u) i =
      if i ∈ s then
        β * tempSoftmax β s x i * (u i - ∑ j ∈ s, tempSoftmax β s x j * u j)
      else 0 := by
  rw [tempHessianMatrix_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, smul_eq_mul]
  have h1 : ∀ j : ι,
      (if i ∈ s then tempSoftmax β s x i else 0) *
        (if j ∈ s then tempSoftmax β s x j else 0) * u j =
      (if i ∈ s then tempSoftmax β s x i else 0) *
        (if j ∈ s then tempSoftmax β s x j * u j else 0) := fun j ↦ by split_ifs <;> ring
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  split_ifs <;> ring

/-- Bilinear form of `tempHessianMatrix β s x`:
`uᵀ H v = β (∑_{i ∈ s} p_i u_i v_i - (∑_{i ∈ s} p_i u_i)(∑_{j ∈ s} p_j v_j))`. -/
theorem dotProduct_tempHessianMatrix_mulVec [Fintype ι] [DecidableEq ι] (β : ℝ) (s : Finset ι)
    (x u v : ι → ℝ) :
    u ⬝ᵥ (tempHessianMatrix β s x *ᵥ v) =
      β * (∑ i ∈ s, tempSoftmax β s x i * u i * v i -
        (∑ i ∈ s, tempSoftmax β s x i * u i) * (∑ j ∈ s, tempSoftmax β s x j * v j)) := by
  simp only [dotProduct, tempHessianMatrix_mulVec_apply, mul_ite, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]
  let μ : ℝ := ∑ j ∈ s, tempSoftmax β s x j * v j
  have hexp : ∀ i ∈ s, u i * (β * tempSoftmax β s x i * (v i - μ)) =
      β * (tempSoftmax β s x i * u i * v i) - β * μ * (tempSoftmax β s x i * u i) :=
    fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [μ]
  ring

private lemma sum_weighted_sq_sub_mean {s : Finset ι} {p : ι → ℝ} (hp : ∑ i ∈ s, p i = 1)
    (u : ι → ℝ) :
    ∑ i ∈ s, p i * (u i - ∑ j ∈ s, p j * u j) ^ 2 =
      ∑ i ∈ s, p i * u i ^ 2 - (∑ j ∈ s, p j * u j) ^ 2 := by
  let μ : ℝ := ∑ j ∈ s, p j * u j
  have hexp : ∀ i ∈ s, p i * (u i - μ) ^ 2 =
      p i * u i ^ 2 - 2 * μ * (p i * u i) + μ ^ 2 * p i := fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp]
  dsimp only [μ]
  ring

/-- Variance form of the Hessian quadratic form:
`uᵀ H u = β ∑_{i ∈ s} p_i (u_i - ∑_{j ∈ s} p_j u_j)²`. -/
theorem dotProduct_tempHessianMatrix_mulVec_self [Fintype ι] [DecidableEq ι] (β : ℝ)
    {s : Finset ι} (hs : s.Nonempty) (x u : ι → ℝ) :
    u ⬝ᵥ (tempHessianMatrix β s x *ᵥ u) =
      β * ∑ i ∈ s, tempSoftmax β s x i * (u i - ∑ j ∈ s, tempSoftmax β s x j * u j) ^ 2 := by
  rw [dotProduct_tempHessianMatrix_mulVec, sum_weighted_sq_sub_mean (sum_tempSoftmax β hs x) u]
  congr 1
  have hsq : ∑ i ∈ s, tempSoftmax β s x i * u i * u i =
      ∑ i ∈ s, tempSoftmax β s x i * u i ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, sq]

/-- Fréchet derivative of the Euclidean softmax gradient equals the Euclidean linear map
induced by `tempHessianMatrix β univ x`. -/
theorem hasFDerivAt_tempSoftmax_euclidean_univ [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (tempSoftmax β Finset.univ y.ofLp))
      (tempHessianMatrix β Finset.univ x.ofLp).toEuclideanLin.toContinuousLinearMap x := by
  let toL : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap
  let ofL : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
  have hcomp := toL.hasFDerivAt.comp x
    ((hasFDerivAt_tempSoftmax Finset.univ_nonempty β x.ofLp).comp x ofL.hasFDerivAt)
  have hlin : (toL.comp (β • (Finset.univ : Finset ι).softmaxJacobian
        (fun i ↦ β * x.ofLp i))).comp ofL =
      (tempHessianMatrix β Finset.univ x.ofLp).toEuclideanLin.toContinuousLinearMap := by
    ext u i
    simp only [ContinuousLinearMap.comp_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      toL, ofL]
    change (β • (Finset.univ : Finset ι).softmaxJacobian
      (fun j ↦ β * x.ofLp j) u.ofLp) i =
      (Matrix.toLpLin 2 2 (tempHessianMatrix β Finset.univ x.ofLp) u).ofLp i
    rw [Pi.smul_apply, smul_eq_mul, Finset.softmaxJacobian_apply, Matrix.toLpLin_apply]
    change β * ((Finset.univ : Finset ι).softmax (fun j ↦ β * x.ofLp j) i *
        (u.ofLp i - ∑ j ∈ Finset.univ,
          (Finset.univ : Finset ι).softmax (fun j ↦ β * x.ofLp j) j * u.ofLp j)) =
      (tempHessianMatrix β Finset.univ x.ofLp *ᵥ u.ofLp) i
    rw [tempHessianMatrix_mulVec_apply, ite_eq_left_iff.mpr (by simp)]
    simp_rw [← tempSoftmax_eq_softmax]
    ring
  rw [← hlin]
  exact hcomp

/-- `tempHessianMatrix β s x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_tempHessianMatrix [DecidableEq ι] (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    (tempHessianMatrix β s x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, tempHessianMatrix_def,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (Ne.symm hij h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    ring

private lemma sum_support_ite_mul [DecidableEq ι] (u : ι →₀ ℝ) (s : Finset ι) (p f : ι → ℝ)
    (hf : ∀ i, u i = 0 → f i = 0) :
    ∑ i ∈ u.support, (if i ∈ s then p i else 0) * f i = ∑ i ∈ s, p i * f i := by
  have hite : ∀ i, (if i ∈ s then p i else 0) * f i = if i ∈ s then p i * f i else 0 :=
    fun i ↦ by split_ifs <;> ring
  simp_rw [hite, Finset.sum_ite_mem]
  exact Finset.sum_subset Finset.inter_subset_right fun i hi hnot ↦ by
    have hu0 : u i = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦
      hnot (Finset.mem_inter.mpr ⟨hmem, hi⟩)
    simp [hf i hu0]

/-- For `β ≥ 0` and nonempty `s`, `tempHessianMatrix β s x` is positive semidefinite
(universe-polymorphically over any `[DecidableEq ι]`). -/
theorem posSemidef_tempHessianMatrix [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β)
    {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    (tempHessianMatrix β s x).PosSemidef := by
  refine ⟨isHermitian_tempHessianMatrix β s x, fun u ↦ ?_⟩
  let p : ι → ℝ := tempSoftmax β s x
  let q : ι → ℝ := fun i ↦ if i ∈ s then p i else 0
  -- Step 1: Evaluate the inner matrix-vector contraction on `u.support`.
  have hinner : ∀ i ∈ u.support,
      (u.sum fun j uj ↦ star (u i) * tempHessianMatrix β s x i j * uj) =
      β * (q i * u i ^ 2 - (q i * u i) * ∑ j ∈ u.support, q j * u j) := fun i hi ↦ by
    rw [Finsupp.sum]
    have hterm : ∀ j ∈ u.support, star (u i) * tempHessianMatrix β s x i j * u j =
        (if i = j then β * q i * u i ^ 2 else 0) - β * (q i * u i) * (q j * u j) :=
      fun j _ ↦ by
        rw [tempHessianMatrix_def]
        change u i * (β * (Matrix.diagonal q i j - Matrix.vecMulVec q q i j)) * u j = _
        simp only [Matrix.diagonal_apply, Matrix.vecMulVec_apply]
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; ring
        · simp only [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq u.support i,
      ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), ← Finset.mul_sum]
    ring
  -- Step 2: Collapse `u.support` sums to `s` and rewrite as a weighted variance.
  have hsum_eq : (u.sum fun i ui ↦ u.sum fun j uj ↦
      star ui * tempHessianMatrix β s x i j * uj) =
      β * ∑ i ∈ s, p i * (u i - ∑ j ∈ s, p j * u j) ^ 2 := by
    rw [Finsupp.sum, Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← sq, sum_weighted_sq_sub_mean (sum_tempSoftmax β hs x) u]
    have h1 : ∑ i ∈ u.support, q i * u i ^ 2 = ∑ i ∈ s, p i * u i ^ 2 :=
      sum_support_ite_mul u s p (fun i ↦ u i ^ 2) fun i h ↦ by simp [h]
    have h2 : ∑ i ∈ u.support, q i * u i = ∑ i ∈ s, p i * u i :=
      sum_support_ite_mul u s p u fun _ h ↦ h
    rw [h1, h2]
  rw [hsum_eq]
  exact mul_nonneg hβ (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (tempSoftmax_nonneg β s x i) (sq_nonneg _))

private lemma sum_weighted_sq_sub_mean_le_half_sum_sq {s : Finset ι}
    {p : ι → ℝ} (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (u : ι → ℝ) :
    ∑ i ∈ s, p i * (u i - ∑ j ∈ s, p j * u j) ^ 2 ≤ (1 / 2 : ℝ) * ∑ i ∈ s, u i ^ 2 := by
  classical
  -- Step 1: Nonnegativity of the off-diagonal pairwise sum `∑_{i ≠ j} p_i p_j (u_i + u_j)^2`.
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      if i = j then (0 : ℝ) else p i * p j * (u i + u j) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hp_nonneg i hi) (hp_nonneg j hj)) (sq_nonneg _)
  -- Step 2: Expand the off-diagonal sum into second-moment, mean-square, and diagonal sums.
  have hsplit : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else p i * p j * (u i + u j) ^ 2) =
      2 * (∑ i ∈ s, p i * u i ^ 2) + 2 * (∑ j ∈ s, p j * u j) ^ 2 -
        4 * ∑ i ∈ s, p i ^ 2 * u i ^ 2 := by
    have hpt : ∀ i ∈ s, ∀ j ∈ s, (if i = j then (0 : ℝ) else p i * p j * (u i + u j) ^ 2) =
        p i * p j * (u i + u j) ^ 2 - if i = j then 4 * p i ^ 2 * u i ^ 2 else 0 :=
      fun i _ j _ ↦ by split_ifs with hij <;> [subst hij; skip] <;> ring
    have hrew : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else p i * p j * (u i + u j) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, p i * p j * (u i + u j) ^ 2 -
          ∑ i ∈ s, ∑ j ∈ s, if i = j then 4 * p i ^ 2 * u i ^ 2 else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpt i hi j hj
    have hdiag : ∑ i ∈ s, ∑ j ∈ s, (if i = j then 4 * p i ^ 2 * u i ^ 2 else 0) =
        4 * ∑ i ∈ s, p i ^ 2 * u i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_ite_eq s i, ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
      ring
    have hfull : ∑ i ∈ s, ∑ j ∈ s, p i * p j * (u i + u j) ^ 2 =
        2 * (∑ i ∈ s, p i * u i ^ 2) + 2 * (∑ j ∈ s, p j * u j) ^ 2 := by
      have hinner : ∀ i ∈ s, ∑ j ∈ s, p i * p j * (u i + u j) ^ 2 =
          p i * u i ^ 2 * (∑ j ∈ s, p j) + 2 * (p i * u i) * (∑ j ∈ s, p j * u j) +
            p i * (∑ j ∈ s, p j * u j ^ 2) := fun i _ ↦ by
        have ht : ∀ j ∈ s, p i * p j * (u i + u j) ^ 2 =
            p i * u i ^ 2 * p j + 2 * (p i * u i) * (p j * u j) + p i * (p j * u j ^ 2) :=
          fun j _ ↦ by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib, hp_sum]
      simp only [mul_one, ← Finset.sum_mul, ← Finset.mul_sum, hp_sum, one_mul]
      ring
    rw [hrew, hfull, hdiag]
  -- Step 3: Bound `p_i (1 - p_i) ≤ 1 / 4` and conclude the variance inequality.
  have hquarter : ∑ i ∈ s, p i * (1 - p i) * u i ^ 2 ≤ (1 / 4 : ℝ) * ∑ i ∈ s, u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p i - 1 / 2)]) (sq_nonneg (u i))
  have hsub : ∑ i ∈ s, p i * (1 - p i) * u i ^ 2 =
      ∑ i ∈ s, p i * u i ^ 2 - ∑ i ∈ s, p i ^ 2 * u i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_weighted_sq_sub_mean hp_sum u]
  linarith

/-- Sharp quadratic form bound for `tempHessianMatrix`:
`uᵀ H u ≤ (β / 2) ∑_{i ∈ s} u_i²` for `β ≥ 0` and nonempty `s`. -/
theorem dotProduct_tempHessianMatrix_mulVec_le [Fintype ι] [DecidableEq ι] {β : ℝ}
    (hβ : 0 ≤ β) {s : Finset ι} (hs : s.Nonempty) (x u : ι → ℝ) :
    u ⬝ᵥ (tempHessianMatrix β s x *ᵥ u) ≤ (β / 2) * ∑ i ∈ s, u i ^ 2 := by
  rw [dotProduct_tempHessianMatrix_mulVec_self β hs x u]
  have hvar := sum_weighted_sq_sub_mean_le_half_sum_sq
    (fun i _ ↦ tempSoftmax_nonneg β s x i) (sum_tempSoftmax β hs x) u
  calc
    β * ∑ i ∈ s, tempSoftmax β s x i * (u i - ∑ j ∈ s, tempSoftmax β s x j * u j) ^ 2
      ≤ β * ((1 / 2 : ℝ) * ∑ i ∈ s, u i ^ 2) := mul_le_mul_of_nonneg_left hvar hβ
    _ = (β / 2) * ∑ i ∈ s, u i ^ 2 := by ring

/-- Euclidean $L^2$ vector norm bound for `tempHessianMatrix β univ x`:
`‖H u‖₂ ≤ β ‖u‖₂` for `β ≥ 0`. -/
theorem norm_tempHessianMatrix_mulVec_euclidean_le [Fintype ι] [DecidableEq ι] {β : ℝ}
    (hβ : 0 ≤ β) (x : ι → ℝ) (u : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (tempHessianMatrix β Finset.univ x *ᵥ u.ofLp)‖ ≤ β * ‖u‖ := by
  have heq : WithLp.toLp 2 (tempHessianMatrix β Finset.univ x *ᵥ u.ofLp) =
      β • WithLp.toLp 2
        ((Finset.univ : Finset ι).softmaxJacobian (fun j ↦ β * x j) u.ofLp) := by
    ext i
    rw [WithLp.ofLp_toLp, tempHessianMatrix_mulVec_apply, ite_eq_left_iff.mpr (by simp)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Finset.softmaxJacobian_apply, ← tempSoftmax_eq_softmax]
    ring
  rw [heq, norm_smul, Real.norm_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left
    (Finset.norm_softmaxJacobian_euclidean_le (fun j ↦ β * x j) u) hβ

/-- Operator norm bound on Euclidean space:
`‖(tempHessianMatrix β Finset.univ x).toEuclideanLin.toContinuousLinearMap‖ ≤ β` for `β ≥ 0`. -/
theorem norm_tempHessianMatrix_toEuclideanCLM_le [Fintype ι] [DecidableEq ι] {β : ℝ}
    (hβ : 0 ≤ β) (x : ι → ℝ) :
    ‖(tempHessianMatrix β Finset.univ x).toEuclideanLin.toContinuousLinearMap‖ ≤ β := by
  refine ContinuousLinearMap.opNorm_le_bound _ hβ fun u ↦ ?_
  change ‖Matrix.toLpLin 2 2 (tempHessianMatrix β Finset.univ x) u‖ ≤ β * ‖u‖
  rw [Matrix.toLpLin_apply]
  exact norm_tempHessianMatrix_mulVec_euclidean_le hβ x u

/-- `1`-Lipschitz inequality for `tempLogSumExp β s` with respect to the `s`-supremum seminorm
for `β > 0`. -/
theorem abs_tempLogSumExp_sub_le_sup' {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) :
    |tempLogSumExp β s x - tempLogSumExp β s y| ≤ s.sup' hs (fun i ↦ |x i - y i|) := by
  let M : ℝ := s.sup' hs (fun i ↦ |x i - y i|)
  have hxy : tempLogSumExp β s x ≤ tempLogSumExp β s y + M := by
    rw [← tempLogSumExp_add_const hβ.ne' hs y M]
    refine tempLogSumExp_mono hβ hs fun i hi ↦ ?_
    linarith [(abs_le.mp (Finset.le_sup' (fun j ↦ |x j - y j|) hi)).2]
  have hyx : tempLogSumExp β s y ≤ tempLogSumExp β s x + M := by
    rw [← tempLogSumExp_add_const hβ.ne' hs x M]
    refine tempLogSumExp_mono hβ hs fun i hi ↦ ?_
    linarith [(abs_le.mp (Finset.le_sup' (fun j ↦ |x j - y j|) hi)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global `1`-Lipschitz continuity of `tempLogSumExp β s` on `(ι → ℝ, ‖·‖_∞)` for `β > 0`. -/
theorem lipschitzWith_one_tempLogSumExp [Fintype ι] {s : Finset ι} (hs : s.Nonempty)
    {β : ℝ} (hβ : 0 < β) : LipschitzWith 1 (tempLogSumExp β s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_tempLogSumExp_sub_le_sup' hβ hs x y).trans (Finset.sup'_le hs _ fun i _ ↦ ?_)
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y i

/-- Global `β`-Lipschitz continuity of `tempSoftmax β univ` on `EuclideanSpace ℝ ι`
for `β ≥ 0`. -/
theorem lipschitzWith_tempSoftmax_euclidean [Fintype ι] {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal β)
      (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (tempSoftmax β Finset.univ x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal β hβ]
  have h1 := Finset.lipschitzWith_softmax_euclidean.dist_le_mul (β • x) (β • y)
  have hcast : ∀ z : EuclideanSpace ℝ ι, WithLp.toLp 2 (tempSoftmax β Finset.univ z.ofLp) =
      WithLp.toLp 2 ((Finset.univ : Finset ι).softmax (β • z).ofLp) := fun z ↦ by
    ext i
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, tempSoftmax_eq_softmax]
    rfl
  rw [hcast x, hcast y]
  calc
    dist (WithLp.toLp 2 ((Finset.univ : Finset ι).softmax (β • x).ofLp))
        (WithLp.toLp 2 ((Finset.univ : Finset ι).softmax (β • y).ofLp))
      ≤ (1 : ℝ≥0) * dist (β • x) (β • y) := h1
    _ = ‖β • (x - y)‖ := by rw [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub]
    _ = β * dist x y := by rw [norm_smul, Real.norm_of_nonneg hβ, dist_eq_norm]

/-- Quadratic `β`-smoothness upper bound for `tempLogSumExp` on `EuclideanSpace ℝ ι`:
`LSE_β(y) ≤ LSE_β(x) + ⟪∇ LSE_β(x), y - x⟫_ℝ + (β / 2) ‖y - x‖²` for `β > 0`. -/
theorem tempLogSumExp_smooth_upper_bound [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (x y : EuclideanSpace ℝ ι) :
    tempLogSumExp β Finset.univ y.ofLp ≤
      tempLogSumExp β Finset.univ x.ofLp +
        ⟪WithLp.toLp 2 (tempSoftmax β Finset.univ x.ofLp), y - x⟫_ℝ +
        (β / 2) * ‖y - x‖ ^ 2 := by
  let d : EuclideanSpace ℝ ι := y - x
  let grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ WithLp.toLp 2 (tempSoftmax β Finset.univ z.ofLp)
  let φ : ℝ → ℝ := fun t ↦ tempLogSumExp β Finset.univ (x + t • d).ofLp
  let g : ℝ → ℝ := fun t ↦
    φ t - φ 0 - t * ⟪grad x, d⟫_ℝ - (β / 2) * t ^ 2 * ‖d‖ ^ 2
  -- Step 1: Differentiate along the segment `t ↦ x + t • d`.
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪grad (x + t • d), d⟫_ℝ t := fun t ↦ by
    let ofL := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have hcomp := (hasFDerivAt_tempLogSumExp Finset.univ_nonempty hβ.ne'
      (ofL (x + t • d))).comp_hasDerivAt t (ofL.hasFDerivAt.comp_hasDerivAt t h1)
    have heq_d := sum_tempSoftmax_proj_apply β (x + t • d) d
    change HasDerivAt φ
      ((∑ i ∈ (Finset.univ : Finset ι), tempSoftmax β Finset.univ (x + t • d).ofLp i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) d.ofLp) t at hcomp
    rwa [heq_d] at hcomp
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (⟪grad (x + t • d) - grad x, d⟫_ℝ - β * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun s : ℝ ↦ (β / 2) * s ^ 2 * ‖d‖ ^ 2) (β * t * ‖d‖ ^ 2) t := by
      convert (hsq.const_mul (β / 2)).mul_const (‖d‖ ^ 2) using 1
      ring
    convert (((hφ_deriv t).sub_const (φ 0)).sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪grad x, d⟫_ℝ)).sub h3 using 1
    rw [inner_sub_left]
  -- Step 2: Combine Cauchy–Schwarz and `β`-Lipschitz continuity of `grad` on `[0, 1]`.
  have hg_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g t ≤ 0 := fun t ht ↦ by
    rw [(hg_deriv t).deriv]
    have hcs := real_inner_le_norm (grad (x + t • d) - grad x) d
    have hlip := (lipschitzWith_tempSoftmax_euclidean hβ.le).dist_le_mul (x + t • d) x
    rw [Real.coe_toNNReal β hβ.le, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg d)]
  -- Step 3: Monotonicity of `g` on `[0, 1]` yields `g 1 ≤ g 0 = 0`.
  have h10 : g 1 ≤ g 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ hg_nonpos t (interior_subset ht)) (by simp) (by simp) (by norm_num)
  dsimp only [g, φ] at h10
  rw [one_smul, add_sub_cancel, zero_smul, add_zero] at h10
  linarith

/-- Global convexity of `tempLogSumExp β s` on `Set.univ` for `β > 0` and nonempty `s`. -/
theorem convexOn_univ_tempLogSumExp {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ (tempLogSumExp β s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp_rw [tempLogSumExp_eq_inv_mul_logSumExp]
  have hconv := (Finset.convexOn_univ_logSumExp hs).2 (Set.mem_univ (fun i ↦ β * x i))
    (Set.mem_univ (fun i ↦ β * y i)) ha hb hab
  have hcomb : (fun i ↦ β * (a • x + b • y) i) =
      a • (fun i ↦ β * x i) + b • (fun i ↦ β * y i) :=
    funext fun _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb]
  have hmul := mul_le_mul_of_nonneg_left hconv (inv_nonneg.mpr hβ.le)
  simp only [smul_eq_mul] at hmul ⊢
  linarith

/-! ### 4. Exact Gibbs–Donsker–Varadhan Variational Duality -/

/-- Exact KL divergence gap identity for `tempLogSumExp`:
`LSE_β(x) - (∑ p_i x_i + β⁻¹ H(p)) = β⁻¹ ∑ p*_i klFun(p_i / p*_i)`. -/
theorem tempLogSumExp_sub_gibbs_eq_inv_mul_kl {β : ℝ} (hβ : β ≠ 0) {s : Finset ι}
    {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) (x : ι → ℝ) :
    tempLogSumExp β s x - (∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p) =
      β⁻¹ * ∑ i ∈ s, tempSoftmax β s x i *
        InformationTheory.klFun (p i / tempSoftmax β s x i) := by
  have hmul := congrArg (fun t ↦ β⁻¹ * t)
    (Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp (fun i ↦ β * x i))
  have hsum : β⁻¹ * ∑ i ∈ s, p i * (β * x i) = ∑ i ∈ s, p i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by field_simp [hβ]
  rw [tempLogSumExp_eq_inv_mul_logSumExp, finsetEntropy_def]
  simp_rw [tempSoftmax_eq_softmax]
  calc
    β⁻¹ * s.logSumExp (fun i ↦ β * x i) -
        (∑ i ∈ s, p i * x i + β⁻¹ * -∑ i ∈ s, p i * Real.log (p i))
      = β⁻¹ * (s.logSumExp (fun i ↦ β * x i) -
          (∑ i ∈ s, p i * (β * x i) - ∑ i ∈ s, p i * Real.log (p i))) := by
        rw [← hsum]; ring
    _ = β⁻¹ * ∑ i ∈ s, s.softmax (fun j ↦ β * x j) i *
          InformationTheory.klFun (p i / s.softmax (fun j ↦ β * x j) i) := hmul

/-- Gibbs variational lower bound:
`∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p ≤ tempLogSumExp β s x` for `β > 0`. -/
theorem gibbs_le_tempLogSumExp {β : ℝ} (hβ : 0 < β) {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (x : ι → ℝ) :
    ∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p ≤ tempLogSumExp β s x := by
  have hgap := tempLogSumExp_sub_gibbs_eq_inv_mul_kl hβ.ne' hp x
  have hnonneg : 0 ≤ β⁻¹ * ∑ i ∈ s, tempSoftmax β s x i *
      InformationTheory.klFun (p i / tempSoftmax β s x i) := by
    refine mul_nonneg (inv_nonneg.mpr hβ.le) (Finset.sum_nonneg fun i hi ↦ ?_)
    exact mul_nonneg (tempSoftmax_nonneg β s x i) (InformationTheory.klFun_nonneg
      (div_nonneg ((Finset.isSimplexWeightOn_iff.mp hp).1 i hi) (tempSoftmax_nonneg β s x i)))
  linarith

/-- Unique attainment criterion for the Gibbs variational inequality:
equality holds if and only if `p` agrees with `tempSoftmax β s x` on `s`. -/
theorem gibbs_eq_tempLogSumExp_iff {β : ℝ} (hβ : 0 < β) {s : Finset ι} {p : ι → ℝ}
    (hp : s.IsSimplexWeightOn p) (x : ι → ℝ) :
    ∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p = tempLogSumExp β s x ↔
      ∀ i ∈ s, p i = tempSoftmax β s x i := by
  have hiff := Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp (fun i ↦ β * x i)
  have hscale : (∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p = tempLogSumExp β s x) ↔
      (∑ i ∈ s, p i * (β * x i) - ∑ i ∈ s, p i * Real.log (p i) =
        s.logSumExp (fun i ↦ β * x i)) := by
    rw [tempLogSumExp_eq_inv_mul_logSumExp, finsetEntropy_def]
    have hsum : ∑ i ∈ s, p i * (β * x i) = β * ∑ i ∈ s, p i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    constructor
    · intro h
      have hmul := congrArg (fun t ↦ β * t) h
      field_simp [hβ.ne'] at hmul
      linarith
    · intro h
      have hmul := congrArg (fun t ↦ β⁻¹ * t) h
      field_simp [hβ.ne'] at hmul ⊢
      linarith
  rw [hscale, hiff]
  simp_rw [tempSoftmax_eq_softmax]

/-- Exact Gibbs–Donsker–Varadhan variational duality: `tempLogSumExp β s x` is the unique
maximum of `p ↦ ∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p` over simplex weights on `s`,
attained uniquely on `s` at `tempSoftmax β s x`. -/
theorem tempLogSumExp_gibbs_duality {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) :
    IsGreatest
        ((fun p : ι → ℝ ↦ ∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p) ''
          {p | s.IsSimplexWeightOn p})
        (tempLogSumExp β s x) ∧
      ∀ p, s.IsSimplexWeightOn p →
        (∑ i ∈ s, p i * x i + β⁻¹ * finsetEntropy s p = tempLogSumExp β s x ↔
          ∀ i ∈ s, p i = tempSoftmax β s x i) := by
  refine ⟨⟨⟨tempSoftmax β s x, isSimplexWeightOn_tempSoftmax β hs x, ?_⟩, ?_⟩,
    fun p hp ↦ gibbs_eq_tempLogSumExp_iff hβ hp x⟩
  · exact (gibbs_eq_tempLogSumExp_iff hβ (isSimplexWeightOn_tempSoftmax β hs x) x).mpr
      fun _ _ ↦ rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact gibbs_le_tempLogSumExp hβ hp x

/-! ### 5. Non-Degenerate `Fin 2` Sharpness Results -/

/-- Non-degenerate strict sandwich bound on `Fin 2`: at `x = ![0, 1]` and `β > 0`,
both sandwich inequalities are strict. -/
theorem tempLogSumExp_fin2_strict_sandwich {β : ℝ} (hβ : 0 < β) :
    1 < tempLogSumExp β Finset.univ ![(0 : ℝ), 1] ∧
      tempLogSumExp β Finset.univ ![(0 : ℝ), 1] < 1 + Real.log 2 / β := by
  rw [show tempLogSumExp β Finset.univ ![(0 : ℝ), 1] = β⁻¹ * Real.log (1 + Real.exp β) by
    rw [tempLogSumExp_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero, Real.exp_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]]
  have hexp_pos : 0 < Real.exp β := Real.exp_pos β
  have hone_lt : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
  have hlo : β < Real.log (1 + Real.exp β) :=
    (Real.log_exp β).symm.trans_lt (Real.log_lt_log hexp_pos (by linarith))
  have hhi : Real.log (1 + Real.exp β) < Real.log 2 + β := by
    rw [show Real.log 2 + β = Real.log (2 * Real.exp β) by
      rw [Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp]]
    exact Real.log_lt_log (by linarith) (by linarith)
  exact ⟨by calc (1 : ℝ) = β⁻¹ * β := by field_simp [hβ.ne']
      _ < β⁻¹ * Real.log (1 + Real.exp β) := mul_lt_mul_of_pos_left hlo (inv_pos.mpr hβ),
    by calc β⁻¹ * Real.log (1 + Real.exp β)
        < β⁻¹ * (Real.log 2 + β) := mul_lt_mul_of_pos_left hhi (inv_pos.mpr hβ)
      _ = 1 + Real.log 2 / β := by field_simp [hβ.ne']; ring⟩

/-- Constant-vector upper-bound attainment on `Fin 2`:
`tempLogSumExp β univ ![c, c] = c + log 2 / β` for `β ≠ 0`. -/
theorem tempLogSumExp_fin2_const_attainment {β : ℝ} (hβ : β ≠ 0) (c : ℝ) :
    tempLogSumExp β Finset.univ ![c, c] = c + Real.log 2 / β := by
  have hfun : (![c, c] : Fin 2 → ℝ) = fun _ ↦ c := funext fun i ↦ by fin_cases i <;> rfl
  rw [hfun, tempLogSumExp_const hβ Finset.univ_nonempty c]
  norm_num

/-- Non-degenerate Hessian evaluation and sharpness on `Fin 2` at `![0, 0]` for `β > 0`:
positive semidefiniteness, exact entries `±β / 4`, and attainment of the sharp `(β / 2)`
quadratic form bound along `u = ![1, -1]`. -/
theorem tempHessianMatrix_fin2_sharpness {β : ℝ} (hβ : 0 < β) :
    (tempHessianMatrix β Finset.univ ![(0 : ℝ), 0]).PosSemidef ∧
      tempHessianMatrix β Finset.univ ![(0 : ℝ), 0] 0 0 = β / 4 ∧
      tempHessianMatrix β Finset.univ ![(0 : ℝ), 0] 0 1 = -(β / 4) ∧
      (![(1 : ℝ), -1]) ⬝ᵥ (tempHessianMatrix β Finset.univ ![(0 : ℝ), 0] *ᵥ ![(1 : ℝ), -1]) =
        (β / 2) * ∑ i : Fin 2, (![(1 : ℝ), -1] i) ^ 2 := by
  have hzero : (![(0 : ℝ), 0] : Fin 2 → ℝ) = fun _ ↦ 0 := funext fun i ↦ by fin_cases i <;> rfl
  have hp : ∀ i : Fin 2, tempSoftmax β Finset.univ ![(0 : ℝ), 0] i = 1 / 2 := fun i ↦ by
    rw [hzero, tempSoftmax_const β Finset.univ_nonempty 0 i]
    norm_num
  refine ⟨posSemidef_tempHessianMatrix hβ.le Finset.univ_nonempty _, ?_, ?_, ?_⟩
  · rw [tempHessianMatrix_univ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      ite_true, smul_eq_mul, hp]
    ring
  · rw [tempHessianMatrix_univ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hp]
    norm_num
    ring
  · rw [dotProduct_tempHessianMatrix_mulVec_self β Finset.univ_nonempty]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hp]
    ring

/-- Non-degenerate strict Gibbs variational gap on `Fin 2`: the uniform weight
`![1/2, 1/2]` is a simplex weight on `Fin 2` whose Gibbs objective at `![0, 1]` and `β = 1`
is strictly less than `tempLogSumExp 1 univ ![0, 1]`. -/
theorem tempLogSumExp_fin2_gibbs_strict_gap :
    (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn ![(1 / 2 : ℝ), 1 / 2] ∧
      ∑ i : Fin 2, ![(1 / 2 : ℝ), 1 / 2] i * ![(0 : ℝ), 1] i +
          (1 : ℝ)⁻¹ * finsetEntropy Finset.univ ![(1 / 2 : ℝ), 1 / 2] <
        tempLogSumExp 1 Finset.univ ![(0 : ℝ), 1] := by
  have hp : (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn ![(1 / 2 : ℝ), 1 / 2] :=
    Finset.isSimplexWeightOn_iff.mpr
      ⟨fun i _ ↦ by fin_cases i <;> norm_num, by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num⟩
  refine ⟨hp, lt_of_le_of_ne (gibbs_le_tempLogSumExp zero_lt_one hp _) fun heq ↦ ?_⟩
  have h0 := (gibbs_eq_tempLogSumExp_iff zero_lt_one hp _).mp heq 0 (Finset.mem_univ 0)
  rw [tempSoftmax_apply] at h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
    Real.exp_zero] at h0
  have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hden : (1 : ℝ) + Real.exp 1 ≠ 0 := by linarith
  field_simp [hden] at h0
  linarith

end PaperLib.SpecialActivation

end
