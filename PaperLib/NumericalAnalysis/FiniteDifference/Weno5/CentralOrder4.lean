module

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.NumericalAnalysis.FiniteDifference.Weno5.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Five-Point Fourth-Order Central Spatial Difference Operators (1D and Multi-D)

Reusable five-point fourth-order central finite-difference infrastructure on `ℝ`, normed real
vector spaces `E`, and `EuclideanSpace ℝ (Fin d)`, verified under standard Lean axioms:
1. **Univariate and multi-D fourth-order operators**: `centralDiff1Order4`, `centralDiff2Order4`,
   `gridCentralDiff1Order4`, `gridCentralDiff2Order4`, `gridCentralDiffMixedOrder4`, and
   `gridDivOrder4`, with `gridShift` expansions, linearity, unconditional mixed commutativity
   `gridCentralDiffMixedOrder4_comm`, and polynomial exactness up to degree `4`
   (`centralDiff1Order4_poly4`) and degree `5` (`centralDiff2Order4_poly5`).
2. **Fourth-order $\mathcal{O}(h^4)$ consistency bounds**:
   * `norm_centralDiff1Order4_sub_deriv_le` (`5 / 18 * B * h ^ 4` for `ContDiff ℝ 5`),
   * `norm_centralDiff2Order4_sub_iteratedDeriv_two_le` (`1 / 9 * B * h ^ 4` for `ContDiff ℝ 6`),
   * local un-bounded variants `exists_norm_centralDiff1Order4_sub_deriv_le` and
     `exists_norm_centralDiff2Order4_sub_iteratedDeriv_two_le`,
   * directional/gradient/Hessian/divergence bounds `norm_gridCentralDiff1Order4_sub_le`,
     `abs_gridCentralDiff1Order4_sub_gradient_le`, `norm_gridGradOrder4_sub_gradient_le`,
     `norm_gridCentralDiff2Order4_sub_le`, `norm_gridCentralDiffMixedOrder4_sub_le`,
     `norm_gridCentralDiffMixedOrder4_sub_iteratedFDeriv_le`, `norm_gridDivOrder4_sub_le`, and
     `abs_gridDivOrder4_euclidean_sub_le`.
3. **Sharpness separation witnesses**: `centralDiff1Order4_poly4_vs_quintic` and
   `centralDiff2Order4_poly5_vs_sextic`.

## Main definitions

* `PaperLib.NumericalAnalysis.centralDiff1Order4`, `PaperLib.NumericalAnalysis.centralDiff2Order4`:
  1D five-point fourth-order central first- and second-derivative operators.
* `PaperLib.NumericalAnalysis.gridCentralDiff1Order4`,
  `PaperLib.NumericalAnalysis.gridCentralDiff2Order4`,
  `PaperLib.NumericalAnalysis.gridCentralDiffMixedOrder4`,
  `PaperLib.NumericalAnalysis.gridDivOrder4`: multi-dimensional Cartesian fourth-order coordinate,
  mixed-partial, and divergence finite-difference operators on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.NumericalAnalysis.centralDiff1Order4_poly4`,
  `PaperLib.NumericalAnalysis.centralDiff1Order4_monomial`,
  `PaperLib.NumericalAnalysis.centralDiff2Order4_poly5`,
  `PaperLib.NumericalAnalysis.centralDiff2Order4_monomial`: polynomial and monomial exactness.
* `PaperLib.NumericalAnalysis.gridCentralDiffMixedOrder4_comm`: unconditional mixed commutativity.
* `PaperLib.NumericalAnalysis.norm_centralDiff1Order4_sub_deriv_le`,
  `PaperLib.NumericalAnalysis.exists_norm_centralDiff1Order4_sub_deriv_le`,
  `PaperLib.NumericalAnalysis.norm_centralDiff2Order4_sub_iteratedDeriv_two_le`,
  `PaperLib.NumericalAnalysis.exists_norm_centralDiff2Order4_sub_iteratedDeriv_two_le`,
  `PaperLib.NumericalAnalysis.norm_gridCentralDiff1Order4_sub_le`,
  `PaperLib.NumericalAnalysis.abs_gridCentralDiff1Order4_sub_gradient_le`,
  `PaperLib.NumericalAnalysis.norm_gridGradOrder4_sub_gradient_le`,
  `PaperLib.NumericalAnalysis.norm_gridCentralDiff2Order4_sub_le`,
  `PaperLib.NumericalAnalysis.norm_gridCentralDiffMixedOrder4_sub_le`,
  `PaperLib.NumericalAnalysis.norm_gridCentralDiffMixedOrder4_sub_iteratedFDeriv_le`,
  `PaperLib.NumericalAnalysis.norm_gridDivOrder4_sub_le`,
  `PaperLib.NumericalAnalysis.abs_gridDivOrder4_euclidean_sub_le`: explicit $\mathcal{O}(h^4)$
  consistency bounds in 1D and multiple dimensions.
* `PaperLib.NumericalAnalysis.centralDiff1Order4_poly4_vs_quintic`,
  `PaperLib.NumericalAnalysis.centralDiff2Order4_poly5_vs_sextic`: quartic/quintic sharpness
  separation theorems.

## References

* Bengt Fornberg (1988), "Generation of Finite Difference Formulas on Arbitrarily Spaced Grids",
  *Mathematics of Computation* 51(184), 699–706, doi:10.1090/s0025-5718-1988-0935077-0.
* Randall J. LeVeque (2007), *Finite Difference Methods for Ordinary and Partial Differential
  Equations*, SIAM, doi:10.1137/1.9780898717839.
* Bertil Gustafsson (2007), *High Order Difference Methods for Time Dependent PDE*, Springer,
  doi:10.1007/978-3-540-74993-6.
-/

public section

open Filter Set NumericalAnalysis
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.NumericalAnalysis

section Order4Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Five-point fourth-order 1D central first-derivative operator:
`(12 h)⁻¹ • (f(x - 2h) - 8 f(x - h) + 8 f(x + h) - f(x + 2h))`. -/
@[expose] noncomputable def centralDiff1Order4 (f : ℝ → E) (h x : ℝ) : E :=
  (12 * h)⁻¹ • (f (x - 2 * h) - (8 : ℝ) • f (x - h) + (8 : ℝ) • f (x + h) - f (x + 2 * h))

/-- Five-point fourth-order 1D central second-derivative operator:
`(12 h²)⁻¹ • (-f(x - 2h) + 16 f(x - h) - 30 f(x) + 16 f(x + h) - f(x + 2h))`. -/
@[expose] noncomputable def centralDiff2Order4 (f : ℝ → E) (h x : ℝ) : E :=
  (12 * h ^ 2)⁻¹ •
    (-f (x - 2 * h) + (16 : ℝ) • f (x - h) - (30 : ℝ) • f x + (16 : ℝ) • f (x + h) -
      f (x + 2 * h))

/-- Pointwise expansion of `centralDiff1Order4`. -/
lemma centralDiff1Order4_apply (f : ℝ → E) (h x : ℝ) :
    centralDiff1Order4 f h x =
      (12 * h)⁻¹ • (f (x - 2 * h) - (8 : ℝ) • f (x - h) + (8 : ℝ) • f (x + h) - f (x + 2 * h)) :=
  rfl

/-- Pointwise expansion of `centralDiff2Order4`. -/
lemma centralDiff2Order4_apply (f : ℝ → E) (h x : ℝ) :
    centralDiff2Order4 f h x =
      (12 * h ^ 2)⁻¹ •
        (-f (x - 2 * h) + (16 : ℝ) • f (x - h) - (30 : ℝ) • f x + (16 : ℝ) • f (x + h) -
          f (x + 2 * h)) := rfl

@[simp] lemma centralDiff1Order4_const (c : E) (h x : ℝ) :
    centralDiff1Order4 (fun _ ↦ c) h x = 0 := by
  rw [centralDiff1Order4_apply]; module

@[simp] lemma centralDiff2Order4_const (c : E) (h x : ℝ) :
    centralDiff2Order4 (fun _ ↦ c) h x = 0 := by
  rw [centralDiff2Order4_apply]; module

/-- Additivity of `centralDiff1Order4` in the input function. -/
lemma centralDiff1Order4_add (f g : ℝ → E) (h x : ℝ) :
    centralDiff1Order4 (fun t ↦ f t + g t) h x =
      centralDiff1Order4 f h x + centralDiff1Order4 g h x := by
  simp only [centralDiff1Order4_apply]; module

/-- Real scalar homogeneity of `centralDiff1Order4` in the input function. -/
lemma centralDiff1Order4_smul (a : ℝ) (f : ℝ → E) (h x : ℝ) :
    centralDiff1Order4 (fun t ↦ a • f t) h x = a • centralDiff1Order4 f h x := by
  simp only [centralDiff1Order4_apply]; module

/-- Additivity of `centralDiff2Order4` in the input function. -/
lemma centralDiff2Order4_add (f g : ℝ → E) (h x : ℝ) :
    centralDiff2Order4 (fun t ↦ f t + g t) h x =
      centralDiff2Order4 f h x + centralDiff2Order4 g h x := by
  simp only [centralDiff2Order4_apply]; module

/-- Real scalar homogeneity of `centralDiff2Order4` in the input function. -/
lemma centralDiff2Order4_smul (a : ℝ) (f : ℝ → E) (h x : ℝ) :
    centralDiff2Order4 (fun t ↦ a • f t) h x = a • centralDiff2Order4 f h x := by
  simp only [centralDiff2Order4_apply]; module

/-- Polynomial exactness of `centralDiff1Order4` up to degree `4` (`h ≠ 0`). -/
theorem centralDiff1Order4_poly4 (c₀ c₁ c₂ c₃ c₄ : E) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralDiff1Order4
        (fun t ↦ c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ + t ^ 4 • c₄) h x =
      c₁ + (2 * x) • c₂ + (3 * x ^ 2) • c₃ + (4 * x ^ 3) • c₄ := by
  have h12 : (12 * h)⁻¹ * (12 * h) = 1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) hh)
  rw [centralDiff1Order4_apply]
  have hnum :
      (c₀ + (x - 2 * h) • c₁ + (x - 2 * h) ^ 2 • c₂ + (x - 2 * h) ^ 3 • c₃ +
          (x - 2 * h) ^ 4 • c₄) -
        (8 : ℝ) • (c₀ + (x - h) • c₁ + (x - h) ^ 2 • c₂ + (x - h) ^ 3 • c₃ +
          (x - h) ^ 4 • c₄) +
        (8 : ℝ) • (c₀ + (x + h) • c₁ + (x + h) ^ 2 • c₂ + (x + h) ^ 3 • c₃ +
          (x + h) ^ 4 • c₄) -
        (c₀ + (x + 2 * h) • c₁ + (x + 2 * h) ^ 2 • c₂ + (x + 2 * h) ^ 3 • c₃ +
          (x + 2 * h) ^ 4 • c₄) =
      (12 * h) • (c₁ + (2 * x) • c₂ + (3 * x ^ 2) • c₃ + (4 * x ^ 3) • c₄) := by
    module
  rw [hnum, smul_smul, h12, one_smul]

/-- Monomial exactness of `centralDiff1Order4` for `k ≤ 4` (`h ≠ 0`). -/
theorem centralDiff1Order4_monomial {k : ℕ} (hk : k ≤ 4) {h : ℝ} (hh : h ≠ 0) (x : ℝ) (c : E) :
    centralDiff1Order4 (fun t ↦ t ^ k • c) h x = ((k : ℝ) * x ^ (k - 1)) • c := by
  interval_cases k
  · simp
  · simpa using centralDiff1Order4_poly4 0 c 0 0 0 hh x
  · simpa using centralDiff1Order4_poly4 0 0 c 0 0 hh x
  · simpa using centralDiff1Order4_poly4 0 0 0 c 0 hh x
  · simpa using centralDiff1Order4_poly4 0 0 0 0 c hh x

/-- Polynomial exactness of `centralDiff2Order4` up to degree `5` (`h ≠ 0`). -/
theorem centralDiff2Order4_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ : E) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centralDiff2Order4
        (fun t ↦ c₀ + t • c₁ + t ^ 2 • c₂ + t ^ 3 • c₃ + t ^ 4 • c₄ + t ^ 5 • c₅) h x =
      (2 : ℝ) • c₂ + (6 * x) • c₃ + (12 * x ^ 2) • c₄ + (20 * x ^ 3) • c₅ := by
  have h12 : (12 * h ^ 2)⁻¹ * (12 * h ^ 2) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh))
  rw [centralDiff2Order4_apply]
  have hnum :
      -(c₀ + (x - 2 * h) • c₁ + (x - 2 * h) ^ 2 • c₂ + (x - 2 * h) ^ 3 • c₃ +
          (x - 2 * h) ^ 4 • c₄ + (x - 2 * h) ^ 5 • c₅) +
        (16 : ℝ) • (c₀ + (x - h) • c₁ + (x - h) ^ 2 • c₂ + (x - h) ^ 3 • c₃ +
          (x - h) ^ 4 • c₄ + (x - h) ^ 5 • c₅) -
        (30 : ℝ) • (c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃ + x ^ 4 • c₄ + x ^ 5 • c₅) +
        (16 : ℝ) • (c₀ + (x + h) • c₁ + (x + h) ^ 2 • c₂ + (x + h) ^ 3 • c₃ +
          (x + h) ^ 4 • c₄ + (x + h) ^ 5 • c₅) -
        (c₀ + (x + 2 * h) • c₁ + (x + 2 * h) ^ 2 • c₂ + (x + 2 * h) ^ 3 • c₃ +
          (x + 2 * h) ^ 4 • c₄ + (x + 2 * h) ^ 5 • c₅) =
      (12 * h ^ 2) • ((2 : ℝ) • c₂ + (6 * x) • c₃ + (12 * x ^ 2) • c₄ + (20 * x ^ 3) • c₅) := by
    module
  rw [hnum, smul_smul, h12, one_smul]

/-- Monomial exactness of `centralDiff2Order4` for `k ≤ 5` (`h ≠ 0`). -/
theorem centralDiff2Order4_monomial {k : ℕ} (hk : k ≤ 5) {h : ℝ} (hh : h ≠ 0) (x : ℝ) (c : E) :
    centralDiff2Order4 (fun t ↦ t ^ k • c) h x =
      ((k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2)) • c := by
  interval_cases k
  · simp
  · simpa using centralDiff2Order4_poly5 0 c 0 0 0 0 hh x
  · convert centralDiff2Order4_poly5 0 0 c 0 0 0 hh x using 1
    · simp
    · norm_num
  · convert centralDiff2Order4_poly5 0 0 0 c 0 0 hh x using 1
    · simp
    · norm_num [mul_assoc]
  · convert centralDiff2Order4_poly5 0 0 0 0 c 0 hh x using 1
    · simp
    · norm_num [mul_assoc]
  · convert centralDiff2Order4_poly5 0 0 0 0 0 c hh x using 1
    · simp
    · norm_num [mul_assoc]

section MultiDOrder4
variable {d : ℕ}

/-- Fourth-order central coordinate partial derivative operator along axis `k` on
`EuclideanSpace ℝ (Fin d) → E`. -/
@[expose] noncomputable def gridCentralDiff1Order4 (f : EuclideanSpace ℝ (Fin d) → E)
    (h : ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : E :=
  centralDiff1Order4 (fun t ↦ f (x + t • EuclideanSpace.single k 1)) h 0

/-- Fourth-order central coordinate second partial derivative operator along axis `k` on
`EuclideanSpace ℝ (Fin d) → E`. -/
@[expose] noncomputable def gridCentralDiff2Order4 (f : EuclideanSpace ℝ (Fin d) → E)
    (h : ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : E :=
  centralDiff2Order4 (fun t ↦ f (x + t • EuclideanSpace.single k 1)) h 0

/-- Fourth-order iterated central mixed partial derivative operator applying `centralDiff1Order4`
along axis `j` to `gridCentralDiff1Order4` along axis `k`. -/
@[expose] noncomputable def gridCentralDiffMixedOrder4 (f : EuclideanSpace ℝ (Fin d) → E)
    (h : ℝ) (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : E :=
  gridCentralDiff1Order4 (fun y ↦ gridCentralDiff1Order4 f h k y) h j x

/-- Fourth-order central divergence operator `∑ k, ∂_{x_k}^{4,FD} F_k` on
`EuclideanSpace ℝ (Fin d) → E`. -/
@[expose] noncomputable def gridDivOrder4 (F : Fin d → EuclideanSpace ℝ (Fin d) → E)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : E :=
  ∑ k : Fin d, gridCentralDiff1Order4 (F k) h k x

/-- Stencil expansion of `gridCentralDiff1Order4` using `gridShift`. -/
theorem gridCentralDiff1Order4_eq_gridShift (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff1Order4 f h k x =
      (12 * h)⁻¹ •
        (f (gridShift h k (-2) x) - (8 : ℝ) • f (gridShift h k (-1) x) +
          (8 : ℝ) • f (gridShift h k 1 x) - f (gridShift h k 2 x)) := by
  simp only [gridCentralDiff1Order4, centralDiff1Order4_apply, gridShift_apply, zero_sub,
    zero_add, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  congr 1; ring_nf

/-- Stencil expansion of `gridCentralDiff2Order4` using `gridShift`. -/
theorem gridCentralDiff2Order4_eq_gridShift (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff2Order4 f h k x =
      (12 * h ^ 2)⁻¹ •
        (-f (gridShift h k (-2) x) + (16 : ℝ) • f (gridShift h k (-1) x) - (30 : ℝ) • f x +
          (16 : ℝ) • f (gridShift h k 1 x) - f (gridShift h k 2 x)) := by
  simp only [gridCentralDiff2Order4, centralDiff2Order4_apply, gridShift_apply, zero_sub,
    zero_add, zero_smul, add_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  congr 1; ring_nf

@[simp] lemma gridCentralDiff1Order4_const (c : E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : gridCentralDiff1Order4 (fun _ ↦ c) h k x = 0 := by
  exact centralDiff1Order4_const c h 0

@[simp] lemma gridCentralDiff2Order4_const (c : E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : gridCentralDiff2Order4 (fun _ ↦ c) h k x = 0 := by
  exact centralDiff2Order4_const c h 0

@[simp] lemma gridCentralDiffMixedOrder4_const (c : E) (h : ℝ) (j k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : gridCentralDiffMixedOrder4 (fun _ ↦ c) h j k x = 0 := by
  simp [gridCentralDiffMixedOrder4]

@[simp] lemma gridDivOrder4_const (c : Fin d → E) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gridDivOrder4 (fun k _ ↦ c k) h x = 0 := by
  simp [gridDivOrder4]

/-- Additivity of `gridCentralDiff1Order4` in the input function. -/
lemma gridCentralDiff1Order4_add (f g : EuclideanSpace ℝ (Fin d) → E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff1Order4 (fun y ↦ f y + g y) h k x =
      gridCentralDiff1Order4 f h k x + gridCentralDiff1Order4 g h k x :=
  centralDiff1Order4_add _ _ h 0

/-- Real scalar homogeneity of `gridCentralDiff1Order4` in the input function. -/
lemma gridCentralDiff1Order4_smul (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff1Order4 (fun y ↦ a • f y) h k x = a • gridCentralDiff1Order4 f h k x :=
  centralDiff1Order4_smul a _ h 0

/-- Additivity of `gridCentralDiff2Order4` in the input function. -/
lemma gridCentralDiff2Order4_add (f g : EuclideanSpace ℝ (Fin d) → E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff2Order4 (fun y ↦ f y + g y) h k x =
      gridCentralDiff2Order4 f h k x + gridCentralDiff2Order4 g h k x :=
  centralDiff2Order4_add _ _ h 0

/-- Real scalar homogeneity of `gridCentralDiff2Order4` in the input function. -/
lemma gridCentralDiff2Order4_smul (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiff2Order4 (fun y ↦ a • f y) h k x = a • gridCentralDiff2Order4 f h k x :=
  centralDiff2Order4_smul a _ h 0

/-- Additivity of `gridCentralDiffMixedOrder4` in the input function. -/
lemma gridCentralDiffMixedOrder4_add (f g : EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiffMixedOrder4 (fun y ↦ f y + g y) h j k x =
      gridCentralDiffMixedOrder4 f h j k x + gridCentralDiffMixedOrder4 g h j k x := by
  simp only [gridCentralDiffMixedOrder4, gridCentralDiff1Order4_add]

/-- Real scalar homogeneity of `gridCentralDiffMixedOrder4` in the input function. -/
lemma gridCentralDiffMixedOrder4_smul (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiffMixedOrder4 (fun y ↦ a • f y) h j k x =
      a • gridCentralDiffMixedOrder4 f h j k x := by
  simp only [gridCentralDiffMixedOrder4, gridCentralDiff1Order4_smul]

/-- Additivity of `gridDivOrder4` in the vector field. -/
lemma gridDivOrder4_add (F G : Fin d → EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridDivOrder4 (fun k y ↦ F k y + G k y) h x =
      gridDivOrder4 F h x + gridDivOrder4 G h x := by
  simp only [gridDivOrder4, gridCentralDiff1Order4_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `gridDivOrder4` in the vector field. -/
lemma gridDivOrder4_smul (a : ℝ) (F : Fin d → EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridDivOrder4 (fun k y ↦ a • F k y) h x = a • gridDivOrder4 F h x := by
  simp only [gridDivOrder4, gridCentralDiff1Order4_smul, Finset.smul_sum]

/-- Unconditional commutativity of `gridCentralDiffMixedOrder4` in the coordinate indices `j, k`.
-/
theorem gridCentralDiffMixedOrder4_comm (f : EuclideanSpace ℝ (Fin d) → E) (h : ℝ)
    (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridCentralDiffMixedOrder4 f h j k x = gridCentralDiffMixedOrder4 f h k j x := by
  simp only [gridCentralDiffMixedOrder4, gridCentralDiff1Order4_eq_gridShift]
  simp only [gridShift_comm h j k]
  module

end MultiDOrder4
end Order4Algebra

section Order4Consistency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma centralDiff1Order4_taylor_cancel {f : ℝ → E} (x h : ℝ) :
    let T : ℝ → E := fun y ↦
      ∑ k ∈ Finset.range 5, ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k) • iteratedDeriv k f x
    centralDiff1Order4 T h x - deriv f x =
      (if h = 0 then -deriv f x else 0) := by
  intro T
  by_cases hh : h = 0
  · subst hh; simp [centralDiff1Order4_apply]
  · simp only [hh, ↓reduceIte, sub_eq_zero]
    have hpoly : T = fun t ↦
        (f x - x • deriv f x + (x ^ 2 / 2 : ℝ) • iteratedDeriv 2 f x -
          (x ^ 3 / 6 : ℝ) • iteratedDeriv 3 f x + (x ^ 4 / 24 : ℝ) • iteratedDeriv 4 f x) +
        t • (deriv f x - x • iteratedDeriv 2 f x + (x ^ 2 / 2 : ℝ) • iteratedDeriv 3 f x -
          (x ^ 3 / 6 : ℝ) • iteratedDeriv 4 f x) +
        t ^ 2 • ((1 / 2 : ℝ) • iteratedDeriv 2 f x - (x / 2 : ℝ) • iteratedDeriv 3 f x +
          (x ^ 2 / 4 : ℝ) • iteratedDeriv 4 f x) +
        t ^ 3 • ((1 / 6 : ℝ) • iteratedDeriv 3 f x - (x / 6 : ℝ) • iteratedDeriv 4 f x) +
        t ^ 4 • ((1 / 24 : ℝ) • iteratedDeriv 4 f x) := by
      ext y
      simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one]
      norm_num; module
    rw [hpoly, centralDiff1Order4_poly4 _ _ _ _ _ hh x]
    module

private lemma norm_centralDiff1Order4_sub_deriv_on {f : ℝ → E} {h R B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hhR : |h| ≤ R) (hf : ContDiff ℝ 5 f) (x : ℝ)
    (hbd : ∀ y ∈ Icc (x - 2 * R) (x + 2 * R), ‖iteratedDeriv 5 f y‖ ≤ B) :
    ‖centralDiff1Order4 f h x - deriv f x‖ ≤ (5 / 18 : ℝ) * B * h ^ 4 := by
  let T : ℝ → E := fun y ↦
    ∑ k ∈ Finset.range 5, ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k) • iteratedDeriv k f x
  let rem : ℝ → E := fun c ↦ f (x + c * h) - T (x + c * h)
  have hrem : ∀ c : ℝ, |c| ≤ 2 → ‖rem c‖ ≤ B * |c * h| ^ 5 / (24 : ℝ) := fun c hc ↦ by
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    have hcR : |c * h| ≤ 2 * R := by
      rw [abs_mul]; exact mul_le_mul hc hhR (abs_nonneg _) (by positivity)
    have ht := norm_sub_taylor_sum_le (n := 4) (R := 2 * R) hcR hf hbd
    simpa [rem, T, hfac] using ht
  have hcan := centralDiff1Order4_taylor_cancel (f := f) x h
  simp only [hh, ↓reduceIte] at hcan
  have hdiff : centralDiff1Order4 f h x - deriv f x =
      (12 * h)⁻¹ • (rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2) := by
    have heq : centralDiff1Order4 f h x - centralDiff1Order4 T h x =
        (12 * h)⁻¹ • (rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2) := by
      simp only [centralDiff1Order4_apply, rem,
        show x + (-2 : ℝ) * h = x - 2 * h by ring,
        show x + (-1 : ℝ) * h = x - h by ring,
        show x + (1 : ℝ) * h = x + h by ring]
      module
    rw [← heq]
    have hT : centralDiff1Order4 T h x = deriv f x := sub_eq_zero.mp hcan
    rw [hT]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 12)]
  have hm2 : ‖rem (-2)‖ ≤ B * (2 * |h|) ^ 5 / 24 := by
    have h0 := hrem (-2) (by norm_num)
    rw [abs_mul] at h0
    have hle : |(-2 : ℝ)| * |h| ≤ 2 * |h| := by norm_num
    exact h0.trans (by gcongr)
  have hm1 := hrem (-1) (by norm_num)
  have h1 := hrem 1 (by norm_num)
  have h2 := hrem 2 (by norm_num)
  simp only [abs_mul, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hm1 h1 h2
  have htri : ‖rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2‖ ≤
      ‖rem (-2)‖ + 8 * ‖rem (-1)‖ + 8 * ‖rem 1‖ + ‖rem 2‖ := by
    calc ‖rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2‖
        ≤ ‖rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1‖ + ‖rem 2‖ := norm_sub_le _ _
      _ ≤ ‖rem (-2) - (8 : ℝ) • rem (-1)‖ + ‖(8 : ℝ) • rem 1‖ + ‖rem 2‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖rem (-2)‖ + ‖(8 : ℝ) • rem (-1)‖ + ‖(8 : ℝ) • rem 1‖ + ‖rem 2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖rem (-2)‖ + 8 * ‖rem (-1)‖ + 8 * ‖rem 1‖ + ‖rem 2‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 8)]
  have hb1 : 8 * ‖rem (-1)‖ ≤ 8 * (B * (1 * |h|) ^ 5 / 24) := by gcongr
  have hb2 : 8 * ‖rem 1‖ ≤ 8 * (B * (1 * |h|) ^ 5 / 24) := by gcongr
  have hid : B * (2 * |h|) ^ 5 / 24 + 8 * (B * (1 * |h|) ^ 5 / 24) +
      8 * (B * (1 * |h|) ^ 5 / 24) + B * (2 * |h|) ^ 5 / 24 =
      (10 / 3 : ℝ) * B * |h| ^ 5 := by ring
  have hnum : ‖rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2‖ ≤
      (10 / 3 : ℝ) * B * |h| ^ 5 := by
    linarith [htri, hm2, hb1, hb2, h2, hid]
  calc (12 * |h|)⁻¹ * ‖rem (-2) - (8 : ℝ) • rem (-1) + (8 : ℝ) • rem 1 - rem 2‖
      ≤ (12 * |h|)⁻¹ * ((10 / 3 : ℝ) * B * |h| ^ 5) := by gcongr
    _ = (5 / 18 : ℝ) * B * h ^ 4 := by
        have h4 : |h| ^ 4 = h ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
        have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
        calc (12 * |h|)⁻¹ * ((10 / 3 : ℝ) * B * |h| ^ 5)
            = (5 / 18 : ℝ) * B * (|h| ^ 4 * (|h| / |h|)) := by ring
          _ = (5 / 18 : ℝ) * B * h ^ 4 := by rw [div_self habs, mul_one, h4]

/-- Fourth-order $\mathcal{O}(h^4)$ consistency bound for `centralDiff1Order4` on `C⁵`
functions `f : ℝ → E` with uniformly bounded fifth derivative `B`. -/
theorem norm_centralDiff1Order4_sub_deriv_le {f : ℝ → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 5 f) (hbd : ∀ y, ‖iteratedDeriv 5 f y‖ ≤ B)
    (x : ℝ) :
    ‖centralDiff1Order4 f h x - deriv f x‖ ≤ (5 / 18 : ℝ) * B * h ^ 4 :=
  norm_centralDiff1Order4_sub_deriv_on hh hB (R := |h|) le_rfl hf x (fun y _ ↦ hbd y)

/-- Local $\mathcal{O}(h^4)$ consistency bound for `centralDiff1Order4` on any `C⁵` function
`f : ℝ → E` without a global derivative bound (`0 < R`, `|h| ≤ R`). -/
theorem exists_norm_centralDiff1Order4_sub_deriv_le {f : ℝ → E} (hf : ContDiff ℝ 5 f)
    (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R →
      ‖centralDiff1Order4 f h x - deriv f x‖ ≤ C * h ^ 4 := by
  have hcont : ContinuousOn (iteratedDeriv 5 f) (Icc (x - 2 * R) (x + 2 * R)) :=
    (hf.continuous_iteratedDeriv 5 (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hx_mem : x ∈ Icc (x - 2 * R) (x + 2 * R) := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM x hx_mem)
  refine ⟨(5 / 18 : ℝ) * M, by positivity, fun hh hhR ↦ ?_⟩
  exact norm_centralDiff1Order4_sub_deriv_on hh hM_nonneg hhR hf x hM

private lemma centralDiff2Order4_taylor_cancel {f : ℝ → E} (x h : ℝ) :
    let T : ℝ → E := fun y ↦
      ∑ k ∈ Finset.range 6, ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k) • iteratedDeriv k f x
    centralDiff2Order4 T h x - iteratedDeriv 2 f x =
      (if h = 0 then -iteratedDeriv 2 f x else 0) := by
  intro T
  by_cases hh : h = 0
  · subst hh; simp [centralDiff2Order4_apply]
  · simp only [hh, ↓reduceIte, sub_eq_zero]
    let d0 := iteratedDeriv 0 f x
    let d1 := iteratedDeriv 1 f x
    let d2 := iteratedDeriv 2 f x
    let d3 := iteratedDeriv 3 f x
    let d4 := iteratedDeriv 4 f x
    let d5 := iteratedDeriv 5 f x
    have hpoly : T = fun t ↦
        (d0 - x • d1 + (x ^ 2 / 2 : ℝ) • d2 - (x ^ 3 / 6 : ℝ) • d3 +
          (x ^ 4 / 24 : ℝ) • d4 - (x ^ 5 / 120 : ℝ) • d5) +
        t • (d1 - x • d2 + (x ^ 2 / 2 : ℝ) • d3 - (x ^ 3 / 6 : ℝ) • d4 +
          (x ^ 4 / 24 : ℝ) • d5) +
        t ^ 2 • ((1 / 2 : ℝ) • d2 - (x / 2 : ℝ) • d3 + (x ^ 2 / 4 : ℝ) • d4 -
          (x ^ 3 / 12 : ℝ) • d5) +
        t ^ 3 • ((1 / 6 : ℝ) • d3 - (x / 6 : ℝ) • d4 + (x ^ 2 / 12 : ℝ) • d5) +
        t ^ 4 • ((1 / 24 : ℝ) • d4 - (x / 24 : ℝ) • d5) +
        t ^ 5 • ((1 / 120 : ℝ) • d5) := by
      ext y
      simp only [T, d0, d1, d2, d3, d4, d5, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.factorial]
      norm_num; module
    rw [hpoly, centralDiff2Order4_poly5 _ _ _ _ _ _ hh x]
    dsimp only [d2, d3, d4, d5]; module

private lemma norm_centralDiff2Order4_sub_iteratedDeriv_two_on {f : ℝ → E} {h R B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hhR : |h| ≤ R) (hf : ContDiff ℝ 6 f) (x : ℝ)
    (hbd : ∀ y ∈ Icc (x - 2 * R) (x + 2 * R), ‖iteratedDeriv 6 f y‖ ≤ B) :
    ‖centralDiff2Order4 f h x - iteratedDeriv 2 f x‖ ≤ (1 / 9 : ℝ) * B * h ^ 4 := by
  let T : ℝ → E := fun y ↦
    ∑ k ∈ Finset.range 6, ((Nat.factorial k : ℝ)⁻¹ * (y - x) ^ k) • iteratedDeriv k f x
  let rem : ℝ → E := fun c ↦ f (x + c * h) - T (x + c * h)
  have hrem : ∀ c : ℝ, |c| ≤ 2 → ‖rem c‖ ≤ B * |c * h| ^ 6 / (120 : ℝ) := fun c hc ↦ by
    have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    have hcR : |c * h| ≤ 2 * R := by
      rw [abs_mul]; exact mul_le_mul hc hhR (abs_nonneg _) (by positivity)
    have ht := norm_sub_taylor_sum_le (n := 5) (R := 2 * R) hcR hf hbd
    simpa [rem, T, hfac] using ht
  have hr0 : rem 0 = 0 := by
    simp only [rem, T, zero_mul, add_zero, sub_self]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have hcan := centralDiff2Order4_taylor_cancel (f := f) x h
  simp only [hh, ↓reduceIte] at hcan
  have hdiff : centralDiff2Order4 f h x - iteratedDeriv 2 f x =
      (12 * h ^ 2)⁻¹ • (-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1 - rem 2) := by
    have heq : centralDiff2Order4 f h x - centralDiff2Order4 T h x =
        (12 * h ^ 2)⁻¹ •
          (-rem (-2) + (16 : ℝ) • rem (-1) - (30 : ℝ) • rem 0 + (16 : ℝ) • rem 1 - rem 2) := by
      simp only [centralDiff2Order4_apply, rem,
        show x + (-2 : ℝ) * h = x - 2 * h by ring,
        show x + (-1 : ℝ) * h = x - h by ring,
        show x + (0 : ℝ) * h = x by ring,
        show x + (1 : ℝ) * h = x + h by ring]
      module
    rw [hr0, smul_zero, sub_zero] at heq
    have hT : centralDiff2Order4 T h x = iteratedDeriv 2 f x := sub_eq_zero.mp hcan
    rw [← heq, hT]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 12), abs_pow]
  have hm2 : ‖rem (-2)‖ ≤ B * (2 * |h|) ^ 6 / 120 := by
    have h0 := hrem (-2) (by norm_num)
    rw [abs_mul] at h0
    have hle : |(-2 : ℝ)| * |h| ≤ 2 * |h| := by norm_num
    exact h0.trans (by gcongr)
  have hm1 := hrem (-1) (by norm_num)
  have h1 := hrem 1 (by norm_num)
  have h2 := hrem 2 (by norm_num)
  simp only [abs_mul, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hm1 h1 h2
  have htri : ‖-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1 - rem 2‖ ≤
      ‖rem (-2)‖ + 16 * ‖rem (-1)‖ + 16 * ‖rem 1‖ + ‖rem 2‖ := by
    calc ‖-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1 - rem 2‖
        ≤ ‖-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1‖ + ‖rem 2‖ := norm_sub_le _ _
      _ ≤ ‖-rem (-2) + (16 : ℝ) • rem (-1)‖ + ‖(16 : ℝ) • rem 1‖ + ‖rem 2‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖-rem (-2)‖ + ‖(16 : ℝ) • rem (-1)‖ + ‖(16 : ℝ) • rem 1‖ + ‖rem 2‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖rem (-2)‖ + 16 * ‖rem (-1)‖ + 16 * ‖rem 1‖ + ‖rem 2‖ := by
          simp only [norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < 16)]
  have hb1 : 16 * ‖rem (-1)‖ ≤ 16 * (B * (1 * |h|) ^ 6 / 120) := by gcongr
  have hb2 : 16 * ‖rem 1‖ ≤ 16 * (B * (1 * |h|) ^ 6 / 120) := by gcongr
  have hid : B * (2 * |h|) ^ 6 / 120 + 16 * (B * (1 * |h|) ^ 6 / 120) +
      16 * (B * (1 * |h|) ^ 6 / 120) + B * (2 * |h|) ^ 6 / 120 =
      (4 / 3 : ℝ) * B * |h| ^ 6 := by ring
  have hnum : ‖-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1 - rem 2‖ ≤
      (4 / 3 : ℝ) * B * |h| ^ 6 := by
    linarith [htri, hm2, hb1, hb2, h2, hid]
  calc (12 * |h| ^ 2)⁻¹ * ‖-rem (-2) + (16 : ℝ) • rem (-1) + (16 : ℝ) • rem 1 - rem 2‖
      ≤ (12 * |h| ^ 2)⁻¹ * ((4 / 3 : ℝ) * B * |h| ^ 6) := by gcongr
    _ = (1 / 9 : ℝ) * B * h ^ 4 := by
        have h2a : |h| ^ 2 = h ^ 2 := sq_abs h
        have h6a : |h| ^ 6 = h ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs]; ring
        rw [h2a, h6a]; field_simp [hh]; ring

/-- Fourth-order $\mathcal{O}(h^4)$ consistency bound for `centralDiff2Order4` on `C⁶`
functions `f : ℝ → E` with uniformly bounded sixth derivative `B`. -/
theorem norm_centralDiff2Order4_sub_iteratedDeriv_two_le {f : ℝ → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 6 f) (hbd : ∀ y, ‖iteratedDeriv 6 f y‖ ≤ B)
    (x : ℝ) :
    ‖centralDiff2Order4 f h x - iteratedDeriv 2 f x‖ ≤ (1 / 9 : ℝ) * B * h ^ 4 :=
  norm_centralDiff2Order4_sub_iteratedDeriv_two_on hh hB (R := |h|) le_rfl hf x (fun y _ ↦ hbd y)

/-- Local $\mathcal{O}(h^4)$ consistency bound for `centralDiff2Order4` on any `C⁶` function
`f : ℝ → E` without a global derivative bound (`0 < R`, `|h| ≤ R`). -/
theorem exists_norm_centralDiff2Order4_sub_iteratedDeriv_two_le {f : ℝ → E} (hf : ContDiff ℝ 6 f)
    (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R →
      ‖centralDiff2Order4 f h x - iteratedDeriv 2 f x‖ ≤ C * h ^ 4 := by
  have hcont : ContinuousOn (iteratedDeriv 6 f) (Icc (x - 2 * R) (x + 2 * R)) :=
    (hf.continuous_iteratedDeriv 6 (by norm_num)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hx_mem : x ∈ Icc (x - 2 * R) (x + 2 * R) := ⟨by linarith, by linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM x hx_mem)
  refine ⟨(1 / 9 : ℝ) * M, by positivity, fun hh hhR ↦ ?_⟩
  exact norm_centralDiff2Order4_sub_iteratedDeriv_two_on hh hM_nonneg hhR hf x hM

section MultiDOrder4Consistency
variable {d : ℕ}

private lemma contDiff_line {f : EuclideanSpace ℝ (Fin d) → E} {n : ℕ}
    (hf : ContDiff ℝ n f) (x w : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun t : ℝ ↦ f (x + t • w)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma iteratedDeriv_line_eq {f : EuclideanSpace ℝ (Fin d) → E} {n : ℕ}
    (hf : ContDiff ℝ n f) (x w : EuclideanSpace ℝ (Fin d)) :
    ∀ {m : ℕ}, m ≤ n → ∀ t : ℝ,
      iteratedDeriv m (fun s : ℝ ↦ f (x + s • w)) t =
        iteratedFDeriv ℝ m f (x + t • w) (fun _ ↦ w) := by
  intro m hm t
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hfun : iteratedDeriv m (fun s : ℝ ↦ f (x + s • w)) =
        fun s ↦ iteratedFDeriv ℝ m f (x + s • w) (fun _ ↦ w) :=
      funext fun s ↦ ih (Nat.le_of_succ_le hm) s
    rw [iteratedDeriv_succ, hfun]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (x + t • w) :=
      (hf.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_of_succ_le hm)) _
    have heval : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ m f y (fun _ ↦ w))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) E
          (fun _ ↦ w)).comp (fderiv ℝ (iteratedFDeriv ℝ m f) (x + t • w))) (x + t • w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) E
        (fun _ ↦ w)).hasFDerivAt.comp (x + t • w) hdiff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
      simpa only [one_smul] using h1.const_add x
    have hd : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m f (x + s • w) (fun _ ↦ w))
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) E
          (fun _ ↦ w)).comp (fderiv ℝ (iteratedFDeriv ℝ m f) (x + t • w))) w) t :=
      heval.comp_hasDerivAt_of_eq t hline rfl
    rw [hd.deriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]; rfl

private lemma deriv_line_eq_fderiv {f : EuclideanSpace ℝ (Fin d) → E}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (w : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t : ℝ ↦ f (x + t • w)) 0 = fderiv ℝ f x w := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) 0 := (hasDerivAt_id (0 : ℝ)).smul_const w
    simpa only [one_smul] using h1.const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • w)) (fderiv ℝ f x w) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact hd.deriv

private lemma norm_iteratedFDeriv_apply_single_le {m : ℕ} {f : EuclideanSpace ℝ (Fin d) → E}
    {y : EuclideanSpace ℝ (Fin d)} {k : Fin d} {B : ℝ} (hB : ‖iteratedFDeriv ℝ m f y‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f y (fun _ ↦ EuclideanSpace.single k 1)‖ ≤ B := by
  have h := (iteratedFDeriv ℝ m f y).le_opNorm (fun _ ↦ EuclideanSpace.single k (1 : ℝ))
  have hnorm : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [Finset.prod_eq_one (fun _ _ ↦ hnorm), mul_one] at h
  exact h.trans hB

/-- Fourth-order $\mathcal{O}(h^4)$ directional consistency bound for `gridCentralDiff1Order4`. -/
theorem norm_gridCentralDiff1Order4_sub_le {f : EuclideanSpace ℝ (Fin d) → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 5 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 5 f y‖ ≤ B)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridCentralDiff1Order4 f h k x - fderiv ℝ f x (EuclideanSpace.single k 1)‖ ≤
      (5 / 18 : ℝ) * B * h ^ 4 := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hline := norm_centralDiff1Order4_sub_deriv_le (f := fun t ↦ f (x + t • ek)) hh hB
    (contDiff_line hf x ek)
    (fun t ↦ by
      rw [iteratedDeriv_line_eq hf x ek le_rfl t]
      exact norm_iteratedFDeriv_apply_single_le (hbd _)) 0
  have hd0 : deriv (fun t : ℝ ↦ f (x + t • ek)) 0 = fderiv ℝ f x ek :=
    deriv_line_eq_fderiv ((hf.differentiable (by norm_num)) x) ek
  simpa only [gridCentralDiff1Order4, hd0] using hline

/-- Coordinate-wise fourth-order consistency bound for `gridCentralDiff1Order4` against
`gradient f x k` when `E = ℝ`. -/
theorem abs_gridCentralDiff1Order4_sub_gradient_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 5 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 5 f y‖ ≤ B)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |gridCentralDiff1Order4 f h k x - gradient f x k| ≤ (5 / 18 : ℝ) * B * h ^ 4 := by
  have hgrad : gradient f x k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial]
  rw [hgrad]
  simpa only [Real.norm_eq_abs] using norm_gridCentralDiff1Order4_sub_le hh hB hf hbd k x

/-- Euclidean norm fourth-order consistency bound for the `gridCentralDiff1Order4` gradient
vector on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_gridGradOrder4_sub_gradient_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 5 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 5 f y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (fun k : Fin d ↦ gridCentralDiff1Order4 f h k x) - gradient f x‖ ≤
      Real.sqrt d * (5 / 18 : ℝ) * B * h ^ 4 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin d, ‖(WithLp.toLp 2 (fun j ↦ gridCentralDiff1Order4 f h j x) -
        gradient f x) k‖ ^ 2) ≤ (d : ℝ) * ((5 / 18 : ℝ) * B * h ^ 4) ^ 2 := by
    calc (∑ k : Fin d, ‖(WithLp.toLp 2 (fun j ↦ gridCentralDiff1Order4 f h j x) -
            gradient f x) k‖ ^ 2)
        ≤ ∑ _k : Fin d, ((5 / 18 : ℝ) * B * h ^ 4) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_gridCentralDiff1Order4_sub_gradient_le hh hB hf hbd k x) 2
      _ = (d : ℝ) * ((5 / 18 : ℝ) * B * h ^ 4) ^ 2 := by simp
  calc √(∑ k : Fin d, ‖(WithLp.toLp 2 (fun j ↦ gridCentralDiff1Order4 f h j x) -
          gradient f x) k‖ ^ 2)
      ≤ √((d : ℝ) * ((5 / 18 : ℝ) * B * h ^ 4) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (5 / 18 : ℝ) * B * h ^ 4 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring

/-- Fourth-order $\mathcal{O}(h^4)$ directional second-derivative consistency bound for
`gridCentralDiff2Order4`. -/
theorem norm_gridCentralDiff2Order4_sub_le {f : EuclideanSpace ℝ (Fin d) → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 6 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 6 f y‖ ≤ B)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridCentralDiff2Order4 f h k x -
        iteratedFDeriv ℝ 2 f x (fun _ ↦ EuclideanSpace.single k 1)‖ ≤
      (1 / 9 : ℝ) * B * h ^ 4 := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hline := norm_centralDiff2Order4_sub_iteratedDeriv_two_le (f := fun t ↦ f (x + t • ek)) hh hB
    (contDiff_line hf x ek)
    (fun t ↦ by
      rw [iteratedDeriv_line_eq hf x ek le_rfl t]
      exact norm_iteratedFDeriv_apply_single_le (hbd _)) 0
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • ek)) 0 =
      iteratedFDeriv ℝ 2 f x (fun _ ↦ ek) := by
    simpa only [zero_smul, add_zero] using iteratedDeriv_line_eq hf x ek (by norm_num) 0
  simpa only [gridCentralDiff2Order4, hd2] using hline

private lemma contDiff_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → E} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (w : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun y ↦ fderiv ℝ f y w) :=
  ((ContinuousLinearMap.apply ℝ E w).contDiff (n := n)).comp (hf.fderiv_right le_rfl)

private lemma norm_iteratedFDeriv_fderiv_apply_le {f : EuclideanSpace ℝ (Fin d) → E} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    {B : ℝ} (hbd : ∀ y, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ B) (y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ f z w) y‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans (hbd y)) fun v ↦ ?_
  let vw : Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) v w
  have h1 : iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ f z w) y v =
      iteratedFDeriv ℝ (n + 1) f y vw := by
    have hfun : (fun z ↦ fderiv ℝ f z w) =
        fun z ↦ (ContinuousLinearMap.apply ℝ E w) (fderiv ℝ f z) := rfl
    have heq : iteratedFDeriv ℝ n (fun z ↦ (ContinuousLinearMap.apply ℝ E w) (fderiv ℝ f z)) y =
        (ContinuousLinearMap.apply ℝ E w).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fderiv ℝ f) y) :=
      ContinuousLinearMap.iteratedFDeriv_comp_left _ (hf.fderiv_right le_rfl).contDiffAt
        (n := n) le_rfl
    rw [hfun, heq, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_succ_apply_right]
    simp only [vw, Fin.init_snoc, Fin.snoc_last]
  rw [h1]
  have hle := (iteratedFDeriv ℝ (n + 1) f y).le_opNorm vw
  have hprod : ∏ i : Fin (n + 1), ‖vw i‖ = ∏ i : Fin n, ‖v i‖ := by
    rw [Fin.prod_univ_castSucc]
    simp only [vw, Fin.snoc_castSucc, Fin.snoc_last, hw, mul_one]
  rw [hprod] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (hbd y)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

private lemma differentiableAt_gridCentralDiff1Order4 {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ 1 f) (h : ℝ) (k : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun z ↦ gridCentralDiff1Order4 f h k z) y := by
  have heq : (fun z ↦ gridCentralDiff1Order4 f h k z) = fun z ↦
      (12 * h)⁻¹ • (f (gridShift h k (-2) z) - (8 : ℝ) • f (gridShift h k (-1) z) +
        (8 : ℝ) • f (gridShift h k 1 z) - f (gridShift h k 2 z)) :=
    funext (gridCentralDiff1Order4_eq_gridShift f h k)
  rw [heq]
  have hd : ∀ m : ℤ, DifferentiableAt ℝ (fun z ↦ f (gridShift h k m z)) y := fun m ↦ by
    have hshift : DifferentiableAt ℝ (fun z ↦ gridShift h k m z) y := by
      have hs : (fun z ↦ gridShift h k m z) =
          fun z ↦ z + ((m : ℝ) * h) • EuclideanSpace.single k 1 := funext (gridShift_apply h k m)
      rw [hs]; fun_prop
    exact ((hf.differentiable (by norm_num)) _).comp y hshift
  exact ((((hd (-2)).sub ((hd (-1)).const_smul 8)).add ((hd 1).const_smul 8)).sub
    (hd 2)).const_smul _

private lemma fderiv_gridCentralDiff1Order4_apply {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ 1 f) (h : ℝ) (k : Fin d) (y w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ gridCentralDiff1Order4 f h k z) y w =
      gridCentralDiff1Order4 (fun z ↦ fderiv ℝ f z w) h k y := by
  have hd : ∀ m : ℤ, HasFDerivAt (fun z ↦ f (gridShift h k m z))
      (fderiv ℝ f (gridShift h k m y)) y := fun m ↦ by
    have hdiff := (hf.differentiable (by norm_num)) (gridShift h k m y)
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
        z + ((m : ℝ) * h) • EuclideanSpace.single k 1) (ContinuousLinearMap.id ℝ _) y :=
      (hasFDerivAt_id y).add_const (((m : ℝ) * h) • EuclideanSpace.single k 1)
    have heq_s : (fun z ↦ f (gridShift h k m z)) =
        f ∘ (fun z ↦ z + ((m : ℝ) * h) • EuclideanSpace.single k 1) := rfl
    rw [heq_s]
    exact hdiff.hasFDerivAt.comp y hshift
  have htot : HasFDerivAt (fun z ↦ gridCentralDiff1Order4 f h k z)
      ((12 * h)⁻¹ • (fderiv ℝ f (gridShift h k (-2) y) -
        (8 : ℝ) • fderiv ℝ f (gridShift h k (-1) y) +
        (8 : ℝ) • fderiv ℝ f (gridShift h k 1 y) -
        fderiv ℝ f (gridShift h k 2 y))) y := by
    have heq : (fun z ↦ gridCentralDiff1Order4 f h k z) = fun z ↦
        (12 * h)⁻¹ • (f (gridShift h k (-2) z) - (8 : ℝ) • f (gridShift h k (-1) z) +
          (8 : ℝ) • f (gridShift h k 1 z) - f (gridShift h k 2 z)) :=
      funext (gridCentralDiff1Order4_eq_gridShift f h k)
    rw [heq]
    exact ((((hd (-2)).sub ((hd (-1)).const_smul (8 : ℝ))).add
      ((hd 1).const_smul (8 : ℝ))).sub (hd 2)).const_smul (12 * h)⁻¹
  rw [htot.fderiv, gridCentralDiff1Order4_eq_gridShift]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply]

/-- Fourth-order $\mathcal{O}(h^4)$ consistency bound for `gridCentralDiffMixedOrder4` on `C⁶`
functions `f : EuclideanSpace ℝ (Fin d) → E` with uniformly bounded sixth derivative `B`. -/
theorem norm_gridCentralDiffMixedOrder4_sub_le {f : EuclideanSpace ℝ (Fin d) → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 6 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 6 f y‖ ≤ B)
    (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridCentralDiffMixedOrder4 f h j k x -
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single j 1)‖ ≤
      (20 / 27 : ℝ) * B * h ^ 4 := by
  -- Step 1: directional `C⁵` bounds and outer approximation along axis `j`
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hek : ‖ek‖ = 1 := by simp [ek]
  let g : EuclideanSpace ℝ (Fin d) → E :=
    fun y ↦ gridCentralDiff1Order4 f h k y - fderiv ℝ f y ek
  have hf_k : ContDiff ℝ 5 (fun y ↦ fderiv ℝ f y ek) :=
    contDiff_fderiv_apply (n := 5) hf ek
  have hf_j : ContDiff ℝ 5 (fun y ↦ fderiv ℝ f y ej) :=
    contDiff_fderiv_apply (n := 5) hf ej
  have hbd_k : ∀ y, ‖iteratedFDeriv ℝ 5 (fun z ↦ fderiv ℝ f z ek) y‖ ≤ B :=
    norm_iteratedFDeriv_fderiv_apply_le (n := 5) hf hek hbd
  have hbd_j : ∀ y, ‖iteratedFDeriv ℝ 5 (fun z ↦ fderiv ℝ f z ej) y‖ ≤ B :=
    norm_iteratedFDeriv_fderiv_apply_le (n := 5) hf hej hbd
  have hterm2 : ‖gridCentralDiff1Order4 (fun y ↦ fderiv ℝ f y ek) h j x -
      fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x ej‖ ≤ (5 / 18 : ℝ) * B * h ^ 4 :=
    norm_gridCentralDiff1Order4_sub_le hh hB hf_k hbd_k j x
  -- Step 2: differentiability and directional bound on `g` via Schwarz symmetry
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y ↦
    (differentiableAt_gridCentralDiff1Order4 (hf.of_le (by norm_num)) h k y).sub
      ((hf_k.differentiable (by norm_num)) y)
  have hg_fderiv : ∀ y, ‖fderiv ℝ g y ej‖ ≤ (5 / 18 : ℝ) * B * h ^ 4 := fun y ↦ by
    have hfd_g : fderiv ℝ g y ej =
        fderiv ℝ (fun z ↦ gridCentralDiff1Order4 f h k z) y ej -
          fderiv ℝ (fun z ↦ fderiv ℝ f z ek) y ej := by
      have h1 := differentiableAt_gridCentralDiff1Order4 (hf.of_le (by norm_num)) h k y
      rw [fderiv_fun_sub h1 ((hf_k.differentiable (by norm_num)) y), FunLike.coe_sub,
        Pi.sub_apply]
    have hsymm : fderiv ℝ (fun z ↦ fderiv ℝ f z ek) y ej =
        fderiv ℝ (fun z ↦ fderiv ℝ f z ej) y ek := by
      have hs := (hf.contDiffAt : ContDiffAt ℝ 6 f y).isSymmSndFDerivAt (by norm_num)
      have heq_f : ∀ u v, fderiv ℝ (fun z ↦ fderiv ℝ f z u) y v = fderiv ℝ (fderiv ℝ f) y v u :=
        fun u v ↦ by
          have hd2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
            ((hf.fderiv_right (m := 5) (by norm_num)).differentiable (by norm_num)) y
          rw [show (fun z ↦ fderiv ℝ f z u) = (ContinuousLinearMap.apply ℝ _ u) ∘ fderiv ℝ f
              from rfl,
            ((ContinuousLinearMap.apply ℝ _ u).hasFDerivAt.comp y hd2.hasFDerivAt).fderiv]
          rfl
      rw [heq_f ek ej, heq_f ej ek]
      exact hs.eq ej ek
    rw [hfd_g, fderiv_gridCentralDiff1Order4_apply (hf.of_le (by norm_num)), hsymm]
    exact norm_gridCentralDiff1Order4_sub_le hh hB hf_j hbd_j k y
  -- Step 3: convex mean-value estimate for symmetric differences of `g` along `ej`
  have hmvt_pos : ∀ r : ℝ, 0 ≤ r → ‖g (x + r • ej) - g (x - r • ej)‖ ≤
      2 * r * ((5 / 18 : ℝ) * B * h ^ 4) := fun r hr ↦ by
    let φ : ℝ → E := fun t ↦ g (x + t • ej)
    have hφ : ∀ t ∈ Icc (-r) r, HasDerivAt φ (fderiv ℝ g (x + t • ej) ej) t := fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • ej) ej t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • ej) ((1 : ℝ) • ej) t :=
          (hasDerivAt_id t).smul_const ej
        simpa only [one_smul] using h1.const_add x
      exact (hg_diff (x + t • ej)).hasFDerivAt.comp_hasDerivAt t hline
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-r) r)
      (f := φ) (f' := fun t ↦ fderiv ℝ g (x + t • ej) ej) (x := -r) (y := r)
      (C := (5 / 18 : ℝ) * B * h ^ 4)
      (fun t ht ↦ (hφ t ht).hasDerivWithinAt) (fun t _ ↦ hg_fderiv _)
      (convex_Icc (-r) r) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have hsub : φ r - φ (-r) = g (x + r • ej) - g (x - r • ej) := by
      simp only [φ, neg_smul, sub_eq_add_neg]
    have hnorm : ‖r - -r‖ = 2 * r := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [hsub, hnorm, mul_comm ((5 / 18 : ℝ) * B * h ^ 4) (2 * r)] at hm
    exact hm
  have hmvt : ∀ r : ℝ, ‖g (x + r • ej) - g (x - r • ej)‖ ≤
      2 * |r| * ((5 / 18 : ℝ) * B * h ^ 4) := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; exact hmvt_pos r hr
    · rw [abs_of_nonpos hr, norm_sub_rev]
      simpa only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] using
        hmvt_pos (-r) (neg_nonneg.mpr hr)
  -- Step 4: combine `gridCentralDiff1Order4 g` bound with `hterm2`
  have hterm1 : ‖gridCentralDiff1Order4 g h j x‖ ≤ (25 / 54 : ℝ) * B * h ^ 4 := by
    have heq : gridCentralDiff1Order4 g h j x =
        (12 * h)⁻¹ • ((8 : ℝ) • (g (x + h • ej) - g (x - h • ej)) -
          (g (x + (2 * h) • ej) - g (x - (2 * h) • ej))) := by
      rw [gridCentralDiff1Order4_eq_gridShift]
      simp only [gridShift_apply, Int.cast_neg, Int.cast_one, Int.cast_ofNat, ej, neg_mul,
        one_mul, neg_smul, ← sub_eq_add_neg]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 12)]
    have htri : ‖(8 : ℝ) • (g (x + h • ej) - g (x - h • ej)) -
          (g (x + (2 * h) • ej) - g (x - (2 * h) • ej))‖ ≤
        8 * ‖g (x + h • ej) - g (x - h • ej)‖ +
          ‖g (x + (2 * h) • ej) - g (x - (2 * h) • ej)‖ := by
      calc ‖(8 : ℝ) • (g (x + h • ej) - g (x - h • ej)) -
            (g (x + (2 * h) • ej) - g (x - (2 * h) • ej))‖
          ≤ ‖(8 : ℝ) • (g (x + h • ej) - g (x - h • ej))‖ +
              ‖g (x + (2 * h) • ej) - g (x - (2 * h) • ej)‖ := norm_sub_le _ _
        _ = 8 * ‖g (x + h • ej) - g (x - h • ej)‖ +
              ‖g (x + (2 * h) • ej) - g (x - (2 * h) • ej)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 8)]
    have hm1 := hmvt h
    have hm2 := hmvt (2 * h)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hm2
    calc (12 * |h|)⁻¹ * ‖(8 : ℝ) • (g (x + h • ej) - g (x - h • ej)) -
          (g (x + (2 * h) • ej) - g (x - (2 * h) • ej))‖
        ≤ (12 * |h|)⁻¹ * (8 * (2 * |h| * ((5 / 18 : ℝ) * B * h ^ 4)) +
            2 * (2 * |h|) * ((5 / 18 : ℝ) * B * h ^ 4)) := by
          gcongr
          exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 (by positivity)) hm2)
      _ = (25 / 54 : ℝ) * B * h ^ 4 := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
          field_simp [habs]; ring
  have hsplit : gridCentralDiffMixedOrder4 f h j k x -
      fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x ej =
      gridCentralDiff1Order4 g h j x +
        (gridCentralDiff1Order4 (fun y ↦ fderiv ℝ f y ek) h j x -
          fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x ej) := by
    have hg_eq : gridCentralDiff1Order4 g h j x =
        gridCentralDiffMixedOrder4 f h j k x -
          gridCentralDiff1Order4 (fun y ↦ fderiv ℝ f y ek) h j x := by
      simp only [gridCentralDiffMixedOrder4, g, gridCentralDiff1Order4_eq_gridShift]
      module
    rw [hg_eq]; abel
  rw [hsplit]
  calc ‖gridCentralDiff1Order4 g h j x +
        (gridCentralDiff1Order4 (fun y ↦ fderiv ℝ f y ek) h j x -
          fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x ej)‖
      ≤ ‖gridCentralDiff1Order4 g h j x‖ +
          ‖gridCentralDiff1Order4 (fun y ↦ fderiv ℝ f y ek) h j x -
            fderiv ℝ (fun y ↦ fderiv ℝ f y ek) x ej‖ := norm_add_le _ _
    _ ≤ (25 / 54 : ℝ) * B * h ^ 4 + (5 / 18 : ℝ) * B * h ^ 4 := add_le_add hterm1 hterm2
    _ = (20 / 27 : ℝ) * B * h ^ 4 := by ring

/-- Fourth-order $\mathcal{O}(h^4)$ consistency of `gridCentralDiffMixedOrder4` against
`iteratedFDeriv ℝ 2 f x ![single j 1, single k 1]`. -/
theorem norm_gridCentralDiffMixedOrder4_sub_iteratedFDeriv_le
    {f : EuclideanSpace ℝ (Fin d) → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 6 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 6 f y‖ ≤ B)
    (j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridCentralDiffMixedOrder4 f h j k x -
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single k 1]‖ ≤
      (20 / 27 : ℝ) * B * h ^ 4 := by
  have heq : iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single k 1] =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single j 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := 5) (by norm_num)).differentiable (by norm_num)) x
    rw [iteratedFDeriv_two_apply, show (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) =
        (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k 1)) ∘ fderiv ℝ f from rfl,
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single k 1)).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv]
    rfl
  rw [heq]
  exact norm_gridCentralDiffMixedOrder4_sub_le hh hB hf hbd j k x

/-- Fourth-order $\mathcal{O}(h^4)$ consistency bound for `gridDivOrder4` against the exact
coordinate divergence `∑ k, fderiv ℝ (F k) x (single k 1)`. -/
theorem norm_gridDivOrder4_sub_le {F : Fin d → EuclideanSpace ℝ (Fin d) → E} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hF : ∀ k, ContDiff ℝ 5 (F k))
    (hbd : ∀ k y, ‖iteratedFDeriv ℝ 5 (F k) y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gridDivOrder4 F h x - ∑ k : Fin d, fderiv ℝ (F k) x (EuclideanSpace.single k 1)‖ ≤
      (d : ℝ) * (5 / 18 : ℝ) * B * h ^ 4 := by
  rw [gridDivOrder4, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin d, (gridCentralDiff1Order4 (F k) h k x -
          fderiv ℝ (F k) x (EuclideanSpace.single k 1))‖
      ≤ ∑ k : Fin d, ‖gridCentralDiff1Order4 (F k) h k x -
          fderiv ℝ (F k) x (EuclideanSpace.single k 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (5 / 18 : ℝ) * B * h ^ 4 :=
        Finset.sum_le_sum fun k _ ↦ norm_gridCentralDiff1Order4_sub_le hh hB (hF k) (hbd k) k x
    _ = (d : ℝ) * (5 / 18 : ℝ) * B * h ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Fourth-order $\mathcal{O}(h^4)$ consistency of `gridDivOrder4` applied to a vector field
`G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` against its exact coordinate trace
`∑ k, fderiv ℝ G x (single k 1) k`. -/
theorem abs_gridDivOrder4_euclidean_sub_le
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h B : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B) (hG : ContDiff ℝ 5 G)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 5 G y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |gridDivOrder4 (fun k y ↦ G y k) h x -
        ∑ k : Fin d, fderiv ℝ G x (EuclideanSpace.single k 1) k| ≤
      (d : ℝ) * (5 / 18 : ℝ) * B * h ^ 4 := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj
  have hF : ∀ k, ContDiff ℝ 5 (fun y ↦ G y k) := fun k ↦ (proj k).contDiff.comp hG
  have hbd_k : ∀ k y, ‖iteratedFDeriv ℝ 5 (fun z ↦ G z k) y‖ ≤ B := fun k y ↦ by
    have heq : iteratedFDeriv ℝ 5 (fun z ↦ G z k) y =
        (proj k).compContinuousMultilinearMap (iteratedFDeriv ℝ 5 G y) :=
      (proj k).iteratedFDeriv_comp_left hG.contDiffAt (n := 5) le_rfl
    rw [heq]
    refine ContinuousMultilinearMap.opNorm_le_bound hB fun v ↦ ?_
    rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    have hp : ‖proj k (iteratedFDeriv ℝ 5 G y v)‖ ≤ ‖iteratedFDeriv ℝ 5 G y v‖ := by
      simpa only [proj, EuclideanSpace.coe_proj, Real.norm_eq_abs] using
        PiLp.norm_apply_le (iteratedFDeriv ℝ 5 G y v) k
    exact hp.trans ((iteratedFDeriv ℝ 5 G y).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hbd y) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
  have hfd : ∀ k, fderiv ℝ (fun y ↦ G y k) x (EuclideanSpace.single k 1) =
      fderiv ℝ G x (EuclideanSpace.single k 1) k := fun k ↦ by
    have heq : fderiv ℝ (fun y ↦ G y k) x = (proj k).comp (fderiv ℝ G x) :=
      ((proj k).hasFDerivAt.comp x ((hG.differentiable (by norm_num)) x).hasFDerivAt).fderiv
    rw [heq]; rfl
  simpa only [Real.norm_eq_abs, hfd] using norm_gridDivOrder4_sub_le hh hB hF hbd_k x

end MultiDOrder4Consistency
end Order4Consistency

section Witnesses

/-- Quartic exactness and quintic separation witness for `centralDiff1Order4`. -/
theorem centralDiff1Order4_poly4_vs_quintic {h : ℝ} (hh : h ≠ 0) :
    centralDiff1Order4 (fun t : ℝ ↦ t ^ 4) h 0 = 0 ∧
      centralDiff1Order4 (fun t : ℝ ↦ t ^ 5) h 0 = -(4 : ℝ) * h ^ 4 ∧
      -(4 : ℝ) * h ^ 4 ≠ 0 := by
  refine ⟨by simpa using centralDiff1Order4_monomial (k := 4) (by norm_num) hh 0 (1 : ℝ), ?_, ?_⟩
  · rw [centralDiff1Order4_apply, smul_eq_mul]; field_simp; ring
  · exact mul_ne_zero (by norm_num : -(4 : ℝ) ≠ 0) (pow_ne_zero 4 hh)

/-- Quintic exactness and sextic separation witness for `centralDiff2Order4`. -/
theorem centralDiff2Order4_poly5_vs_sextic {h : ℝ} (hh : h ≠ 0) :
    centralDiff2Order4 (fun t : ℝ ↦ t ^ 5) h 0 = 0 ∧
      centralDiff2Order4 (fun t : ℝ ↦ t ^ 6) h 0 = -(8 : ℝ) * h ^ 4 ∧
      -(8 : ℝ) * h ^ 4 ≠ 0 := by
  refine ⟨by simpa using centralDiff2Order4_monomial (k := 5) (by norm_num) hh 0 (1 : ℝ), ?_, ?_⟩
  · rw [centralDiff2Order4_apply, smul_eq_mul]; field_simp; ring
  · exact mul_ne_zero (by norm_num : -(8 : ℝ) ≠ 0) (pow_ne_zero 4 hh)

end Witnesses

end PaperLib.NumericalAnalysis
