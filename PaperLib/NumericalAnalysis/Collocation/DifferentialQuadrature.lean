module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Differential Quadrature Weights, Shifted CGL Grids, and Schur Condensation

This module develops the algebraic and numerical-analytic theory of Generalized Differential
Quadrature (GDQ) methods on arbitrary injective stencils and shifted Chebyshev--Gauss--Lobatto
(CGL) grids, extending `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto`,
`PaperLib.NumericalAnalysis.FiniteDifference.Stencil`, and
`PaperLib.LinearAlgebra.Matrix.SchurComplement`:

1. **Shifted CGL grids on `[a, b]` (`Polynomial.Chebyshev.shiftedCglNode`)**:
   affine map of `Polynomial.Chebyshev.cglNode N` to `[a, b]`, endpoint attainment (`a` and `b`),
   the `[0, L]` cosine formula `L / 2 * (1 - Real.cos (k / (N - 1) * Real.pi))`, strict
   monotonicity, injectivity, and interval containment.
2. **Shu--Richards / Quan--Chang GDQ weighting matrices (`NumericalAnalysis.gdqWeightMatrix`)**:
   explicit recursive construction from nodal products `gdqNodalProduct` and negative off-diagonal
   row sums, together with the fundamental equivalence theorem
   `NumericalAnalysis.gdqWeightMatrix_eq_fornbergDiffMatrix` identifying `gdqWeightMatrix x m`
   with `fornbergDiffMatrix x m` on every injective stencil `x : ι → K` over any field `K`. This
   transfers power/product/commutativity laws, univariate polynomial exactness, zero positive-order
   row sums, and affine scaling covariance to `shiftedCglNode a b N`.
3. **Two-dimensional Kronecker GDQ differential operators**:
   `NumericalAnalysis.gdqDiffX`, `NumericalAnalysis.gdqDiffY`, `NumericalAnalysis.gdqDiffXY`, and
   `NumericalAnalysis.gdqBiharmonic`, with exact matrix-vector stencil actions, directional
   commutativity, separable and general bivariate `MvPolynomial` differentiation exactness, and
   exact discrete biharmonic action.
4. **Schur-complement static condensation**:
   `NumericalAnalysis.exists_boundary_iff_schurComplement` and
   `NumericalAnalysis.det_fromBlocks_sub_diagonal_eq_schurComplement`, reducing coupled
   interior-boundary collocation eigenvalue systems to `Matrix.genSchurComplement₂₂`.
5. **Non-vacuity and sharpness witnesses**:
   explicit 3-node CGL matrix verification, sign-sharpness showing that omitting the minus sign in
   the GDQ diagonal sum violates constant annihilation, and a concrete `2 × 2` block
   Schur-complement condensation eigenvalue witness.

## Main declarations

* `Polynomial.Chebyshev.shiftedCglNode`, `Polynomial.Chebyshev.shiftedCglNode_def`,
  `Polynomial.Chebyshev.shiftedCglNode_apply`, `Polynomial.Chebyshev.shiftedCglNode_zero_left`,
  `Polynomial.Chebyshev.shiftedCglNode_zero`, `Polynomial.Chebyshev.shiftedCglNode_last`,
  `Polynomial.Chebyshev.strictMono_shiftedCglNode`,
  `Polynomial.Chebyshev.injective_shiftedCglNode`,
  `Polynomial.Chebyshev.shiftedCglNode_mem_Icc`,
  `Polynomial.Chebyshev.shiftedCglNode_interior_mem_Ioo`.
* `NumericalAnalysis.gdqNodalProduct`, `NumericalAnalysis.gdqWeightMatrix`,
  `NumericalAnalysis.gdqWeightMatrix_zero`, `NumericalAnalysis.gdqWeightMatrix_one_apply_ne`,
  `NumericalAnalysis.gdqWeightMatrix_one_apply_self`,
  `NumericalAnalysis.gdqWeightMatrix_succ_apply_ne`,
  `NumericalAnalysis.gdqWeightMatrix_succ_apply_self`,
  `NumericalAnalysis.gdqWeightMatrix_eq_fornbergDiffMatrix`,
  `NumericalAnalysis.gdqWeightMatrix_one_pow`, `NumericalAnalysis.gdqWeightMatrix_mul`,
  `NumericalAnalysis.gdqWeightMatrix_commute`, `NumericalAnalysis.gdqWeightMatrix_mulVec_eval`,
  `NumericalAnalysis.gdqWeightMatrix_row_sum_pos`,
  `NumericalAnalysis.gdqWeightMatrix_shiftedCglNode`.
* `NumericalAnalysis.gdqDiffX`, `NumericalAnalysis.gdqDiffY`, `NumericalAnalysis.gdqDiffXY`,
  `NumericalAnalysis.gdqBiharmonic`, `NumericalAnalysis.gdqDiffX_mulVec`,
  `NumericalAnalysis.gdqDiffY_mulVec`, `NumericalAnalysis.gdqDiffXY_mulVec`,
  `NumericalAnalysis.gdqDiffX_commute_gdqDiffY`, `NumericalAnalysis.gdqDiffXY_mulVec_eval_prod`,
  `NumericalAnalysis.gdqDiffXY_mulVec_mvPoly`, `NumericalAnalysis.gdqBiharmonic_mulVec`.
* `NumericalAnalysis.exists_boundary_iff_schurComplement`,
  `NumericalAnalysis.det_fromBlocks_sub_diagonal_eq_schurComplement`.
* `NumericalAnalysis.gdqWeightMatrix_cgl_three_witness`,
  `NumericalAnalysis.gdqWeightMatrix_pos_diag_sharpness_witness`,
  `NumericalAnalysis.schurCondensation_fin_one_witness`.
-/

@[expose] public section

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Shifted Chebyshev--Gauss--Lobatto Grids on `[a, b]` -/

namespace Polynomial.Chebyshev

/-- The `k`-th shifted Chebyshev--Gauss--Lobatto (CGL) node on `[a, b]` for `N` points, mapped
affinely from `cglNode N k ∈ [-1, 1]` via `(a + b) / 2 + (b - a) / 2 * cglNode N k`. -/
noncomputable def shiftedCglNode (a b : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * cglNode N k

/-- Definitional expansion of `Polynomial.Chebyshev.shiftedCglNode`. -/
theorem shiftedCglNode_def (a b : ℝ) (N : ℕ) :
    shiftedCglNode a b N = fun k ↦ (a + b) / 2 + (b - a) / 2 * cglNode N k :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.shiftedCglNode`. -/
@[simp, grind =]
theorem shiftedCglNode_apply (a b : ℝ) (N : ℕ) (k : Fin N) :
    shiftedCglNode a b N k = (a + b) / 2 + (b - a) / 2 * cglNode N k :=
  rfl

/-- Closed-form cosine representation on `[0, L]` for `2 ≤ N`:
`shiftedCglNode 0 L N k = L / 2 * (1 - Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi))`. -/
theorem shiftedCglNode_zero_left (L : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    shiftedCglNode 0 L N k =
      L / 2 * (1 - Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi)) := by
  rw [shiftedCglNode_apply, cglNode_of_two_le hN]
  ring

/-- For `2 ≤ N`, the initial shifted CGL node (`k = 0`) equals `a`. -/
theorem shiftedCglNode_zero (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    shiftedCglNode a b N ⟨0, by omega⟩ = a := by
  rw [shiftedCglNode_apply, cglNode_zero hN]
  ring

/-- For `2 ≤ N`, the final shifted CGL node (`k = N - 1`) equals `b`. -/
theorem shiftedCglNode_last (a b : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    shiftedCglNode a b N ⟨N - 1, by omega⟩ = b := by
  rw [shiftedCglNode_apply, cglNode_last hN]
  ring

/-- For `a < b` and `2 ≤ N`, `shiftedCglNode a b N` is strictly increasing on `Fin N`. -/
theorem strictMono_shiftedCglNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (shiftedCglNode a b N) := by
  intro i j hij
  have hhalf : 0 < (b - a) / 2 := by linarith
  have hlt := strictMono_cglNode hN hij
  rw [shiftedCglNode_apply, shiftedCglNode_apply]
  linarith [mul_lt_mul_of_pos_left hlt hhalf]

/-- For `a < b` and `2 ≤ N`, the shifted CGL nodes `shiftedCglNode a b N` are pairwise distinct. -/
theorem injective_shiftedCglNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (shiftedCglNode a b N) :=
  (strictMono_shiftedCglNode hab hN).injective

/-- For `a ≤ b`, every shifted CGL node lies in `[a, b]`. -/
theorem shiftedCglNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) (k : Fin N) :
    shiftedCglNode a b N k ∈ Set.Icc a b := by
  rcases cglNode_mem_Icc N k with ⟨hlo, hhi⟩
  have hhalf : 0 ≤ (b - a) / 2 := by linarith
  rw [shiftedCglNode_apply]
  constructor <;> nlinarith

/-- For `a < b` and `2 ≤ N`, every interior shifted CGL node (`0 < k.val < N - 1`) lies in the
open interval `(a, b)`. -/
theorem shiftedCglNode_interior_mem_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N)
    {k : Fin N} (hk0 : 0 < k.val) (hkN : k.val < N - 1) :
    shiftedCglNode a b N k ∈ Set.Ioo a b := by
  have hk_cast : k = ⟨k.val, k.isLt⟩ := rfl
  have h0 : (⟨0, by omega⟩ : Fin N) < k := Fin.mk_lt_mk.mpr hk0
  have hN1 : k < (⟨N - 1, by omega⟩ : Fin N) := Fin.mk_lt_mk.mpr hkN
  exact
    ⟨by
        calc
          a = shiftedCglNode a b N ⟨0, by omega⟩ := (shiftedCglNode_zero a b hN).symm
          _ < shiftedCglNode a b N k := strictMono_shiftedCglNode hab hN h0,
     by
        calc
          shiftedCglNode a b N k < shiftedCglNode a b N ⟨N - 1, by omega⟩ :=
              strictMono_shiftedCglNode hab hN hN1
          _ = b := shiftedCglNode_last a b hN⟩

end Polynomial.Chebyshev

/-! ### Section 2: Shu--Richards / Quan--Chang GDQ Weighting Matrices -/

namespace NumericalAnalysis

section GDQWeights

variable {K : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th nodal product `M^(1)(x_i) = ∏_{k ≠ i} (x_i - x_k)` associated with a finite stencil
`x : ι → K`. -/
def gdqNodalProduct [CommRing K] (x : ι → K) (i : ι) : K :=
  ∏ k ∈ (Finset.univ : Finset ι).erase i, (x i - x k)

/-- Definitional expansion of `NumericalAnalysis.gdqNodalProduct`. -/
theorem gdqNodalProduct_def [CommRing K] (x : ι → K) (i : ι) :
    gdqNodalProduct x i = ∏ k ∈ (Finset.univ : Finset ι).erase i, (x i - x k) :=
  rfl

/-- On an injective stencil `x : ι → K` over a domain `K`, every nodal product `gdqNodalProduct x i`
is nonzero. -/
theorem gdqNodalProduct_ne_zero [CommRing K] [IsDomain K] {x : ι → K} (hx : Function.Injective x)
    (i : ι) :
    gdqNodalProduct x i ≠ 0 := by
  rw [gdqNodalProduct_def, Finset.prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm)

/-- The `m`-th order Generalized Differential Quadrature (GDQ) weighting coefficient matrix on a
finite stencil `x : ι → K`, computed via the Shu--Richards / Quan--Chang recursion. -/
def gdqWeightMatrix [Field K] (x : ι → K) : ℕ → Matrix ι ι K
  | 0 => 1
  | 1 =>
      let off : Matrix ι ι K := Matrix.of fun i j ↦
        if i = j then 0 else gdqNodalProduct x i / ((x i - x j) * gdqNodalProduct x j)
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, off i k else off i j
  | m + 2 =>
      let W1 := gdqWeightMatrix x 1
      let Wm := gdqWeightMatrix x (m + 1)
      let off : Matrix ι ι K := Matrix.of fun i j ↦
        if i = j then 0
        else ((m + 2 : ℕ) : K) * (Wm i i * W1 i j - Wm i j / (x i - x j))
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase i, off i k else off i j

variable [Field K]

/-- The zeroth-order GDQ weighting matrix is the identity matrix. -/
@[simp, grind =]
theorem gdqWeightMatrix_zero (x : ι → K) : gdqWeightMatrix x 0 = 1 := by
  simp [gdqWeightMatrix]

/-- Off-diagonal entry formula for the first-order GDQ weighting matrix (`i ≠ j`). -/
theorem gdqWeightMatrix_one_apply_ne (x : ι → K) {i j : ι} (hij : i ≠ j) :
    gdqWeightMatrix x 1 i j = gdqNodalProduct x i / ((x i - x j) * gdqNodalProduct x j) := by
  simp [gdqWeightMatrix, hij]

/-- Diagonal entry formula for the first-order GDQ weighting matrix:
`c^(1)_{ii} = -∑_{k ≠ i} c^(1)_{ik}`. -/
theorem gdqWeightMatrix_one_apply_self (x : ι → K) (i : ι) :
    gdqWeightMatrix x 1 i i = -∑ k ∈ Finset.univ.erase i, gdqWeightMatrix x 1 i k := by
  simp only [gdqWeightMatrix, Matrix.of_apply, ↓reduceIte, neg_inj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
  simp [hik]

/-- Off-diagonal Shu--Richards recurrence for `m ≥ 1` (`m' = m + 1 ≥ 2`, `i ≠ j`). -/
theorem gdqWeightMatrix_succ_apply_ne (x : ι → K) (m : ℕ) {i j : ι} (hij : i ≠ j) :
    gdqWeightMatrix x (m + 2) i j =
      ((m + 2 : ℕ) : K) *
        (gdqWeightMatrix x (m + 1) i i * gdqWeightMatrix x 1 i j -
          gdqWeightMatrix x (m + 1) i j / (x i - x j)) := by
  simp [gdqWeightMatrix, hij]

/-- Diagonal sum rule for higher-order GDQ weighting matrices (`m ≥ 2`):
`c^(m + 2)_{ii} = -∑_{k ≠ i} c^(m + 2)_{ik}`. -/
theorem gdqWeightMatrix_succ_apply_self (x : ι → K) (m : ℕ) (i : ι) :
    gdqWeightMatrix x (m + 2) i i =
      -∑ k ∈ Finset.univ.erase i, gdqWeightMatrix x (m + 2) i k := by
  simp only [gdqWeightMatrix, Matrix.of_apply, ↓reduceIte, neg_inj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
  simp [hik]

private lemma derivative_iterate_X_sub_C_mul {R : Type*} [CommRing R] (a : R) :
    ∀ (m : ℕ) (p : R[X]),
      Polynomial.derivative^[m + 1] ((Polynomial.X - Polynomial.C a) * p) =
        (Polynomial.X - Polynomial.C a) * Polynomial.derivative^[m + 1] p +
          ((m + 1 : ℕ) : R[X]) * Polynomial.derivative^[m] p
  | 0, p => by
      simp [Polynomial.derivative_mul, add_comm]
  | m + 1, p => by
      rw [Function.iterate_succ_apply', derivative_iterate_X_sub_C_mul a m p,
        Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
        Polynomial.derivative_natCast_mul]
      rw [← Function.iterate_succ_apply' Polynomial.derivative m p,
        ← Function.iterate_succ_apply' Polynomial.derivative (m + 1) p]
      push_cast
      ring

private lemma lagrange_basis_eq_C_inv_mul_nodalQuot {x : ι → K} (j : ι) :
    Lagrange.basis Finset.univ x j =
      Polynomial.C (gdqNodalProduct x j)⁻¹ *
        ∏ k ∈ (Finset.univ : Finset ι).erase j, (Polynomial.X - Polynomial.C (x k)) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
    ← Finset.prod_inv_distrib, gdqNodalProduct_def]

private lemma X_sub_C_mul_lagrange_basis {x : ι → K} (j : ι) :
    (Polynomial.X - Polynomial.C (x j)) * Lagrange.basis Finset.univ x j =
      Polynomial.C (gdqNodalProduct x j)⁻¹ *
        ∏ k : ι, (Polynomial.X - Polynomial.C (x k)) := by
  rw [lagrange_basis_eq_C_inv_mul_nodalQuot j, mul_left_comm,
    Finset.mul_prod_erase (s := Finset.univ) (f := fun k ↦ Polynomial.X - Polynomial.C (x k))
      (Finset.mem_univ j)]

private lemma derivative_iterate_C_mul' {R : Type*} [CommSemiring R] (c : R) (p : R[X]) :
    ∀ m : ℕ, Polynomial.derivative^[m] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[m] p
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', derivative_iterate_C_mul' c p m,
        Polynomial.derivative_C_mul, Function.iterate_succ_apply']

private lemma eval_derivative_iterate_nodalPoly {x : ι → K} (hx : Function.Injective x) (m : ℕ)
    (i : ι) :
    (Polynomial.derivative^[m + 1] (∏ k : ι, (Polynomial.X - Polynomial.C (x k)))).eval (x i) =
      ((m + 1 : ℕ) : K) * gdqNodalProduct x i * fornbergDiffMatrix x m i i := by
  let Q := ∏ k ∈ (Finset.univ : Finset ι).erase i, (Polynomial.X - Polynomial.C (x k))
  have hP : (∏ k : ι, (Polynomial.X - Polynomial.C (x k))) =
      (Polynomial.X - Polynomial.C (x i)) * Q :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ Polynomial.X - Polynomial.C (x k))
      (Finset.mem_univ i)).symm
  rw [hP, derivative_iterate_X_sub_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_natCast]
  have hQ : Q = Polynomial.C (gdqNodalProduct x i) * Lagrange.basis Finset.univ x i := by
    rw [lagrange_basis_eq_C_inv_mul_nodalQuot i, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ (gdqNodalProduct_ne_zero hx i), Polynomial.C_1, one_mul]
  rw [hQ, derivative_iterate_C_mul', Polynomial.eval_mul, Polynomial.eval_C,
    fornbergDiffMatrix_apply, mul_assoc]

private lemma fornbergDiffMatrix_recurrence {x : ι → K} (hx : Function.Injective x) (m : ℕ)
    {i j : ι} :
    (x i - x j) * fornbergDiffMatrix x (m + 1) i j +
        ((m + 1 : ℕ) : K) * fornbergDiffMatrix x m i j =
      ((m + 1 : ℕ) : K) * (gdqNodalProduct x i / gdqNodalProduct x j) *
        fornbergDiffMatrix x m i i := by
  have hL := congrArg (Polynomial.eval (x i) ∘ (Polynomial.derivative^[m + 1]))
    (X_sub_C_mul_lagrange_basis (x := x) j)
  dsimp only [Function.comp_apply] at hL
  rw [derivative_iterate_X_sub_C_mul, derivative_iterate_C_mul',
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_mul,
    Polynomial.eval_C, eval_derivative_iterate_nodalPoly hx m i] at hL
  simp only [fornbergDiffMatrix_apply, div_eq_mul_inv]
  rw [fornbergDiffMatrix_apply] at hL
  linear_combination hL

/-- **Equivalence between recursive GDQ weighting matrices and Fornberg differentiation matrices**:
on every finite injective stencil `x : ι → K` over any field `K` and for every derivative order
`m : ℕ`, `gdqWeightMatrix x m = fornbergDiffMatrix x m`. -/
theorem gdqWeightMatrix_eq_fornbergDiffMatrix {x : ι → K} (hx : Function.Injective x) :
    ∀ m : ℕ, gdqWeightMatrix x m = fornbergDiffMatrix x m
  | 0 => by rw [gdqWeightMatrix_zero, fornbergDiffMatrix_zero hx]
  | 1 => by
      have hoff : ∀ {i j : ι}, i ≠ j →
          gdqWeightMatrix x 1 i j = fornbergDiffMatrix x 1 i j := fun {i j} hij ↦ by
        have hrec := fornbergDiffMatrix_recurrence hx 0 (i := i) (j := j)
        rw [show (0 + 1 : ℕ) = 1 from rfl, fornbergDiffMatrix_zero hx, Matrix.one_apply_ne hij,
          Matrix.one_apply_eq] at hrec
        simp only [Nat.cast_one, mul_zero, add_zero, one_mul, mul_one] at hrec
        have hxij : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
        rw [gdqWeightMatrix_one_apply_ne x hij]
        symm
        rw [eq_div_iff (mul_ne_zero hxij (gdqNodalProduct_ne_zero hx j))]
        have h := congrArg (· * gdqNodalProduct x j) hrec
        rw [div_mul_cancel₀ _ (gdqNodalProduct_ne_zero hx j)] at h
        rw [← h]
        ring
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [gdqWeightMatrix_one_apply_self]
        have hsum := fornbergDiffMatrix_row_sum_pos hx zero_lt_one i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have hsum' : ∑ k ∈ Finset.univ.erase i, gdqWeightMatrix x 1 i k =
            ∑ k ∈ Finset.univ.erase i, fornbergDiffMatrix x 1 i k :=
          Finset.sum_congr rfl fun k hk ↦ hoff (Finset.ne_of_mem_erase hk).symm
        rw [hsum']
        exact (eq_neg_of_add_eq_zero_left hsum).symm
      · exact hoff hij
  | m + 2 => by
      have ih1 := gdqWeightMatrix_eq_fornbergDiffMatrix hx 1
      have ihm := gdqWeightMatrix_eq_fornbergDiffMatrix hx (m + 1)
      have hoff : ∀ {i j : ι}, i ≠ j →
          gdqWeightMatrix x (m + 2) i j = fornbergDiffMatrix x (m + 2) i j := fun {i j} hij ↦ by
        have hrec := fornbergDiffMatrix_recurrence hx (m + 1) (i := i) (j := j)
        have h1 := congrFun (congrFun ih1 i) j
        have hxij : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
        have h1' : gdqNodalProduct x i / gdqNodalProduct x j =
            (x i - x j) * fornbergDiffMatrix x 1 i j := by
          rw [← h1, gdqWeightMatrix_one_apply_ne x hij]
          field_simp [hxij, gdqNodalProduct_ne_zero hx j]
        rw [h1'] at hrec
        rw [gdqWeightMatrix_succ_apply_ne x m hij, ih1, ihm]
        have hdiv : (x i - x j) * fornbergDiffMatrix x (m + 2) i j =
            (x i - x j) * (((m + 2 : ℕ) : K) *
              (fornbergDiffMatrix x (m + 1) i i * fornbergDiffMatrix x 1 i j -
                fornbergDiffMatrix x (m + 1) i j / (x i - x j))) := by
          have hcalc : (x i - x j) * fornbergDiffMatrix x (m + 2) i j =
              ((m + 2 : ℕ) : K) * ((x i - x j) * fornbergDiffMatrix x 1 i j) *
                fornbergDiffMatrix x (m + 1) i i -
              ((m + 2 : ℕ) : K) * fornbergDiffMatrix x (m + 1) i j := by
            have hrec' : (x i - x j) * fornbergDiffMatrix x (m + 2) i j +
                ((m + 2 : ℕ) : K) * fornbergDiffMatrix x (m + 1) i j =
                ((m + 2 : ℕ) : K) * ((x i - x j) * fornbergDiffMatrix x 1 i j) *
                  fornbergDiffMatrix x (m + 1) i i := by
              simpa [show m + 1 + 1 = m + 2 by rfl] using hrec
            exact eq_sub_of_add_eq hrec'
          rw [hcalc]
          field_simp [hxij]
        exact (mul_left_cancel₀ hxij hdiv).symm
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [gdqWeightMatrix_succ_apply_self]
        have hsum := fornbergDiffMatrix_row_sum_pos hx (Nat.succ_pos (m + 1)) i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have hsum' : ∑ k ∈ Finset.univ.erase i, gdqWeightMatrix x (m + 2) i k =
            ∑ k ∈ Finset.univ.erase i, fornbergDiffMatrix x (m + 2) i k :=
          Finset.sum_congr rfl fun k hk ↦ hoff (Finset.ne_of_mem_erase hk).symm
        rw [hsum']
        exact (eq_neg_of_add_eq_zero_left hsum).symm
      · exact hoff hij

/-- Power law for GDQ weighting matrices on an injective stencil:
`gdqWeightMatrix x 1 ^ m = gdqWeightMatrix x m`. -/
theorem gdqWeightMatrix_one_pow {x : ι → K} (hx : Function.Injective x) (m : ℕ) :
    gdqWeightMatrix x 1 ^ m = gdqWeightMatrix x m := by
  rw [gdqWeightMatrix_eq_fornbergDiffMatrix hx, gdqWeightMatrix_eq_fornbergDiffMatrix hx,
    fornbergDiffMatrix_one_pow hx]

/-- Product law for GDQ weighting matrices on an injective stencil:
`gdqWeightMatrix x k * gdqWeightMatrix x l = gdqWeightMatrix x (k + l)`. -/
theorem gdqWeightMatrix_mul {x : ι → K} (hx : Function.Injective x) (k l : ℕ) :
    gdqWeightMatrix x k * gdqWeightMatrix x l = gdqWeightMatrix x (k + l) := by
  simp only [gdqWeightMatrix_eq_fornbergDiffMatrix hx, fornbergDiffMatrix_mul hx]

/-- Commutativity of GDQ weighting matrices of all orders on the same injective stencil. -/
theorem gdqWeightMatrix_commute {x : ι → K} (hx : Function.Injective x) (k l : ℕ) :
    Commute (gdqWeightMatrix x k) (gdqWeightMatrix x l) := by
  simp only [gdqWeightMatrix_eq_fornbergDiffMatrix hx, fornbergDiffMatrix_commute hx]

/-- Polynomial differentiation exactness for `gdqWeightMatrix`: on an injective stencil `x`,
`gdqWeightMatrix x m` differentiates every polynomial of degree `< Fintype.card ι` exactly at
every node `x i`. -/
theorem gdqWeightMatrix_mulVec_eval {x : ι → K} (hx : Function.Injective x) (m : ℕ)
    (p : Polynomial K) (hp : p.degree < Fintype.card ι) (i : ι) :
    (gdqWeightMatrix x m *ᵥ fun j ↦ p.eval (x j)) i =
      (Polynomial.derivative^[m] p).eval (x i) := by
  rw [gdqWeightMatrix_eq_fornbergDiffMatrix hx]
  exact fornbergDiffMatrix_mulVec_eval hx m p hp i

/-- Every row of a positive-order GDQ weighting matrix on an injective stencil sums to `0`. -/
theorem gdqWeightMatrix_row_sum_pos {x : ι → K} (hx : Function.Injective x)
    {m : ℕ} (hm : 0 < m) (i : ι) :
    ∑ j : ι, gdqWeightMatrix x m i j = 0 := by
  rw [gdqWeightMatrix_eq_fornbergDiffMatrix hx]
  exact fornbergDiffMatrix_row_sum_pos hx hm i

/-- Affine scaling law for `gdqWeightMatrix` on shifted CGL grids on `[a, b]` (`a < b`, `2 ≤ N`):
`gdqWeightMatrix (shiftedCglNode a b N) m = ((b - a) / 2)⁻¹ ^ m • gdqWeightMatrix (cglNode N) m`.
-/
theorem gdqWeightMatrix_shiftedCglNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    gdqWeightMatrix (Polynomial.Chebyshev.shiftedCglNode a b N) m =
      (((b - a) / 2)⁻¹ ^ m) • gdqWeightMatrix (Polynomial.Chebyshev.cglNode N) m := by
  have hsc : (b - a) / 2 ≠ 0 := by linarith
  have hcgl : Function.Injective (Polynomial.Chebyshev.cglNode N) :=
    Polynomial.Chebyshev.injective_cglNode hN
  have hsh : Function.Injective (Polynomial.Chebyshev.shiftedCglNode a b N) :=
    Polynomial.Chebyshev.injective_shiftedCglNode hab hN
  have hfun : Polynomial.Chebyshev.shiftedCglNode a b N =
      fun k ↦ ((b - a) / 2) * Polynomial.Chebyshev.cglNode N k + (a + b) / 2 := by
    ext k
    simp [Polynomial.Chebyshev.shiftedCglNode_apply, add_comm]
  rw [gdqWeightMatrix_eq_fornbergDiffMatrix hsh, gdqWeightMatrix_eq_fornbergDiffMatrix hcgl, hfun,
    fornbergDiffMatrix_add_const (fun i j hij ↦ hcgl (mul_left_cancel₀ hsc hij)),
    show (fun k ↦ (b - a) / 2 * Polynomial.Chebyshev.cglNode N k) =
      ((b - a) / 2) • Polynomial.Chebyshev.cglNode N from rfl,
    fornbergDiffMatrix_smul hcgl hsc m]

end GDQWeights

end NumericalAnalysis

/-! ### Section 3: Two-Dimensional Kronecker GDQ Operators and Bivariate Polynomial Exactness -/

namespace NumericalAnalysis

section KroneckerGDQ

variable {K : Type*} [Field K] {ι₁ ι₂ : Type*}

/-- 2D Kronecker GDQ partial differentiation matrix of order `m` in the first (`x`) coordinate on
`ι₁ × ι₂`: `gdqWeightMatrix x m ⊗ₖ 1`. -/
def gdqDiffX [Fintype ι₁] [DecidableEq ι₁] (x : ι₁ → K) (m : ℕ) (ι₂ : Type*) [DecidableEq ι₂] :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) K :=
  gdqWeightMatrix x m ⊗ₖ (1 : Matrix ι₂ ι₂ K)

/-- 2D Kronecker GDQ partial differentiation matrix of order `n` in the second (`y`) coordinate on
`ι₁ × ι₂`: `1 ⊗ₖ gdqWeightMatrix y n`. -/
def gdqDiffY (ι₁ : Type*) [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (y : ι₂ → K) (n : ℕ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) K :=
  (1 : Matrix ι₁ ι₁ K) ⊗ₖ gdqWeightMatrix y n

/-- 2D Kronecker GDQ mixed partial differentiation matrix of order `(m, n)` on `ι₁ × ι₂`:
`gdqWeightMatrix x m ⊗ₖ gdqWeightMatrix y n`. -/
def gdqDiffXY [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) K :=
  gdqWeightMatrix x m ⊗ₖ gdqWeightMatrix y n

/-- 2D scaled Kronecker GDQ biharmonic plate operator
`D_x^(4) + 2 β^2 D_x^(2) D_y^(2) + β^4 D_y^(4)` on `ι₁ × ι₂`. -/
def gdqBiharmonic [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (x : ι₁ → K) (y : ι₂ → K) (β : K) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) K :=
  gdqDiffX x 4 ι₂ + (2 * β ^ 2) • gdqDiffXY x y 2 2 + (β ^ 4) • gdqDiffY ι₁ y 4

/-- Entrywise formula for `NumericalAnalysis.gdqDiffX`. -/
@[simp, grind =]
theorem gdqDiffX_apply [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₂]
    (x : ι₁ → K) (m : ℕ) (p q : ι₁ × ι₂) :
    gdqDiffX x m ι₂ p q = if p.2 = q.2 then gdqWeightMatrix x m p.1 q.1 else 0 := by
  simp [gdqDiffX, Matrix.one_apply]

/-- Entrywise formula for `NumericalAnalysis.gdqDiffY`. -/
@[simp, grind =]
theorem gdqDiffY_apply [Fintype ι₂] [DecidableEq ι₂] [DecidableEq ι₁] (y : ι₂ → K) (n : ℕ)
    (p q : ι₁ × ι₂) :
    gdqDiffY ι₁ y n p q = if p.1 = q.1 then gdqWeightMatrix y n p.2 q.2 else 0 := by
  simp [gdqDiffY, Matrix.one_apply]

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Entrywise formula for `NumericalAnalysis.gdqDiffXY`. -/
@[simp, grind =]
theorem gdqDiffXY_apply (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) (p q : ι₁ × ι₂) :
    gdqDiffXY x y m n p q = gdqWeightMatrix x m p.1 q.1 * gdqWeightMatrix y n p.2 q.2 :=
  rfl

/-- Matrix-vector stencil action of `gdqDiffX`:
`(gdqDiffX x m ι₂ *ᵥ w) (i, j) = ∑ k, gdqWeightMatrix x m i k * w (k, j)`. -/
theorem gdqDiffX_mulVec (x : ι₁ → K) (m : ℕ) (w : ι₁ × ι₂ → K) (i : ι₁) (j : ι₂) :
    (gdqDiffX x m ι₂ *ᵥ w) (i, j) = ∑ k : ι₁, gdqWeightMatrix x m i k * w (k, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gdqDiffX_apply, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [hbj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Matrix-vector stencil action of `gdqDiffY`:
`(gdqDiffY ι₁ y n *ᵥ w) (i, j) = ∑ l, gdqWeightMatrix y n j l * w (i, l)`. -/
theorem gdqDiffY_mulVec (y : ι₂ → K) (n : ℕ) (w : ι₁ × ι₂ → K) (i : ι₁) (j : ι₂) :
    (gdqDiffY ι₁ y n *ᵥ w) (i, j) = ∑ l : ι₂, gdqWeightMatrix y n j l * w (i, l) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gdqDiffY_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp [hai.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Matrix-vector stencil action of `gdqDiffXY`:
`(gdqDiffXY x y m n *ᵥ w) (i, j) =
  ∑ l, gdqWeightMatrix y n j l * ∑ k, gdqWeightMatrix x m i k * w (k, l)`. -/
theorem gdqDiffXY_mulVec (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) (w : ι₁ × ι₂ → K) (i : ι₁)
    (j : ι₂) :
    (gdqDiffXY x y m n *ᵥ w) (i, j) =
      ∑ l : ι₂, gdqWeightMatrix y n j l * ∑ k : ι₁, gdqWeightMatrix x m i k * w (k, l) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gdqDiffXY_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Factoring `gdqDiffXY x y m n` as `gdqDiffX x m ι₂ * gdqDiffY ι₁ y n`. -/
theorem gdqDiffX_mul_gdqDiffY (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) :
    gdqDiffX x m ι₂ * gdqDiffY ι₁ y n = gdqDiffXY x y m n := by
  rw [gdqDiffX, gdqDiffY, gdqDiffXY, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Factoring `gdqDiffXY x y m n` in reverse order as `gdqDiffY ι₁ y n * gdqDiffX x m ι₂`. -/
theorem gdqDiffY_mul_gdqDiffX (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) :
    gdqDiffY ι₁ y n * gdqDiffX x m ι₂ = gdqDiffXY x y m n := by
  rw [gdqDiffX, gdqDiffY, gdqDiffXY, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of 2D Kronecker partial differentiation operators in `x` and `y`. -/
theorem gdqDiffX_commute_gdqDiffY (x : ι₁ → K) (y : ι₂ → K) (m n : ℕ) :
    Commute (gdqDiffX x m ι₂) (gdqDiffY ι₁ y n) := by
  rw [Commute, SemiconjBy, gdqDiffX_mul_gdqDiffY, gdqDiffY_mul_gdqDiffX]

/-- Separable bivariate polynomial exactness: for injective stencils `x : ι₁ → K` and `y : ι₂ → K`
and polynomials `p, q : Polynomial K` with `p.degree < Fintype.card ι₁` and
`q.degree < Fintype.card ι₂`, `gdqDiffXY x y m n` differentiates
`(i, j) ↦ p.eval (x i) * q.eval (y j)` exactly at every grid point `(x i, y j)`. -/
theorem gdqDiffXY_mulVec_eval_prod {x : ι₁ → K} {y : ι₂ → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (m n : ℕ)
    (p q : Polynomial K) (hp : p.degree < Fintype.card ι₁) (hq : q.degree < Fintype.card ι₂)
    (i : ι₁) (j : ι₂) :
    (gdqDiffXY x y m n *ᵥ fun r : ι₁ × ι₂ ↦ p.eval (x r.1) * q.eval (y r.2)) (i, j) =
      (Polynomial.derivative^[m] p).eval (x i) * (Polynomial.derivative^[n] q).eval (y j) := by
  rw [gdqDiffXY_mulVec]
  have hx' : ∀ l : ι₂, ∑ k : ι₁, gdqWeightMatrix x m i k * (p.eval (x k) * q.eval (y l)) =
      (Polynomial.derivative^[m] p).eval (x i) * q.eval (y l) := fun l ↦ by
    have hp' := gdqWeightMatrix_mulVec_eval hx m p hp i
    simp only [Matrix.mulVec, dotProduct] at hp'
    calc
      ∑ k : ι₁, gdqWeightMatrix x m i k * (p.eval (x k) * q.eval (y l))
          = (∑ k : ι₁, gdqWeightMatrix x m i k * p.eval (x k)) * q.eval (y l) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (Polynomial.derivative^[m] p).eval (x i) * q.eval (y l) := by rw [hp']
  simp_rw [hx']
  have hq' := gdqWeightMatrix_mulVec_eval hy n q hq j
  simp only [Matrix.mulVec, dotProduct] at hq'
  calc
    ∑ l : ι₂, gdqWeightMatrix y n j l * ((Polynomial.derivative^[m] p).eval (x i) * q.eval (y l))
        = (Polynomial.derivative^[m] p).eval (x i) *
            ∑ l : ι₂, gdqWeightMatrix y n j l * q.eval (y l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (Polynomial.derivative^[m] p).eval (x i) * (Polynomial.derivative^[n] q).eval (y j) := by
          rw [hq']

private lemma pderiv_iterate_add {R : Type*} [CommSemiring R] (v : Fin 2) :
    ∀ (k : ℕ) (F G : MvPolynomial (Fin 2) R),
      (MvPolynomial.pderiv v)^[k] (F + G) =
        (MvPolynomial.pderiv v)^[k] F + (MvPolynomial.pderiv v)^[k] G
  | 0, F, G => rfl
  | k + 1, F, G => by
      rw [Function.iterate_succ_apply', pderiv_iterate_add v k F G, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma pderiv_iterate_C_mul {R : Type*} [CommSemiring R] (v : Fin 2) (c : R) :
    ∀ (k : ℕ) (F : MvPolynomial (Fin 2) R),
      (MvPolynomial.pderiv v)^[k] (MvPolynomial.C c * F) =
        MvPolynomial.C c * (MvPolynomial.pderiv v)^[k] F
  | 0, F => rfl
  | k + 1, F => by
      rw [Function.iterate_succ_apply', pderiv_iterate_C_mul v c k F, MvPolynomial.pderiv_C_mul,
        Function.iterate_succ_apply']

private lemma pderiv_iterate_mul_X_pow_ne {R : Type*} [CommSemiring R] {u v : Fin 2} (huv : u ≠ v)
    (b : ℕ) :
    ∀ (k : ℕ) (F : MvPolynomial (Fin 2) R),
      (MvPolynomial.pderiv u)^[k] (F * (MvPolynomial.X v) ^ b) =
        ((MvPolynomial.pderiv u)^[k] F) * (MvPolynomial.X v) ^ b
  | 0, F => rfl
  | k + 1, F => by
      have hkill : MvPolynomial.pderiv u ((MvPolynomial.X v : MvPolynomial (Fin 2) R) ^ b) = 0 := by
        induction b with
        | zero => simp
        | succ b ih =>
            rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_of_ne huv.symm]
            simp
      rw [Function.iterate_succ_apply', pderiv_iterate_mul_X_pow_ne huv b k F,
        MvPolynomial.pderiv_mul, hkill, mul_zero, add_zero, Function.iterate_succ_apply']

private lemma pderiv_iterate_X_pow_eval {u : Fin 2} (v : Fin 2 → K) :
    ∀ (k a : ℕ),
      MvPolynomial.eval v
          ((MvPolynomial.pderiv u)^[k] ((MvPolynomial.X u : MvPolynomial (Fin 2) K) ^ a)) =
        (Polynomial.derivative^[k] (Polynomial.X ^ a : Polynomial K)).eval (v u)
  | 0, a => by simp
  | k + 1, a => by
      cases a with
      | zero =>
          simp [Function.iterate_succ_apply]
      | succ a =>
          have hmv :
              MvPolynomial.pderiv u ((MvPolynomial.X u : MvPolynomial (Fin 2) K) ^ (a + 1)) =
                MvPolynomial.C ((a + 1 : ℕ) : K) * (MvPolynomial.X u) ^ a := by
            rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
            simp [nsmul_eq_mul]
          have hpoly : Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (a + 1)) =
              Polynomial.C ((a + 1 : ℕ) : K) * Polynomial.X ^ a := by
            rw [Polynomial.derivative_X_pow]
            simp
          rw [Function.iterate_succ_apply, hmv, pderiv_iterate_C_mul, MvPolynomial.eval_mul,
            MvPolynomial.eval_C, pderiv_iterate_X_pow_eval v k a,
            Function.iterate_succ_apply, hpoly, derivative_iterate_C_mul',
            Polynomial.eval_mul, Polynomial.eval_C]

private lemma pderiv_iterate_eq_zero_of_pderiv_eq_zero {R : Type*} [CommSemiring R] (u v : Fin 2)
    (q : MvPolynomial (Fin 2) R) (hq : MvPolynomial.pderiv u q = 0) :
    ∀ k : ℕ, MvPolynomial.pderiv u ((MvPolynomial.pderiv v)^[k] q) = 0
  | 0 => hq
  | k + 1 => by
      rw [Function.iterate_succ_apply', MvPolynomial.pderiv_comm,
        pderiv_iterate_eq_zero_of_pderiv_eq_zero u v q hq k, map_zero]

private lemma pderiv_iterate_mul_of_pderiv_eq_zero {R : Type*} [CommSemiring R] (u : Fin 2)
    (p : MvPolynomial (Fin 2) R) (hp : MvPolynomial.pderiv u p = 0) :
    ∀ (k : ℕ) (q : MvPolynomial (Fin 2) R),
      (MvPolynomial.pderiv u)^[k] (q * p) = (MvPolynomial.pderiv u)^[k] q * p
  | 0, q => rfl
  | k + 1, q => by
      rw [Function.iterate_succ_apply', pderiv_iterate_mul_of_pderiv_eq_zero u p hp k q,
        MvPolynomial.pderiv_mul, hp, mul_zero, add_zero, Function.iterate_succ_apply']

/-- **Bivariate polynomial exactness of 2D Kronecker GDQ operators**: for injective stencils
`x : ι₁ → K` and `y : ι₂ → K`, and any bivariate polynomial `F : MvPolynomial (Fin 2) K` with
`F.degreeOf 0 < Fintype.card ι₁` and `F.degreeOf 1 < Fintype.card ι₂`, `gdqDiffXY x y m n`
reproduces the `(m, n)`-th mixed formal partial derivative of `F` at every grid point
`(x i, y j)`. -/
theorem gdqDiffXY_mulVec_mvPoly {x : ι₁ → K} {y : ι₂ → K}
    (hx : Function.Injective x) (hy : Function.Injective y) (m n : ℕ)
    (F : MvPolynomial (Fin 2) K)
    (hdeg0 : F.degreeOf 0 < Fintype.card ι₁) (hdeg1 : F.degreeOf 1 < Fintype.card ι₂)
    (i : ι₁) (j : ι₂) :
    (gdqDiffXY x y m n *ᵥ fun r : ι₁ × ι₂ ↦ MvPolynomial.eval ![x r.1, y r.2] F) (i, j) =
      MvPolynomial.eval ![x i, y j]
        ((MvPolynomial.pderiv 0)^[m] ((MvPolynomial.pderiv 1)^[n] F)) := by
  have hsumF : F = ∑ d ∈ F.support, MvPolynomial.C (F.coeff d) *
      ((MvPolynomial.X 0) ^ d 0 * (MvPolynomial.X 1) ^ d 1) := by
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hsupp : d.support ⊆ ({0, 1} : Finset (Fin 2)) := Finset.subset_univ _
    have hprod : (∏ x_1 ∈ d.support, (MvPolynomial.X x_1 : MvPolynomial (Fin 2) K) ^ d x_1) =
        (MvPolynomial.X 0) ^ d 0 * (MvPolynomial.X 1) ^ d 1 := by
      have hsub := Finset.prod_subset hsupp (f := fun a : Fin 2 ↦
        (MvPolynomial.X a : MvPolynomial (Fin 2) K) ^ d a)
        (fun a _ ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, pow_zero])
      rw [hsub, Finset.prod_pair (by decide)]
    rw [hprod]
  conv_lhs => rw [hsumF]
  conv_rhs => rw [hsumF]
  have hvec : (fun r : ι₁ × ι₂ ↦ MvPolynomial.eval ![x r.1, y r.2]
      (∑ d ∈ F.support, MvPolynomial.C (F.coeff d) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0 * (MvPolynomial.X 1) ^ d 1))) =
      ∑ d ∈ F.support, F.coeff d •
        fun r : ι₁ × ι₂ ↦ (x r.1) ^ d 0 * (y r.2) ^ d 1 := by
    ext r
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvec, Matrix.mulVec_sum, Finset.sum_apply]
  have hrhs_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K),
      (MvPolynomial.pderiv 0)^[m] ((MvPolynomial.pderiv 1)^[n] (∑ d ∈ s, g d)) =
        ∑ d ∈ s, (MvPolynomial.pderiv 0)^[m] ((MvPolynomial.pderiv 1)^[n] (g d)) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
        have hz : ∀ (v : Fin 2) (k : ℕ),
            (MvPolynomial.pderiv v)^[k] (0 : MvPolynomial (Fin 2) K) = 0 := by
          intro v k
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
        simp [hz]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, pderiv_iterate_add, pderiv_iterate_add, ih]
  rw [hrhs_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 < Fintype.card ι₁ :=
    lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support 0 hd) hdeg0
  have hd1 : d 1 < Fintype.card ι₂ :=
    lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support 1 hd) hdeg1
  have hterm := gdqDiffXY_mulVec_eval_prod hx hy m n
    (Polynomial.X ^ d 0) (Polynomial.X ^ d 1)
    (by simpa [Polynomial.degree_X_pow] using WithBot.coe_lt_coe.mpr hd0)
    (by simpa [Polynomial.degree_X_pow] using WithBot.coe_lt_coe.mpr hd1) i j
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hterm
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hterm]
  rw [pderiv_iterate_C_mul, pderiv_iterate_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  congr 1
  have hswap : (MvPolynomial.pderiv 1)^[n]
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0 * (MvPolynomial.X 1) ^ d 1) =
      (MvPolynomial.X 0) ^ d 0 * (MvPolynomial.pderiv 1)^[n] ((MvPolynomial.X 1) ^ d 1) := by
    have hmul : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0 * (MvPolynomial.X 1) ^ d 1 =
        (MvPolynomial.X 1) ^ d 1 * (MvPolynomial.X 0) ^ d 0 := mul_comm _ _
    rw [hmul, pderiv_iterate_mul_X_pow_ne (by decide : (1 : Fin 2) ≠ 0) (d 0), mul_comm]
  rw [hswap]
  have hkill0 : MvPolynomial.pderiv 0 ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ d 1) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero]
  have hkilln : MvPolynomial.pderiv 0
      ((MvPolynomial.pderiv 1)^[n] ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ d 1)) = 0 :=
    pderiv_iterate_eq_zero_of_pderiv_eq_zero 0 1 _ hkill0 n
  rw [pderiv_iterate_mul_of_pderiv_eq_zero 0 _ hkilln m ((MvPolynomial.X 0) ^ d 0),
    MvPolynomial.eval_mul]
  have hp0 : MvPolynomial.eval ![x i, y j]
      ((MvPolynomial.pderiv 0)^[m] ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ d 0)) =
      (Polynomial.derivative^[m] (Polynomial.X ^ d 0 : Polynomial K)).eval (x i) := by
    simpa using pderiv_iterate_X_pow_eval (u := (0 : Fin 2)) ![x i, y j] m (d 0)
  have hp1 : MvPolynomial.eval ![x i, y j]
      ((MvPolynomial.pderiv 1)^[n] ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ d 1)) =
      (Polynomial.derivative^[n] (Polynomial.X ^ d 1 : Polynomial K)).eval (y j) := by
    simpa using pderiv_iterate_X_pow_eval (u := (1 : Fin 2)) ![x i, y j] n (d 1)
  rw [hp0, hp1]

/-- Expanded stencil formula for `gdqBiharmonic x y β *ᵥ w`, matching the discretized Kirchhoff
biharmonic plate operator. -/
theorem gdqBiharmonic_mulVec (x : ι₁ → K) (y : ι₂ → K) (β : K) (w : ι₁ × ι₂ → K)
    (i : ι₁) (j : ι₂) :
    (gdqBiharmonic x y β *ᵥ w) (i, j) =
      (∑ k : ι₁, gdqWeightMatrix x 4 i k * w (k, j)) +
        2 * β ^ 2 *
          (∑ l : ι₂, gdqWeightMatrix y 2 j l * ∑ k : ι₁, gdqWeightMatrix x 2 i k * w (k, l)) +
        β ^ 4 * (∑ l : ι₂, gdqWeightMatrix y 4 j l * w (i, l)) := by
  simp only [gdqBiharmonic, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, gdqDiffX_mulVec, gdqDiffXY_mulVec, gdqDiffY_mulVec]

end KroneckerGDQ

end NumericalAnalysis

/-! ### Section 4: Schur-Complement Static Condensation for Collocation Eigenvalue Systems -/

namespace NumericalAnalysis

section SchurCondensation

variable {R : Type*} {ι_I ι_B : Type*} [Fintype ι_I] [Fintype ι_B] [DecidableEq ι_B]

/-- **Schur-complement static condensation equivalence**: when the boundary/continuity block
`A_BB` is invertible (`IsUnit A_BB`), a condensed interior mode `W_I` admits a boundary completion
`W_B` solving the coupled eigenvalue system
`A_II *ᵥ W_I + A_IB *ᵥ W_B = lam • W_I` and `A_BI *ᵥ W_I + A_BB *ᵥ W_B = 0`
if and only if `W_I` is an eigenvector of the Schur complement
`Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹` with eigenvalue `lam`.
Moreover, the boundary completion is uniquely `-(A_BB⁻¹ *ᵥ (A_BI *ᵥ W_I))`. -/
theorem exists_boundary_iff_schurComplement [CommRing R]
    (A_II : Matrix ι_I ι_I R) (A_IB : Matrix ι_I ι_B R)
    (A_BI : Matrix ι_B ι_I R) (A_BB : Matrix ι_B ι_B R) (hBB : IsUnit A_BB)
    (W_I : ι_I → R) (lam : R) :
    (∃ W_B : ι_B → R, A_II *ᵥ W_I + A_IB *ᵥ W_B = lam • W_I ∧
        A_BI *ᵥ W_I + A_BB *ᵥ W_B = 0) ↔
      Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ *ᵥ W_I = lam • W_I := by
  have hdet : IsUnit A_BB.det := (Matrix.isUnit_iff_isUnit_det A_BB).mp hBB
  have hmul_inv : A_BB * A_BB⁻¹ = 1 := Matrix.mul_nonsing_inv A_BB hdet
  have hinv_mul : A_BB⁻¹ * A_BB = 1 := Matrix.nonsing_inv_mul A_BB hdet
  have hschur : Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ *ᵥ W_I =
      A_II *ᵥ W_I - A_IB *ᵥ (A_BB⁻¹ *ᵥ (A_BI *ᵥ W_I)) := by
    rw [Matrix.genSchurComplement₂₂_def, Matrix.sub_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec (M := A_IB), ← Matrix.mulVec_mulVec (M := A_BB⁻¹)]
  rw [hschur]
  constructor
  · rintro ⟨W_B, hI, hB⟩
    have h1 := congrArg (A_BB⁻¹ *ᵥ ·) hB
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have hsolve : W_B = -(A_BB⁻¹ *ᵥ (A_BI *ᵥ W_I)) := by
      rw [← Matrix.mulVec_mulVec (M := A_BB⁻¹)] at h1
      exact eq_neg_of_add_eq_zero_right h1
    rw [hsolve, Matrix.mulVec_neg, ← sub_eq_add_neg] at hI
    exact hI
  · intro hS
    refine ⟨-(A_BB⁻¹ *ᵥ (A_BI *ᵥ W_I)), ?_, ?_⟩
    · rw [Matrix.mulVec_neg, ← sub_eq_add_neg]
      exact hS
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, add_neg_cancel]

/-- Determinant factorization for a shifted `2 × 2` block eigenvalue operator around an
invertible boundary block `A_BB`:
`det (fromBlocks (A_II - lam • 1) A_IB A_BI A_BB) =
  det A_BB * det (genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ - lam • 1)`. -/
theorem det_fromBlocks_sub_diagonal_eq_schurComplement [CommRing R] [DecidableEq ι_I]
    (A_II : Matrix ι_I ι_I R) (A_IB : Matrix ι_I ι_B R)
    (A_BI : Matrix ι_B ι_I R) (A_BB : Matrix ι_B ι_B R) (hBB : IsUnit A_BB) (lam : R) :
    (Matrix.fromBlocks (A_II - lam • 1) A_IB A_BI A_BB).det =
      A_BB.det * (Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ - lam • 1).det := by
  have hdet : IsUnit A_BB.det := (Matrix.isUnit_iff_isUnit_det A_BB).mp hBB
  have hmul : A_IB * A_BB⁻¹ * A_BB = A_IB := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A_BB hdet, Matrix.mul_one]
  have h := Matrix.det_fromBlocks_of_mul_eq_left₂₂ (A_II - lam • 1) A_BI (D := A_BB) hmul
  rw [h, Matrix.genSchurComplement₂₂_def, sub_right_comm]

end SchurCondensation

end NumericalAnalysis

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

namespace NumericalAnalysis

private lemma injective_shifted_cgl3_01 :
    Function.Injective (Polynomial.Chebyshev.shiftedCglNode (0 : ℝ) 1 3) :=
  Polynomial.Chebyshev.injective_shiftedCglNode (by norm_num) (N := 3) (by omega)

/-- Concrete 3-node CGL witness on `[0, 1]` (`x = ![0, 1 / 2, 1]`): verifies explicit first- and
second-order GDQ weighting matrices via `gdqWeightMatrix_eq_fornbergDiffMatrix`, exact quadratic
differentiation, and zero row sums. -/
theorem gdqWeightMatrix_cgl_three_witness :
    let x : Fin 3 → ℝ := Polynomial.Chebyshev.shiftedCglNode 0 1 3
    x = ![0, 1 / 2, 1] ∧
      gdqWeightMatrix x 1 0 0 = -3 ∧
      gdqWeightMatrix x 1 0 1 = 4 ∧
      gdqWeightMatrix x 1 0 2 = -1 ∧
      gdqWeightMatrix x 2 0 0 = 4 ∧
      gdqWeightMatrix x 2 0 1 = -8 ∧
      gdqWeightMatrix x 2 0 2 = 4 ∧
      ∑ j : Fin 3, gdqWeightMatrix x 1 0 j = 0 ∧
      ∑ j : Fin 3, gdqWeightMatrix x 2 0 j = 0 ∧
      (gdqWeightMatrix x 2 *ᵥ fun j ↦ x j ^ 2) 0 = 2 := by
  intro x
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have hx : x = ![0, 1 / 2, 1] := by
    ext k
    fin_cases k
    · change Polynomial.Chebyshev.shiftedCglNode 0 1 3 0 = 0
      rw [Polynomial.Chebyshev.shiftedCglNode_apply, hcgl]
      norm_num
    · change Polynomial.Chebyshev.shiftedCglNode 0 1 3 1 = 1 / 2
      rw [Polynomial.Chebyshev.shiftedCglNode_apply, hcgl]
      norm_num
    · change Polynomial.Chebyshev.shiftedCglNode 0 1 3 2 = 1
      rw [Polynomial.Chebyshev.shiftedCglNode_apply, hcgl]
      norm_num
  have h101 : gdqWeightMatrix x 1 0 1 = 4 := by
    rw [gdqWeightMatrix_one_apply_ne x (by decide), gdqNodalProduct_def, gdqNodalProduct_def]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [he0, he1, Finset.prod_pair (by decide), Finset.prod_pair (by decide), hx]
    norm_num
  have h102 : gdqWeightMatrix x 1 0 2 = -1 := by
    rw [gdqWeightMatrix_one_apply_ne x (by decide), gdqNodalProduct_def, gdqNodalProduct_def]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he0, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide), hx]
    norm_num
  have h100 : gdqWeightMatrix x 1 0 0 = -3 := by
    rw [gdqWeightMatrix_one_apply_self]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide), h101, h102]
    norm_num
  have h201 : gdqWeightMatrix x 2 0 1 = -8 := by
    rw [gdqWeightMatrix_succ_apply_ne x 0 (by decide), h100, h101, hx]
    norm_num
  have h202 : gdqWeightMatrix x 2 0 2 = 4 := by
    rw [gdqWeightMatrix_succ_apply_ne x 0 (by decide), h100, h102, hx]
    norm_num
  have h200 : gdqWeightMatrix x 2 0 0 = 4 := by
    rw [gdqWeightMatrix_succ_apply_self]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [he0, Finset.sum_pair (by decide), h201, h202]
    norm_num
  have hrow1 : ∑ j : Fin 3, gdqWeightMatrix x 1 0 j = 0 :=
    gdqWeightMatrix_row_sum_pos injective_shifted_cgl3_01 zero_lt_one 0
  have hrow2 : ∑ j : Fin 3, gdqWeightMatrix x 2 0 j = 0 :=
    gdqWeightMatrix_row_sum_pos injective_shifted_cgl3_01 (by omega) 0
  have hquad : (gdqWeightMatrix x 2 *ᵥ fun j ↦ x j ^ 2) 0 = 2 := by
    have hdeg : (Polynomial.X ^ 2 : Polynomial ℝ).degree < Fintype.card (Fin 3) := by
      rw [Polynomial.degree_X_pow, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (by decide)
    have heval := gdqWeightMatrix_mulVec_eval injective_shifted_cgl3_01 2 (Polynomial.X ^ 2) hdeg 0
    have hderiv : Polynomial.derivative^[2] (Polynomial.X ^ 2 : Polynomial ℝ) = Polynomial.C 2 := by
      simp [Function.iterate_succ_apply', one_add_one_eq_two]
    rw [hderiv, Polynomial.eval_C] at heval
    have hvec : (fun j ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval (x j)) = fun j ↦ x j ^ 2 := by
      ext j
      simp
    change (gdqWeightMatrix x 2 *ᵥ fun j ↦ x j ^ 2) 0 = 2
    rw [← hvec]
    exact heval
  exact ⟨hx, h100, h101, h102, h200, h201, h202, hrow1, hrow2, hquad⟩

/-- Sharpness witness for the negative diagonal sum rule: replacing `-∑_{k ≠ i} c^(m)_{ik}` with
`+∑_{k ≠ i} c^(m)_{ik}` on the 3-node CGL grid `[0, 1 / 2, 1]` yields nonzero row sums (`6 ≠ 0`
for `m = 1` and `-8 ≠ 0` for `m = 2`), breaking constant-function annihilation. -/
theorem gdqWeightMatrix_pos_diag_sharpness_witness :
    let x : Fin 3 → ℝ := Polynomial.Chebyshev.shiftedCglNode 0 1 3
    (∑ k ∈ Finset.univ.erase (0 : Fin 3), gdqWeightMatrix x 1 0 k) +
        (∑ k ∈ Finset.univ.erase (0 : Fin 3), gdqWeightMatrix x 1 0 k) = 6 ∧
      (∑ k ∈ Finset.univ.erase (0 : Fin 3), gdqWeightMatrix x 2 0 k) +
        (∑ k ∈ Finset.univ.erase (0 : Fin 3), gdqWeightMatrix x 2 0 k) = -8 := by
  intro x
  have hw := gdqWeightMatrix_cgl_three_witness
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [he0, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  rcases hw with ⟨-, -, h101, h102, -, h201, h202, -, -, -⟩
  dsimp only [x] at h101 h102 h201 h202 ⊢
  constructor <;> linarith

/-- Active `1 × 1` block Schur-complement condensation witness: for `A_II = 5`, `A_IB = 2`,
`A_BI = 3`, `A_BB = 2`, the boundary block is invertible, the condensed operator equals `2`,
`lam = 2` is an eigenvalue for `W_I = ![1]` with unique boundary completion `W_B = ![-3 / 2]`,
and `det (fromBlocks (5 - 2) 2 3 2) = 0`. -/
theorem schurCondensation_fin_one_witness :
    let A_II : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
    let A_IB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let A_BI : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
    let A_BB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let W_I : Fin 1 → ℝ := ![1]
    let W_B : Fin 1 → ℝ := ![-3 / 2]
    IsUnit A_BB ∧
      Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ = Matrix.of ![![2]] ∧
      (A_II *ᵥ W_I + A_IB *ᵥ W_B = (2 : ℝ) • W_I ∧ A_BI *ᵥ W_I + A_BB *ᵥ W_B = 0) ∧
      (Matrix.fromBlocks (A_II - (2 : ℝ) • 1) A_IB A_BI A_BB).det = 0 := by
  intro A_II A_IB A_BI A_BB W_I W_B
  have hBB : IsUnit A_BB := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact Ne.isUnit (by norm_num [A_BB])
  have hinv : A_BB⁻¹ = Matrix.of ![![1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [A_BB, Matrix.mul_apply]
  have hschur : Matrix.genSchurComplement₂₂ A_II A_IB A_BI A_BB⁻¹ = Matrix.of ![![2]] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.genSchurComplement₂₂_apply, hinv, A_II, A_IB, A_BI, Matrix.mul_apply]
    norm_num
  have heig : A_II *ᵥ W_I + A_IB *ᵥ W_B = (2 : ℝ) • W_I ∧ A_BI *ᵥ W_I + A_BB *ᵥ W_B = 0 := by
    constructor
    · ext i
      fin_cases i
      simp [A_II, A_IB, W_I, W_B]
      norm_num
    · ext i
      fin_cases i
      simp [A_BI, A_BB, W_I, W_B]
  have hdet : (Matrix.fromBlocks (A_II - (2 : ℝ) • 1) A_IB A_BI A_BB).det = 0 := by
    rw [det_fromBlocks_sub_diagonal_eq_schurComplement A_II A_IB A_BI A_BB hBB 2, hschur,
      Matrix.det_fin_one]
    simp [Matrix.sub_apply]
  exact ⟨hBB, hschur, heig, hdet⟩

end NumericalAnalysis
