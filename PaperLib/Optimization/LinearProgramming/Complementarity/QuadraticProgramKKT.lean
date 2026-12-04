module

public import PaperLib.Optimization.Complementarity.ComplementaryBasis
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import PaperLib.Optimization.Complementarity.BasisExistence
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

/-!
# KKT-to-LCP Equivalence for Nonnegativity-Constrained Convex Quadratic Programs

For finite index types `ι` and `κ`, this module develops the Karush--Kuhn--Tucker (KKT)
equivalence between nonnegativity-constrained convex quadratic (and linear, via `Q = 0`) programs
and linear complementarity problems (LCPs) over saddle-point block matrices, under standard Lean
axioms:

1. **KKT--LCP saddle-point systems**: the upper-bounded block matrix
   `PaperLib.Complementarity.kktLCPMatrixLe Q A = Matrix.fromBlocks Q Aᵀ (-A) 0` and vector
   `PaperLib.Complementarity.kktLCPVecLe c b = Sum.elim c b` for `A *ᵥ x ≤ b` and `0 ≤ x`,
   together with the lower-bounded counterparts `PaperLib.Complementarity.kktLCPMatrixGe` and
   `PaperLib.Complementarity.kktLCPVecGe` for `b ≤ A *ᵥ x` and `0 ≤ x`, block-entry evaluation
   lemmas, sign-conversion bridges, `mulVec` residual identities, and monotonicity/sufficiency for
   `Q.PosSemidef`.
2. **Exact KKT equivalence, global optimality, and basic solutions (`A *ᵥ x ≤ b`, `0 ≤ x`)**:
   exact characterization `PaperLib.Complementarity.isLCPSolution_kktLCP_le_iff` of
   `LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)` solutions `Sum.elim x y` as primal-dual KKT pairs
   for `min (1/2) x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x` subject to `A *ᵥ x ≤ b` and `0 ≤ x`; global primal
   optimality sufficiency when `Q.PosSemidef`, necessity when `Q.IsSymm`, combined equivalence
   under `Q.PosSemidef`, and existence of a nonsingular complementary basic KKT solution via
   Frank--Wolfe quadratic attainment and sufficient-matrix basis extension whenever `Q.PosSemidef`
   and the objective is feasible and bounded below.
3. **Lower-bounded inequality form (`b ≤ A *ᵥ x`, `0 ≤ x`)**: exact KKT equivalence, global
   optimality sufficiency and necessity, and nonsingular complementary basic solution existence
   for `LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)` by reduction to the `≤` system with `(-A, -b)`.

## Main definitions

- `PaperLib.Complementarity.kktLCPMatrixLe`, `PaperLib.Complementarity.kktLCPVecLe`:
  saddle-point KKT block matrix and vector for `A *ᵥ x ≤ b`, `0 ≤ x`.
- `PaperLib.Complementarity.kktLCPMatrixGe`, `PaperLib.Complementarity.kktLCPVecGe`:
  saddle-point KKT block matrix and vector for `b ≤ A *ᵥ x`, `0 ≤ x`.

## Main results

- `PaperLib.Complementarity.kktLCPMatrixLe_mulVec`,
  `PaperLib.Complementarity.kktLCPMatrixLe_mulVec_add_kktLCPVecLe`,
  `PaperLib.Complementarity.kktLCPMatrixGe_mulVec`,
  `PaperLib.Complementarity.kktLCPMatrixGe_mulVec_add_kktLCPVecGe`,
  `PaperLib.Complementarity.kktLCPMatrixGe_eq_kktLCPMatrixLe_neg`,
  `PaperLib.Complementarity.kktLCPVecGe_eq_kktLCPVecLe_neg`,
  `PaperLib.Complementarity.kktLCPMatrixLe_transpose`,
  `PaperLib.Complementarity.kktLCPMatrixGe_transpose`,
  `PaperLib.Complementarity.isMonotoneMatrix_kktLCPMatrixLe`,
  `PaperLib.Complementarity.isSufficient_kktLCPMatrixLe`,
  `PaperLib.Complementarity.isMonotoneMatrix_kktLCPMatrixGe`,
  `PaperLib.Complementarity.isSufficient_kktLCPMatrixGe`.
- `PaperLib.Complementarity.isLCPSolution_kktLCP_le_iff`,
  `PaperLib.Complementarity.isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le`,
  `PaperLib.Complementarity.isMinOn_qpObj_nonneg_le_of_isLCPSolution_kktLCP_le`,
  `PaperLib.Complementarity.exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt`,
  `PaperLib.Complementarity.exists_isLCPSolution_kktLCP_le_of_isMinOn_qpObj`,
  `PaperLib.Complementarity.isQPPrimalOpt_nonneg_iff_exists_isLCPSolution_kktLCP_le`,
  `PaperLib.Complementarity.exists_nonsingular_basic_kktLCP_le_of_bddBelow`.
- `PaperLib.Complementarity.isLCPSolution_kktLCP_ge_iff`,
  `PaperLib.Complementarity.isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_ge`,
  `PaperLib.Complementarity.isMinOn_qpObj_nonneg_ge_of_isLCPSolution_kktLCP_ge`,
  `PaperLib.Complementarity.exists_isLCPSolution_kktLCP_ge_of_isQPPrimalOpt`,
  `PaperLib.Complementarity.exists_isLCPSolution_kktLCP_ge_of_isMinOn_qpObj`,
  `PaperLib.Complementarity.isQPPrimalOpt_nonneg_iff_exists_isLCPSolution_kktLCP_ge`,
  `PaperLib.Complementarity.exists_nonsingular_basic_kktLCP_ge_of_bddBelow`.

## References

- R. W. Cottle, J.-S. Pang, and R. E. Stone, *The Linear Complementarity Problem*,
  Academic Press, Boston, 1992 (reprinted in Classics in Applied Mathematics 60, SIAM, 2009),
  Ch. 1 & Ch. 3.
- R. W. Cottle, J.-S. Pang, and V. Venkateswaran, *Sufficient matrices and the linear
  complementarity problem*, Linear Algebra Appl. **114/115** (1989), 231--249.
- [S. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004),
  Cambridge University Press, Ch. 4 & Ch. 5, ISBN 978-0-521-83378-3.
- M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Quart.
  **3** (1956), 95--110.
-/

public section

open Matrix Complementarity Optimization
open scoped BigOperators

namespace PaperLib.Complementarity

/-! ### KKT LCP Block Matrices, Vectors, and Algebraic API -/

section KKTSystem

section EntryAPI

variable {ι κ α : Type*}

/-- The KKT LCP block matrix `Matrix.fromBlocks Q Aᵀ (-A) 0` for inequality constraints
`A *ᵥ x ≤ b` and `0 ≤ x`. -/
@[expose]
def kktLCPMatrixLe [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) α :=
  Matrix.fromBlocks Q Aᵀ (-A) 0

/-- Top-left block entry of `PaperLib.Complementarity.kktLCPMatrixLe`. -/
@[simp, grind =]
theorem kktLCPMatrixLe_inl_inl [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) (i j : ι) :
    kktLCPMatrixLe Q A (Sum.inl i) (Sum.inl j) = Q i j :=
  rfl

/-- Top-right block entry of `PaperLib.Complementarity.kktLCPMatrixLe`. -/
@[simp, grind =]
theorem kktLCPMatrixLe_inl_inr [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (i : ι) (j : κ) :
    kktLCPMatrixLe Q A (Sum.inl i) (Sum.inr j) = A j i :=
  rfl

/-- Bottom-left block entry of `PaperLib.Complementarity.kktLCPMatrixLe`. -/
@[simp, grind =]
theorem kktLCPMatrixLe_inr_inl [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (j : κ) (i : ι) :
    kktLCPMatrixLe Q A (Sum.inr j) (Sum.inl i) = -A j i :=
  rfl

/-- Bottom-right block entry of `PaperLib.Complementarity.kktLCPMatrixLe`. -/
@[simp, grind =]
theorem kktLCPMatrixLe_inr_inr [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (j k : κ) :
    kktLCPMatrixLe Q A (Sum.inr j) (Sum.inr k) = 0 :=
  rfl

/-- The KKT LCP right-hand side vector `Sum.elim c b` for `A *ᵥ x ≤ b` and `0 ≤ x`. -/
@[expose]
def kktLCPVecLe (c : ι → α) (b : κ → α) : ι ⊕ κ → α :=
  Sum.elim c b

/-- Left-block coordinate of `PaperLib.Complementarity.kktLCPVecLe`. -/
@[simp, grind =]
theorem kktLCPVecLe_inl (c : ι → α) (b : κ → α) (i : ι) :
    kktLCPVecLe c b (Sum.inl i) = c i :=
  rfl

/-- Right-block coordinate of `PaperLib.Complementarity.kktLCPVecLe`. -/
@[simp, grind =]
theorem kktLCPVecLe_inr (c : ι → α) (b : κ → α) (j : κ) :
    kktLCPVecLe c b (Sum.inr j) = b j :=
  rfl

/-- The KKT LCP block matrix `Matrix.fromBlocks Q (-Aᵀ) A 0` for inequality constraints
`b ≤ A *ᵥ x` and `0 ≤ x`. -/
@[expose]
def kktLCPMatrixGe [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) α :=
  Matrix.fromBlocks Q (-Aᵀ) A 0

/-- Top-left block entry of `PaperLib.Complementarity.kktLCPMatrixGe`. -/
@[simp, grind =]
theorem kktLCPMatrixGe_inl_inl [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) (i j : ι) :
    kktLCPMatrixGe Q A (Sum.inl i) (Sum.inl j) = Q i j :=
  rfl

/-- Top-right block entry of `PaperLib.Complementarity.kktLCPMatrixGe`. -/
@[simp, grind =]
theorem kktLCPMatrixGe_inl_inr [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (i : ι) (j : κ) :
    kktLCPMatrixGe Q A (Sum.inl i) (Sum.inr j) = -A j i :=
  rfl

/-- Bottom-left block entry of `PaperLib.Complementarity.kktLCPMatrixGe`. -/
@[simp, grind =]
theorem kktLCPMatrixGe_inr_inl [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (j : κ) (i : ι) :
    kktLCPMatrixGe Q A (Sum.inr j) (Sum.inl i) = A j i :=
  rfl

/-- Bottom-right block entry of `PaperLib.Complementarity.kktLCPMatrixGe`. -/
@[simp, grind =]
theorem kktLCPMatrixGe_inr_inr [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (j k : κ) :
    kktLCPMatrixGe Q A (Sum.inr j) (Sum.inr k) = 0 :=
  rfl

/-- The KKT LCP right-hand side vector `Sum.elim c (-b)` for `b ≤ A *ᵥ x` and `0 ≤ x`. -/
@[expose]
def kktLCPVecGe [Neg α] (c : ι → α) (b : κ → α) : ι ⊕ κ → α :=
  Sum.elim c (-b)

/-- Left-block coordinate of `PaperLib.Complementarity.kktLCPVecGe`. -/
@[simp, grind =]
theorem kktLCPVecGe_inl [Neg α] (c : ι → α) (b : κ → α) (i : ι) :
    kktLCPVecGe c b (Sum.inl i) = c i :=
  rfl

/-- Right-block coordinate of `PaperLib.Complementarity.kktLCPVecGe`. -/
@[simp, grind =]
theorem kktLCPVecGe_inr [Neg α] (c : ι → α) (b : κ → α) (j : κ) :
    kktLCPVecGe c b (Sum.inr j) = -b j :=
  rfl

/-- Sign-negation conversion relating `kktLCPMatrixGe` and `kktLCPMatrixLe`. -/
theorem kktLCPMatrixGe_eq_kktLCPMatrixLe_neg [Zero α] [InvolutiveNeg α]
    (Q : Matrix ι ι α) (A : Matrix κ ι α) :
    kktLCPMatrixGe Q A = kktLCPMatrixLe Q (-A) := by
  ext (i | j) (i' | j') <;> simp

/-- Sign-negation conversion relating `kktLCPVecGe` and `kktLCPVecLe`. -/
theorem kktLCPVecGe_eq_kktLCPVecLe_neg [Neg α] (c : ι → α) (b : κ → α) :
    kktLCPVecGe c b = kktLCPVecLe c (-b) :=
  rfl

/-- Transpose duality between `kktLCPMatrixLe` and `kktLCPMatrixGe`. -/
theorem kktLCPMatrixLe_transpose [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) :
    (kktLCPMatrixLe Q A)ᵀ = kktLCPMatrixGe Qᵀ A := by
  ext (i | j) (i' | j') <;> simp

/-- Transpose duality between `kktLCPMatrixGe` and `kktLCPMatrixLe`. -/
theorem kktLCPMatrixGe_transpose [Zero α] [Neg α] (Q : Matrix ι ι α) (A : Matrix κ ι α) :
    (kktLCPMatrixGe Q A)ᵀ = kktLCPMatrixLe Qᵀ A := by
  ext (i | j) (i' | j') <;> simp

end EntryAPI

section MulVecAPI

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [NonUnitalNonAssocRing α]

/-- Block matrix-vector action of `PaperLib.Complementarity.kktLCPMatrixLe Q A` on
`Sum.elim x y`. -/
theorem kktLCPMatrixLe_mulVec (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (x : ι → α) (y : κ → α) :
    kktLCPMatrixLe Q A *ᵥ Sum.elim x y = Sum.elim (Q *ᵥ x + Aᵀ *ᵥ y) (-(A *ᵥ x)) := by
  rw [kktLCPMatrixLe, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero]

/-- Residual identity for `LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)` at `Sum.elim x y`. -/
theorem kktLCPMatrixLe_mulVec_add_kktLCPVecLe (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (c : ι → α) (b : κ → α) (x : ι → α) (y : κ → α) :
    kktLCPMatrixLe Q A *ᵥ Sum.elim x y + kktLCPVecLe c b =
      Sum.elim (Q *ᵥ x + Aᵀ *ᵥ y + c) (b - A *ᵥ x) := by
  rw [kktLCPMatrixLe_mulVec, kktLCPVecLe]
  ext (i | j) <;> simp [sub_eq_neg_add]

/-- Block matrix-vector action of `PaperLib.Complementarity.kktLCPMatrixGe Q A` on
`Sum.elim x y`. -/
theorem kktLCPMatrixGe_mulVec (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (x : ι → α) (y : κ → α) :
    kktLCPMatrixGe Q A *ᵥ Sum.elim x y = Sum.elim (Q *ᵥ x - Aᵀ *ᵥ y) (A *ᵥ x) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPMatrixLe_mulVec]
  simp [Matrix.transpose_neg, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Residual identity for `LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)` at `Sum.elim x y`. -/
theorem kktLCPMatrixGe_mulVec_add_kktLCPVecGe (Q : Matrix ι ι α) (A : Matrix κ ι α)
    (c : ι → α) (b : κ → α) (x : ι → α) (y : κ → α) :
    kktLCPMatrixGe Q A *ᵥ Sum.elim x y + kktLCPVecGe c b =
      Sum.elim (Q *ᵥ x - Aᵀ *ᵥ y + c) (A *ᵥ x - b) := by
  rw [kktLCPMatrixGe_mulVec, kktLCPVecGe]
  ext (i | j) <;> simp [sub_eq_add_neg]

end MulVecAPI

end KKTSystem

/-! ### KKT-to-LCP Equivalence, Optimality, and Nonsingular Basic Solutions -/

section KKTToLCP

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Monotonicity of the upper-bounded KKT block matrix `kktLCPMatrixLe Q A` when `Q.PosSemidef`. -/
theorem isMonotoneMatrix_kktLCPMatrixLe {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (A : Matrix κ ι ℝ) : IsMonotoneMatrix (kktLCPMatrixLe Q A) :=
  isMonotoneMatrix_fromBlocks_kkt hQ A

/-- Sufficiency of the upper-bounded KKT block matrix `kktLCPMatrixLe Q A` when `Q.PosSemidef`. -/
theorem isSufficient_kktLCPMatrixLe {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (A : Matrix κ ι ℝ) :
    (kktLCPMatrixLe Q A).IsSufficient :=
  isSufficient_fromBlocks_kkt hQ A

/-- Monotonicity of the lower-bounded KKT block matrix `kktLCPMatrixGe Q A` when `Q.PosSemidef`. -/
theorem isMonotoneMatrix_kktLCPMatrixGe {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (A : Matrix κ ι ℝ) : IsMonotoneMatrix (kktLCPMatrixGe Q A) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg]
  exact isMonotoneMatrix_kktLCPMatrixLe hQ (-A)

/-- Sufficiency of the lower-bounded KKT block matrix `kktLCPMatrixGe Q A` when `Q.PosSemidef`. -/
theorem isSufficient_kktLCPMatrixGe {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (A : Matrix κ ι ℝ) :
    (kktLCPMatrixGe Q A).IsSufficient :=
  (isMonotoneMatrix_kktLCPMatrixGe hQ A).isSufficient

omit [Fintype κ] in
private lemma mulVec_fromRows_neg_one [DecidableEq ι] (A : Matrix κ ι ℝ) (x : ι → ℝ) :
    Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))) *ᵥ x = Sum.elim (A *ᵥ x) (-x) := by
  ext (j | i)
  · rfl
  · change ((-(1 : Matrix ι ι ℝ)) *ᵥ x) i = -x i
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rfl

private lemma transpose_fromRows_neg_one_mulVec [DecidableEq ι] (A : Matrix κ ι ℝ)
    (y : κ → ℝ) (s : ι → ℝ) :
    (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))ᵀ *ᵥ Sum.elim y s = Aᵀ *ᵥ y - s := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.sub_apply]
  have h1 : ∑ j : κ, (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))ᵀ i (Sum.inl j) * y j =
      (Aᵀ *ᵥ y) i :=
    rfl
  have h2 : ∑ r : ι, (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))ᵀ i (Sum.inr r) * s r =
      -s i := by
    have heq : ∀ r : ι,
        (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))ᵀ i (Sum.inr r) * s r =
          -(if r = i then s i else 0) := fun r ↦ by
      change (-(1 : Matrix ι ι ℝ) r i) * s r = _
      by_cases hri : r = i <;> simp [hri, Matrix.one_apply]
    simp_rw [heq, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct]
  ring

omit [Fintype κ] in
private lemma isQPFeasible_fromRows_neg_one_iff [DecidableEq ι] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {x : ι → ℝ} :
    IsQPFeasible (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ)))) (Sum.elim b (0 : ι → ℝ)) x ↔
      (∀ j, (A *ᵥ x) j ≤ b j) ∧ (∀ i, 0 ≤ x i) := by
  rw [isQPFeasible_iff, mulVec_fromRows_neg_one]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, neg_nonpos]

/-- **Exact KKT-to-LCP equivalence (`A *ᵥ x ≤ b`, `0 ≤ x`)**: `Sum.elim x y` solves
`LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)` if and only if `(x, y)` satisfies the primal-dual
Karush--Kuhn--Tucker conditions for `min (1/2) x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x` subject to `A *ᵥ x ≤ b` and
`0 ≤ x`. -/
theorem isLCPSolution_kktLCP_le_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ} :
    IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ b j) ∧ (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ (Q *ᵥ x + Aᵀ *ᵥ y + c) i) ∧
        (∀ i, x i * (Q *ᵥ x + Aᵀ *ᵥ y + c) i = 0) ∧
        (∀ j, y j * (b j - (A *ᵥ x) j) = 0) := by
  rw [isLCPSolution_iff, kktLCPMatrixLe_mulVec_add_kktLCPVecLe]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_nonneg]
  tauto

/-- **Sufficiency of KKT LCP solutions for global convex QP optimality (`A *ᵥ x ≤ b`, `0 ≤ x`)**:
if `Q.PosSemidef` and `Sum.elim x y` solves `LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)`, then `x`
globally minimizes `Optimization.qpObj Q c` over `{x | (∀ j, (A *ᵥ x) j ≤ b j) ∧ (∀ i, 0 ≤ x i)}`.
-/
theorem isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (hsol : IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y)) :
    IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))
      (Sum.elim b (0 : ι → ℝ)) x := by
  obtain ⟨hx_nn, hAx_le, hy_nn, hs_nn, hx_comp, hy_comp⟩ := isLCPSolution_kktLCP_le_iff.mp hsol
  let s : ι → ℝ := Q *ᵥ x + Aᵀ *ᵥ y + c
  let lam : κ ⊕ ι → ℝ := Sum.elim y s
  refine isQPPrimalOpt_of_isQPKKT hQ (lam := lam) ?_
  rw [isQPKKT_iff, mulVec_fromRows_neg_one, transpose_fromRows_neg_one_mulVec]
  refine ⟨isQPFeasible_fromRows_neg_one_iff.mpr ⟨hAx_le, hx_nn⟩,
    fun r ↦ by rcases r with j | i <;> [exact hy_nn j; exact hs_nn i], ?_, ?_⟩
  · rintro (j | i)
    · simp only [lam, Sum.elim_inl]; linarith [hy_comp j]
    · simp only [lam, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, sub_zero, mul_neg, neg_eq_zero]
      rw [mul_comm]
      exact hx_comp i
  · ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, s]
    ring

/-- **Global `IsMinOn` sufficiency (`A *ᵥ x ≤ b`, `0 ≤ x`)** requiring no `[DecidableEq ι]`. -/
theorem isMinOn_qpObj_nonneg_le_of_isLCPSolution_kktLCP_le {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (hsol : IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y)) :
    x ∈ {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, (A *ᵥ u) j ≤ b j)} ∧
      IsMinOn (qpObj Q c) {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, (A *ᵥ u) j ≤ b j)} x := by
  classical
  have hopt := isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le hQ hsol
  refine ⟨⟨?_, ?_⟩, fun u hu ↦ hopt.le_of_feasible (isQPFeasible_fromRows_neg_one_iff.mpr
    ⟨hu.2, hu.1⟩)⟩
  · exact (isQPFeasible_fromRows_neg_one_iff.mp hopt.feasible).2
  · exact (isQPFeasible_fromRows_neg_one_iff.mp hopt.feasible).1

/-- **Necessity of KKT LCP solutions for global QP optimality (`A *ᵥ x ≤ b`, `0 ≤ x`)**: if
`Q.IsSymm` and `x` is a global minimizer of `Optimization.qpObj Q c` over
`{x | (∀ j, (A *ᵥ x) j ≤ b j) ∧ (∀ i, 0 ≤ x i)}`, then there exists `y : κ → ℝ` such that
`Sum.elim x y` solves `LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)`. -/
theorem exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hopt : IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))
      (Sum.elim b (0 : ι → ℝ)) x) :
    ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) := by
  obtain ⟨lam, hkkt⟩ := exists_isQPKKT_of_isQPPrimalOpt hQ hopt
  let y : κ → ℝ := fun j ↦ lam (Sum.inl j)
  let s : ι → ℝ := fun i ↦ lam (Sum.inr i)
  have hlam : lam = Sum.elim y s := by
    ext (j | i) <;> rfl
  have hstat_eq : Q *ᵥ x + Aᵀ *ᵥ y + c = s := by
    have hstat := hkkt.stationarity
    rw [hlam, transpose_fromRows_neg_one_mulVec] at hstat
    ext i
    have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  obtain ⟨hAx_le, hx_nn⟩ := isQPFeasible_fromRows_neg_one_iff.mp hkkt.feasible
  refine ⟨y, isLCPSolution_kktLCP_le_iff.mpr ⟨hx_nn, hAx_le, fun j ↦ hkkt.lam_nonneg (Sum.inl j),
    fun i ↦ hstat_eq ▸ hkkt.lam_nonneg (Sum.inr i), fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hcomp := hkkt.comp_slack (Sum.inr i)
    rw [mulVec_fromRows_neg_one] at hcomp
    simp only [Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, sub_zero, mul_neg, neg_eq_zero] at hcomp
    rw [hstat_eq, mul_comm]
    exact hcomp
  · have hcomp := hkkt.comp_slack (Sum.inl j)
    rw [mulVec_fromRows_neg_one] at hcomp
    simp only [Sum.elim_inl] at hcomp
    change y j * ((A *ᵥ x) j - b j) = 0 at hcomp
    linarith

/-- **Global `IsMinOn` necessity (`A *ᵥ x ≤ b`, `0 ≤ x`)** requiring no `[DecidableEq ι]`. -/
theorem exists_isLCPSolution_kktLCP_le_of_isMinOn_qpObj {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hx : x ∈ {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, (A *ᵥ u) j ≤ b j)})
    (hmin : IsMinOn (qpObj Q c) {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, (A *ᵥ u) j ≤ b j)} x) :
    ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) := by
  classical
  refine exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt hQ ?_
  refine ⟨isQPFeasible_fromRows_neg_one_iff.mpr ⟨hx.2, hx.1⟩, fun u hu ↦ ?_⟩
  obtain ⟨hAu, hu_nn⟩ := isQPFeasible_fromRows_neg_one_iff.mp hu
  exact hmin ⟨hu_nn, hAu⟩

/-- **Exact KKT--LCP global optimality characterization (`A *ᵥ x ≤ b`, `0 ≤ x`)** for convex QPs
(`Q.PosSemidef`). -/
theorem isQPPrimalOpt_nonneg_iff_exists_isLCPSolution_kktLCP_le [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ}
    {x : ι → ℝ} :
    IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))
        (Sum.elim b (0 : ι → ℝ)) x ↔
      ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) :=
  ⟨exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt hQ.isHermitian.isSymm,
    fun ⟨_, hsol⟩ ↦ isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le hQ hsol⟩

/-- **Existence of a nonsingular complementary basic KKT solution (`A *ᵥ x ≤ b`, `0 ≤ x`)**: if
`Q.PosSemidef`, the feasible set `{x | (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ b j)}` is nonempty,
and `Optimization.qpObj Q c` is bounded below on it, then
`LCP(kktLCPMatrixLe Q A, kktLCPVecLe c b)` admits a nonsingular complementary basic solution. -/
theorem exists_nonsingular_basic_kktLCP_le_of_bddBelow [DecidableEq ι] [DecidableEq κ]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (A : Matrix κ ι ℝ) (c : ι → ℝ) (b : κ → ℝ)
    (hfeas : ∃ x₀ : ι → ℝ, (∀ i, 0 ≤ x₀ i) ∧ (∀ j, (A *ᵥ x₀) j ≤ b j))
    (hbdd : BddBelow (qpObj Q c ''
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ b j)})) :
    ∃ J : Finset (ι ⊕ κ),
      (complementarySubmatrix (kktLCPMatrixLe Q A) J).det ≠ 0 ∧
        IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b)
          (basicPairZ (kktLCPMatrixLe Q A) (kktLCPVecLe c b) J) := by
  obtain ⟨x₀, hx₀_nn, hAx₀_le⟩ := hfeas
  have hfeas_rows : ∃ p₀ : ι → ℝ,
      IsQPFeasible (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ)))) (Sum.elim b (0 : ι → ℝ)) p₀ :=
    ⟨x₀, isQPFeasible_fromRows_neg_one_iff.mpr ⟨hAx₀_le, hx₀_nn⟩⟩
  have hbdd_rows : BddBelow (qpObj Q c ''
      qpFeasibleSet (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ)))) (Sum.elim b (0 : ι → ℝ))) := by
    have hset : qpFeasibleSet (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ))))
        (Sum.elim b (0 : ι → ℝ)) =
        {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ j, (A *ᵥ x) j ≤ b j)} := by
      ext x
      simp only [mem_qpFeasibleSet_iff, isQPFeasible_fromRows_neg_one_iff, Set.mem_ofPred_eq]
      exact and_comm
    rwa [hset]
  obtain ⟨xStar, hxStar_opt⟩ := exists_isQPPrimalOpt_of_bddBelow Q c
    (Matrix.of (Sum.elim A (-(1 : Matrix ι ι ℝ)))) (Sum.elim b (0 : ι → ℝ)) hfeas_rows hbdd_rows
  obtain ⟨yStar, hsol⟩ :=
    exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt hQ.isHermitian.isSymm hxStar_opt
  obtain ⟨J, hdet, hbasic, _⟩ :=
    exists_nonsingular_basic_isLCPSolution_of_isColSufficient
      (isSufficient_kktLCPMatrixLe hQ A).colSufficient ⟨Sum.elim xStar yStar, hsol⟩
  exact ⟨J, hdet, hbasic⟩

/-- **Exact KKT-to-LCP equivalence (`b ≤ A *ᵥ x`, `0 ≤ x`)**: `Sum.elim x y` solves
`LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)` if and only if `(x, y)` satisfies the primal-dual
Karush--Kuhn--Tucker conditions for `min (1/2) x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x` subject to `b ≤ A *ᵥ x` and
`0 ≤ x`. -/
theorem isLCPSolution_kktLCP_ge_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ} :
    IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, b j ≤ (A *ᵥ x) j) ∧ (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ (Q *ᵥ x - Aᵀ *ᵥ y + c) i) ∧
        (∀ i, x i * (Q *ᵥ x - Aᵀ *ᵥ y + c) i = 0) ∧
        (∀ j, y j * ((A *ᵥ x) j - b j) = 0) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg,
    isLCPSolution_kktLCP_le_iff]
  simp only [Matrix.neg_mulVec, Matrix.transpose_neg, Pi.neg_apply, neg_le_neg_iff,
    ← sub_eq_add_neg, neg_sub_neg]

/-- **Sufficiency of KKT LCP solutions for global convex QP optimality (`b ≤ A *ᵥ x`, `0 ≤ x`)**:
if `Q.PosSemidef` and `Sum.elim x y` solves `LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)`, then `x`
globally minimizes `Optimization.qpObj Q c` over `{x | (∀ j, b j ≤ (A *ᵥ x) j) ∧ (∀ i, 0 ≤ x i)}`.
-/
theorem isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_ge [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (hsol : IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y)) :
    IsQPPrimalOpt Q c (Matrix.of (Sum.elim (-A) (-(1 : Matrix ι ι ℝ))))
      (Sum.elim (-b) (0 : ι → ℝ)) x := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg] at hsol
  exact isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le hQ hsol

/-- **Global `IsMinOn` sufficiency (`b ≤ A *ᵥ x`, `0 ≤ x`)** requiring no `[DecidableEq ι]`. -/
theorem isMinOn_qpObj_nonneg_ge_of_isLCPSolution_kktLCP_ge {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {y : κ → ℝ}
    (hsol : IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y)) :
    x ∈ {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, b j ≤ (A *ᵥ u) j)} ∧
      IsMinOn (qpObj Q c) {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, b j ≤ (A *ᵥ u) j)} x := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg] at hsol
  simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using
    isMinOn_qpObj_nonneg_le_of_isLCPSolution_kktLCP_le hQ hsol

/-- **Necessity of KKT LCP solutions for global QP optimality (`b ≤ A *ᵥ x`, `0 ≤ x`)**: if
`Q.IsSymm` and `x` globally minimizes `Optimization.qpObj Q c` over
`{x | (∀ j, b j ≤ (A *ᵥ x) j) ∧ (∀ i, 0 ≤ x i)}`, then there exists `y : κ → ℝ` such that
`Sum.elim x y` solves `LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)`. -/
theorem exists_isLCPSolution_kktLCP_ge_of_isQPPrimalOpt [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hopt : IsQPPrimalOpt Q c (Matrix.of (Sum.elim (-A) (-(1 : Matrix ι ι ℝ))))
      (Sum.elim (-b) (0 : ι → ℝ)) x) :
    ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg]
  exact exists_isLCPSolution_kktLCP_le_of_isQPPrimalOpt hQ hopt

/-- **Global `IsMinOn` necessity (`b ≤ A *ᵥ x`, `0 ≤ x`)** requiring no `[DecidableEq ι]`. -/
theorem exists_isLCPSolution_kktLCP_ge_of_isMinOn_qpObj {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hx : x ∈ {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, b j ≤ (A *ᵥ u) j)})
    (hmin : IsMinOn (qpObj Q c) {u : ι → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, b j ≤ (A *ᵥ u) j)} x) :
    ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg]
  exact exists_isLCPSolution_kktLCP_le_of_isMinOn_qpObj hQ
    (by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx)
    (by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hmin)

/-- **Exact KKT--LCP global optimality characterization (`b ≤ A *ᵥ x`, `0 ≤ x`)** for convex QPs
(`Q.PosSemidef`). -/
theorem isQPPrimalOpt_nonneg_iff_exists_isLCPSolution_kktLCP_ge [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {A : Matrix κ ι ℝ} {c : ι → ℝ} {b : κ → ℝ}
    {x : ι → ℝ} :
    IsQPPrimalOpt Q c (Matrix.of (Sum.elim (-A) (-(1 : Matrix ι ι ℝ))))
        (Sum.elim (-b) (0 : ι → ℝ)) x ↔
      ∃ y : κ → ℝ, IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b) (Sum.elim x y) :=
  ⟨exists_isLCPSolution_kktLCP_ge_of_isQPPrimalOpt hQ.isHermitian.isSymm,
    fun ⟨_, hsol⟩ ↦ isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_ge hQ hsol⟩

/-- **Existence of a nonsingular complementary basic KKT solution (`b ≤ A *ᵥ x`, `0 ≤ x`)**: if
`Q.PosSemidef`, the feasible set `{x | (∀ i, 0 ≤ x i) ∧ (∀ j, b j ≤ (A *ᵥ x) j)}` is nonempty,
and `Optimization.qpObj Q c` is bounded below on it, then
`LCP(kktLCPMatrixGe Q A, kktLCPVecGe c b)` admits a nonsingular complementary basic solution. -/
theorem exists_nonsingular_basic_kktLCP_ge_of_bddBelow [DecidableEq ι] [DecidableEq κ]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (A : Matrix κ ι ℝ) (c : ι → ℝ) (b : κ → ℝ)
    (hfeas : ∃ x₀ : ι → ℝ, (∀ i, 0 ≤ x₀ i) ∧ (∀ j, b j ≤ (A *ᵥ x₀) j))
    (hbdd : BddBelow (qpObj Q c ''
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ j, b j ≤ (A *ᵥ x) j)})) :
    ∃ J : Finset (ι ⊕ κ),
      (complementarySubmatrix (kktLCPMatrixGe Q A) J).det ≠ 0 ∧
        IsLCPSolution (kktLCPMatrixGe Q A) (kktLCPVecGe c b)
          (basicPairZ (kktLCPMatrixGe Q A) (kktLCPVecGe c b) J) := by
  rw [kktLCPMatrixGe_eq_kktLCPMatrixLe_neg, kktLCPVecGe_eq_kktLCPVecLe_neg]
  exact exists_nonsingular_basic_kktLCP_le_of_bddBelow hQ (-A) c (-b)
    (by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hfeas)
    (by simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hbdd)

end KKTToLCP

/-! ### Non-Vacuity and Sharpness Examples -/

section Examples

-- Non-degenerate strictly convex QP on `Fin 2` with coupled Hessian `![![2, 1], ![1, 2]]`,
-- coupled inequality constraints `x₀ + x₁ ≤ 2` and `x₀ ≤ 5`, active primal-dual KKT pair
-- `x = ![1, 1]`, `y = ![3, 0]`, global optimality, and nonsingular basic KKT solution existence.
example :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b x y : Fin 2 → ℝ),
      Q.PosDef ∧
      (0 < x 0 ∧ 0 < x 1) ∧ (0 < y 0 ∧ y 1 = 0) ∧
      IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) ∧
      IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (Sum.elim b (0 : Fin 2 → ℝ)) x ∧
      ∃ J : Finset (Fin 2 ⊕ Fin 2),
        (complementarySubmatrix (kktLCPMatrixLe Q A) J).det ≠ 0 ∧
          IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b)
            (basicPairZ (kktLCPMatrixLe Q A) (kktLCPVecLe c b) J) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  let c : Fin 2 → ℝ := ![-6, -6]
  let b : Fin 2 → ℝ := ![2, 5]
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![3, 0]
  have hQ : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q]
    · have hquad : star v ⬝ᵥ (Q *ᵥ v) = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
        simp [Q, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      rw [hquad]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      rcases hne with h0 | h1
      · nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1), sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_pos_of_ne_zero h1]
  have hsol : IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) := by
    rw [isLCPSolution_kktLCP_le_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x],
      fun j ↦ by fin_cases j <;> norm_num [A, b, x, mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num [y],
      fun i ↦ by fin_cases i <;>
        norm_num [Q, A, c, x, y, mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;>
        norm_num [Q, A, c, x, y, mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;>
        norm_num [A, b, x, y, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hopt : IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix (Fin 2) (Fin 2) ℝ))))
      (Sum.elim b (0 : Fin 2 → ℝ)) x :=
    isQPPrimalOpt_nonneg_of_isLCPSolution_kktLCP_le hQ.posSemidef hsol
  have hbdd : BddBelow (qpObj Q c ''
      {u : Fin 2 → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, (A *ᵥ u) j ≤ b j)}) := by
    refine ⟨qpObj Q c x, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hopt.le_of_feasible (isQPFeasible_fromRows_neg_one_iff.mpr ⟨hu.2, hu.1⟩)
  have hfeas : ∃ x₀ : Fin 2 → ℝ, (∀ i, 0 ≤ x₀ i) ∧ (∀ j, (A *ᵥ x₀) j ≤ b j) :=
    ⟨x, (isLCPSolution_kktLCP_le_iff.mp hsol).1, (isLCPSolution_kktLCP_le_iff.mp hsol).2.1⟩
  exact ⟨Q, A, c, b, x, y, hQ, by norm_num [x], by norm_num [y], hsol, hopt,
    exists_nonsingular_basic_kktLCP_le_of_bddBelow hQ.posSemidef A c b hfeas hbdd⟩

-- Lower-bounded LP (`Q = 0`) example on `Fin 2` (`1 ≤ x₀ + x₁`, `0 ≤ x`, minimizing `2 x₀ + x₁`):
-- `(x, y) = (![0, 1], ![1])` solves `LCP(kktLCPMatrixGe 0 A, kktLCPVecGe c b)` and globally
-- minimizes the linear objective.
example :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (c : Fin 2 → ℝ) (b : Fin 1 → ℝ)
      (x : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      IsLCPSolution (kktLCPMatrixGe (0 : Matrix (Fin 2) (Fin 2) ℝ) A) (kktLCPVecGe c b)
        (Sum.elim x y) ∧
      IsMinOn (qpObj (0 : Matrix (Fin 2) (Fin 2) ℝ) c)
        {u : Fin 2 → ℝ | (∀ i, 0 ≤ u i) ∧ (∀ j, b j ≤ (A *ᵥ u) j)} x := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1]]
  let c : Fin 2 → ℝ := ![2, 1]
  let b : Fin 1 → ℝ := ![1]
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 1 → ℝ := ![1]
  have hsol : IsLCPSolution (kktLCPMatrixGe (0 : Matrix (Fin 2) (Fin 2) ℝ) A) (kktLCPVecGe c b)
      (Sum.elim x y) := by
    rw [isLCPSolution_kktLCP_ge_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x],
      fun j ↦ by fin_cases j; norm_num [A, b, x, mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j; norm_num [y],
      fun i ↦ by fin_cases i <;>
        norm_num [A, c, y, mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;>
        norm_num [A, c, x, y, mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j; norm_num [A, b, x, y, mulVec, dotProduct, Fin.sum_univ_two]⟩
  exact ⟨A, c, b, x, y, hsol,
    (isMinOn_qpObj_nonneg_ge_of_isLCPSolution_kktLCP_ge Matrix.PosSemidef.zero hsol).2⟩

-- Sharpness example for `Q.PosSemidef`: for the symmetric non-PSD Hessian
-- `Q = ![![-1, 0], ![0, 0]]` on `Fin 2`, `(x, y) = (0, 0)` solves
-- `LCP(kktLCPMatrixLe Q 1, kktLCPVecLe 0 ![2, 2])` yet is not a global minimizer (since
-- `u = ![2, 0]` is feasible with strictly smaller objective `-2 < 0`).
example :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b x y : Fin 2 → ℝ),
      Q.IsSymm ∧ ¬ Q.PosSemidef ∧
      IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) ∧
      ¬ IsQPPrimalOpt Q c (Matrix.of (Sum.elim A (-(1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (Sum.elim b (0 : Fin 2 → ℝ)) x := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let c : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := ![2, 2]
  let x : Fin 2 → ℝ := 0
  let y : Fin 2 → ℝ := 0
  have hsymm : Q.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hnot_psd : ¬ Q.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    have hval : star ![1, 0] ⬝ᵥ (Q *ᵥ ![1, 0]) = -1 := by
      norm_num [Q, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  have hsol : IsLCPSolution (kktLCPMatrixLe Q A) (kktLCPVecLe c b) (Sum.elim x y) := by
    rw [isLCPSolution_kktLCP_le_iff]
    refine ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> norm_num [A, b, x], fun _ ↦ le_rfl,
      fun _ ↦ by simp [Q, A, c, x, y], fun _ ↦ by simp [x], fun _ ↦ by simp [y]⟩
  have hnot_opt : ¬ IsQPPrimalOpt Q c
      (Matrix.of (Sum.elim A (-(1 : Matrix (Fin 2) (Fin 2) ℝ))))
      (Sum.elim b (0 : Fin 2 → ℝ)) x := by
    intro hopt
    let u : Fin 2 → ℝ := ![2, 0]
    have hu_feas : IsQPFeasible (Matrix.of (Sum.elim A (-(1 : Matrix (Fin 2) (Fin 2) ℝ))))
        (Sum.elim b (0 : Fin 2 → ℝ)) u := by
      rw [isQPFeasible_fromRows_neg_one_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [A, b, u],
        fun i ↦ by fin_cases i <;> norm_num [u]⟩
    have hle := hopt.le_of_feasible hu_feas
    have hval_u : qpObj Q c u = -2 := by
      norm_num [qpObj_def, Q, c, u, dotProduct, mulVec, Fin.sum_univ_two]
    have hval_x : qpObj Q c x = 0 := by simp [x]
    linarith
  exact ⟨Q, A, c, b, x, y, hsymm, hnot_psd, hsol, hnot_opt⟩

end Examples

end PaperLib.Complementarity
