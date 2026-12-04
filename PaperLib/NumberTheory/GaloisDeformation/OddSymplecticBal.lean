module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic

/-!
# Odd Symplectic Complex Conjugation and Global Greenberg–Wiles Selmer Balance
Eigensubmodule decompositions and global Greenberg–Wiles Selmer Euler characteristics for odd
symplectic Galois representations into $\mathrm{GSp}_4$ over totally real number fields:
1. Block symplectic form $J_{\mathrm{blk}}$ and Lie algebras $\mathfrak{sp}_4(k) \subset
   \mathfrak{gsp}_4(k)$.
2. Odd complex conjugation $c_{\mathrm{odd}} = \mathrm{diag}(1, 1, -1, -1)$, projectors, dimensions
   $4 + 6 = 10$ (trace $-2$) on $\mathfrak{sp}_4$, $5 + 6 = 11$ on $\mathfrak{gsp}_4$, and $6$ on
   the cyclotomic dual $\mathfrak{sp}_4(1)$.
3. Global Greenberg–Wiles Selmer balance ($l_0 = 0$ regular vs. $l_0 = [F : \mathbb{Q}]$ limit
   weights), sharpness counterexamples ($c_{\mathrm{even}}$, $I_4$, limit weights), and $\mathbb{Q}$
   ground realizations.
## References
* A. Genestier and J. Tilouine, *Systèmes de Taylor–Wiles pour $\mathrm{GSp}_4$*, Astérisque 302
  (2005), 177–290, Proposition 2.2.4.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021), 153–501, Lemma 7.4.1 and Proposition 7.4.3.
-/
@[expose] public section

namespace NumberTheory.GaloisDeformation.OddSymplecticBal

open Matrix Module

/-! ### 1. Block Symplectic Form and Symplectic Lie Submodules -/
/-- The $4 \times 4$ block symplectic matrix $J_{\mathrm{blk}}$ over a commutative ring $R$. -/
def blockSymplecticJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => -1 | 3, 1 => -1 | _, _ => 0
/-- Skew-symmetry $J_{\mathrm{blk}}^T = -J_{\mathrm{blk}}$. -/
@[scoped simp] theorem blockSymplecticJ_transpose (R : Type*) [CommRing R] :
    (blockSymplecticJ R)ᵀ = -blockSymplecticJ R := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  all_goals fin_cases j
  all_goals simp [blockSymplecticJ]
/-- Complex-structure identity $J_{\mathrm{blk}}^2 = -I_4$. -/
@[scoped simp] theorem blockSymplecticJ_sq (R : Type*) [CommRing R] :
    blockSymplecticJ R * blockSymplecticJ R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  all_goals fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ]
/-- Unit determinant $\det(J_{\mathrm{blk}}) = 1$. -/
theorem blockSymplecticJ_det (R : Type*) [CommRing R] : (blockSymplecticJ R).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, blockSymplecticJ, Fin.succAbove]
/-- The symplectic Lie algebra $\mathfrak{sp}_4(k)$ as a $k$-submodule of $M_4(k)$. -/
def sp4BlockSubmodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * blockSymplecticJ k + blockSymplecticJ k * (X + Y) = 0
    have hcalc : (X + Y)ᵀ * blockSymplecticJ k + blockSymplecticJ k * (X + Y) =
        (Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X) +
          (Yᵀ * blockSymplecticJ k + blockSymplecticJ k * Y) := by
      rw [Matrix.transpose_add, add_mul, mul_add]
      abel
    rw [hcalc, hX, hY, add_zero]
  zero_mem' := by
    change (0 : Matrix (Fin 4) (Fin 4) k)ᵀ * blockSymplecticJ k + blockSymplecticJ k * 0 = 0
    simp
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * blockSymplecticJ k + blockSymplecticJ k * (c • X) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]
/-- Membership criterion for $\mathfrak{sp}_4(k)$. -/
theorem mem_sp4BlockSubmodule_iff {k : Type*} [Field k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ sp4BlockSubmodule k ↔ Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X = 0 :=
  Iff.rfl
/-- Assembles $\begin{pmatrix} A & B \\ C & -A^T \end{pmatrix}$ from $A, B, C \in M_2(k)$. -/
def sp4FromBlocks {k : Type*} [Field k] (A B C : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 0, 2 => B 0 0 | 0, 3 => B 0 1
    | 1, 0 => A 1 0 | 1, 1 => A 1 1 | 1, 2 => B 1 0 | 1, 3 => B 1 1
    | 2, 0 => C 0 0 | 2, 1 => C 0 1 | 2, 2 => -A 0 0 | 2, 3 => -A 1 0
    | 3, 0 => C 1 0 | 3, 1 => C 1 1 | 3, 2 => -A 0 1 | 3, 3 => -A 1 1
private theorem sp4_entry_rels {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4BlockSubmodule k) :
    (X 0 3 = X 1 2 ∧ X 2 1 = X 3 0) ∧
      (X 2 2 = -X 0 0 ∧ X 2 3 = -X 1 0 ∧ X 3 2 = -X 0 1 ∧ X 3 3 = -X 1 1) := by
  rw [mem_sp4BlockSubmodule_iff] at hX
  have h23 : X 1 2 + -X 0 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 2 3) hX
  have h01 : -X 3 0 + X 2 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 0 1) hX
  have h02 : X 0 0 + X 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 0 2) hX
  have h12 : X 0 1 + X 3 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 1 2) hX
  have h03 : X 1 0 + X 2 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 0 3) hX
  have h13 : X 1 1 + X 3 3 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using congrArg (fun Z ↦ Z 1 3) hX
  exact ⟨⟨by linear_combination -h23, by linear_combination h01⟩,
    ⟨by linear_combination h02, by linear_combination h03,
      by linear_combination h12, by linear_combination h13⟩⟩
/-- Symmetry criterion $B^T = B \land C^T = C$ for $\mathrm{sp4FromBlocks}(A, B, C)$. -/
theorem sp4FromBlocks_mem_iff {k : Type*} [Field k] (A B C : Matrix (Fin 2) (Fin 2) k) :
    sp4FromBlocks A B C ∈ sp4BlockSubmodule k ↔ Bᵀ = B ∧ Cᵀ = C := by
  constructor
  · intro h
    rcases sp4_entry_rels h with ⟨⟨hB0, hC0⟩, _⟩
    have hB : B 0 1 = B 1 0 := by simpa [sp4FromBlocks] using hB0
    have hC : C 0 1 = C 1 0 := by simpa [sp4FromBlocks] using hC0
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [hB]
    · ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [hC]
  · rintro ⟨hB, hC⟩
    rw [mem_sp4BlockSubmodule_iff]
    have hB01 : B 1 0 = B 0 1 := by simpa [Matrix.transpose_apply] using congrArg (fun Z ↦ Z 0 1) hB
    have hC01 : C 1 0 = C 0 1 := by simpa [Matrix.transpose_apply] using congrArg (fun Z ↦ Z 0 1) hC
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_four, sp4FromBlocks, blockSymplecticJ,
      hB01, hC01]
/-- Block decomposition of arbitrary matrices in $\mathfrak{sp}_4(k)$. -/
theorem mem_sp4BlockSubmodule_blocks_iff {k : Type*} [Field k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ sp4BlockSubmodule k ↔
      ∃ A B C : Matrix (Fin 2) (Fin 2) k, Bᵀ = B ∧ Cᵀ = C ∧ X = sp4FromBlocks A B C := by
  constructor
  · intro hX
    rcases sp4_entry_rels hX with ⟨⟨hB, hC⟩, h22, h23, h32, h33⟩
    refine ⟨Matrix.of fun i j ↦ match i, j with
        | 0, 0 => X 0 0 | 0, 1 => X 0 1 | 1, 0 => X 1 0 | 1, 1 => X 1 1,
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => X 0 2 | 0, 1 => X 0 3 | 1, 0 => X 1 2 | 1, 1 => X 1 3,
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => X 2 0 | 0, 1 => X 2 1 | 1, 0 => X 3 0 | 1, 1 => X 3 1, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [hB]
    · ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [hC]
    · ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [sp4FromBlocks, h22, h23, h32, h33]
  · rintro ⟨A, B, C, hB, hC, rfl⟩
    exact (sp4FromBlocks_mem_iff A B C).mpr ⟨hB, hC⟩
/-- Vanishing trace $\mathrm{tr}(X) = 0$ for $X \in \mathfrak{sp}_4(k)$. -/
theorem trace_eq_zero_of_mem_sp4 {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4BlockSubmodule k) : X.trace = 0 := by
  rcases sp4_entry_rels hX with ⟨_, h22, _, _, h33⟩
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, h22, h33]
/-- Closure of $\mathfrak{sp}_4(k)$ under matrix commutators $[X, Y] = X Y - Y X$. -/
theorem commutator_mem_sp4BlockSubmodule {k : Type*} [Field k]
    {X Y : Matrix (Fin 4) (Fin 4) k} (hX : X ∈ sp4BlockSubmodule k)
    (hY : Y ∈ sp4BlockSubmodule k) : X * Y - Y * X ∈ sp4BlockSubmodule k := by
  rw [mem_sp4BlockSubmodule_iff] at hX hY ⊢
  have hXJ : Xᵀ * blockSymplecticJ k = -(blockSymplecticJ k * X) := eq_neg_of_add_eq_zero_left hX
  have hYJ : Yᵀ * blockSymplecticJ k = -(blockSymplecticJ k * Y) := eq_neg_of_add_eq_zero_left hY
  calc
    (X * Y - Y * X)ᵀ * blockSymplecticJ k + blockSymplecticJ k * (X * Y - Y * X)
      = Yᵀ * (Xᵀ * blockSymplecticJ k) - Xᵀ * (Yᵀ * blockSymplecticJ k) +
          blockSymplecticJ k * X * Y - blockSymplecticJ k * Y * X := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
        noncomm_ring
    _ = 0 := by
        rw [hXJ, hYJ]
        simp only [mul_neg, neg_mul, sub_neg_eq_add, ← mul_assoc, hXJ, hYJ]
        abel
/-- The symplectic similitude Lie algebra $\mathfrak{gsp}_4(k) \subseteq M_4(k)$. -/
def gsp4BlockSubmodule (k : Type*) [Field k] : Submodule k (Matrix (Fin 4) (Fin 4) k) where
  carrier := {X | ∃ μ : k,
    Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X = μ • blockSymplecticJ k}
  add_mem' {X Y} := by
    rintro ⟨μX, hX⟩ ⟨μY, hY⟩
    refine ⟨μX + μY, ?_⟩
    have hcalc : (X + Y)ᵀ * blockSymplecticJ k + blockSymplecticJ k * (X + Y) =
        (Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X) +
          (Yᵀ * blockSymplecticJ k + blockSymplecticJ k * Y) := by
      rw [Matrix.transpose_add, add_mul, mul_add]
      abel
    rw [hcalc, hX, hY, add_smul]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' c {X} := by
    rintro ⟨μ, hX⟩
    exact ⟨c * μ, by
      rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, mul_smul]⟩
/-- Membership criterion for $\mathfrak{gsp}_4(k)$. -/
theorem mem_gsp4BlockSubmodule_iff {k : Type*} [Field k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ gsp4BlockSubmodule k ↔
      ∃ μ : k, Xᵀ * blockSymplecticJ k + blockSymplecticJ k * X = μ • blockSymplecticJ k :=
  Iff.rfl
/-- Inclusion $\mathfrak{sp}_4(k) \le \mathfrak{gsp}_4(k)$ and $I_4 \in \mathfrak{gsp}_4(k)$. -/
theorem sp4_le_and_one_mem_gsp4 (k : Type*) [Field k] :
    sp4BlockSubmodule k ≤ gsp4BlockSubmodule k ∧
      (1 : Matrix (Fin 4) (Fin 4) k) ∈ gsp4BlockSubmodule k :=
  ⟨fun _ hX ↦ ⟨0, by
    rw [zero_smul]
    exact hX⟩,
    ⟨2, by rw [Matrix.transpose_one, one_mul, mul_one, two_smul]⟩⟩
/-! ### 2. Odd Symplectic Complex Conjugation and Adjoint Involution -/
/-- Sign diagonal $(1, 1, -1, -1)$ defining odd symplectic complex conjugation. -/
def oddSignVec (R : Type*) [CommRing R] : Fin 4 → R := ![1, 1, -1, -1]
/-- Odd symplectic complex conjugation $c_{\mathrm{odd}} = \mathrm{diag}(1, 1, -1, -1)$. -/
def oddConjMatrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (oddSignVec R)
/-- Explicit diagonal form of $c_{\mathrm{odd}}$. -/
theorem oddConjMatrix_eq_diagonal (R : Type*) [CommRing R] :
    oddConjMatrix R = Matrix.diagonal (oddSignVec R) ∧
      oddSignVec R 0 = 1 ∧ oddSignVec R 2 = -1 := ⟨rfl, rfl, rfl⟩
/-- Symmetry $c_{\mathrm{odd}}^T = c_{\mathrm{odd}}$. -/
@[scoped simp] theorem oddConjMatrix_transpose (R : Type*) [CommRing R] :
    (oddConjMatrix R)ᵀ = oddConjMatrix R := Matrix.diagonal_transpose (oddSignVec R)
/-- Involution law $c_{\mathrm{odd}}^2 = I_4$. -/
@[scoped simp] theorem oddConjMatrix_sq (R : Type*) [CommRing R] :
    oddConjMatrix R * oddConjMatrix R = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  all_goals fin_cases j
  all_goals simp [oddConjMatrix, oddSignVec]
/-- Determinant law $\det(c_{\mathrm{odd}}) = 1$. -/
theorem oddConjMatrix_det (R : Type*) [CommRing R] : (oddConjMatrix R).det = 1 := by
  rw [oddConjMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [oddSignVec]
/-- Odd similitude law: $c_{\mathrm{odd}}^T J_{\mathrm{blk}} c_{\mathrm{odd}} =
-J_{\mathrm{blk}}$. -/
theorem oddConjMatrix_similitude (R : Type*) [CommRing R] :
    (oddConjMatrix R)ᵀ * blockSymplecticJ R * oddConjMatrix R = -blockSymplecticJ R := by
  rw [oddConjMatrix_transpose]
  ext i j
  rw [oddConjMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i
  all_goals fin_cases j
  all_goals simp [oddSignVec, blockSymplecticJ]
/-- Anticommutation $c_{\mathrm{odd}} J_{\mathrm{blk}} = -J_{\mathrm{blk}} c_{\mathrm{odd}}$. -/
theorem oddConjMatrix_anticomm_J (R : Type*) [CommRing R] :
    oddConjMatrix R * blockSymplecticJ R = -(blockSymplecticJ R * oddConjMatrix R) ∧
      ∀ X : Matrix (Fin 4) (Fin 4) R,
        (oddConjMatrix R * X * oddConjMatrix R)ᵀ * blockSymplecticJ R +
          blockSymplecticJ R * (oddConjMatrix R * X * oddConjMatrix R) =
          -(oddConjMatrix R * (Xᵀ * blockSymplecticJ R + blockSymplecticJ R * X) *
            oddConjMatrix R) := by
  have hsim := oddConjMatrix_similitude R
  rw [oddConjMatrix_transpose] at hsim
  have hanti : oddConjMatrix R * blockSymplecticJ R = -(blockSymplecticJ R * oddConjMatrix R) := by
    calc oddConjMatrix R * blockSymplecticJ R
      _ = (oddConjMatrix R * blockSymplecticJ R * oddConjMatrix R) * oddConjMatrix R := by
          rw [mul_assoc, oddConjMatrix_sq, mul_one]
      _ = -(blockSymplecticJ R * oddConjMatrix R) := by rw [hsim, neg_mul]
  refine ⟨hanti, fun X ↦ ?_⟩
  have hsymm : blockSymplecticJ R * oddConjMatrix R = -(oddConjMatrix R * blockSymplecticJ R) := by
    rw [hanti, neg_neg]
  have h1 : (oddConjMatrix R * X * oddConjMatrix R)ᵀ * blockSymplecticJ R =
      -(oddConjMatrix R * (Xᵀ * blockSymplecticJ R) * oddConjMatrix R) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, oddConjMatrix_transpose]
    calc oddConjMatrix R * (Xᵀ * oddConjMatrix R) * blockSymplecticJ R
      _ = oddConjMatrix R * Xᵀ * (oddConjMatrix R * blockSymplecticJ R) := by noncomm_ring
      _ = -(oddConjMatrix R * (Xᵀ * blockSymplecticJ R) * oddConjMatrix R) := by
          rw [hanti]
          noncomm_ring
  have h2 : blockSymplecticJ R * (oddConjMatrix R * X * oddConjMatrix R) =
      -(oddConjMatrix R * (blockSymplecticJ R * X) * oddConjMatrix R) := by
    calc blockSymplecticJ R * (oddConjMatrix R * X * oddConjMatrix R)
      _ = (blockSymplecticJ R * oddConjMatrix R) * X * oddConjMatrix R := by noncomm_ring
      _ = -(oddConjMatrix R * (blockSymplecticJ R * X) * oddConjMatrix R) := by
          rw [hsymm]
          noncomm_ring
  rw [h1, h2]
  noncomm_ring
/-- Stability of $\mathfrak{sp}_4(k)$ under conjugation by $c_{\mathrm{odd}}$. -/
theorem conj_mem_sp4BlockSubmodule {k : Type*} [Field k] {X : Matrix (Fin 4) (Fin 4) k}
    (hX : X ∈ sp4BlockSubmodule k) :
    oddConjMatrix k * X * oddConjMatrix k ∈ sp4BlockSubmodule k := by
  rw [mem_sp4BlockSubmodule_iff] at hX ⊢
  rw [(oddConjMatrix_anticomm_J k).2 X, hX, mul_zero, zero_mul, neg_zero]
/-- Adjoint linear involution $\mathrm{Ad}(c_{\mathrm{odd}}) \in \mathrm{End}_k(\mathfrak{sp}_4(k))$
sending $X \mapsto c_{\mathrm{odd}} X c_{\mathrm{odd}}$. -/
def oddConjAdjoint (k : Type*) [Field k] : Module.End k (sp4BlockSubmodule k) where
  toFun x := ⟨oddConjMatrix k * x.1 * oddConjMatrix k, conj_mem_sp4BlockSubmodule x.2⟩
  map_add' x y := Subtype.ext (by
    change oddConjMatrix k * (x.1 + y.1) * oddConjMatrix k =
      oddConjMatrix k * x.1 * oddConjMatrix k + oddConjMatrix k * y.1 * oddConjMatrix k
    noncomm_ring)
  map_smul' c x := Subtype.ext (by
    change oddConjMatrix k * (c • x.1) * oddConjMatrix k =
      c • (oddConjMatrix k * x.1 * oddConjMatrix k)
    rw [mul_smul_comm, smul_mul_assoc])
/-- Underlying matrix coercion of $\mathrm{Ad}(c_{\mathrm{odd}})$. -/
@[scoped simp] theorem oddConjAdjoint_coe {k : Type*} [Field k] (x : sp4BlockSubmodule k) :
    ((oddConjAdjoint k x : sp4BlockSubmodule k) : Matrix (Fin 4) (Fin 4) k) =
      oddConjMatrix k * x.1 * oddConjMatrix k := rfl
/-- Pointwise involution law for $\mathrm{Ad}(c_{\mathrm{odd}})$ on $\mathfrak{sp}_4(k)$. -/
@[scoped simp] theorem oddConjAdjoint_apply_self {k : Type*} [Field k] (x : sp4BlockSubmodule k) :
    oddConjAdjoint k (oddConjAdjoint k x) = x := by
  apply Subtype.ext
  change oddConjMatrix k * (oddConjMatrix k * x.1 * oddConjMatrix k) * oddConjMatrix k = x.1
  have h : oddConjMatrix k * (oddConjMatrix k * x.1 * oddConjMatrix k) * oddConjMatrix k =
      (oddConjMatrix k * oddConjMatrix k) * x.1 * (oddConjMatrix k * oddConjMatrix k) := by
    noncomm_ring
  rw [h, oddConjMatrix_sq, one_mul, mul_one]
/-- Operator involution law $\mathrm{Ad}(c_{\mathrm{odd}}) \circ \mathrm{Ad}(c_{\mathrm{odd}}) =
\mathrm{id}$. -/
@[scoped simp] theorem oddConjAdjoint_comp_self (k : Type*) [Field k] :
    oddConjAdjoint k ∘ₗ oddConjAdjoint k = LinearMap.id :=
  LinearMap.ext oddConjAdjoint_apply_self
/-- Extension of $\mathrm{Ad}(c_{\mathrm{odd}})$ to $\mathfrak{gsp}_4(k)$. -/
def gsp4OddConjAdjoint (k : Type*) [Field k] : Module.End k (gsp4BlockSubmodule k) where
  toFun x := ⟨oddConjMatrix k * x.1 * oddConjMatrix k, by
    rcases x.2 with ⟨μ, hμ⟩
    have hsim := oddConjMatrix_similitude k
    rw [oddConjMatrix_transpose] at hsim
    exact ⟨μ, by
      rw [(oddConjMatrix_anticomm_J k).2 x.1, hμ, mul_smul_comm, smul_mul_assoc, hsim,
        smul_neg, neg_neg]⟩⟩
  map_add' x y := Subtype.ext (by
    change oddConjMatrix k * (x.1 + y.1) * oddConjMatrix k =
      oddConjMatrix k * x.1 * oddConjMatrix k + oddConjMatrix k * y.1 * oddConjMatrix k
    noncomm_ring)
  map_smul' c x := Subtype.ext (by
    change oddConjMatrix k * (c • x.1) * oddConjMatrix k =
      c • (oddConjMatrix k * x.1 * oddConjMatrix k)
    rw [mul_smul_comm, smul_mul_assoc])
/-- Operator involution law for $\mathrm{Ad}(c_{\mathrm{odd}})$ on $\mathfrak{gsp}_4(k)$. -/
@[scoped simp] theorem gsp4OddConjAdjoint_comp_self (k : Type*) [Field k] :
    gsp4OddConjAdjoint k ∘ₗ gsp4OddConjAdjoint k = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
  change oddConjMatrix k * (oddConjMatrix k * x.1 * oddConjMatrix k) * oddConjMatrix k = x.1
  have h : oddConjMatrix k * (oddConjMatrix k * x.1 * oddConjMatrix k) * oddConjMatrix k =
      (oddConjMatrix k * oddConjMatrix k) * x.1 * (oddConjMatrix k * oddConjMatrix k) := by
    noncomm_ring
  rw [h, oddConjMatrix_sq, one_mul, mul_one]
/-- Cyclotomic-twisted dual adjoint involution $-\mathrm{Ad}(c_{\mathrm{odd}})$ on
$\mathfrak{sp}_4(k)(1)$. -/
def sp4CyclotomicDualAdjoint (k : Type*) [Field k] : Module.End k (sp4BlockSubmodule k) where
  toFun x := -oddConjAdjoint k x
  map_add' x y := by simp [neg_add_rev, add_comm]
  map_smul' c x := by simp
/-- Involution law for $-\mathrm{Ad}(c_{\mathrm{odd}})$ on $\mathfrak{sp}_4(k)(1)$. -/
@[scoped simp] theorem sp4CyclotomicDualAdjoint_comp_self (k : Type*) [Field k] :
    sp4CyclotomicDualAdjoint k ∘ₗ sp4CyclotomicDualAdjoint k = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp [sp4CyclotomicDualAdjoint]
/-! ### 3. Adjoint Eigensubmodules, Projectors, Dimensions, and Trace -/
private theorem is_compl_ker_invol {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] (f : Module.End k V) (hf : f ∘ₗ f = LinearMap.id) :
    IsCompl (LinearMap.ker (f - LinearMap.id)) (LinearMap.ker (f + LinearMap.id)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, Submodule.mem_bot]
    refine ⟨?_, fun h0 ↦ by simp [h0]⟩
    rintro ⟨hp, hm⟩
    have hfx : f x = x := sub_eq_zero.mp hp
    rw [hfx, ← two_smul k x] at hm
    exact (smul_eq_zero.mp hm).resolve_left two_ne_zero
  · ext x
    simp only [Submodule.mem_top, iff_true]
    have hinv : f (f x) = x := LinearMap.congr_fun hf x
    have hxp : (2 : k)⁻¹ • (x + f x) ∈ LinearMap.ker (f - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hinv,
        add_comm, sub_self]
    have hxm : (2 : k)⁻¹ • (x - f x) ∈ LinearMap.ker (f + LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hinv,
        ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    have hsum : (2 : k)⁻¹ • (x + f x) + (2 : k)⁻¹ • (x - f x) = x := by
      rw [← smul_add]
      have h2x : (x + f x) + (x - f x) = (2 : k) • x := by
        rw [two_smul]
        abel
      rw [h2x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hxp hxm
/-- The $+1$-eigensubmodule $\mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = +1}$. -/
def sp4OddPlusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (oddConjAdjoint k - LinearMap.id)
/-- The $-1$-eigensubmodule $\mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = -1}$. -/
def sp4OddMinusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (oddConjAdjoint k + LinearMap.id)
/-- Explicit $+1$-projector $\Pi_+ = \frac{1}{2}(I + \mathrm{Ad}(c_{\mathrm{odd}}))$. -/
noncomputable def oddPlusProjector (k : Type*) [Field k] [CharZero k] :
    Module.End k (sp4BlockSubmodule k) where
  toFun x := (2 : k)⁻¹ • (x + oddConjAdjoint k x)
  map_add' x y := by
    apply MulAction.injective₀ (two_ne_zero (α := k))
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := k)), one_smul, map_add]
    abel
  map_smul' c x := by
    rw [map_smul, ← smul_add, smul_comm]
    rfl
/-- Explicit $-1$-projector $\Pi_- = \frac{1}{2}(I - \mathrm{Ad}(c_{\mathrm{odd}}))$. -/
noncomputable def oddMinusProjector (k : Type*) [Field k] [CharZero k] :
    Module.End k (sp4BlockSubmodule k) where
  toFun x := (2 : k)⁻¹ • (x - oddConjAdjoint k x)
  map_add' x y := by
    apply MulAction.injective₀ (two_ne_zero (α := k))
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := k)), one_smul, map_add]
    abel
  map_smul' c x := by
    rw [map_smul, ← smul_sub, smul_comm]
    rfl
/-- Image membership and idempotence of $\Pi_+$. -/
theorem oddPlusProjector_mem_and_idem {k : Type*} [Field k] [CharZero k]
    (x : sp4BlockSubmodule k) :
    oddPlusProjector k x ∈ sp4OddPlusSubmodule k ∧
      oddPlusProjector k (oddPlusProjector k x) = oddPlusProjector k x := by
  have hfix : oddConjAdjoint k (oddPlusProjector k x) = oddPlusProjector k x := by
    change oddConjAdjoint k ((2 : k)⁻¹ • (x + oddConjAdjoint k x)) =
      (2 : k)⁻¹ • (x + oddConjAdjoint k x)
    rw [map_smul, map_add, oddConjAdjoint_apply_self, add_comm]
  refine ⟨sub_eq_zero.mpr hfix, ?_⟩
  change (2 : k)⁻¹ • (oddPlusProjector k x + oddConjAdjoint k (oddPlusProjector k x)) =
    oddPlusProjector k x
  rw [hfix, ← two_smul k (oddPlusProjector k x), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Image membership and idempotence of $\Pi_-$. -/
theorem oddMinusProjector_mem_and_idem {k : Type*} [Field k] [CharZero k]
    (x : sp4BlockSubmodule k) :
    oddMinusProjector k x ∈ sp4OddMinusSubmodule k ∧
      oddMinusProjector k (oddMinusProjector k x) = oddMinusProjector k x := by
  have hfix : oddConjAdjoint k (oddMinusProjector k x) = -oddMinusProjector k x := by
    change oddConjAdjoint k ((2 : k)⁻¹ • (x - oddConjAdjoint k x)) =
      -((2 : k)⁻¹ • (x - oddConjAdjoint k x))
    rw [map_smul, map_sub, oddConjAdjoint_apply_self, ← neg_sub x (oddConjAdjoint k x), smul_neg]
  refine ⟨add_eq_zero_iff_eq_neg.mpr hfix, ?_⟩
  change (2 : k)⁻¹ • (oddMinusProjector k x - oddConjAdjoint k (oddMinusProjector k x)) =
    oddMinusProjector k x
  rw [hfix, sub_neg_eq_add, ← two_smul k (oddMinusProjector k x), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Resolution of the identity $\Pi_+ + \Pi_- = I$ and orthogonality $\Pi_+ \circ \Pi_- = 0$. -/
theorem oddPlus_add_oddMinus_projector {k : Type*} [Field k] [CharZero k]
    (x : sp4BlockSubmodule k) :
    oddPlusProjector k x + oddMinusProjector k x = x ∧
      oddPlusProjector k (oddMinusProjector k x) = 0 := by
  refine ⟨?_, ?_⟩
  · change (2 : k)⁻¹ • (x + oddConjAdjoint k x) + (2 : k)⁻¹ • (x - oddConjAdjoint k x) = x
    rw [← smul_add]
    have hsum : (x + oddConjAdjoint k x) + (x - oddConjAdjoint k x) = (2 : k) • x := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · have hfix : oddConjAdjoint k (oddMinusProjector k x) = -oddMinusProjector k x :=
      add_eq_zero_iff_eq_neg.mp (oddMinusProjector_mem_and_idem x).1
    change (2 : k)⁻¹ • (oddMinusProjector k x + oddConjAdjoint k (oddMinusProjector k x)) = 0
    rw [hfix, add_neg_cancel, smul_zero]
/-- Complementary eigensubmodule decomposition of $\mathfrak{sp}_4(k)$. -/
theorem isCompl_sp4OddPlus_sp4OddMinus (k : Type*) [Field k] [CharZero k] :
    IsCompl (sp4OddPlusSubmodule k) (sp4OddMinusSubmodule k) :=
  is_compl_ker_invol (oddConjAdjoint k) (oddConjAdjoint_comp_self k)
private theorem zero_of_neg_eq {k : Type*} [Field k] [CharZero k] {a : k} (h : -a = a) : a = 0 :=
  (mul_eq_zero.mp (show (2 : k) * a = 0 by linear_combination -h)).resolve_left two_ne_zero
/-- Explicit $k$-linear isomorphism $k^4 \simeq_k \mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = +1}$. -/
def sp4OddPlusEquivFin4 (k : Type*) [Field k] [CharZero k] :
    (Fin 4 → k) ≃ₗ[k] sp4OddPlusSubmodule k where
  toFun v := ⟨⟨sp4FromBlocks (Matrix.of fun i j ↦ match i, j with
        | 0, 0 => v 0 | 0, 1 => v 1 | 1, 0 => v 2 | 1, 1 => v 3) 0 0,
      (sp4FromBlocks_mem_iff _ 0 0).mpr ⟨Matrix.transpose_zero, Matrix.transpose_zero⟩⟩, by
      apply sub_eq_zero.mpr
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      rw [oddConjAdjoint_coe, oddConjMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i
      all_goals fin_cases j
      all_goals simp [oddSignVec, sp4FromBlocks]⟩
  map_add' u v := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply, sp4FromBlocks,
      Matrix.of_apply, Matrix.zero_apply]
    all_goals ring
  map_smul' c v := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [SetLike.val_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, sp4FromBlocks, Matrix.of_apply, Matrix.zero_apply]
    all_goals ring
  invFun x := ![x.1.1 0 0, x.1.1 0 1, x.1.1 1 0, x.1.1 1 1]
  left_inv v := by
    ext i
    fin_cases i
    all_goals simp [sp4FromBlocks]
  right_inv x := by
    rcases x with ⟨⟨X, hX⟩, hfix⟩
    rcases sp4_entry_rels hX with ⟨_, h22, h23, h32, h33⟩
    have hmat : Matrix.diagonal (oddSignVec k) * X * Matrix.diagonal (oddSignVec k) = X :=
      congr_arg Subtype.val (sub_eq_zero.mp hfix)
    have hz (i j : Fin 4) (hd : oddSignVec k i * oddSignVec k j = -1) : 0 = X i j := by
      have hij := congrArg (fun Z ↦ Z i j) hmat
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have h2 : (2 : k) * X i j = 0 := by linear_combination X i j * hd - hij
      exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero).symm
    have h0 : X 0 2 = 0 ∧ X 0 3 = 0 ∧ X 1 2 = 0 ∧ X 1 3 = 0 ∧
        X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 3 0 = 0 ∧ X 3 1 = 0 :=
      ⟨(hz 0 2 (by simp [oddSignVec])).symm, (hz 0 3 (by simp [oddSignVec])).symm,
        (hz 1 2 (by simp [oddSignVec])).symm, (hz 1 3 (by simp [oddSignVec])).symm,
        (hz 2 0 (by simp [oddSignVec])).symm, (hz 2 1 (by simp [oddSignVec])).symm,
        (hz 3 0 (by simp [oddSignVec])).symm, (hz 3 1 (by simp [oddSignVec])).symm⟩
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4FromBlocks, h22, h23, h32, h33, h0]
/-- Dimension $\dim_k \mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = +1} = 4$. -/
theorem finrank_sp4OddPlusSubmodule (k : Type*) [Field k] [CharZero k] :
    FiniteDimensional k (sp4OddPlusSubmodule k) ∧ Module.finrank k (sp4OddPlusSubmodule k) = 4 :=
  ⟨inferInstance, by rw [(sp4OddPlusEquivFin4 k).symm.finrank_eq, Module.finrank_fin_fun]⟩
/-- Explicit $k$-linear isomorphism $k^6 \simeq_k \mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = -1}$. -/
def sp4OddMinusEquivFin6 (k : Type*) [Field k] [CharZero k] :
    (Fin 6 → k) ≃ₗ[k] sp4OddMinusSubmodule k where
  toFun w := ⟨⟨sp4FromBlocks 0
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => w 0 | 0, 1 => w 1 | 1, 0 => w 1 | 1, 1 => w 2)
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => w 3 | 0, 1 => w 4 | 1, 0 => w 4 | 1, 1 => w 5), by
      exact (sp4FromBlocks_mem_iff _ _ _).mpr ⟨Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals rfl, Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals rfl⟩⟩, by
      apply add_eq_zero_iff_eq_neg.mpr
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      rw [oddConjAdjoint_coe, Submodule.coe_neg, Matrix.neg_apply, oddConjMatrix,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i
      all_goals fin_cases j
      all_goals simp [oddSignVec, sp4FromBlocks]⟩
  map_add' u w := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply, sp4FromBlocks,
      Matrix.of_apply, Matrix.zero_apply]
    all_goals ring
  map_smul' c w := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [SetLike.val_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, sp4FromBlocks, Matrix.of_apply, Matrix.zero_apply]
    all_goals ring
  invFun x := ![x.1.1 0 2, x.1.1 0 3, x.1.1 1 3, x.1.1 2 0, x.1.1 2 1, x.1.1 3 1]
  left_inv w := by
    ext i
    fin_cases i
    all_goals simp [sp4FromBlocks]
  right_inv x := by
    rcases x with ⟨⟨X, hX⟩, hneg⟩
    rcases sp4_entry_rels hX with ⟨⟨hB, hC⟩, _⟩
    have hmat : Matrix.diagonal (oddSignVec k) * X * Matrix.diagonal (oddSignVec k) = -X :=
      congr_arg Subtype.val (add_eq_zero_iff_eq_neg.mp hneg)
    have hz (i j : Fin 4) (hd : oddSignVec k i * oddSignVec k j = 1) : 0 = X i j := by
      have hij := congrArg (fun Z ↦ Z i j) hmat
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at hij
      have h2 : (2 : k) * X i j = 0 := by linear_combination hij - X i j * hd
      exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero).symm
    have h0 : X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 0 ∧
        X 2 2 = 0 ∧ X 2 3 = 0 ∧ X 3 2 = 0 ∧ X 3 3 = 0 :=
      ⟨(hz 0 0 (by simp [oddSignVec])).symm, (hz 0 1 (by simp [oddSignVec])).symm,
        (hz 1 0 (by simp [oddSignVec])).symm, (hz 1 1 (by simp [oddSignVec])).symm,
        (hz 2 2 (by simp [oddSignVec])).symm, (hz 2 3 (by simp [oddSignVec])).symm,
        (hz 3 2 (by simp [oddSignVec])).symm, (hz 3 3 (by simp [oddSignVec])).symm⟩
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4FromBlocks, hB, hC, h0]
/-- Dimension $\dim_k \mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = -1} = 6$. -/
theorem finrank_sp4OddMinusSubmodule (k : Type*) [Field k] [CharZero k] :
    FiniteDimensional k (sp4OddMinusSubmodule k) ∧
      Module.finrank k (sp4OddMinusSubmodule k) = 6 :=
  ⟨inferInstance, by rw [(sp4OddMinusEquivFin6 k).symm.finrank_eq, Module.finrank_fin_fun]⟩
/-- Explicit $10$-parameter eigen-coordinate isomorphism
$(\mathrm{Fin}\,4 \oplus \mathrm{Fin}\,6 \to k) \simeq_k \mathfrak{sp}_4(k)$. -/
def sp4EigenCoordEquiv (k : Type*) [Field k] :
    (Fin 4 ⊕ Fin 6 → k) ≃ₗ[k] sp4BlockSubmodule k where
  toFun f := ⟨sp4FromBlocks
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => f (Sum.inl 0) | 0, 1 => f (Sum.inl 1)
          | 1, 0 => f (Sum.inl 2) | 1, 1 => f (Sum.inl 3))
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => f (Sum.inr 0) | 0, 1 => f (Sum.inr 1)
          | 1, 0 => f (Sum.inr 1) | 1, 1 => f (Sum.inr 2))
        (Matrix.of fun i j ↦ match i, j with
          | 0, 0 => f (Sum.inr 3) | 0, 1 => f (Sum.inr 4)
          | 1, 0 => f (Sum.inr 4) | 1, 1 => f (Sum.inr 5)), by
      exact (sp4FromBlocks_mem_iff _ _ _).mpr ⟨Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals rfl, Matrix.ext fun i j ↦ by
        fin_cases i
        all_goals fin_cases j
        all_goals rfl⟩⟩
  map_add' f g := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply, sp4FromBlocks,
      Matrix.of_apply]
    all_goals ring
  map_smul' c f := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [SetLike.val_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, sp4FromBlocks, Matrix.of_apply]
    all_goals ring
  invFun x := Sum.elim ![x.1 0 0, x.1 0 1, x.1 1 0, x.1 1 1]
      ![x.1 0 2, x.1 0 3, x.1 1 3, x.1 2 0, x.1 2 1, x.1 3 1]
  left_inv f := by
    ext s
    rcases s with i | j
    · fin_cases i
      all_goals simp [sp4FromBlocks]
    · fin_cases j
      all_goals simp [sp4FromBlocks]
  right_inv x := by
    rcases x with ⟨X, hX⟩
    rcases sp4_entry_rels hX with ⟨⟨hB, hC⟩, h22, h23, h32, h33⟩
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4FromBlocks, hB, hC, h22, h23, h32, h33]
/-- Total dimension theorem: $\dim_k \mathfrak{sp}_4(k) = 4 + 6 = 10$. -/
theorem finrank_sp4BlockSubmodule (k : Type*) [Field k] [CharZero k] :
    FiniteDimensional k (sp4BlockSubmodule k) ∧ Module.finrank k (sp4BlockSubmodule k) = 10 ∧
      Module.finrank k (sp4OddPlusSubmodule k) + Module.finrank k (sp4OddMinusSubmodule k) =
        Module.finrank k (sp4BlockSubmodule k) := by
  have hdim : Module.finrank k (sp4BlockSubmodule k) = 10 := by
    rw [(sp4EigenCoordEquiv k).symm.finrank_eq, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  refine ⟨inferInstance, hdim, ?_⟩
  rw [(finrank_sp4OddPlusSubmodule k).2, (finrank_sp4OddMinusSubmodule k).2, hdim]
/-- Eigenbasis of $\mathfrak{sp}_4(k)$ indexed by $\mathrm{Fin}\,4 \oplus \mathrm{Fin}\,6$. -/
noncomputable def sp4EigenBasis (k : Type*) [Field k] :
    Module.Basis (Fin 4 ⊕ Fin 6) k (sp4BlockSubmodule k) :=
  Module.Basis.ofEquivFun (sp4EigenCoordEquiv k).symm
/-- Adjoint trace formula:
$\mathrm{tr}(\mathrm{Ad}(c_{\mathrm{odd}})|_{\mathfrak{sp}_4(k)}) = -2$. -/
theorem trace_oddConjAdjoint_eq_neg_two (k : Type*) [Field k] :
    LinearMap.trace k (sp4BlockSubmodule k) (oddConjAdjoint k) = -2 ∧
      (sp4EigenCoordEquiv k).symm (sp4EigenBasis k (Sum.inl 0)) (Sum.inl 0) = 1 := by
  refine ⟨?_, by simp [sp4EigenBasis]⟩
  rw [LinearMap.trace_eq_matrix_trace k (sp4EigenBasis k) (oddConjAdjoint k), Matrix.trace]
  simp only [Matrix.diag, Fintype.sum_sum_type]
  have hplus (i : Fin 4) :
      LinearMap.toMatrix (sp4EigenBasis k) (sp4EigenBasis k) (oddConjAdjoint k)
        (Sum.inl i) (Sum.inl i) = 1 := by
    rw [LinearMap.toMatrix_apply]
    simp only [sp4EigenBasis, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
      LinearEquiv.symm_symm]
    have hact : oddConjAdjoint k ((sp4EigenCoordEquiv k) (Pi.single (Sum.inl i) 1)) =
        (sp4EigenCoordEquiv k) (Pi.single (Sum.inl i) 1) := by
      refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
      rw [oddConjAdjoint_coe, oddConjMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases a
      all_goals fin_cases b
      all_goals simp [oddSignVec, sp4EigenCoordEquiv, sp4FromBlocks]
    rw [hact, LinearEquiv.symm_apply_apply, Pi.single_eq_same]
  have hminus (j : Fin 6) :
      LinearMap.toMatrix (sp4EigenBasis k) (sp4EigenBasis k) (oddConjAdjoint k)
        (Sum.inr j) (Sum.inr j) = -1 := by
    rw [LinearMap.toMatrix_apply]
    simp only [sp4EigenBasis, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
      LinearEquiv.symm_symm]
    have hact : oddConjAdjoint k ((sp4EigenCoordEquiv k) (Pi.single (Sum.inr j) 1)) =
        -(sp4EigenCoordEquiv k) (Pi.single (Sum.inr j) 1) := by
      refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
      rw [oddConjAdjoint_coe, Submodule.coe_neg, Matrix.neg_apply, oddConjMatrix,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases a
      all_goals fin_cases b
      all_goals simp [oddSignVec, sp4EigenCoordEquiv, sp4FromBlocks]
    rw [hact, map_neg, LinearEquiv.symm_apply_apply]
    simp
  simp only [hplus, hminus, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num
/-- The $+1$-eigensubmodule $\mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = +1}$. -/
def gsp4OddPlusSubmodule (k : Type*) [Field k] : Submodule k (gsp4BlockSubmodule k) :=
  LinearMap.ker (gsp4OddConjAdjoint k - LinearMap.id)
/-- The $-1$-eigensubmodule $\mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = -1}$. -/
def gsp4OddMinusSubmodule (k : Type*) [Field k] : Submodule k (gsp4BlockSubmodule k) :=
  LinearMap.ker (gsp4OddConjAdjoint k + LinearMap.id)
/-- Direct-sum isomorphism $\mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = +1} \times k \simeq_k
\mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = +1}$ via $I_4$. -/
noncomputable def gsp4OddPlusEquivProd (k : Type*) [Field k] [CharZero k] :
    (sp4OddPlusSubmodule k × k) ≃ₗ[k] gsp4OddPlusSubmodule k where
  toFun p := ⟨⟨p.1.1.1 + p.2 • (1 : Matrix (Fin 4) (Fin 4) k),
      (gsp4BlockSubmodule k).add_mem ((sp4_le_and_one_mem_gsp4 k).1 p.1.1.2)
        ((gsp4BlockSubmodule k).smul_mem p.2 (sp4_le_and_one_mem_gsp4 k).2)⟩, by
      apply sub_eq_zero.mpr
      apply Subtype.ext
      have hp : oddConjMatrix k * p.1.1.1 * oddConjMatrix k = p.1.1.1 :=
        congr_arg Subtype.val (sub_eq_zero.mp p.1.2)
      change oddConjMatrix k * (p.1.1.1 + p.2 • 1) * oddConjMatrix k = p.1.1.1 + p.2 • 1
      rw [mul_add, add_mul, hp, mul_smul_comm, smul_mul_assoc, mul_one, oddConjMatrix_sq]⟩
  map_add' p q := Subtype.ext (Subtype.ext (by
    change (p.1.1.1 + q.1.1.1) + (p.2 + q.2) • (1 : Matrix (Fin 4) (Fin 4) k) =
      (p.1.1.1 + p.2 • 1) + (q.1.1.1 + q.2 • 1)
    rw [add_smul]
    abel))
  map_smul' c p := Subtype.ext (Subtype.ext (by
    change c • p.1.1.1 + (c * p.2) • (1 : Matrix (Fin 4) (Fin 4) k) = c • (p.1.1.1 + p.2 • 1)
    rw [smul_add, mul_smul]))
  invFun x := (⟨⟨x.1.1 - ((2 : k)⁻¹ * (x.1.1 0 0 + x.1.1 2 2)) • 1, by
      rcases x.1.2 with ⟨μ, hμ⟩
      have h02 : x.1.1 0 0 + x.1.1 2 2 = μ := by
        simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ] using
          congrArg (fun Z ↦ Z 0 2) hμ
      have hs : (2 : k) * ((2 : k)⁻¹ * (x.1.1 0 0 + x.1.1 2 2)) = μ := by
        rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
        linear_combination h02
      rw [mem_sp4BlockSubmodule_iff, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      have hcomb (r : k) : x.1.1ᵀ * blockSymplecticJ k - r • blockSymplecticJ k +
          (blockSymplecticJ k * x.1.1 - r • blockSymplecticJ k) =
          (x.1.1ᵀ * blockSymplecticJ k + blockSymplecticJ k * x.1.1) -
            ((2 : k) * r) • blockSymplecticJ k := by
        rw [mul_smul, two_smul]
        abel
      rw [hcomb, hμ, hs, sub_self]⟩, by
      apply sub_eq_zero.mpr
      apply Subtype.ext
      have hx : oddConjMatrix k * x.1.1 * oddConjMatrix k = x.1.1 :=
        congr_arg Subtype.val (sub_eq_zero.mp x.2)
      change oddConjMatrix k * (x.1.1 - _ • 1) * oddConjMatrix k = x.1.1 - _ • 1
      rw [mul_sub, sub_mul, hx, mul_smul_comm, smul_mul_assoc, mul_one, oddConjMatrix_sq]⟩,
      (2 : k)⁻¹ * (x.1.1 0 0 + x.1.1 2 2))
  left_inv p := by
    rcases sp4_entry_rels p.1.1.2 with ⟨_, h22, _, _, _⟩
    have hs : (2 : k)⁻¹ * ((p.1.1.1 + p.2 • (1 : Matrix (Fin 4) (Fin 4) k)) 0 0 +
        (p.1.1.1 + p.2 • (1 : Matrix (Fin 4) (Fin 4) k)) 2 2) = p.2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        h22]
      have h2 : (2 : k) ≠ 0 := two_ne_zero
      field_simp [h2]
      ring
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) hs
    dsimp only
    rw [hs, add_sub_cancel_right]
  right_inv x := Subtype.ext (Subtype.ext (by simp only [sub_add_cancel]))
/-- Isomorphism $\mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = -1} \simeq_k
\mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = -1}$. -/
def sp4OddMinusEquivGsp4Minus (k : Type*) [Field k] [CharZero k] :
    sp4OddMinusSubmodule k ≃ₗ[k] gsp4OddMinusSubmodule k where
  toFun x := ⟨⟨x.1.1, (sp4_le_and_one_mem_gsp4 k).1 x.1.2⟩, by
    have hm : oddConjAdjoint k x.1 + x.1 = 0 := x.2
    have hval : oddConjMatrix k * x.1.1 * oddConjMatrix k = -x.1.1 :=
      congr_arg Subtype.val (add_eq_zero_iff_eq_neg.mp hm)
    exact add_eq_zero_iff_eq_neg.mpr (Subtype.ext hval)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1.1, by
      have hm : gsp4OddConjAdjoint k y.1 + y.1 = 0 := y.2
      have hmat : Matrix.diagonal (oddSignVec k) * y.1.1 * Matrix.diagonal (oddSignVec k) =
          -y.1.1 := congr_arg Subtype.val (add_eq_zero_iff_eq_neg.mp hm)
      have h00 : y.1.1 0 0 = 0 := by
        have h : y.1.1 0 0 = -y.1.1 0 0 := by
          simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, oddSignVec] using
            congrArg (fun Z ↦ Z 0 0) hmat
        exact (mul_eq_zero.mp
          (show (2 : k) * y.1.1 0 0 = 0 by linear_combination h)).resolve_left two_ne_zero
      have h22 : y.1.1 2 2 = 0 := by
        have h : y.1.1 2 2 = -y.1.1 2 2 := by
          simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, oddSignVec] using
            congrArg (fun Z ↦ Z 2 2) hmat
        exact (mul_eq_zero.mp
          (show (2 : k) * y.1.1 2 2 = 0 by linear_combination h)).resolve_left two_ne_zero
      rcases y.1.2 with ⟨μ, hμ⟩
      have h02 : 0 = μ := by
        simpa [Matrix.mul_apply, Fin.sum_univ_four, blockSymplecticJ, h00, h22] using
          congrArg (fun Z ↦ Z 0 2) hμ
      rw [mem_sp4BlockSubmodule_iff, hμ, ← h02, zero_smul]⟩, by
      have hm : gsp4OddConjAdjoint k y.1 + y.1 = 0 := y.2
      have hval : oddConjMatrix k * y.1.1 * oddConjMatrix k = -y.1.1 :=
        congr_arg Subtype.val (add_eq_zero_iff_eq_neg.mp hm)
      exact add_eq_zero_iff_eq_neg.mpr (Subtype.ext hval)⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Dimensions $\dim_k \mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = +1} = 5$ and
$\dim_k \mathfrak{gsp}_4(k)^{c_{\mathrm{odd}} = -1} = 6$. -/
theorem finrank_gsp4OddSubmodules (k : Type*) [Field k] [CharZero k] :
    FiniteDimensional k (gsp4OddPlusSubmodule k) ∧ FiniteDimensional k (gsp4OddMinusSubmodule k) ∧
      Module.finrank k (gsp4OddPlusSubmodule k) = 5 ∧
      Module.finrank k (gsp4OddMinusSubmodule k) = 6 := by
  let e5 : (Fin 5 → k) ≃ₗ[k] (sp4OddPlusSubmodule k × k) :=
    { toFun := fun v ↦ (sp4OddPlusEquivFin4 k ![v 0, v 1, v 2, v 3], v 4)
      map_add' := fun u v ↦ Prod.ext (by
        dsimp only [Prod.fst_add]
        rw [← map_add]
        congr 1
        ext i
        fin_cases i
        all_goals rfl) rfl
      map_smul' := fun c v ↦ Prod.ext (by
        dsimp only [Prod.smul_fst, RingHom.id_apply]
        rw [← map_smul]
        congr 1
        ext i
        fin_cases i
        all_goals rfl) rfl
      invFun := fun p i ↦ match i with
        | 0 => (sp4OddPlusEquivFin4 k).symm p.1 0 | 1 => (sp4OddPlusEquivFin4 k).symm p.1 1
        | 2 => (sp4OddPlusEquivFin4 k).symm p.1 2 | 3 => (sp4OddPlusEquivFin4 k).symm p.1 3
        | 4 => p.2
      left_inv := fun v ↦ by
        ext i
        fin_cases i
        all_goals simp
      right_inv := fun p ↦ Prod.ext (by
        dsimp only
        have hvec : ![(sp4OddPlusEquivFin4 k).symm p.1 0, (sp4OddPlusEquivFin4 k).symm p.1 1,
            (sp4OddPlusEquivFin4 k).symm p.1 2, (sp4OddPlusEquivFin4 k).symm p.1 3] =
            (sp4OddPlusEquivFin4 k).symm p.1 := by
          ext i
          fin_cases i
          all_goals rfl
        rw [hvec, LinearEquiv.apply_symm_apply]) rfl }
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [(e5.trans (gsp4OddPlusEquivProd k)).symm.finrank_eq, Module.finrank_fin_fun]
  · rw [(sp4OddMinusEquivGsp4Minus k).symm.finrank_eq, (finrank_sp4OddMinusSubmodule k).2]
/-- Direct-sum decomposition and total dimension $\dim_k \mathfrak{gsp}_4(k) = 5 + 6 = 11$. -/
theorem finrank_gsp4BlockSubmodule (k : Type*) [Field k] [CharZero k] :
    IsCompl (gsp4OddPlusSubmodule k) (gsp4OddMinusSubmodule k) ∧
      FiniteDimensional k (gsp4BlockSubmodule k) ∧
      Module.finrank k (gsp4BlockSubmodule k) = 11 := by
  have hcpl : IsCompl (gsp4OddPlusSubmodule k) (gsp4OddMinusSubmodule k) :=
    is_compl_ker_invol (gsp4OddConjAdjoint k) (gsp4OddConjAdjoint_comp_self k)
  refine ⟨hcpl, inferInstance, ?_⟩
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (gsp4OddPlusSubmodule k) (gsp4OddMinusSubmodule k)
  rw [hcpl.sup_eq_top, hcpl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    (finrank_gsp4OddSubmodules k).2.2.1, (finrank_gsp4OddSubmodules k).2.2.2] at hsup
  exact hsup
/-- The $+1$-invariant submodule $\mathfrak{sp}_4(k)(1)^{c_{\mathrm{odd}} = +1}$. -/
def sp4DualOddPlusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (sp4CyclotomicDualAdjoint k - LinearMap.id)
/-- On $\mathfrak{sp}_4(k)(1)$, $+1$-invariants equal $\mathfrak{sp}_4(k)^{c_{\mathrm{odd}} = -1}$
of dimension $6$. -/
theorem finrank_sp4DualOddPlusSubmodule (k : Type*) [Field k] [CharZero k] :
    sp4DualOddPlusSubmodule k = sp4OddMinusSubmodule k ∧
      FiniteDimensional k (sp4DualOddPlusSubmodule k) ∧
      Module.finrank k (sp4DualOddPlusSubmodule k) = 6 := by
  have heq : sp4DualOddPlusSubmodule k = sp4OddMinusSubmodule k := by
    ext x
    simp only [sp4DualOddPlusSubmodule, sp4OddMinusSubmodule, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, sp4CyclotomicDualAdjoint]
    change -oddConjAdjoint k x - x = 0 ↔ oddConjAdjoint k x + x = 0
    rw [sub_eq_zero, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg]
  refine ⟨heq, inferInstance, ?_⟩
  rw [heq, (finrank_sp4OddMinusSubmodule k).2]
/-- The $1$-dimensional odd cyclotomic involution $x \mapsto -x$ on $k$. -/
def cyclotomicSignEnd (k : Type*) [Field k] : Module.End k k := -LinearMap.id
/-- The $+1$-invariant submodule $k(1)^{c = +1} = \{x \in k : -x = x\}$. -/
def cyclotomicFixedSubmodule (k : Type*) [Field k] : Submodule k k :=
  LinearMap.ker (cyclotomicSignEnd k - LinearMap.id)
/-- Vanishing of real invariants $h^0(\mathbb{R}, k(1)) = 0$ versus $h^0(\mathbb{R}, k) = 1$. -/
theorem finrank_cyclotomicFixedSubmodule (k : Type*) [Field k] [CharZero k] :
    cyclotomicFixedSubmodule k = ⊥ ∧ FiniteDimensional k (cyclotomicFixedSubmodule k) ∧
      Module.finrank k (cyclotomicFixedSubmodule k) = 0 ∧
      Module.finrank k (⊤ : Submodule k k) = 1 := by
  have hbot : cyclotomicFixedSubmodule k = ⊥ := by
    ext x
    simp only [cyclotomicFixedSubmodule, LinearMap.mem_ker, LinearMap.sub_apply,
      cyclotomicSignEnd, LinearMap.neg_apply, LinearMap.id_apply, Submodule.mem_bot]
    exact ⟨fun hx ↦ zero_of_neg_eq (sub_eq_zero.mp hx), fun h0 ↦ by simp [h0]⟩
  refine ⟨hbot, inferInstance, ?_, ?_⟩
  · rw [hbot, finrank_bot]
  · rw [finrank_top, Module.finrank_self]
/-! ### 4. Global Greenberg–Wiles Euler–Poincaré Balance and Limit-Weight Defect -/
/-- Pure-data summary of local $p$-adic Hodge–Tate filtration and real archimedean invariants
governing global Greenberg–Wiles Selmer numerology over a totally real field $F$. -/
structure SymplecticEulerSummary where
  /-- Degree $d = [F : \mathbb{Q}]$ of the totally real base field $F$. -/
  fieldDegree : ℕ
  /-- Local degrees $([F_v : \mathbb{Q}_p])_{v \mid p}$ at the $p$-adic places of $F$. -/
  localDegrees : List ℕ
  /-- Dimension $\dim_k \mathfrak{g}$ of the ambient adjoint Lie representation. -/
  ambientLieDim : ℕ
  /-- Dimension $\dim_k \mathrm{Fil}^0$ of the local $p$-adic Hodge–Tate filtration. -/
  localFilDim : ℕ
  /-- Dimension $\dim_k \mathfrak{g}^{c = +1}$ of real archimedean invariants per place. -/
  archPlusDim : ℕ
/-- Extensionality principle for `SymplecticEulerSummary`. -/
@[scoped ext] theorem symplecticEulerSummary_ext {s₁ s₂ : SymplecticEulerSummary}
    (hd : s₁.fieldDegree = s₂.fieldDegree) (hl : s₁.localDegrees = s₂.localDegrees)
    (ha : s₁.ambientLieDim = s₂.ambientLieDim) (hf : s₁.localFilDim = s₂.localFilDim)
    (hp : s₁.archPlusDim = s₂.archPlusDim) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only [SymplecticEulerSummary.mk.injEq]
  exact ⟨hd, hl, ha, hf, hp⟩
/-- Local $p$-adic tangent excess per unit local degree $\dim_k \mathfrak{g} -
\dim_k \mathrm{Fil}^0$. -/
def localExcessRate (s : SymplecticEulerSummary) : ℤ := (s.ambientLieDim : ℤ) - (s.localFilDim : ℤ)
/-- Total local $p$-adic tangent excess $\sum_{v \mid p} d_v (\dim_k \mathfrak{g} -
\dim_k \mathrm{Fil}^0)$. -/
def totalLocalPExcess (s : SymplecticEulerSummary) : ℤ :=
  (s.localDegrees.map fun (dv : ℕ) ↦ (dv : ℤ) * localExcessRate s).sum
/-- Total real archimedean $H^0$-dimension $d \cdot \dim_k \mathfrak{g}^{c = +1}$. -/
def totalArchInvariants (s : SymplecticEulerSummary) : ℤ :=
  (s.fieldDegree : ℤ) * (s.archPlusDim : ℤ)
/-- Global Greenberg–Wiles Selmer Euler characteristic $\chi_{\mathcal{L}}$. -/
def selmerEulerChar (s : SymplecticEulerSummary) : ℤ :=
  totalLocalPExcess s - totalArchInvariants s
/-- Calegari–Geraghty / Boxer–Calegari–Gee–Pilloni Taylor–Wiles patching defect $l_0$. -/
def patchingDefectL0 (s : SymplecticEulerSummary) : ℤ :=
  totalArchInvariants s - totalLocalPExcess s
private theorem list_sum_mul_const (l : List ℕ) (r : ℤ) :
    (l.map fun (dv : ℕ) ↦ (dv : ℤ) * r).sum = (l.sum : ℤ) * r := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.cast_add]
    ring
/-- Factorization of total local $p$-adic excess across the primes above $p$. -/
theorem totalLocalPExcess_eq_sum_mul (s : SymplecticEulerSummary) :
    totalLocalPExcess s = (s.localDegrees.sum : ℤ) * localExcessRate s ∧
      patchingDefectL0 s = -selmerEulerChar s := by
  refine ⟨list_sum_mul_const s.localDegrees (localExcessRate s), ?_⟩
  simp only [patchingDefectL0, selmerEulerChar]
  ring
/-- Degree-decomposition condition for a totally real field $F$ of degree $d \ge 1$. -/
def IsTotallyRealSplit (s : SymplecticEulerSummary) : Prop :=
  1 ≤ s.fieldDegree ∧ s.localDegrees.sum = s.fieldDegree ∧ ∀ dv ∈ s.localDegrees, 1 ≤ dv
/-- Odd regular discrete-series $\mathfrak{sp}_4$-Selmer configuration. -/
def IsOddRegularSymplectic (s : SymplecticEulerSummary) : Prop :=
  IsTotallyRealSplit s ∧ s.ambientLieDim = 10 ∧ s.localFilDim = 6 ∧ s.archPlusDim = 4
/-- Odd regular $\mathfrak{gsp}_4$-Selmer configuration with unfixed multiplier. -/
def IsOddUnfixedMultiplier (s : SymplecticEulerSummary) : Prop :=
  IsTotallyRealSplit s ∧ s.ambientLieDim = 11 ∧ s.localFilDim = 6 ∧ s.archPlusDim = 5
/-- Odd limit-of-discrete-series $\mathfrak{sp}_4$-Selmer configuration ($\dim \mathrm{Fil}^0 =
7$). -/
def IsOddLimitWeight (s : SymplecticEulerSummary) : Prop :=
  IsTotallyRealSplit s ∧ s.ambientLieDim = 10 ∧ s.localFilDim = 7 ∧ s.archPlusDim = 4
/-- Pure-data summary pairing a Selmer configuration with primal and dual Selmer dimensions. -/
structure SelmerCohortSummary where
  /-- Underlying global symplectic Selmer Euler-characteristic summary. -/
  euler : SymplecticEulerSummary
  /-- Primal Greenberg–Wiles Selmer dimension $\dim_k H^1_{\mathcal{L}}$. -/
  selmerDim : ℕ
  /-- Dual Greenberg–Wiles Selmer dimension $\dim_k H^1_{\mathcal{L}^\perp}$. -/
  dualSelmerDim : ℕ
/-- Extensionality principle for `SelmerCohortSummary`. -/
@[scoped ext] theorem selmerCohortSummary_ext {c₁ c₂ : SelmerCohortSummary}
    (he : c₁.euler = c₂.euler) (hs : c₁.selmerDim = c₂.selmerDim)
    (hd : c₁.dualSelmerDim = c₂.dualSelmerDim) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [SelmerCohortSummary.mk.injEq]
  exact ⟨he, hs, hd⟩
/-- Greenberg–Wiles Euler–Poincaré relation $\dim H^1_{\mathcal{L}} -
\dim H^1_{\mathcal{L}^\perp} = \chi_{\mathcal{L}}$. -/
def IsGreenbergWilesCohort (c : SelmerCohortSummary) : Prop :=
  (c.selmerDim : ℤ) - (c.dualSelmerDim : ℤ) = selmerEulerChar c.euler
/-- Canonical odd regular $\mathfrak{sp}_4(k)$-Selmer summary constructed from `finrank`. -/
noncomputable def mkSp4RegularSummary (k : Type*) [Field k] (d : ℕ)
    (degs : List ℕ) : SymplecticEulerSummary :=
  { fieldDegree := d, localDegrees := degs, ambientLieDim := Module.finrank k (sp4BlockSubmodule k),
    localFilDim := 6, archPlusDim := Module.finrank k (sp4OddPlusSubmodule k) }
/-- Canonical odd unfixed-multiplier $\mathfrak{gsp}_4(k)$-Selmer summary from `finrank`. -/
noncomputable def mkGsp4UnfixedSummary (k : Type*) [Field k] (d : ℕ)
    (degs : List ℕ) : SymplecticEulerSummary :=
  { fieldDegree := d, localDegrees := degs,
    ambientLieDim := Module.finrank k (gsp4BlockSubmodule k),
    localFilDim := 6, archPlusDim := Module.finrank k (gsp4OddPlusSubmodule k) }
/-- Canonical odd limit-weight $\mathfrak{sp}_4(k)$-Selmer summary ($\dim \mathrm{Fil}^0 = 7$). -/
noncomputable def mkSp4LimitSummary (k : Type*) [Field k] (d : ℕ)
    (degs : List ℕ) : SymplecticEulerSummary :=
  { fieldDegree := d, localDegrees := degs, ambientLieDim := Module.finrank k (sp4BlockSubmodule k),
    localFilDim := 7, archPlusDim := Module.finrank k (sp4OddPlusSubmodule k) }
/-- **Genestier–Tilouine Proposition 2.2.4 / Boxer–Calegari–Gee–Pilloni Lemma 7.4.1**:
$\chi_{\mathcal{L}} = 4 d - 4 d = 0$ and $l_0 = 0$. -/
theorem oddRegular_global_balance {s : SymplecticEulerSummary} (hs : IsOddRegularSymplectic s) :
    totalLocalPExcess s = 4 * (s.fieldDegree : ℤ) ∧
      totalArchInvariants s = 4 * (s.fieldDegree : ℤ) ∧
      selmerEulerChar s = 0 ∧ patchingDefectL0 s = 0 := by
  rcases hs with ⟨⟨_, hsum, _⟩, hamb, hfil, harch⟩
  rw [selmerEulerChar, patchingDefectL0, (totalLocalPExcess_eq_sum_mul s).1, hsum,
    localExcessRate, totalArchInvariants, hamb, hfil, harch]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Intrinsic global balance theorem for $\mathfrak{sp}_4(k)$ and $c_{\mathrm{odd}}$. -/
theorem mkSp4RegularSummary_balance (k : Type*) [Field k] [CharZero k] {d : ℕ}
    {degs : List ℕ} (hd : 1 ≤ d) (hsum : degs.sum = d) (hpos : ∀ dv ∈ degs, 1 ≤ dv) :
    IsTotallyRealSplit (mkSp4RegularSummary k d degs) ∧
      IsOddRegularSymplectic (mkSp4RegularSummary k d degs) ∧
      selmerEulerChar (mkSp4RegularSummary k d degs) = 0 ∧
      patchingDefectL0 (mkSp4RegularSummary k d degs) = 0 := by
  have hreg : IsOddRegularSymplectic (mkSp4RegularSummary k d degs) :=
    ⟨⟨hd, hsum, hpos⟩, (finrank_sp4BlockSubmodule k).2.1, rfl, (finrank_sp4OddPlusSubmodule k).2⟩
  exact ⟨hreg.1, hreg, (oddRegular_global_balance hreg).2.2.1,
    (oddRegular_global_balance hreg).2.2.2⟩
/-- Balanced Selmer equality $\dim H^1_{\mathcal{L}} = \dim H^1_{\mathcal{L}^\perp}$. -/
theorem greenbergWiles_selmer_dim_eq {c : SelmerCohortSummary}
    (hreg : IsOddRegularSymplectic c.euler) (hgw : IsGreenbergWilesCohort c) :
    c.selmerDim = c.dualSelmerDim ∧ (c.dualSelmerDim = 0 → c.selmerDim = 0) := by
  rw [IsGreenbergWilesCohort, (oddRegular_global_balance hreg).2.2.1] at hgw
  exact ⟨by omega, by omega⟩
/-- Unfixed-multiplier global balance on $\mathfrak{gsp}_4$: $(5 d) - (4 d + d) = 0$. -/
theorem oddUnfixedMultiplier_global_balance {s : SymplecticEulerSummary}
    (hs : IsOddUnfixedMultiplier s) :
    totalLocalPExcess s = 5 * (s.fieldDegree : ℤ) ∧
      totalArchInvariants s = 4 * (s.fieldDegree : ℤ) + (s.fieldDegree : ℤ) ∧
      selmerEulerChar s = 0 ∧ patchingDefectL0 s = 0 := by
  rcases hs with ⟨⟨_, hsum, _⟩, hamb, hfil, harch⟩
  rw [selmerEulerChar, patchingDefectL0, (totalLocalPExcess_eq_sum_mul s).1, hsum,
    localExcessRate, totalArchInvariants, hamb, hfil, harch]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Intrinsic $\mathfrak{gsp}_4(k)$ unfixed-multiplier balance theorem. -/
theorem mkGsp4UnfixedSummary_balance (k : Type*) [Field k] [CharZero k] {d : ℕ}
    {degs : List ℕ} (hd : 1 ≤ d) (hsum : degs.sum = d) (hpos : ∀ dv ∈ degs, 1 ≤ dv) :
    IsOddUnfixedMultiplier (mkGsp4UnfixedSummary k d degs) ∧
      selmerEulerChar (mkGsp4UnfixedSummary k d degs) = 0 ∧
      patchingDefectL0 (mkGsp4UnfixedSummary k d degs) = 0 := by
  have hunf : IsOddUnfixedMultiplier (mkGsp4UnfixedSummary k d degs) :=
    ⟨⟨hd, hsum, hpos⟩, (finrank_gsp4BlockSubmodule k).2.2, rfl,
      (finrank_gsp4OddSubmodules k).2.2.1⟩
  exact ⟨hunf, (oddUnfixedMultiplier_global_balance hunf).2.2.1,
    (oddUnfixedMultiplier_global_balance hunf).2.2.2⟩
/-- **Boxer–Calegari–Gee–Pilloni Proposition 7.4.3**: limit-weight defect $l_0 = 4 d - 3 d = d$. -/
theorem oddLimitWeight_defect_law {s : SymplecticEulerSummary} (hs : IsOddLimitWeight s) :
    totalLocalPExcess s = 3 * (s.fieldDegree : ℤ) ∧
      totalArchInvariants s = 4 * (s.fieldDegree : ℤ) ∧
      selmerEulerChar s = -(s.fieldDegree : ℤ) ∧ patchingDefectL0 s = (s.fieldDegree : ℤ) := by
  rcases hs with ⟨⟨_, hsum, _⟩, hamb, hfil, harch⟩
  rw [selmerEulerChar, patchingDefectL0, (totalLocalPExcess_eq_sum_mul s).1, hsum,
    localExcessRate, totalArchInvariants, hamb, hfil, harch]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Intrinsic $\mathfrak{sp}_4(k)$ limit-weight defect theorem giving $l_0 = d$. -/
theorem mkSp4LimitSummary_defect_law (k : Type*) [Field k] [CharZero k] {d : ℕ}
    {degs : List ℕ} (hd : 1 ≤ d) (hsum : degs.sum = d) (hpos : ∀ dv ∈ degs, 1 ≤ dv) :
    IsOddLimitWeight (mkSp4LimitSummary k d degs) ∧
      selmerEulerChar (mkSp4LimitSummary k d degs) = -(d : ℤ) ∧
      patchingDefectL0 (mkSp4LimitSummary k d degs) = (d : ℤ) := by
  have hlim : IsOddLimitWeight (mkSp4LimitSummary k d degs) :=
    ⟨⟨hd, hsum, hpos⟩, (finrank_sp4BlockSubmodule k).2.1, rfl, (finrank_sp4OddPlusSubmodule k).2⟩
  have hdef := oddLimitWeight_defect_law hlim
  exact ⟨hlim, hdef.2.2.1, hdef.2.2.2⟩
/-! ### 5. Sharpness Counterexamples: Even Conjugation, Trivial Conjugation, and Limit Defect -/
/-- Sign diagonal $(1, -1, 1, -1)$ defining even symplectic complex conjugation. -/
def evenSignVec (R : Type*) [CommRing R] : Fin 4 → R := ![1, -1, 1, -1]
/-- Even symplectic complex conjugation $c_{\mathrm{even}} = \mathrm{diag}(1, -1, 1, -1)$. -/
def evenConjMatrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (evenSignVec R)
/-- Involution, determinant, and $+1$ symplectic similitude properties of $c_{\mathrm{even}}$. -/
theorem evenConjMatrix_similitude (R : Type*) [CommRing R] :
    evenConjMatrix R * evenConjMatrix R = 1 ∧ (evenConjMatrix R).det = 1 ∧
      (evenConjMatrix R)ᵀ * blockSymplecticJ R * evenConjMatrix R = blockSymplecticJ R ∧
      evenSignVec R 1 = -1 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [evenConjMatrix, evenSignVec]
  · rw [evenConjMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [evenSignVec]
  · rw [evenConjMatrix, Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i
    all_goals fin_cases j
    all_goals simp [evenSignVec, blockSymplecticJ]
/-- Adjoint linear involution $\mathrm{Ad}(c_{\mathrm{even}})$ on $\mathfrak{sp}_4(k)$. -/
def evenConjAdjoint (k : Type*) [Field k] : Module.End k (sp4BlockSubmodule k) where
  toFun x := ⟨evenConjMatrix k * x.1 * evenConjMatrix k, by
    have hX := x.2
    rw [mem_sp4BlockSubmodule_iff] at hX ⊢
    have htr : (evenConjMatrix k)ᵀ = evenConjMatrix k := Matrix.diagonal_transpose (evenSignVec k)
    have hcomm : evenConjMatrix k * blockSymplecticJ k = blockSymplecticJ k * evenConjMatrix k := by
      have hsim := (evenConjMatrix_similitude k).2.2.1
      rw [htr] at hsim
      calc evenConjMatrix k * blockSymplecticJ k
        _ = (evenConjMatrix k * blockSymplecticJ k * evenConjMatrix k) * evenConjMatrix k := by
            rw [mul_assoc, (evenConjMatrix_similitude k).1, mul_one]
        _ = blockSymplecticJ k * evenConjMatrix k := by rw [hsim]
    have h1 : (evenConjMatrix k * x.1 * evenConjMatrix k)ᵀ * blockSymplecticJ k =
        evenConjMatrix k * (x.1ᵀ * blockSymplecticJ k) * evenConjMatrix k := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, htr]
      calc evenConjMatrix k * (x.1ᵀ * evenConjMatrix k) * blockSymplecticJ k
        _ = evenConjMatrix k * x.1ᵀ * (evenConjMatrix k * blockSymplecticJ k) := by noncomm_ring
        _ = evenConjMatrix k * (x.1ᵀ * blockSymplecticJ k) * evenConjMatrix k := by
            rw [hcomm]
            noncomm_ring
    have h2 : blockSymplecticJ k * (evenConjMatrix k * x.1 * evenConjMatrix k) =
        evenConjMatrix k * (blockSymplecticJ k * x.1) * evenConjMatrix k := by
      calc blockSymplecticJ k * (evenConjMatrix k * x.1 * evenConjMatrix k)
        _ = (blockSymplecticJ k * evenConjMatrix k) * x.1 * evenConjMatrix k := by noncomm_ring
        _ = evenConjMatrix k * (blockSymplecticJ k * x.1) * evenConjMatrix k := by
            rw [← hcomm]
            noncomm_ring
    have hsum : evenConjMatrix k * (x.1ᵀ * blockSymplecticJ k) * evenConjMatrix k +
        evenConjMatrix k * (blockSymplecticJ k * x.1) * evenConjMatrix k =
        evenConjMatrix k * (x.1ᵀ * blockSymplecticJ k + blockSymplecticJ k * x.1) *
          evenConjMatrix k := by noncomm_ring
    rw [h1, h2, hsum, hX, mul_zero, zero_mul]⟩
  map_add' x y := Subtype.ext (by
    change evenConjMatrix k * (x.1 + y.1) * evenConjMatrix k =
      evenConjMatrix k * x.1 * evenConjMatrix k + evenConjMatrix k * y.1 * evenConjMatrix k
    noncomm_ring)
  map_smul' c x := Subtype.ext (by
    change evenConjMatrix k * (c • x.1) * evenConjMatrix k =
      c • (evenConjMatrix k * x.1 * evenConjMatrix k)
    rw [mul_smul_comm, smul_mul_assoc])
/-- Operator involution identity for $\mathrm{Ad}(c_{\mathrm{even}})$ on $\mathfrak{sp}_4(k)$. -/
@[scoped simp] theorem evenConjAdjoint_comp_self (k : Type*) [Field k] :
    evenConjAdjoint k ∘ₗ evenConjAdjoint k = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
  change evenConjMatrix k * (evenConjMatrix k * x.1 * evenConjMatrix k) * evenConjMatrix k = x.1
  have h : evenConjMatrix k * (evenConjMatrix k * x.1 * evenConjMatrix k) * evenConjMatrix k =
      (evenConjMatrix k * evenConjMatrix k) * x.1 * (evenConjMatrix k * evenConjMatrix k) := by
    noncomm_ring
  rw [h, (evenConjMatrix_similitude k).1, one_mul, mul_one]
/-- The $+1$-eigensubmodule $\mathfrak{sp}_4(k)^{c_{\mathrm{even}} = +1} \cong
\mathfrak{sp}_2(k) \times \mathfrak{sp}_2(k)$. -/
def sp4EvenPlusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (evenConjAdjoint k - LinearMap.id)
/-- The $-1$-eigensubmodule $\mathfrak{sp}_4(k)^{c_{\mathrm{even}} = -1}$. -/
def sp4EvenMinusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (evenConjAdjoint k + LinearMap.id)
/-- Explicit $k$-linear isomorphism $k^6 \simeq_k \mathfrak{sp}_4(k)^{c_{\mathrm{even}} = +1}$. -/
def sp4EvenPlusEquivFin6 (k : Type*) [Field k] [CharZero k] :
    (Fin 6 → k) ≃ₗ[k] sp4EvenPlusSubmodule k where
  toFun w := ⟨⟨sp4FromBlocks (Matrix.diagonal ![w 0, w 1]) (Matrix.diagonal ![w 2, w 3])
        (Matrix.diagonal ![w 4, w 5]),
      (sp4FromBlocks_mem_iff _ _ _).mpr
        ⟨Matrix.diagonal_transpose _, Matrix.diagonal_transpose _⟩⟩, by
      apply sub_eq_zero.mpr
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      dsimp only [evenConjAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
      rw [evenConjMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i
      all_goals fin_cases j
      all_goals simp [evenSignVec, sp4FromBlocks]⟩
  map_add' u w := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp only [Submodule.coe_add, Matrix.add_apply, Pi.add_apply, sp4FromBlocks,
      Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true, Fin.reduceEq, ite_false]
    all_goals ring
  map_smul' c w := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4FromBlocks]
  invFun x := ![x.1.1 0 0, x.1.1 1 1, x.1.1 0 2, x.1.1 1 3, x.1.1 2 0, x.1.1 3 1]
  left_inv w := by
    ext i
    fin_cases i
    all_goals simp [sp4FromBlocks]
  right_inv x := by
    rcases x with ⟨⟨X, hX⟩, hfix⟩
    rcases sp4_entry_rels hX with ⟨_, h22, h23, h32, h33⟩
    have hmat : Matrix.diagonal (evenSignVec k) * X * Matrix.diagonal (evenSignVec k) = X :=
      congr_arg Subtype.val (sub_eq_zero.mp hfix)
    have hz (i j : Fin 4) (hd : evenSignVec k i * evenSignVec k j = -1) : 0 = X i j := by
      have hij := congrArg (fun Z ↦ Z i j) hmat
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      have h2 : (2 : k) * X i j = 0 := by linear_combination X i j * hd - hij
      exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero).symm
    have h0 : X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 3 = 0 ∧ X 1 2 = 0 ∧
        X 2 1 = 0 ∧ X 3 0 = 0 ∧ X 2 3 = 0 ∧ X 3 2 = 0 :=
      ⟨(hz 0 1 (by simp [evenSignVec])).symm, (hz 1 0 (by simp [evenSignVec])).symm,
        (hz 0 3 (by simp [evenSignVec])).symm, (hz 1 2 (by simp [evenSignVec])).symm,
        (hz 2 1 (by simp [evenSignVec])).symm, (hz 3 0 (by simp [evenSignVec])).symm,
        (hz 2 3 (by simp [evenSignVec])).symm, (hz 3 2 (by simp [evenSignVec])).symm⟩
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i
    all_goals fin_cases j
    all_goals simp [sp4FromBlocks, h22, h33, h0]
/-- Even-conjugation $+1$-eigensubmodule dimension: $\dim_k \mathfrak{sp}_4(k)^{c_{\mathrm{even}} =
+1} = 6 \ne 4$. -/
theorem finrank_sp4EvenPlusSubmodule (k : Type*) [Field k] [CharZero k] :
    FiniteDimensional k (sp4EvenPlusSubmodule k) ∧ Module.finrank k (sp4EvenPlusSubmodule k) = 6 ∧
      Module.finrank k (sp4EvenPlusSubmodule k) ≠ 4 := by
  have hd : Module.finrank k (sp4EvenPlusSubmodule k) = 6 := by
    rw [(sp4EvenPlusEquivFin6 k).symm.finrank_eq, Module.finrank_fin_fun]
  refine ⟨inferInstance, hd, ?_⟩
  rw [hd]
  decide
/-- Complementary decomposition and $-1$-eigensubmodule dimension $\dim_k
\mathfrak{sp}_4(k)^{c_{\mathrm{even}} = -1} = 4$. -/
theorem finrank_sp4EvenMinusSubmodule (k : Type*) [Field k] [CharZero k] :
    IsCompl (sp4EvenPlusSubmodule k) (sp4EvenMinusSubmodule k) ∧
      FiniteDimensional k (sp4EvenMinusSubmodule k) ∧
      Module.finrank k (sp4EvenMinusSubmodule k) = 4 := by
  have hcpl : IsCompl (sp4EvenPlusSubmodule k) (sp4EvenMinusSubmodule k) :=
    is_compl_ker_invol (evenConjAdjoint k) (evenConjAdjoint_comp_self k)
  refine ⟨hcpl, inferInstance, ?_⟩
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (sp4EvenPlusSubmodule k) (sp4EvenMinusSubmodule k)
  rw [hcpl.sup_eq_top, hcpl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    (finrank_sp4BlockSubmodule k).2.1, (finrank_sp4EvenPlusSubmodule k).2.1] at hsup
  omega
/-- Global Selmer summary attached to even symplectic conjugation $c_{\mathrm{even}}$. -/
noncomputable def mkSp4EvenSummary (k : Type*) [Field k] (d : ℕ)
    (degs : List ℕ) : SymplecticEulerSummary :=
  { fieldDegree := d, localDegrees := degs, ambientLieDim := Module.finrank k (sp4BlockSubmodule k),
    localFilDim := 6, archPlusDim := Module.finrank k (sp4EvenPlusSubmodule k) }
/-- **Sharpness I (Even Symplectic Conjugation Failure)**: $4 d - 6 d = -2 d < 0$. -/
theorem evenConj_unbalanced_sharpness (k : Type*) [Field k] [CharZero k] {d : ℕ}
    {degs : List ℕ} (hd : 1 ≤ d) (hsum : degs.sum = d) :
    selmerEulerChar (mkSp4EvenSummary k d degs) = -2 * (d : ℤ) ∧
      selmerEulerChar (mkSp4EvenSummary k d degs) < 0 ∧
      ¬IsOddRegularSymplectic (mkSp4EvenSummary k d degs) := by
  have hchi : selmerEulerChar (mkSp4EvenSummary k d degs) = -2 * (d : ℤ) := by
    rw [selmerEulerChar, (totalLocalPExcess_eq_sum_mul _).1]
    simp only [mkSp4EvenSummary, hsum, localExcessRate, totalArchInvariants,
      (finrank_sp4BlockSubmodule k).2.1, (finrank_sp4EvenPlusSubmodule k).2.1]
    ring
  refine ⟨hchi, by omega, ?_⟩
  rintro ⟨_, _, _, harch⟩
  simp only [mkSp4EvenSummary, (finrank_sp4EvenPlusSubmodule k).2.1] at harch
  omega
/-- The $+1$-eigensubmodule $\mathfrak{sp}_4(k)^{I_4 = +1}$ of trivial conjugation $c = I_4$. -/
def sp4TrivialPlusSubmodule (k : Type*) [Field k] : Submodule k (sp4BlockSubmodule k) :=
  LinearMap.ker (0 : Module.End k (sp4BlockSubmodule k))
/-- Trivial conjugation $c = I_4$ fixes all of $\mathfrak{sp}_4(k)$ of dimension $10$. -/
theorem finrank_sp4TrivialPlusSubmodule (k : Type*) [Field k] [CharZero k] :
    sp4TrivialPlusSubmodule k = ⊤ ∧ FiniteDimensional k (sp4TrivialPlusSubmodule k) ∧
      Module.finrank k (sp4TrivialPlusSubmodule k) = 10 := by
  have htop : sp4TrivialPlusSubmodule k = ⊤ := LinearMap.ker_zero
  refine ⟨htop, inferInstance, ?_⟩
  rw [htop, finrank_top, (finrank_sp4BlockSubmodule k).2.1]
/-- Global Selmer summary attached to trivial complex conjugation $c = I_4$. -/
noncomputable def mkSp4TrivialSummary (k : Type*) [Field k] (d : ℕ)
    (degs : List ℕ) : SymplecticEulerSummary :=
  { fieldDegree := d, localDegrees := degs, ambientLieDim := Module.finrank k (sp4BlockSubmodule k),
    localFilDim := 6, archPlusDim := Module.finrank k (sp4TrivialPlusSubmodule k) }
/-- **Sharpness II (Trivial Conjugation Failure)**: $4 d - 10 d = -6 d < 0$. -/
theorem trivialConj_unbalanced_sharpness (k : Type*) [Field k] [CharZero k] {d : ℕ}
    {degs : List ℕ} (hd : 1 ≤ d) (hsum : degs.sum = d) :
    selmerEulerChar (mkSp4TrivialSummary k d degs) = -6 * (d : ℤ) ∧
      selmerEulerChar (mkSp4TrivialSummary k d degs) < 0 ∧
      ¬IsOddRegularSymplectic (mkSp4TrivialSummary k d degs) := by
  have hchi : selmerEulerChar (mkSp4TrivialSummary k d degs) = -6 * (d : ℤ) := by
    rw [selmerEulerChar, (totalLocalPExcess_eq_sum_mul _).1]
    simp only [mkSp4TrivialSummary, hsum, localExcessRate, totalArchInvariants,
      (finrank_sp4BlockSubmodule k).2.1, (finrank_sp4TrivialPlusSubmodule k).2.2]
    ring
  refine ⟨hchi, by omega, ?_⟩
  rintro ⟨_, _, _, harch⟩
  simp only [mkSp4TrivialSummary, (finrank_sp4TrivialPlusSubmodule k).2.2] at harch
  omega
/-- **Sharpness III (Limit-Weight Nonzero Defect)**: $\chi_{\mathcal{L}} = -d < 0$ and
$l_0 = d \ge 1 \ne 0$. -/
theorem limitWeight_defect_sharpness {s : SymplecticEulerSummary} (hs : IsOddLimitWeight s) :
    selmerEulerChar s < 0 ∧ 1 ≤ patchingDefectL0 s ∧
      patchingDefectL0 s ≠ 0 ∧ ¬IsOddRegularSymplectic s := by
  have hdef := oddLimitWeight_defect_law hs
  have hd : 1 ≤ s.fieldDegree := hs.1.1
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨_, _, hfil6, _⟩
  have hfil7 : s.localFilDim = 7 := hs.2.2.1
  omega
/-! ### 6. Closed Ground Realizations over $\mathbb{Q}$ -/
/-- Explicit nonzero $+1$-eigenmatrix in $\mathfrak{sp}_4(\mathbb{Q})^{c_{\mathrm{odd}} = +1}$. -/
def ratOddPlusSample : sp4OddPlusSubmodule ℚ := sp4OddPlusEquivFin4 ℚ ![2, -3, 5, 7]
/-- Explicit nonzero $-1$-eigenmatrix in $\mathfrak{sp}_4(\mathbb{Q})^{c_{\mathrm{odd}} = -1}$. -/
def ratOddMinusSample : sp4OddMinusSubmodule ℚ := sp4OddMinusEquivFin6 ℚ ![1, -2, 4, 3, -5, 6]
/-- Explicit nonzero $+1$-eigenmatrix in $\mathfrak{sp}_4(\mathbb{Q})^{c_{\mathrm{even}} = +1}$. -/
def ratEvenPlusSample : sp4EvenPlusSubmodule ℚ := sp4EvenPlusEquivFin6 ℚ ![1, 2, 3, 4, 5, 6]
/-- Explicit nonzero $+1$-eigenmatrix in $\mathfrak{gsp}_4(\mathbb{Q})^{c_{\mathrm{odd}} = +1}$. -/
noncomputable def ratGsp4PlusSample : gsp4OddPlusSubmodule ℚ :=
  gsp4OddPlusEquivProd ℚ (ratOddPlusSample, 4)
/-- Ground odd regular $\mathfrak{sp}_4$-summary over $F = \mathbb{Q}$ ($d = 1$). -/
def ratQRegularSummary : SymplecticEulerSummary :=
  { fieldDegree := 1, localDegrees := [1], ambientLieDim := 10, localFilDim := 6, archPlusDim := 4 }
/-- Ground odd regular $\mathfrak{sp}_4$-summary over a real quadratic field ($d = 2$). -/
def ratRealQuadRegularSummary : SymplecticEulerSummary :=
  { fieldDegree := 2, localDegrees := [1, 1], ambientLieDim := 10, localFilDim := 6,
    archPlusDim := 4 }
/-- Ground odd regular $\mathfrak{sp}_4$-summary over a totally real cubic field ($d = 3$). -/
def ratCubicRegularSummary : SymplecticEulerSummary :=
  { fieldDegree := 3, localDegrees := [2, 1], ambientLieDim := 10, localFilDim := 6,
    archPlusDim := 4 }
/-- Ground parallel-weight $(2, 2)$ limit-weight summary over $F = \mathbb{Q}$ ($d = 1$). -/
def ratQLimitSummary : SymplecticEulerSummary :=
  { fieldDegree := 1, localDegrees := [1], ambientLieDim := 10, localFilDim := 7, archPlusDim := 4 }
/-- Ground unfixed-multiplier $\mathfrak{gsp}_4$-summary over a totally real cubic field. -/
def ratCubicUnfixedSummary : SymplecticEulerSummary :=
  { fieldDegree := 3, localDegrees := [2, 1], ambientLieDim := 11, localFilDim := 6,
    archPlusDim := 5 }
/-- Ground counterexample summary over $F = \mathbb{Q}$ with even complex conjugation. -/
def ratQEvenCounterSummary : SymplecticEulerSummary :=
  { fieldDegree := 1, localDegrees := [1], ambientLieDim := 10, localFilDim := 6, archPlusDim := 6 }
/-- Ground balanced Selmer cohort over $\mathbb{Q}$ with vanishing Selmer groups. -/
def ratQVanishingCohort : SelmerCohortSummary :=
  { euler := ratQRegularSummary, selmerDim := 0, dualSelmerDim := 0 }
/-- Ground balanced Selmer cohort over a real quadratic field with rank-$1$ Selmer groups. -/
def ratRealQuadRankOneCohort : SelmerCohortSummary :=
  { euler := ratRealQuadRegularSummary, selmerDim := 1, dualSelmerDim := 1 }
/-- Ground limit-weight Selmer cohort over $\mathbb{Q}$ with defect $l_0 = 1$. -/
def ratQLimitCohort : SelmerCohortSummary :=
  { euler := ratQLimitSummary, selmerDim := 0, dualSelmerDim := 1 }
/-- Closed ground verification of $\mathfrak{sp}_4(\mathbb{Q})$ eigenmatrices and projectors. -/
theorem ratEigenSamples_properties :
    (sp4OddPlusEquivFin4 ℚ).symm ratOddPlusSample = ![2, -3, 5, 7] ∧
      (sp4OddMinusEquivFin6 ℚ).symm ratOddMinusSample = ![1, -2, 4, 3, -5, 6] ∧
      oddPlusProjector ℚ ratOddPlusSample.1 = ratOddPlusSample.1 ∧
      oddMinusProjector ℚ ratOddMinusSample.1 = ratOddMinusSample.1 := by
  refine ⟨(sp4OddPlusEquivFin4 ℚ).symm_apply_apply _,
    (sp4OddMinusEquivFin6 ℚ).symm_apply_apply _, ?_, ?_⟩
  · change (2 : ℚ)⁻¹ • (ratOddPlusSample.1 + oddConjAdjoint ℚ ratOddPlusSample.1) =
      ratOddPlusSample.1
    have hp : oddConjAdjoint ℚ ratOddPlusSample.1 = ratOddPlusSample.1 :=
      sub_eq_zero.mp ratOddPlusSample.2
    rw [hp, ← two_smul ℚ ratOddPlusSample.1, smul_smul]
    norm_num
  · change (2 : ℚ)⁻¹ • (ratOddMinusSample.1 - oddConjAdjoint ℚ ratOddMinusSample.1) =
      ratOddMinusSample.1
    have hm : oddConjAdjoint ℚ ratOddMinusSample.1 = -ratOddMinusSample.1 :=
      add_eq_zero_iff_eq_neg.mp ratOddMinusSample.2
    rw [hm, sub_neg_eq_add, ← two_smul ℚ ratOddMinusSample.1, smul_smul]
    norm_num
/-- Closed ground verification of $\mathfrak{gsp}_4(\mathbb{Q})$ and even-conjugation samples. -/
theorem ratGsp4AndEvenSamples_properties :
    (gsp4OddPlusEquivProd ℚ).symm ratGsp4PlusSample = (ratOddPlusSample, 4) ∧
      (sp4EvenPlusEquivFin6 ℚ).symm ratEvenPlusSample = ![1, 2, 3, 4, 5, 6] ∧
      (sp4OddMinusEquivGsp4Minus ℚ ratOddMinusSample).1.1 0 2 = 1 ∧
      cyclotomicSignEnd ℚ (1 : ℚ) = -1 :=
  ⟨(gsp4OddPlusEquivProd ℚ).symm_apply_apply _, (sp4EvenPlusEquivFin6 ℚ).symm_apply_apply _,
    by simp [sp4OddMinusEquivGsp4Minus, ratOddMinusSample, sp4OddMinusEquivFin6, sp4FromBlocks],
    by simp [cyclotomicSignEnd]⟩
/-- Closed field-level inspection across all ground `SymplecticEulerSummary` realizations. -/
theorem ratGroundSummaries_fields :
    ratQRegularSummary.fieldDegree = 1 ∧ ratCubicRegularSummary.localDegrees = [2, 1] ∧
      ratCubicUnfixedSummary.ambientLieDim = 11 ∧ ratQLimitSummary.localFilDim = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Closed ground verification of regular $\mathfrak{sp}_4$ balance for $d = 1, 2, 3$. -/
theorem ratGroundRegular_verified :
    ratQRegularSummary = mkSp4RegularSummary ℚ 1 [1] ∧
      IsTotallyRealSplit ratRealQuadRegularSummary ∧
      IsOddRegularSymplectic ratRealQuadRegularSummary ∧
      IsOddRegularSymplectic ratCubicRegularSummary :=
  ⟨symplecticEulerSummary_ext rfl rfl (finrank_sp4BlockSubmodule ℚ).2.1.symm rfl
      (finrank_sp4OddPlusSubmodule ℚ).2.symm,
    ⟨by decide, rfl, by decide⟩, ⟨⟨by decide, rfl, by decide⟩, rfl, rfl, rfl⟩,
    ⟨⟨by decide, rfl, by decide⟩, rfl, rfl, rfl⟩⟩
/-- Closed ground verification of limit-weight defect ($l_0 = 1$) and unfixed-multiplier balance. -/
theorem ratGroundLimitAndUnfixed_verified :
    ratQLimitSummary = mkSp4LimitSummary ℚ 1 [1] ∧ IsOddLimitWeight ratQLimitSummary ∧
      ratCubicUnfixedSummary = mkGsp4UnfixedSummary ℚ 3 [2, 1] ∧
      IsOddUnfixedMultiplier ratCubicUnfixedSummary :=
  ⟨symplecticEulerSummary_ext rfl rfl (finrank_sp4BlockSubmodule ℚ).2.1.symm rfl
      (finrank_sp4OddPlusSubmodule ℚ).2.symm,
    ⟨⟨by decide, rfl, by decide⟩, rfl, rfl, rfl⟩,
    symplecticEulerSummary_ext rfl rfl (finrank_gsp4BlockSubmodule ℚ).2.2.symm rfl
      (finrank_gsp4OddSubmodules ℚ).2.2.1.symm,
    ⟨⟨by decide, rfl, by decide⟩, rfl, rfl, rfl⟩⟩
/-- Closed ground verification of primal/dual Selmer cohorts over $\mathbb{Q}$ and real quadratic
fields. -/
theorem ratGroundCohorts_verified :
    SelmerCohortSummary.euler ratQVanishingCohort = ratQRegularSummary ∧
      SelmerCohortSummary.selmerDim ratRealQuadRankOneCohort = 1 ∧
      SelmerCohortSummary.dualSelmerDim ratQLimitCohort = 1 ∧
      IsGreenbergWilesCohort ratRealQuadRankOneCohort :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Closed ground verification of even-conjugation, trivial-conjugation, and limit-weight
sharpness counterexamples over $\mathbb{Q}$. -/
theorem ratGroundSharpness_verified :
    ratQEvenCounterSummary.archPlusDim = 6 ∧ ratQEvenCounterSummary = mkSp4EvenSummary ℚ 1 [1] ∧
      selmerEulerChar ratQEvenCounterSummary = -2 ∧
      selmerEulerChar (mkSp4TrivialSummary ℚ 1 [1]) = -6 :=
  ⟨rfl, symplecticEulerSummary_ext rfl rfl (finrank_sp4BlockSubmodule ℚ).2.1.symm rfl
      (finrank_sp4EvenPlusSubmodule ℚ).2.1.symm,
    rfl, (trivialConj_unbalanced_sharpness ℚ (by decide) rfl).1⟩

end NumberTheory.GaloisDeformation.OddSymplecticBal
