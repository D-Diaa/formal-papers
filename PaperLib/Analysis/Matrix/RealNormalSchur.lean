/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Real Normal Spectral and Schur Block Decomposition

This module develops the real orthogonal spectral block decomposition for real normal matrices
(Horn and Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013), together with
its characteristic polynomial and complex/real root factorizations, explicit planar unitary
diagonalization, and specializations to real symmetric, real skew-symmetric, and real orthogonal
matrices. All results are proved under standard Lean axioms.

Given coefficient families `a b : ι → ℝ` and `μ : κ → ℝ`, the split block matrix
`Matrix.realNormalSchurBlock a b μ` on `ι ⊕ κ ⊕ ι` arranges `2 × 2` rotation-scaling blocks with
entries `a j` and `± b j` across the outer `ι` summands and a `1 × 1` real diagonal block `μ` in
the middle `κ` summand. Every real normal matrix `A : Matrix n n ℝ` is orthogonally similar to
such a split block matrix with positive moduli `0 < lam j`, angles `θ j ∈ (0, π)`, and real
eigenvalue tuple `μ` enumerating `A.charpoly.roots` with multiplicity.

## Main declarations

- `Matrix.realNormalSchurBlock`, `Matrix.realNormalSchurBlock_def`,
  `Matrix.realNormalSchurBlock_transpose`, `Matrix.realNormalSchurBlock_symPart`,
  `Matrix.realNormalSchurBlock_skewPart`, `Matrix.realNormalSchurBlock_mul`,
  `Matrix.realNormalSchurBlock_isStarNormal`: canonical split real normal Schur block matrix and
  its algebraic structure.
- `Matrix.realNormalSchurBlock_charpoly`, `Matrix.realNormalSchurBlock_roots_eq`,
  `Matrix.realNormalSchurBlock_card_roots`, `Matrix.realNormalSchurBlock_map_ofReal_roots_eq`:
  characteristic polynomial factorization and real/complex root multisets.
- `Matrix.rotScale2Unitary`, `Matrix.rotScale2Unitary_mem_unitaryGroup`,
  `Matrix.star_rotScale2Unitary_mul_mul`, `Matrix.rotScale2_complex_eq_mul_diagonal_mul_star`,
  `Matrix.star_rotScale2Unitary_mul_polar_mul`: explicit `2 × 2` complex unitary diagonalization of
  planar rotation-scaling blocks.
- `Matrix.finThreeBlockEquiv`, `Matrix.finThreeBlockEquiv_def`: canonical index equivalence
  `Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n` when `2 * p + r = n`.
- `Matrix.exists_mem_orthogonalGroup_realNormalSchurBlock`,
  `Matrix.exists_mem_orthogonalGroup_realNormalSchurBlock_fin`: real orthogonal spectral block
  decomposition of real normal matrices.
- `Matrix.isSymm_iff_realNormalSchur_zero_complex`, `Matrix.card_roots_charpoly_of_isSymm`,
  `Matrix.isStarNormal_of_transpose_eq_neg`, `Matrix.transpose_eq_neg_realNormalSchurBlock_iff`,
  `Matrix.exists_mem_orthogonalGroup_skewSymmetric_schurBlock`,
  `Matrix.exists_mem_orthogonalGroup_skewSymmetric_schurBlock_fin`,
  `Matrix.mem_orthogonalGroup_realNormalSchurBlock_iff`,
  `Matrix.exists_mem_orthogonalGroup_orthogonal_schurBlock`: symmetric, skew-symmetric, and
  orthogonal matrix specializations.
- `Matrix.sampleRealNormalFin3`, `Matrix.sampleRealNormalFin3_spec`: non-degenerate `3 × 3`
  non-symmetric, non-skew-symmetric real normal witness with `p = 1` and `r = 1`.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Split Real Normal Schur Block Matrix -/

section RealNormalSchurBlock

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The canonical split real normal Schur block matrix on `ι ⊕ κ ⊕ ι`, placing `diagonal a` on the
two `ι × ι` diagonal blocks, `diagonal μ` on the middle `κ × κ` diagonal block, `-diagonal b` in
the upper-right `ι × ι` corner, and `diagonal b` in the lower-left `ι × ι` corner. -/
def realNormalSchurBlock (a b : ι → ℝ) (μ : κ → ℝ) : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl i, Sum.inl j => diagonal a i j
    | Sum.inl i, Sum.inr (Sum.inr j) => -diagonal b i j
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inl l) => diagonal μ k l
    | Sum.inr (Sum.inr i), Sum.inl j => diagonal b i j
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => diagonal a i j
    | _, _ => 0

/-- Definitional expansion of `Matrix.realNormalSchurBlock`. -/
theorem realNormalSchurBlock_def (a b : ι → ℝ) (μ : κ → ℝ) :
    realNormalSchurBlock a b μ =
      Matrix.of fun x y ↦ match x, y with
        | Sum.inl i, Sum.inl j => diagonal a i j
        | Sum.inl i, Sum.inr (Sum.inr j) => -diagonal b i j
        | Sum.inr (Sum.inl k), Sum.inr (Sum.inl l) => diagonal μ k l
        | Sum.inr (Sum.inr i), Sum.inl j => diagonal b i j
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => diagonal a i j
        | _, _ => 0 := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inl_inl (a b : ι → ℝ) (μ : κ → ℝ) (i j : ι) :
    realNormalSchurBlock a b μ (Sum.inl i) (Sum.inl j) = diagonal a i j := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inl_inr_inl (a b : ι → ℝ) (μ : κ → ℝ) (i : ι)
    (k : κ) : realNormalSchurBlock a b μ (Sum.inl i) (Sum.inr (Sum.inl k)) = 0 := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inl_inr_inr (a b : ι → ℝ) (μ : κ → ℝ) (i j : ι) :
    realNormalSchurBlock a b μ (Sum.inl i) (Sum.inr (Sum.inr j)) = -diagonal b i j := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inl_inl (a b : ι → ℝ) (μ : κ → ℝ) (k : κ)
    (j : ι) : realNormalSchurBlock a b μ (Sum.inr (Sum.inl k)) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inl_inr_inl (a b : ι → ℝ) (μ : κ → ℝ)
    (k l : κ) :
    realNormalSchurBlock a b μ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l)) = diagonal μ k l := by
  rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inl_inr_inr (a b : ι → ℝ) (μ : κ → ℝ) (k : κ)
    (j : ι) : realNormalSchurBlock a b μ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0 := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inr_inl (a b : ι → ℝ) (μ : κ → ℝ) (i j : ι) :
    realNormalSchurBlock a b μ (Sum.inr (Sum.inr i)) (Sum.inl j) = diagonal b i j := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inr_inr_inl (a b : ι → ℝ) (μ : κ → ℝ) (i : ι)
    (k : κ) : realNormalSchurBlock a b μ (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)) = 0 := by rfl

@[simp, grind =] theorem realNormalSchurBlock_inr_inr_inr_inr (a b : ι → ℝ) (μ : κ → ℝ) (i j : ι) :
    realNormalSchurBlock a b μ (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = diagonal a i j := by
  rfl

/-- Transposing `Matrix.realNormalSchurBlock a b μ` negates the off-diagonal parameter `b`. -/
@[simp]
theorem realNormalSchurBlock_transpose (a b : ι → ℝ) (μ : κ → ℝ) :
    (realNormalSchurBlock a b μ)ᵀ = realNormalSchurBlock a (-b) μ := by
  ext (i | k | i) (j | l | j) <;>
    simp only [transpose_apply, realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.neg_apply, eq_comm] <;>
    split_ifs <;> subst_vars <;> ring

/-- The symmetric part of `Matrix.realNormalSchurBlock a b μ` kills `b`. -/
@[simp]
theorem realNormalSchurBlock_symPart (a b : ι → ℝ) (μ : κ → ℝ) :
    (realNormalSchurBlock a b μ).symPart = realNormalSchurBlock a 0 μ := by
  ext (i | k | i) (j | l | j) <;>
    simp only [symPart_apply, realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply, eq_comm] <;>
    (try split_ifs) <;> subst_vars <;> ring

/-- The skew-symmetric part of `Matrix.realNormalSchurBlock a b μ` retains only `b`. -/
@[simp]
theorem realNormalSchurBlock_skewPart (a b : ι → ℝ) (μ : κ → ℝ) :
    (realNormalSchurBlock a b μ).skewPart = realNormalSchurBlock 0 b 0 := by
  ext (i | k | i) (j | l | j) <;>
    simp only [skewPart_apply, realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply, eq_comm] <;>
    (try split_ifs) <;> subst_vars <;> ring

private lemma sum_diag_mul {α : Type*} [Fintype α] [DecidableEq α] (f g : α → ℝ) (i j : α) :
    ∑ m : α, diagonal f i m * diagonal g m j = diagonal (f * g) i j := by
  rw [← Matrix.mul_apply, diagonal_mul_diagonal]; rfl

/-- Split real normal Schur blocks multiply according to componentwise complex multiplication on
`(a, b)` and pointwise multiplication on `μ`. -/
theorem realNormalSchurBlock_mul [Fintype ι] [Fintype κ]
    (a₁ b₁ a₂ b₂ : ι → ℝ) (μ₁ μ₂ : κ → ℝ) :
    realNormalSchurBlock a₁ b₁ μ₁ * realNormalSchurBlock a₂ b₂ μ₂ =
      realNormalSchurBlock (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) (μ₁ * μ₂) := by
  ext (i | k | i) (j | l | j) <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, realNormalSchurBlock_inl_inl,
      realNormalSchurBlock_inl_inr_inl, realNormalSchurBlock_inl_inr_inr,
      realNormalSchurBlock_inr_inl_inl, realNormalSchurBlock_inr_inl_inr_inl,
      realNormalSchurBlock_inr_inl_inr_inr, realNormalSchurBlock_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inr,
      zero_mul, mul_zero, neg_mul, mul_neg, Finset.sum_const_zero, Finset.sum_neg_distrib,
      sum_diag_mul, add_zero, zero_add, neg_zero] <;>
    simp only [diagonal_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply] <;>
    split_ifs <;> ring

/-- Every split real normal Schur block matrix is normal (`IsStarNormal`). -/
theorem realNormalSchurBlock_isStarNormal [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (μ : κ → ℝ) :
    IsStarNormal (realNormalSchurBlock a b μ) := by
  constructor
  rw [Commute, SemiconjBy, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    realNormalSchurBlock_transpose, realNormalSchurBlock_mul, realNormalSchurBlock_mul]
  have ha : a * a - (-b) * b = a * a - b * (-b) := by
    ext j; simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring
  have hb : a * b + (-b) * a = a * (-b) + b * a := by
    ext j; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
  rw [ha, hb]

end RealNormalSchurBlock

/-! ### 2. Characteristic Polynomial, Root Multisets, and Planar Unitary Diagonalization -/

section CharpolyAndRoots

private def schurPairEquiv {ι κ : Type*} : κ ⊕ (Fin 2 × ι) ≃ ι ⊕ κ ⊕ ι where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl)
    fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr (Sum.inr p.2)
  invFun := Sum.elim (fun j ↦ Sum.inr (0, j))
    (Sum.elim Sum.inl fun j ↦ Sum.inr (1, j))
  left_inv := by
    rintro (k | ⟨p, j⟩)
    · rfl
    · fin_cases p <;> simp
  right_inv := by rintro (j | k | j) <;> simp

private lemma charpoly_blockDiagonal_aux {m o R : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq o] [Fintype o] [CommRing R] (M : o → Matrix m m R) :
    (blockDiagonal M).charpoly = ∏ j : o, (M j).charpoly := by
  simp only [Matrix.charpoly]
  rw [← det_blockDiagonal]
  congr 1; ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hij : i = j <;> simp [charmatrix, blockDiagonal_apply, diagonal_apply, hij]

private lemma charpoly_planar_block (a b : ℝ) :
    (Matrix.of ![![a, -b], ![b, a]]).charpoly = (X - C a) ^ 2 + C (b ^ 2) := by
  rw [Matrix.charpoly, charmatrix, det_fin_two]; simp; ring

/-- The characteristic polynomial of `Matrix.realNormalSchurBlock a b μ` factors into linear terms
`X - C (μ k)` and quadratic terms `(X - C (a j)) ^ 2 + C (b j ^ 2)`. -/
theorem realNormalSchurBlock_charpoly {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a b : ι → ℝ) (μ : κ → ℝ) :
    (realNormalSchurBlock a b μ).charpoly =
      (∏ k : κ, (X - C (μ k))) * ∏ j : ι, ((X - C (a j)) ^ 2 + C (b j ^ 2)) := by
  have hsub : reindex schurPairEquiv.symm schurPairEquiv.symm (realNormalSchurBlock a b μ) =
      fromBlocks (diagonal μ) 0 0
        (blockDiagonal fun j : ι ↦ Matrix.of ![![a j, -b j], ![b j, a j]]) := by
    ext (k | ⟨p, i⟩) (l | ⟨q, j⟩)
    · simp [schurPairEquiv]
    · fin_cases q <;> simp [schurPairEquiv]
    · fin_cases p <;> simp [schurPairEquiv]
    · fin_cases p <;> fin_cases q <;> by_cases hij : i = j <;>
        simp [schurPairEquiv, hij, blockDiagonal_apply]
  rw [← charpoly_reindex schurPairEquiv.symm (realNormalSchurBlock a b μ), hsub,
    charpoly_fromBlocks_zero₂₁, charpoly_diagonal, charpoly_blockDiagonal_aux]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ charpoly_planar_block (a j) (b j)

private lemma roots_prod_X_sub_C_fintype {α R : Type*} [Fintype α] [CommRing R] [IsDomain R]
    (f : α → R) :
    (∏ i : α, (X - C (f i))).roots = Multiset.map f Finset.univ.val := by
  have hprod : (∏ i : α, (X - C (f i))) =
      ((Finset.univ.val.map f).map fun c ↦ X - C c).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

private lemma monic_quadratic_block (a b2 : ℝ) :
    ((X - C a) ^ 2 + C b2).Monic := by
  have hm2 : ((X - C a) ^ 2).Monic := (monic_X_sub_C a).pow 2
  refine hm2.add_of_left ?_
  rw [degree_eq_natDegree hm2.ne_zero, (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C]
  exact lt_of_le_of_lt degree_C_le (by decide)

/-- When `b j ≠ 0` for every `j : ι`, the quadratic blocks have no real roots and the real root
multiset of `(Matrix.realNormalSchurBlock a b μ).charpoly` is `Multiset.map μ Finset.univ.val`. -/
theorem realNormalSchurBlock_roots_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a b : ι → ℝ) (μ : κ → ℝ) (hb : ∀ j : ι, b j ≠ 0) :
    (realNormalSchurBlock a b μ).charpoly.roots = Multiset.map μ Finset.univ.val := by
  have hlin_ne : (∏ k : κ, (X - C (μ k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_sub_C_ne_zero (μ k)
  have hquad_monic : (∏ j : ι, ((X - C (a j)) ^ 2 + C (b j ^ 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_quadratic_block (a j) (b j ^ 2)
  have hquad_roots : (∏ j : ι, ((X - C (a j)) ^ 2 + C (b j ^ 2))).roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have heval := isRoot_of_mem_roots hx
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at heval
    obtain ⟨j, _, hj⟩ := heval
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C] at hj
    nlinarith [sq_pos_of_ne_zero (hb j), sq_nonneg (x - a j)]
  rw [realNormalSchurBlock_charpoly, roots_mul (mul_ne_zero hlin_ne hquad_monic.ne_zero),
    roots_prod_X_sub_C_fintype, hquad_roots, add_zero]

/-- When `b j ≠ 0` for every `j : ι`, the number of real characteristic roots of
`Matrix.realNormalSchurBlock a b μ` (counted with multiplicity) equals `Fintype.card κ`. -/
theorem realNormalSchurBlock_card_roots {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a b : ι → ℝ) (μ : κ → ℝ) (hb : ∀ j : ι, b j ≠ 0) :
    (realNormalSchurBlock a b μ).charpoly.roots.card = Fintype.card κ := by
  rw [realNormalSchurBlock_roots_eq a b μ hb, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- Over `ℂ`, the characteristic root multiset of `(Matrix.realNormalSchurBlock a b μ)` splits into
the real eigenvalues `μ k` together with the conjugate pairs `a j + b j * I` and
`a j - b j * I`. -/
theorem realNormalSchurBlock_map_ofReal_roots_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a b : ι → ℝ) (μ : κ → ℝ) :
    ((realNormalSchurBlock a b μ).map Complex.ofReal).charpoly.roots =
      Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val +
        Multiset.map (fun j ↦ (a j : ℂ) + (b j : ℂ) * Complex.I) Finset.univ.val +
        Multiset.map (fun j ↦ (a j : ℂ) - (b j : ℂ) * Complex.I) Finset.univ.val := by
  have hmap : (realNormalSchurBlock a b μ).map Complex.ofReal =
      (realNormalSchurBlock a b μ).map (algebraMap ℝ ℂ) := rfl
  have hchar : ((realNormalSchurBlock a b μ).map Complex.ofReal).charpoly =
      ((∏ k : κ, (X - C (μ k : ℂ))) *
        ∏ j : ι, (X - C ((a j : ℂ) + (b j : ℂ) * Complex.I))) *
        ∏ j : ι, (X - C ((a j : ℂ) - (b j : ℂ) * Complex.I)) := by
    rw [hmap, charpoly_map, realNormalSchurBlock_charpoly, Polynomial.map_mul,
      Polynomial.map_prod, Polynomial.map_prod]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      map_C, Complex.coe_algebraMap, Complex.ofReal_pow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc (X - C (a j : ℂ)) ^ 2 + C ((b j : ℂ) ^ 2)
        = (X - C (a j : ℂ)) ^ 2 - C ((b j : ℂ) ^ 2 * (-1)) := by simp
      _ = (X - C (a j : ℂ)) ^ 2 - C (((b j : ℂ) * Complex.I) ^ 2) := by rw [mul_pow, Complex.I_sq]
      _ = (X - C ((a j : ℂ) + (b j : ℂ) * Complex.I)) *
            (X - C ((a j : ℂ) - (b j : ℂ) * Complex.I)) := by
          simp only [C_add, C_sub, C_mul, C_pow]; ring
  have hne1 : (∏ k : κ, (X - C (μ k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_sub_C_ne_zero _
  have hne2 : (∏ j : ι, (X - C ((a j : ℂ) + (b j : ℂ) * Complex.I))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  have hne3 : (∏ j : ι, (X - C ((a j : ℂ) - (b j : ℂ) * Complex.I))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  rw [hchar, roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    roots_mul (mul_ne_zero hne1 hne2), roots_prod_X_sub_C_fintype,
    roots_prod_X_sub_C_fintype, roots_prod_X_sub_C_fintype]

private def rotScale2Base : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![Complex.I, 1]]

/-- The canonical `2 × 2` unitary matrix `(√2)⁻¹ • ![![1, I], ![I, 1]]` that diagonalizes every
complexified planar rotation-scaling block. -/
def rotScale2Unitary : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.of ![![1, Complex.I], ![Complex.I, 1]]

/-- Definitional expansion of `Matrix.rotScale2Unitary`. -/
theorem rotScale2Unitary_def :
    rotScale2Unitary =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Matrix.of ![![1, Complex.I], ![Complex.I, 1]] := by rfl

private lemma csqrt2_inv_mul_two :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
  norm_cast
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `Matrix.rotScale2Unitary` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem rotScale2Unitary_mem_unitaryGroup : rotScale2Unitary ∈ unitaryGroup (Fin 2) ℂ := by
  have hbase : rotScale2Base * star rotScale2Base = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotScale2Base, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  rw [mem_unitaryGroup_iff]
  change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • rotScale2Base) *
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • rotScale2Base) = 1
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hbase, smul_smul,
    csqrt2_inv_mul_two, one_smul]

/-- Conjugating a complexified planar rotation-scaling block `![![a, -b], ![b, a]]` by
`Matrix.rotScale2Unitary` yields `diagonal ![a - b * I, a + b * I]`. -/
theorem star_rotScale2Unitary_mul_mul (a b : ℝ) :
    star rotScale2Unitary * Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]] *
        rotScale2Unitary =
      diagonal ![(a : ℂ) - (b : ℂ) * Complex.I, (a : ℂ) + (b : ℂ) * Complex.I] := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]]
  have hbase : star rotScale2Base * M * rotScale2Base =
      (2 : ℂ) • diagonal ![(a : ℂ) - (b : ℂ) * Complex.I, (a : ℂ) + (b : ℂ) * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotScale2Base, M, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  change star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • rotScale2Base) * M *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • rotScale2Base) = _
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hbase, smul_smul, csqrt2_inv_mul_two, one_smul]

/-- Explicit `2 × 2` unitary similarity reconstructing `![![a, -b], ![b, a]]` over `ℂ` from its
eigenvalue diagonal `diagonal ![a - b * I, a + b * I]`. -/
theorem rotScale2_complex_eq_mul_diagonal_mul_star (a b : ℝ) :
    Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]] =
      rotScale2Unitary *
        diagonal ![(a : ℂ) - (b : ℂ) * Complex.I, (a : ℂ) + (b : ℂ) * Complex.I] *
        star rotScale2Unitary := by
  have hU : rotScale2Unitary * star rotScale2Unitary = 1 :=
    mem_unitaryGroup_iff.mp rotScale2Unitary_mem_unitaryGroup
  rw [← star_rotScale2Unitary_mul_mul a b]
  calc Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]]
      = (rotScale2Unitary * star rotScale2Unitary) *
          Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]] *
          (rotScale2Unitary * star rotScale2Unitary) := by rw [hU]; simp
    _ = rotScale2Unitary *
          (star rotScale2Unitary * Matrix.of ![![(a : ℂ), -(b : ℂ)], ![(b : ℂ), (a : ℂ)]] *
            rotScale2Unitary) *
          star rotScale2Unitary := by simp only [Matrix.mul_assoc]

/-- Polar unitary diagonalization of a planar rotation-scaling block with modulus `lam` and angle
`θ`, identifying the diagonal entries with `lam * exp (∓ θ * I)`. -/
theorem star_rotScale2Unitary_mul_polar_mul (lam θ : ℝ) :
    star rotScale2Unitary *
        Matrix.of ![![((lam * Real.cos θ : ℝ) : ℂ), -((lam * Real.sin θ : ℝ) : ℂ)],
          ![((lam * Real.sin θ : ℝ) : ℂ), ((lam * Real.cos θ : ℝ) : ℂ)]] *
        rotScale2Unitary =
      diagonal ![(lam : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I),
        (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)] := by
  rw [star_rotScale2Unitary_mul_mul]
  congr 1; ext i; fin_cases i <;> dsimp
  · have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring

end CharpolyAndRoots

/-! ### 3. Canonical Three-Block `Fin` Equivalence -/

section FinThreeBlockEquiv

/-- Canonical equivalence `Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n` for `2 * p + r = n`, mapping the first
`Fin p` block to `0 .. p - 1`, the middle `Fin r` block to `p .. p + r - 1`, and the trailing
`Fin p` block to `p + r .. n - 1`. -/
def finThreeBlockEquiv {p r n : ℕ} (h : 2 * p + r = n) :
    Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n :=
  ((Equiv.refl (Fin p)).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Definitional expansion of `Matrix.finThreeBlockEquiv`. -/
theorem finThreeBlockEquiv_def {p r n : ℕ} (h : 2 * p + r = n) :
    finThreeBlockEquiv h =
      ((Equiv.refl (Fin p)).sumCongr finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by omega))) := by rfl

@[simp, grind =] theorem finThreeBlockEquiv_inl {p r n : ℕ} (h : 2 * p + r = n) (j : Fin p) :
    finThreeBlockEquiv h (Sum.inl j) = ⟨j.1, by omega⟩ := by ext; simp [finThreeBlockEquiv]

@[simp, grind =] theorem finThreeBlockEquiv_inr_inl {p r n : ℕ} (h : 2 * p + r = n) (k : Fin r) :
    finThreeBlockEquiv h (Sum.inr (Sum.inl k)) = ⟨p + k.1, by omega⟩ := by
  ext; simp [finThreeBlockEquiv]

@[simp, grind =] theorem finThreeBlockEquiv_inr_inr {p r n : ℕ} (h : 2 * p + r = n) (j : Fin p) :
    finThreeBlockEquiv h (Sum.inr (Sum.inr j)) = ⟨p + r + j.1, by omega⟩ := by
  ext; simp [finThreeBlockEquiv]; omega

end FinThreeBlockEquiv

/-! ### 4. Real Normal Spectral Decomposition -/

section RealNormalDecomposition

private lemma isStarNormal_real_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ :=
  ⟨fun h ↦ by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h.star_comm_self,
   fun h ↦ ⟨by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h⟩⟩

private lemma isStarNormal_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hA : IsStarNormal A) :
    IsStarNormal (Qᵀ * A * Q) := by
  have hQ2 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  rw [isStarNormal_real_iff] at hA ⊢
  calc (Qᵀ * A * Q)ᵀ * (Qᵀ * A * Q)
      = Qᵀ * Aᵀ * (Q * Qᵀ) * (A * Q) := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Qᵀ * (Aᵀ * A) * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Qᵀ * (A * Aᵀ) * Q := by rw [hA]
    _ = Qᵀ * A * (Q * Qᵀ) * (Aᵀ * Q) := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Qᵀ * A * Q) * (Qᵀ * A * Q)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma isStarNormal_submatrix {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {A : Matrix n n ℝ} (hA : IsStarNormal A) :
    IsStarNormal (A.submatrix e e) := by
  rw [isStarNormal_real_iff] at hA ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Aᵀ A e e e, hA, ← submatrix_mul_equiv A Aᵀ e e e]

private lemma fromBlocks_zero₂₁_eq_zero₁₂_of_isStarNormal {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] {B₁₁ : Matrix n₁ n₁ ℝ} {B₁₂ : Matrix n₁ n₂ ℝ}
    {B₂₂ : Matrix n₂ n₂ ℝ} (hM : IsStarNormal (fromBlocks B₁₁ B₁₂ 0 B₂₂))
    (hB₁₁ : IsStarNormal B₁₁) :
    B₁₂ = 0 ∧ IsStarNormal B₂₂ := by
  rw [isStarNormal_real_iff] at hM hB₁₁ ⊢
  have hmul :
      fromBlocks (B₁₁ᵀ * B₁₁) (B₁₁ᵀ * B₁₂) (B₁₂ᵀ * B₁₁) (B₁₂ᵀ * B₁₂ + B₂₂ᵀ * B₂₂) =
        fromBlocks (B₁₁ * B₁₁ᵀ + B₁₂ * B₁₂ᵀ) (B₁₂ * B₂₂ᵀ) (B₂₂ * B₁₂ᵀ) (B₂₂ * B₂₂ᵀ) := by
    simpa [fromBlocks_transpose, fromBlocks_multiply] using hM
  have hprod0 : B₁₂ * B₁₂ᵀ = 0 := by
    have h11 : B₁₁ᵀ * B₁₁ = B₁₁ * B₁₁ᵀ + B₁₂ * B₁₂ᵀ := congrArg toBlocks₁₁ hmul
    rw [hB₁₁] at h11; simpa using sub_eq_zero.mpr h11.symm
  have hB12 : B₁₂ = 0 := by
    ext i j
    have hdiag : ∑ k : n₂, B₁₂ i k * B₁₂ i k = 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hprod0 i) i
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (B₁₂ i k)).mp hdiag
    exact mul_self_eq_zero.mp (hall j (Finset.mem_univ j))
  exact ⟨hB12, by simpa [hB12] using congrArg toBlocks₂₂ hmul⟩

private lemma submatrix_id_perm_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (α : n ≃ n) :
    Q.submatrix id α ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  ext i j; rw [Matrix.mul_apply, ← hQ, Matrix.mul_apply]
  exact α.sum_comp fun k ↦ Q i k * Q j k

private lemma submatrix_id_perm_conj {n : Type*} [Fintype n] (Q B : Matrix n n ℝ) (α : n ≃ n) :
    Q.submatrix id α * B * (Q.submatrix id α)ᵀ = Q * B.submatrix α.symm α.symm * Qᵀ := by
  have hB : B = (B.submatrix α.symm α.symm).submatrix α α := by ext i j; simp
  calc Q.submatrix id α * B * (Q.submatrix id α)ᵀ
      = Q.submatrix (Equiv.refl n) α * (B.submatrix α.symm α.symm).submatrix α α *
          (Qᵀ).submatrix α (Equiv.refl n) := by
        rw [← hB, transpose_submatrix]; rfl
    _ = (Q * B.submatrix α.symm α.symm).submatrix (Equiv.refl n) α *
          (Qᵀ).submatrix α (Equiv.refl n) := by
        rw [submatrix_mul_equiv Q (B.submatrix α.symm α.symm) (Equiv.refl n) α α]
    _ = Q * B.submatrix α.symm α.symm * Qᵀ := by
        rw [submatrix_mul_equiv (Q * B.submatrix α.symm α.symm) Qᵀ (Equiv.refl n) α
          (Equiv.refl n)]
        rfl

private lemma reindex_mem_orthogonalGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) :
    Q.submatrix e.symm e.symm ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Q Qᵀ e.symm e.symm e.symm, hQ, submatrix_one_equiv]

private lemma exists_ker_of_eval_charpoly_field {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {μ : K} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin n) μ - A = -(A - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private def extendRealBlockEquiv (p r : ℕ) :
    Fin 1 ⊕ (Fin p ⊕ Fin r ⊕ Fin p) ≃ Fin p ⊕ Fin (r + 1) ⊕ Fin p where
  toFun := Sum.elim (fun _ ↦ Sum.inr (Sum.inl 0))
    (Sum.elim Sum.inl (Sum.elim (fun k ↦ Sum.inr (Sum.inl k.succ)) (Sum.inr ∘ Sum.inr)))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl)
    (Sum.elim (Fin.cases (Sum.inl 0) fun k' ↦ Sum.inr (Sum.inr (Sum.inl k')))
      (Sum.inr ∘ Sum.inr ∘ Sum.inr))
  left_inv := by
    rintro (i | j | k | j)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · rfl
    · simp
    · rfl
  right_inv := by
    rintro (j | k | j)
    · rfl
    · refine Fin.cases ?_ (fun k' ↦ ?_) k <;> simp
    · rfl

private lemma realNormalSchurBlock_cons_real {p r : ℕ} (a b : Fin p → ℝ) (μ₀ : ℝ)
    (μ : Fin r → ℝ) :
    (realNormalSchurBlock a b (Fin.cons μ₀ μ)).submatrix
        (extendRealBlockEquiv p r) (extendRealBlockEquiv p r) =
      fromBlocks (diagonal ![μ₀]) 0 0 (realNormalSchurBlock a b μ) := by
  ext (i | j | k | j) (i' | j' | k' | j') <;>
    simp [extendRealBlockEquiv, Fin.eq_zero, diagonal_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

private def extendComplexBlockEquiv (p r : ℕ) :
    Fin 2 ⊕ (Fin p ⊕ Fin r ⊕ Fin p) ≃ Fin (p + 1) ⊕ Fin r ⊕ Fin (p + 1) where
  toFun := Sum.elim (fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr (Sum.inr 0))
    (Sum.elim (fun j ↦ Sum.inl j.succ)
      (Sum.elim (Sum.inr ∘ Sum.inl) (fun j ↦ Sum.inr (Sum.inr j.succ))))
  invFun := Sum.elim (Fin.cases (Sum.inl 0) fun j' ↦ Sum.inr (Sum.inl j'))
    (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (Fin.cases (Sum.inl 1) fun j' ↦ Sum.inr (Sum.inr (Sum.inr j'))))
  left_inv := by
    rintro (i | j | k | j)
    · fin_cases i <;> simp
    · simp
    · rfl
    · simp
  right_inv := by
    rintro (j | k | j)
    · refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
    · rfl
    · refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private lemma realNormalSchurBlock_cons_complex {p r : ℕ} (a₀ b₀ : ℝ) (a b : Fin p → ℝ)
    (μ : Fin r → ℝ) :
    (realNormalSchurBlock (Fin.cons a₀ a) (Fin.cons b₀ b) μ).submatrix
        (extendComplexBlockEquiv p r) (extendComplexBlockEquiv p r) =
      fromBlocks (Matrix.of ![![a₀, -b₀], ![b₀, a₀]]) 0 0 (realNormalSchurBlock a b μ) := by
  ext (i | j | k | j) (i' | j' | k' | j') <;>
    (try fin_cases i) <;> (try fin_cases i') <;>
    simp [extendComplexBlockEquiv, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma complex_pair_orthogonality {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStarNormal A) {a b : ℝ} (hb : b ≠ 0) {u v : Fin N → ℝ}
    (huv_ne : u ≠ 0 ∨ v ≠ 0)
    (hu : A *ᵥ u = a • u + b • v) (hv : A *ᵥ v = -b • u + a • v) :
    u ⬝ᵥ u = v ⬝ᵥ v ∧ 0 < u ⬝ᵥ u ∧ u ⬝ᵥ v = 0 := by
  let M : Matrix (Fin N) (Fin N) ℝ := A - a • 1
  have hA_comm : Aᵀ * A = A * Aᵀ := isStarNormal_real_iff.mp hA
  have hM_comm : Mᵀ * M = M * Mᵀ := by
    simp only [M, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hA_comm]; abel
  have hMu : M *ᵥ u = b • v := by simp [M, sub_mulVec, smul_mulVec, one_mulVec, hu]
  have hMv : M *ᵥ v = (-b) • u := by simp [M, sub_mulVec, smul_mulVec, one_mulVec, hv]
  have hadj (x y : Fin N → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have hnorm_eq (x : Fin N → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    calc (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ x)) := hadj x (Mᵀ *ᵥ x)
      _ = x ⬝ᵥ ((M * Mᵀ) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x)) := by rw [← hM_comm, ← mulVec_mulVec]
      _ = (Mᵀ *ᵥ (M *ᵥ x)) ⬝ᵥ x := dotProduct_comm _ _
      _ = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := hadj (M *ᵥ x) x
  have hident (x y : Fin N → ℝ) (c : ℝ) (hx : M *ᵥ x = c • y) (hy : M *ᵥ y = (-c) • x) :
      (Mᵀ *ᵥ x + c • y) ⬝ᵥ (Mᵀ *ᵥ x + c • y) = 2 * c ^ 2 * (y ⬝ᵥ y - x ⬝ᵥ x) := by
    have h1 : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = c ^ 2 * (y ⬝ᵥ y) := by
      rw [hnorm_eq x, hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have h2 : (Mᵀ *ᵥ x) ⬝ᵥ (c • y) = -(c ^ 2 * (x ⬝ᵥ x)) := by
      rw [dotProduct_smul, hadj x y, hy, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (c • y), h1, h2,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hself_nn (x : Fin N → ℝ) : 0 ≤ x ⬝ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hp := hident u v b hMu hMv
  have hq : (Mᵀ *ᵥ v + (-b) • u) ⬝ᵥ (Mᵀ *ᵥ v + (-b) • u) = 2 * b ^ 2 * (u ⬝ᵥ u - v ⬝ᵥ v) := by
    simpa using hident v u (-b) hMv (by simpa using hMu)
  have hu_eq_v : u ⬝ᵥ u = v ⬝ᵥ v := by
    nlinarith [sq_pos_of_ne_zero hb, hself_nn (Mᵀ *ᵥ u + b • v), hself_nn (Mᵀ *ᵥ v + (-b) • u)]
  have hMTu : Mᵀ *ᵥ u = -(b • v) :=
    eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.mp (by rw [hp, hu_eq_v]; ring))
  have huv0 : u ⬝ᵥ v = 0 := by
    have hdot : b * (u ⬝ᵥ v) = -(b * (u ⬝ᵥ v)) := by
      calc b * (u ⬝ᵥ v) = u ⬝ᵥ (M *ᵥ u) := by rw [hMu, dotProduct_smul, smul_eq_mul]
        _ = (Mᵀ *ᵥ u) ⬝ᵥ u := (hadj u u).symm
        _ = -(b * (u ⬝ᵥ v)) := by
            rw [hMTu, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    exact (mul_eq_zero.mp (show (2 * b) * (u ⬝ᵥ v) = 0 by linarith)).resolve_left
      (mul_ne_zero two_ne_zero hb)
  have hu_pos : 0 < u ⬝ᵥ u := by
    rcases huv_ne with hne | hne
    · exact lt_of_le_of_ne (hself_nn u) fun h0 ↦ hne (dotProduct_self_eq_zero.mp h0.symm)
    · rw [hu_eq_v]
      exact lt_of_le_of_ne (hself_nn v) fun h0 ↦ hne (dotProduct_self_eq_zero.mp h0.symm)
  exact ⟨hu_eq_v, hu_pos, huv0⟩

private lemma exists_complex_upper_root_of_no_real_roots {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hroots : A.charpoly.roots = 0) :
    ∃ z : ℂ, 0 < z.im ∧ ((A.map Complex.ofReal).charpoly).eval (star z) = 0 := by
  let AC : Matrix (Fin N) (Fin N) ℂ := A.map (algebraMap ℝ ℂ)
  have hAC_char : AC.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := charpoly_map A (algebraMap ℝ ℂ)
  have hdeg : 0 < AC.charpoly.degree := by
    rw [degree_eq_natDegree (charpoly_monic AC).ne_zero, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_pos.mpr hN
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
  rw [IsRoot.def, hAC_char, eval_map_algebraMap] at hz₀
  have hz₀_im : z₀.im ≠ 0 := fun him ↦ by
    have hz₀_eq : z₀ = algebraMap ℝ ℂ z₀.re := Complex.ext rfl (by simpa using him)
    rw [hz₀_eq, Polynomial.aeval_algebraMap_apply ℂ z₀.re A.charpoly] at hz₀
    simp only [Complex.coe_algebraMap, Complex.ofReal_eq_zero, coe_aeval_eq_eval] at hz₀
    have hmem : z₀.re ∈ A.charpoly.roots :=
      (mem_roots (charpoly_monic A).ne_zero).mpr hz₀
    rw [hroots] at hmem; exact Multiset.notMem_zero _ hmem
  have hconj : aeval (star z₀) A.charpoly = 0 := by
    have h := Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom z₀ A.charpoly
    simpa [hz₀] using h
  have heval_iff (w : ℂ) : ((A.map Complex.ofReal).charpoly).eval w = aeval w A.charpoly := by
    change AC.charpoly.eval w = _; rw [hAC_char, eval_map_algebraMap]
  by_cases hpos : 0 < z₀.im
  · exact ⟨z₀, hpos, by rw [heval_iff, hconj]⟩
  · refine ⟨star z₀, ?_, by rw [heval_iff, star_star, hz₀]⟩
    simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hz₀_im)

private lemma real_step_split {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : IsStarNormal A) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ A.charpoly.roots) :
    ∃ (Q₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (A' : Matrix (Fin d) (Fin d) ℝ)
      (e₁ : Fin 1 ⊕ Fin d ≃ Fin (d + 1)),
      Q₁ ∈ orthogonalGroup (Fin (d + 1)) ℝ ∧
      IsStarNormal A' ∧
      A = Q₁ * (fromBlocks (diagonal ![μ₀]) 0 0 A').submatrix e₁.symm e₁.symm * Q₁ᵀ := by
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := exists_ker_of_eval_charpoly_field (isRoot_of_mem_roots hμ₀)
  let u₀_raw : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 v₀
  let u₀ : EuclideanSpace ℝ (Fin (d + 1)) := (‖u₀_raw‖⁻¹ : ℝ) • u₀_raw
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr fun h ↦ hv₀_ne (congrArg WithLp.ofLp h))]
  have hAu₀ : A *ᵥ u₀.ofLp = μ₀ • u₀.ofLp := by
    change A *ᵥ ((‖u₀_raw‖⁻¹ : ℝ) • v₀) = μ₀ • ((‖u₀_raw‖⁻¹ : ℝ) • v₀)
    rw [mulVec_smul, hv₀_eig, smul_comm]
  have horth : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj; simp [hu₀_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : b 0 = u₀ := hb 0 (Set.mem_singleton 0)
  let Q₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix b.toBasis
  have hQ₁ : Q₁ ∈ orthogonalGroup (Fin (d + 1)) ℝ := by
    have hU := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
    rw [mem_orthogonalGroup_iff]; simpa [Q₁, mem_unitaryGroup_iff, star_eq_conjTranspose] using hU
  have hQ₁_apply (j k) : Q₁ j k = (b k).ofLp j := by simp [Q₁, Module.Basis.toMatrix_apply]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Q₁ᵀ * A * Q₁
  have hB_col (i : Fin (d + 1)) : B i 0 = μ₀ * ⟪b i, b 0⟫_ℝ := by
    have hAQ₁ (k) : (A * Q₁) k 0 = μ₀ * u₀.ofLp k := by
      rw [Matrix.mul_apply, show (∑ l, A k l * Q₁ l 0) = (A *ᵥ u₀.ofLp) k by
        simp [mulVec, dotProduct, hQ₁_apply, hb0], hAu₀]; rfl
    rw [show B = Q₁ᵀ * (A * Q₁) from Matrix.mul_assoc _ _ _, Matrix.mul_apply, hb0,
      PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, hQ₁_apply, hAQ₁ k, RCLike.inner_apply]
    change (b i).ofLp k * (μ₀ * u₀.ofLp k) = μ₀ * (u₀.ofLp k * (b i).ofLp k); ring
  have hB00 : B 0 0 = μ₀ := by
    rw [hB_col 0, real_inner_self_eq_norm_sq, hb0, hu₀_norm, one_pow, mul_one]
  have hB_succ0 (i : Fin d) : B i.succ 0 = 0 := by
    rw [hB_col i.succ, b.orthonormal.2 (Fin.succ_ne_zero i), mul_zero]
  let e₁ : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))
  have he₁_inl (i : Fin 1) : e₁ (Sum.inl i) = 0 := by ext; simp [e₁, Fin.eq_zero i]
  have he₁_inr (i : Fin d) : e₁ (Sum.inr i) = i.succ := Fin.ext (by simp [e₁])
  let A' : Matrix (Fin d) (Fin d) ℝ := B.submatrix Fin.succ Fin.succ
  let B₁₂ : Matrix (Fin 1) (Fin d) ℝ := B.submatrix (e₁ ∘ Sum.inl) (e₁ ∘ Sum.inr)
  have hB_sub : B.submatrix e₁ e₁ = fromBlocks (diagonal ![μ₀]) B₁₂ 0 A' := by
    ext (i | i) (j | j)
    · simp [Fin.eq_zero i, Fin.eq_zero j, he₁_inl, hB00]
    · rfl
    · simp [Fin.eq_zero j, he₁_inl, he₁_inr, hB_succ0]
    · simp [A', he₁_inr]
  have hB_norm : IsStarNormal (fromBlocks (diagonal ![μ₀]) B₁₂ 0 A') := by
    rw [← hB_sub]; exact isStarNormal_submatrix e₁ (isStarNormal_conj_orthogonal hQ₁ hA)
  have hdiag_norm : IsStarNormal (diagonal ![μ₀]) := by
    rw [isStarNormal_real_iff, diagonal_transpose]
  obtain ⟨hB₁₂, hA'_norm⟩ := fromBlocks_zero₂₁_eq_zero₁₂_of_isStarNormal hB_norm hdiag_norm
  rw [hB₁₂] at hB_sub
  have hQ₁_orth : Q₁ * Q₁ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ₁
  have hB_eq : B = (fromBlocks (diagonal ![μ₀]) 0 0 A').submatrix e₁.symm e₁.symm := by
    rw [← hB_sub]; ext i j; simp
  refine ⟨Q₁, A', e₁, hQ₁, hA'_norm, ?_⟩
  calc A = (Q₁ * Q₁ᵀ) * A * (Q₁ * Q₁ᵀ) := by rw [hQ₁_orth]; simp
    _ = Q₁ * B * Q₁ᵀ := by simp only [B, Matrix.mul_assoc]
    _ = Q₁ * (fromBlocks (diagonal ![μ₀]) 0 0 A').submatrix e₁.symm e₁.symm * Q₁ᵀ := by rw [hB_eq]

private lemma complex_step_split {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStarNormal A) (hroots : A.charpoly.roots = 0) :
    ∃ (d : ℕ) (hd : N = d + 2) (Q₁ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ)
      (A' : Matrix (Fin d) (Fin d) ℝ) (e₂ : Fin 2 ⊕ Fin d ≃ Fin (d + 2)) (lam₀ θ₀ : ℝ),
      Q₁ ∈ orthogonalGroup (Fin (d + 2)) ℝ ∧
      0 < lam₀ ∧
      θ₀ ∈ Set.Ioo 0 Real.pi ∧
      IsStarNormal A' ∧
      ((hd ▸ A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) =
        Q₁ * (fromBlocks (Matrix.of ![![lam₀ * Real.cos θ₀, -(lam₀ * Real.sin θ₀)],
          ![lam₀ * Real.sin θ₀, lam₀ * Real.cos θ₀]]) 0 0 A').submatrix e₂.symm e₂.symm *
          Q₁ᵀ) := by
  obtain ⟨z, hz_im, hz_eval⟩ := exists_complex_upper_root_of_no_real_roots hN hroots
  obtain ⟨w, hw_ne, hw_eig⟩ := exists_ker_of_eval_charpoly_field hz_eval
  let u : Fin N → ℝ := fun i ↦ (w i).re
  let v : Fin N → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h; exact hw_ne (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hAu : A *ᵥ u = z.re • u + z.im • v := by
    ext i; simpa [mulVec, dotProduct, u, v, sub_eq_add_neg] using
      congrArg Complex.re (congrFun hw_eig i)
  have hAv : A *ᵥ v = -z.im • u + z.re • v := by
    ext i
    have hi := congrArg Complex.im (congrFun hw_eig i)
    simp only [mulVec, dotProduct, Complex.im_sum, map_apply, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Pi.add_apply] at hi ⊢
    have hlhs : (∑ x, A i x * (w x).im) = (A *ᵥ v) i := rfl
    rw [hlhs] at hi
    change (A *ᵥ v) i = -z.im * u i + z.re * v i
    linarith [show (w i).re = u i from rfl, show (w i).im = v i from rfl]
  obtain ⟨huv_eq, hu_pos, huv_orth⟩ :=
    complex_pair_orthogonality hA hz_im.ne' huv_ne hAu hAv
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by omega
    subst hN1
    simp only [dotProduct, Fin.sum_univ_one] at huv_eq hu_pos huv_orth
    rcases mul_eq_zero.mp huv_orth with hu0 | hv0 <;> nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN2
  let u_lp : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 u
  let v_lp : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 v
  have hu_norm_sq : ‖u_lp‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u_lp, dotProduct, sq]
  have hv_norm_sq : ‖v_lp‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v_lp, dotProduct, sq]
  have hu_norm_pos : 0 < ‖u_lp‖ := by nlinarith [norm_nonneg u_lp]
  have hv_norm_eq : ‖v_lp‖ = ‖u_lp‖ := by
    have hsq : ‖v_lp‖ ^ 2 = ‖u_lp‖ ^ 2 := by rw [hv_norm_sq, hu_norm_sq, huv_eq]
    nlinarith [norm_nonneg u_lp, norm_nonneg v_lp]
  let c : ℝ := ‖u_lp‖⁻¹
  let q₁ : EuclideanSpace ℝ (Fin (d + 2)) := c • u_lp
  let q₂ : EuclideanSpace ℝ (Fin (d + 2)) := c • v_lp
  have hq₁_norm : ‖q₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos),
      inv_mul_cancel₀ hu_norm_pos.ne']
  have hq₂_norm : ‖q₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos), hv_norm_eq,
      inv_mul_cancel₀ hu_norm_pos.ne']
  have hq₁₂_orth : ⟪q₁, q₂⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hinner_uv : ⟪u_lp, v_lp⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]; simpa [u_lp, v_lp, dotProduct, mul_comm] using huv_orth
    rw [hinner_uv, mul_zero, mul_zero]
  have hAq₁ : A *ᵥ q₁.ofLp = z.re • q₁.ofLp + z.im • q₂.ofLp := by
    change A *ᵥ (c • u) = z.re • (c • u) + z.im • (c • v)
    rw [mulVec_smul, hAu, smul_add, smul_comm c z.re, smul_comm c z.im]
  have hAq₂ : A *ᵥ q₂.ofLp = -z.im • q₁.ofLp + z.re • q₂.ofLp := by
    change A *ᵥ (c • v) = -z.im • (c • u) + z.re • (c • v)
    rw [mulVec_smul, hAv, smul_add, smul_comm c (-z.im), smul_comm c z.re]
  let f2 : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) := fun i ↦ if i = 0 then q₁ else q₂
  have h01 : (0 : Fin (d + 2)) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have horth : Orthonormal ℝ (({0, 1} : Set (Fin (d + 2))).domRestrict f2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [f2, hq₁_norm]
    · simp [Subtype.ext_iff, f2, h01, h01.symm, hq₁₂_orth]
    · simp [Subtype.ext_iff, f2, h01.symm, real_inner_comm q₁, hq₁₂_orth]
    · simp [f2, h01.symm, hq₂_norm]
  obtain ⟨b_orth, hb_orth⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : b_orth 0 = q₁ := by simpa [f2] using hb_orth 0 (by simp)
  have hb1 : b_orth 1 = q₂ := by simpa [f2, h01.symm] using hb_orth 1 (by simp)
  let Q₁ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    (EuclideanSpace.basisFun (Fin (d + 2)) ℝ).toBasis.toMatrix b_orth.toBasis
  have hQ₁ : Q₁ ∈ orthogonalGroup (Fin (d + 2)) ℝ := by
    have hU :=
      (EuclideanSpace.basisFun (Fin (d + 2)) ℝ).toMatrix_orthonormalBasis_mem_unitary b_orth
    rw [mem_orthogonalGroup_iff]; simpa [Q₁, mem_unitaryGroup_iff, star_eq_conjTranspose] using hU
  have hQ₁_apply (j k) : Q₁ j k = (b_orth k).ofLp j := by simp [Q₁, Module.Basis.toMatrix_apply]
  let B : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := Q₁ᵀ * A * Q₁
  have hB_col0 (i : Fin (d + 2)) :
      B i 0 = z.re * ⟪b_orth i, b_orth 0⟫_ℝ + z.im * ⟪b_orth i, b_orth 1⟫_ℝ := by
    have hAQ0 (k) : (A * Q₁) k 0 = z.re * q₁.ofLp k + z.im * q₂.ofLp k := by
      rw [Matrix.mul_apply, show (∑ l, A k l * Q₁ l 0) = (A *ᵥ q₁.ofLp) k by
        simp [mulVec, dotProduct, hQ₁_apply, hb0], hAq₁]; rfl
    rw [show B = Q₁ᵀ * (A * Q₁) from Matrix.mul_assoc _ _ _, Matrix.mul_apply, hb0, hb1,
      PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, hQ₁_apply, hAQ0 k, RCLike.inner_apply, RCLike.inner_apply]
    change (b_orth i).ofLp k * (z.re * q₁.ofLp k + z.im * q₂.ofLp k) =
      z.re * (q₁.ofLp k * (b_orth i).ofLp k) + z.im * (q₂.ofLp k * (b_orth i).ofLp k); ring
  have hB_col1 (i : Fin (d + 2)) :
      B i 1 = -z.im * ⟪b_orth i, b_orth 0⟫_ℝ + z.re * ⟪b_orth i, b_orth 1⟫_ℝ := by
    have hAQ1 (k) : (A * Q₁) k 1 = -z.im * q₁.ofLp k + z.re * q₂.ofLp k := by
      rw [Matrix.mul_apply, show (∑ l, A k l * Q₁ l 1) = (A *ᵥ q₂.ofLp) k by
        simp [mulVec, dotProduct, hQ₁_apply, hb1], hAq₂]; rfl
    rw [show B = Q₁ᵀ * (A * Q₁) from Matrix.mul_assoc _ _ _, Matrix.mul_apply, hb0, hb1,
      PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, hQ₁_apply, hAQ1 k, RCLike.inner_apply, RCLike.inner_apply]
    change (b_orth i).ofLp k * (-z.im * q₁.ofLp k + z.re * q₂.ofLp k) =
      -z.im * (q₁.ofLp k * (b_orth i).ofLp k) + z.re * (q₂.ofLp k * (b_orth i).ofLp k); ring
  let e₂ : Fin 2 ⊕ Fin d ≃ Fin (d + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 d))
  have he₂_inl0 : e₂ (Sum.inl 0) = 0 := by ext; simp [e₂]
  have he₂_inl1 : e₂ (Sum.inl 1) = 1 := by ext; simp [e₂]
  have he₂_inr_ne0 (k : Fin d) : e₂ (Sum.inr k) ≠ 0 := fun hk ↦ by
    have := congrArg Fin.val hk; simp [e₂] at this
  have he₂_inr_ne1 (k : Fin d) : e₂ (Sum.inr k) ≠ 1 := fun hk ↦ by
    have := congrArg Fin.val hk; simp [e₂] at this
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![z.re, -z.im], ![z.im, z.re]]
  let B₁₂ : Matrix (Fin 2) (Fin d) ℝ := B.submatrix (e₂ ∘ Sum.inl) (e₂ ∘ Sum.inr)
  let A' : Matrix (Fin d) (Fin d) ℝ := B.submatrix (e₂ ∘ Sum.inr) (e₂ ∘ Sum.inr)
  have h01_in : ⟪b_orth 0, b_orth 1⟫_ℝ = 0 := b_orth.orthonormal.2 h01
  have h10_in : ⟪b_orth 1, b_orth 0⟫_ℝ = 0 := b_orth.orthonormal.2 h01.symm
  have hB_sub : B.submatrix e₂ e₂ = fromBlocks P₀ B₁₂ 0 A' := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [P₀, he₂_inl0, he₂_inl1, hB_col0, hB_col1, h01_in, h10_in]
    · rfl
    · fin_cases j <;>
        simp [he₂_inl0, he₂_inl1, hB_col0, hB_col1, b_orth.orthonormal.2 (he₂_inr_ne0 i),
          b_orth.orthonormal.2 (he₂_inr_ne1 i)]
    · rfl
  have hP₀_norm : IsStarNormal P₀ := by
    rw [isStarNormal_real_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB_norm : IsStarNormal (fromBlocks P₀ B₁₂ 0 A') := by
    rw [← hB_sub]; exact isStarNormal_submatrix e₂ (isStarNormal_conj_orthogonal hQ₁ hA)
  obtain ⟨hB₁₂, hA'_norm⟩ := fromBlocks_zero₂₁_eq_zero₁₂_of_isStarNormal hB_norm hP₀_norm
  rw [hB₁₂] at hB_sub
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_im
  have hlam_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have harg_pos : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz_im.le) fun h0 ↦ ?_
    have hsin := Complex.sin_arg z
    rw [← h0, Real.sin_zero, eq_comm, div_eq_zero_iff] at hsin
    exact hz_im.ne' (hsin.resolve_right hlam_pos.ne')
  have harg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
  have hP₀_polar : P₀ = Matrix.of ![![‖z‖ * Real.cos z.arg, -(‖z‖ * Real.sin z.arg)],
      ![‖z‖ * Real.sin z.arg, ‖z‖ * Real.cos z.arg]] := by
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hQ₁_orth : Q₁ * Q₁ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ₁
  have hB_eq : B = (fromBlocks P₀ 0 0 A').submatrix e₂.symm e₂.symm := by
    rw [← hB_sub]; ext i j; simp
  have hA_eq : A = Q₁ * (fromBlocks P₀ 0 0 A').submatrix e₂.symm e₂.symm * Q₁ᵀ := by
    calc A = (Q₁ * Q₁ᵀ) * A * (Q₁ * Q₁ᵀ) := by rw [hQ₁_orth]; simp
      _ = Q₁ * B * Q₁ᵀ := by simp only [B, Matrix.mul_assoc]
      _ = Q₁ * (fromBlocks P₀ 0 0 A').submatrix e₂.symm e₂.symm * Q₁ᵀ := by rw [hB_eq]
  exact ⟨d, rfl, Q₁, A', e₂, ‖z‖, z.arg, hQ₁, hlam_pos, ⟨harg_pos, harg_lt⟩, hA'_norm,
    hP₀_polar ▸ hA_eq⟩

private lemma realNormalSchur_aux :
    ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ), IsStarNormal A →
      ∃ (p r : ℕ) (_ : 2 * p + r = N) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin N)
        (Q : Matrix (Fin N) (Fin N) ℝ) (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
        Q ∈ orthogonalGroup (Fin N) ℝ ∧
        (∀ j : Fin p, 0 < lam j) ∧
        (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
        A = Q *
          (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
            (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A hA
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨0, 0, rfl, finThreeBlockEquiv rfl, 1, Fin.elim0, Fin.elim0, Fin.elim0,
        Submonoid.one_mem _, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
      ext i; exact i.elim0
    · by_cases hroots_empty : A.charpoly.roots = 0
      · obtain ⟨d, rfl, Q₁, A', e₂, lam₀, θ₀, hQ₁, hlam₀, hθ₀, hA', hA_eq⟩ :=
          complex_step_split (Nat.pos_of_ne_zero hN0) hA hroots_empty
        dsimp only at hA_eq
        obtain ⟨p, r, hpr', e', Q', lam', θ', μ, hQ', hlam', hθ', hA'_eq⟩ :=
          ih d (by omega) A' hA'
        let Q₂ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
          (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q').submatrix e₂.symm e₂.symm
        have hQ₂ : Q₂ ∈ orthogonalGroup (Fin (d + 2)) ℝ := by
          refine reindex_mem_orthogonalGroup e₂ ?_
          rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
          simp [(mem_orthogonalGroup_iff _ _).mp hQ', fromBlocks_one]
        let lam : Fin (p + 1) → ℝ := Fin.cons lam₀ lam'
        let θ : Fin (p + 1) → ℝ := Fin.cons θ₀ θ'
        let a : Fin (p + 1) → ℝ := fun j ↦ lam j * Real.cos (θ j)
        let b : Fin (p + 1) → ℝ := fun j ↦ lam j * Real.sin (θ j)
        let a' : Fin p → ℝ := fun j ↦ lam' j * Real.cos (θ' j)
        let b' : Fin p → ℝ := fun j ↦ lam' j * Real.sin (θ' j)
        have ha_cons : a = Fin.cons (lam₀ * Real.cos θ₀) a' := by
          ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        have hb_cons : b = Fin.cons (lam₀ * Real.sin θ₀) b' := by
          ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        let e_new : Fin (p + 1) ⊕ Fin r ⊕ Fin (p + 1) ≃ Fin (d + 2) :=
          (extendComplexBlockEquiv p r).symm.trans (((Equiv.refl (Fin 2)).sumCongr e').trans e₂)
        refine ⟨p + 1, r, by omega, e_new, Q₁ * Q₂, lam, θ, μ, Submonoid.mul_mem _ hQ₁ hQ₂,
          Fin.cases hlam₀ hlam', Fin.cases hθ₀ hθ', ?_⟩
        have hsub2 :
            (realNormalSchurBlock a b μ).submatrix
              (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r))
              (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r)) =
            fromBlocks (Matrix.of ![![lam₀ * Real.cos θ₀, -(lam₀ * Real.sin θ₀)],
              ![lam₀ * Real.sin θ₀, lam₀ * Real.cos θ₀]]) 0 0
              ((realNormalSchurBlock a' b' μ).submatrix e'.symm e'.symm) := by
          change ((realNormalSchurBlock a b μ).submatrix
            (extendComplexBlockEquiv p r) (extendComplexBlockEquiv p r)).submatrix
            ((Equiv.refl (Fin 2)).sumCongr e'.symm) ((Equiv.refl (Fin 2)).sumCongr e'.symm) = _
          rw [ha_cons, hb_cons, realNormalSchurBlock_cons_complex]
          ext (i | x) (j | y) <;> simp
        have hblock :
            fromBlocks (Matrix.of ![![lam₀ * Real.cos θ₀, -(lam₀ * Real.sin θ₀)],
              ![lam₀ * Real.sin θ₀, lam₀ * Real.cos θ₀]]) 0 0 A' =
            fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q' *
              ((realNormalSchurBlock a b μ).submatrix
                (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r))
                (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r))) *
              (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q')ᵀ := by
          rw [hsub2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
          simp only [Matrix.one_mul, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
            zero_add, transpose_one, Matrix.mul_one]
          rw [hA'_eq]
        have hreind :
            (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q' *
              ((realNormalSchurBlock a b μ).submatrix
                (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r))
                (((Equiv.refl (Fin 2)).sumCongr e'.symm).trans (extendComplexBlockEquiv p r))) *
              (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q')ᵀ).submatrix e₂.symm e₂.symm =
            Q₂ * (realNormalSchurBlock a b μ).submatrix e_new.symm e_new.symm * Q₂ᵀ := by
          rw [← submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm,
            ← submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm, ← transpose_submatrix]
          rfl
        rw [hA_eq, hblock, hreind]; simp only [transpose_mul, Matrix.mul_assoc]; rfl
      · obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hroots_empty
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        obtain ⟨Q₁, A', e₁, hQ₁, hA', hA_eq⟩ := real_step_split hA hμ₀
        obtain ⟨p, r, hpr', e', Q', lam, θ, μ', hQ', hlam, hθ, hA'_eq⟩ :=
          ih d (Nat.lt_succ_self d) A' hA'
        let Q₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
          (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q').submatrix e₁.symm e₁.symm
        have hQ₂ : Q₂ ∈ orthogonalGroup (Fin (d + 1)) ℝ := by
          refine reindex_mem_orthogonalGroup e₁ ?_
          rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
          simp [(mem_orthogonalGroup_iff _ _).mp hQ', fromBlocks_one]
        let μ : Fin (r + 1) → ℝ := Fin.cons μ₀ μ'
        let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
        let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
        let e_new : Fin p ⊕ Fin (r + 1) ⊕ Fin p ≃ Fin (d + 1) :=
          (extendRealBlockEquiv p r).symm.trans (((Equiv.refl (Fin 1)).sumCongr e').trans e₁)
        refine ⟨p, r + 1, by omega, e_new, Q₁ * Q₂, lam, θ, μ, Submonoid.mul_mem _ hQ₁ hQ₂,
          hlam, hθ, ?_⟩
        have hsub1 :
            (realNormalSchurBlock a b μ).submatrix
              (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r))
              (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r)) =
            fromBlocks (diagonal ![μ₀]) 0 0
              ((realNormalSchurBlock a b μ').submatrix e'.symm e'.symm) := by
          change ((realNormalSchurBlock a b μ).submatrix
            (extendRealBlockEquiv p r) (extendRealBlockEquiv p r)).submatrix
            ((Equiv.refl (Fin 1)).sumCongr e'.symm) ((Equiv.refl (Fin 1)).sumCongr e'.symm) = _
          rw [realNormalSchurBlock_cons_real a b μ₀ μ']; ext (i | x) (j | y) <;> simp
        have hblock :
            fromBlocks (diagonal ![μ₀]) 0 0 A' =
            fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q' *
              ((realNormalSchurBlock a b μ).submatrix
                (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r))
                (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r))) *
              (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q')ᵀ := by
          rw [hsub1, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
          simp only [Matrix.one_mul, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
            zero_add, transpose_one, Matrix.mul_one]
          rw [hA'_eq]
        have hreind :
            (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q' *
              ((realNormalSchurBlock a b μ).submatrix
                (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r))
                (((Equiv.refl (Fin 1)).sumCongr e'.symm).trans (extendRealBlockEquiv p r))) *
              (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Q')ᵀ).submatrix e₁.symm e₁.symm =
            Q₂ * (realNormalSchurBlock a b μ).submatrix e_new.symm e_new.symm * Q₂ᵀ := by
          rw [← submatrix_mul_equiv _ _ e₁.symm e₁.symm e₁.symm,
            ← submatrix_mul_equiv _ _ e₁.symm e₁.symm e₁.symm, ← transpose_submatrix]
          rfl
        rw [hA_eq, hblock, hreind]; simp only [transpose_mul, Matrix.mul_assoc]; rfl

private lemma charpoly_conj_orthogonal_general {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    (Q * M * Qᵀ).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hQ,
    Matrix.one_mul]

/-- **Real normal spectral block decomposition on `Fin n`**: every real normal `n × n` matrix `A`
is orthogonally similar via `Matrix.finThreeBlockEquiv` to a split real normal Schur block matrix
with positive moduli `0 < lam j`, angles `θ j ∈ (0, π)`, and real root tuple `μ`. -/
theorem exists_mem_orthogonalGroup_realNormalSchurBlock_fin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsStarNormal A) :
    ∃ (p r : ℕ) (hpr : 2 * p + r = n)
      (Q : Matrix (Fin n) (Fin n) ℝ) (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin p, 0 < lam j) ∧
      (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      A = Q *
        (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
          (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix
          (finThreeBlockEquiv hpr).symm (finThreeBlockEquiv hpr).symm * Qᵀ ∧
      A.charpoly.roots = Multiset.map μ Finset.univ.val := by
  obtain ⟨p, r, hpr, e, Q, lam, θ, μ, hQ, hlam, hθ, hA_eq⟩ := realNormalSchur_aux n A hA
  let e₀ := finThreeBlockEquiv hpr
  let β : Fin n ≃ Fin n := e₀.symm.trans e
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := Q.submatrix id β
  have hQ₀ : Q₀ ∈ orthogonalGroup (Fin n) ℝ := submatrix_id_perm_mem_orthogonalGroup hQ β
  have hA_eq₀ : A = Q₀ *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e₀.symm e₀.symm * Q₀ᵀ := by
    rw [submatrix_id_perm_conj Q _ β, hA_eq]; congr 2; ext i j; simp [β, e₀]
  refine ⟨p, r, hpr, Q₀, lam, θ, μ, hQ₀, hlam, hθ, hA_eq₀, ?_⟩
  have hb_ne : ∀ j : Fin p, lam j * Real.sin (θ j) ≠ 0 := fun j ↦
    mul_ne_zero (hlam j).ne' (Real.sin_pos_of_mem_Ioo (hθ j)).ne'
  have hchar : A.charpoly =
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).charpoly := by
    rw [hA_eq₀, charpoly_conj_orthogonal_general hQ₀]
    exact charpoly_reindex e₀ (realNormalSchurBlock _ _ μ)
  rw [hchar, realNormalSchurBlock_roots_eq _ _ μ hb_ne]

/-- **Real normal spectral block decomposition**: every real normal matrix `A : Matrix n n ℝ` on a
finite index type `n` admits dimensions `2 * p + r = Fintype.card n`, an equivalence
`e : Fin p ⊕ Fin r ⊕ Fin p ≃ n`, an orthogonal matrix `Q ∈ Matrix.orthogonalGroup n ℝ`, moduli
`lam : Fin p → ℝ` with `0 < lam j`, angles `θ : Fin p → ℝ` in `(0, π)`, and real eigenvalues
`μ : Fin r → ℝ` enumerating `A.charpoly.roots` with multiplicity. -/
theorem exists_mem_orthogonalGroup_realNormalSchurBlock {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsStarNormal A) :
    ∃ (p r : ℕ) (_ : 2 * p + r = Fintype.card n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
      (Q : Matrix n n ℝ) (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧
      (∀ j : Fin p, 0 < lam j) ∧
      (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      A = Q *
        (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
          (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ ∧
      A.charpoly.roots = Multiset.map μ Finset.univ.val := by
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  obtain ⟨p, r, hpr, Q₀, lam, θ, μ, hQ₀, hlam, hθ, hA₀_eq, hroots⟩ :=
    exists_mem_orthogonalGroup_realNormalSchurBlock_fin (A.submatrix en en)
      (isStarNormal_submatrix en hA)
  let e : Fin p ⊕ Fin r ⊕ Fin p ≃ n := (finThreeBlockEquiv hpr).trans en
  let Q : Matrix n n ℝ := Q₀.submatrix en.symm en.symm
  have hQ : Q ∈ orthogonalGroup n ℝ := reindex_mem_orthogonalGroup en hQ₀
  refine ⟨p, r, hpr, e, Q, lam, θ, μ, hQ, hlam, hθ, ?_, ?_⟩
  · calc A = (A.submatrix en en).submatrix en.symm en.symm := by ext i j; simp
      _ = (Q₀ *
            (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
              (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix
              (finThreeBlockEquiv hpr).symm (finThreeBlockEquiv hpr).symm *
            Q₀ᵀ).submatrix en.symm en.symm := by rw [hA₀_eq]
      _ = Q *
            (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
              (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm *
            Qᵀ := by
          rw [← submatrix_mul_equiv _ _ en.symm en.symm en.symm,
            ← submatrix_mul_equiv _ _ en.symm en.symm en.symm, ← transpose_submatrix]
          rfl
  · have hchar : A.charpoly = (A.submatrix en en).charpoly := by
      simpa using (charpoly_reindex en.symm A).symm
    rw [hchar, hroots]

end RealNormalDecomposition

/-! ### 5. Symmetric, Skew-Symmetric, and Orthogonal Specializations -/

section SpecialCases

private lemma conj_orthogonal_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Q X Y : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) :
    Q * X * Qᵀ = Q * Y * Qᵀ ↔ X = Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  calc X = (Qᵀ * Q) * X * (Qᵀ * Q) := by rw [hQ1]; simp
    _ = Qᵀ * (Q * X * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * (Q * Y * Qᵀ) * Q := by rw [h]
    _ = (Qᵀ * Q) * Y * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hQ1]; simp

/-- A real normal matrix written in split real normal Schur form with `0 < lam j` and
`θ j ∈ (0, π)` is symmetric if and only if it has no `2 × 2` non-real blocks (`p = 0`). -/
theorem isSymm_iff_realNormalSchur_zero_complex {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    A.IsSymm ↔ p = 0 := by
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  have hAT : Aᵀ = Q * (realNormalSchurBlock a (-b) μ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix,
      realNormalSchurBlock_transpose, Matrix.mul_assoc]
  rw [IsSymm, hAT, hA, conj_orthogonal_eq_iff hQ]
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hp
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    have hj₀ : -b j₀ = b j₀ := by
      have heq := congrArg (fun M ↦ M.submatrix e e) h
      simpa [diagonal_apply_eq] using congrFun (congrFun heq (Sum.inr (Sum.inr j₀))) (Sum.inl j₀)
    linarith [mul_pos (hlam j₀) (Real.sin_pos_of_mem_Ioo (hθ j₀))]
  · subst hp
    have hb0 : -b = b := by ext j; exact j.elim0
    rw [hb0]

/-- The characteristic polynomial of any real symmetric matrix `A : Matrix n n ℝ` splits completely
over `ℝ`: `A.charpoly.roots.card = Fintype.card n`. -/
theorem card_roots_charpoly_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.charpoly.roots.card = Fintype.card n := by
  have hnorm : IsStarNormal A := by rw [isStarNormal_real_iff, hA.eq]
  obtain ⟨p, r, hpr, e, Q, lam, θ, μ, hQ, hlam, hθ, hA_eq, hroots⟩ :=
    exists_mem_orthogonalGroup_realNormalSchurBlock A hnorm
  have hp0 : p = 0 := (isSymm_iff_realNormalSchur_zero_complex e hQ hlam hθ hA_eq).mp hA
  rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  omega

/-- Every real skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`) is normal (`IsStarNormal Ω`). -/
theorem isStarNormal_of_transpose_eq_neg {n : Type*} [Fintype n] {Ω : Matrix n n ℝ}
    (hΩ : Ωᵀ = -Ω) :
    IsStarNormal Ω := by
  rw [isStarNormal_real_iff, hΩ, Matrix.neg_mul, Matrix.mul_neg]

/-- A real normal matrix written in split real normal Schur form with `0 < lam j` and
`θ j ∈ (0, π)` is skew-symmetric (`Aᵀ = -A`) if and only if `θ j = π / 2` for every `j` and
`μ k = 0` for every `k`. -/
theorem transpose_eq_neg_realNormalSchurBlock_iff {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    Aᵀ = -A ↔ (∀ j : Fin p, θ j = Real.pi / 2) ∧ (∀ k : Fin r, μ k = 0) := by
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  have hAT : Aᵀ = Q * (realNormalSchurBlock a (-b) μ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix,
      realNormalSchurBlock_transpose, Matrix.mul_assoc]
  have hnegA : -A = Q * (-realNormalSchurBlock a b μ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, ← Matrix.neg_mul, ← Matrix.mul_neg]; rfl
  rw [hAT, hnegA, conj_orthogonal_eq_iff hQ]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun ⟨hθ_pi, hμ0⟩ ↦ ?_⟩
  · have heq := congrArg (fun M ↦ M.submatrix e e) h
    have hj : a j = -a j := by
      simpa [diagonal_apply_eq] using congrFun (congrFun heq (Sum.inl j)) (Sum.inl j)
    have hcos0 : Real.cos (θ j) = 0 :=
      (mul_eq_zero.mp (show a j = 0 by linarith)).resolve_left (hlam j).ne'
    exact Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (hθ j))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [hcos0, Real.cos_pi_div_two])
  · have heq := congrArg (fun M ↦ M.submatrix e e) h
    have hk : μ k = -μ k := by
      simpa [diagonal_apply_eq] using
        congrFun (congrFun heq (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl k))
    linarith
  · have ha0 : a = 0 := funext fun j ↦ by simp [a, hθ_pi j]
    have hμ_eq : μ = 0 := funext hμ0
    rw [ha0, hμ_eq]
    congr 1
    ext (i | k | i) (j | l | j) <;>
      simp only [Matrix.neg_apply, realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
        realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
        realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
        realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
        realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply, Pi.neg_apply] <;>
      (try split_ifs) <;> ring

/-- **Real skew-symmetric canonical block decomposition**: every real skew-symmetric matrix
`Ω : Matrix n n ℝ` (`Ωᵀ = -Ω`) is orthogonally similar to `Matrix.realNormalSchurBlock 0 σ 0` for
a positive antitone tuple `σ : Fin p → ℝ`. -/
theorem exists_mem_orthogonalGroup_skewSymmetric_schurBlock {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : Matrix n n ℝ) (hΩ : Ωᵀ = -Ω) :
    ∃ (p r : ℕ) (_ : 2 * p + r = Fintype.card n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
      (Q : Matrix n n ℝ) (σ : Fin p → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧
      (∀ j : Fin p, 0 < σ j) ∧
      Antitone σ ∧
      Ω = Q * (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm * Qᵀ := by
  obtain ⟨p, r, hpr, e, Q, lam, θ, μ, hQ, hlam, hθ, hΩ_eq, _⟩ :=
    exists_mem_orthogonalGroup_realNormalSchurBlock Ω (isStarNormal_of_transpose_eq_neg hΩ)
  obtain ⟨hθ_pi, hμ0⟩ :=
    (transpose_eq_neg_realNormalSchurBlock_iff e hQ hlam hθ hΩ_eq).mp hΩ
  have ha0 : (fun j ↦ lam j * Real.cos (θ j)) = 0 := funext fun j ↦ by simp [hθ_pi j]
  have hb_eq : (fun j ↦ lam j * Real.sin (θ j)) = lam := funext fun j ↦ by simp [hθ_pi j]
  have hμ_eq : μ = 0 := funext hμ0
  rw [ha0, hb_eq, hμ_eq] at hΩ_eq
  let τ : Equiv.Perm (Fin p) := Tuple.sortDesc lam
  let σ : Fin p → ℝ := lam ∘ τ
  let π_blk : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin p ⊕ Fin r ⊕ Fin p :=
    τ.sumCongr ((Equiv.refl (Fin r)).sumCongr τ)
  have hsort_blk : (realNormalSchurBlock 0 σ 0).submatrix π_blk.symm π_blk.symm =
      realNormalSchurBlock 0 lam 0 := by
    ext (i | k | i) (j | l | j) <;> simp [π_blk, σ, diagonal_apply]
  refine ⟨p, r, hpr, π_blk.trans e, Q, σ, hQ, fun j ↦ hlam (τ j),
    Tuple.antitone_sortDesc lam, ?_⟩
  rw [hΩ_eq, ← hsort_blk]; rfl

/-- `Fin n` specialization of `Matrix.exists_mem_orthogonalGroup_skewSymmetric_schurBlock` using
`Matrix.finThreeBlockEquiv`. -/
theorem exists_mem_orthogonalGroup_skewSymmetric_schurBlock_fin {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ωᵀ = -Ω) :
    ∃ (p r : ℕ) (hpr : 2 * p + r = n)
      (Q : Matrix (Fin n) (Fin n) ℝ) (σ : Fin p → ℝ),
      Q ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin p, 0 < σ j) ∧
      Antitone σ ∧
      Ω = Q * (realNormalSchurBlock 0 σ 0).submatrix
        (finThreeBlockEquiv hpr).symm (finThreeBlockEquiv hpr).symm * Qᵀ := by
  obtain ⟨p, r, hpr, e, Q, σ, hQ, hσ_pos, hσ_anti, hΩ_eq⟩ :=
    exists_mem_orthogonalGroup_skewSymmetric_schurBlock Ω hΩ
  have hpr' : 2 * p + r = n := by simpa using hpr
  let e₀ := finThreeBlockEquiv hpr'
  let β : Fin n ≃ Fin n := e₀.symm.trans e
  refine ⟨p, r, hpr', Q.submatrix id β, σ, submatrix_id_perm_mem_orthogonalGroup hQ β,
    hσ_pos, hσ_anti, ?_⟩
  rw [submatrix_id_perm_conj Q _ β, hΩ_eq]; congr 2; ext i j; simp [β, e₀]

/-- A real normal matrix written in split real normal Schur form with `0 < lam j` belongs to
`Matrix.orthogonalGroup n ℝ` if and only if every planar modulus is `1` (`lam j = 1`) and every
real eigenvalue is `±1` (`μ k = 1 ∨ μ k = -1`). -/
theorem mem_orthogonalGroup_realNormalSchurBlock_iff {ι κ n : Type*}
    [DecidableEq ι] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (e : ι ⊕ κ ⊕ ι ≃ n) {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    {lam θ : ι → ℝ} {μ : κ → ℝ} (hlam : ∀ j : ι, 0 < lam j)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    A ∈ orthogonalGroup n ℝ ↔ (∀ j : ι, lam j = 1) ∧ (∀ k : κ, μ k = 1 ∨ μ k = -1) := by
  have : Finite (ι ⊕ κ ⊕ ι) := Finite.of_equiv n e.symm
  have : Finite ι := Finite.of_injective (Sum.inl : ι → ι ⊕ κ ⊕ ι) Sum.inl_injective
  have : Finite κ := Finite.of_injective (fun k : κ ↦ (Sum.inr (Sum.inl k) : ι ⊕ κ ⊕ ι))
    fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  let a : ι → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : ι → ℝ := fun j ↦ lam j * Real.sin (θ j)
  let B := realNormalSchurBlock a b μ
  have hQ_orth : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_orth' : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hAAT : A * Aᵀ = Q * (B * Bᵀ).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix]
    calc Q * B.submatrix e.symm e.symm * Qᵀ * (Q * (Bᵀ.submatrix e.symm e.symm * Qᵀ))
        = Q * B.submatrix e.symm e.symm * (Qᵀ * Q) * (Bᵀ.submatrix e.symm e.symm * Qᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Q * (B.submatrix e.symm e.symm * Bᵀ.submatrix e.symm e.symm) * Qᵀ := by
          rw [hQ_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (B * Bᵀ).submatrix e.symm e.symm * Qᵀ := by
          rw [submatrix_mul_equiv B Bᵀ e.symm e.symm e.symm]
  have hBBT : B * Bᵀ = realNormalSchurBlock (fun j ↦ lam j ^ 2) 0 (fun k ↦ μ k ^ 2) := by
    rw [realNormalSchurBlock_transpose, realNormalSchurBlock_mul]
    congr 1
    · ext j; simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, a, b]
      calc lam j * Real.cos (θ j) * (lam j * Real.cos (θ j)) -
            lam j * Real.sin (θ j) * -(lam j * Real.sin (θ j))
          = lam j ^ 2 * (Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2) := by ring
        _ = lam j ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · ext j; simp; ring
    · ext k; simp [sq]
  have hone : (1 : Matrix n n ℝ) =
      Q * (realNormalSchurBlock 1 0 1 : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ).submatrix
        e.symm e.symm * Qᵀ := by
    have hB1 : (realNormalSchurBlock 1 0 1 : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ) = 1 := by
      rw [← diagonal_one]
      ext (i | k | i) (j | l | j) <;> simp [diagonal_apply]
    rw [hB1, submatrix_one_equiv, Matrix.mul_one, hQ_orth]
  rw [mem_orthogonalGroup_iff, hAAT]
  conv_lhs => rhs; rw [hone]
  rw [conj_orthogonal_eq_iff hQ, hBBT]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun ⟨hl1, hμ1⟩ ↦ ?_⟩
  · have heq := congrArg (fun M ↦ M.submatrix e e) h
    have hj : lam j ^ 2 = 1 := by
      simpa [diagonal_apply_eq] using congrFun (congrFun heq (Sum.inl j)) (Sum.inl j)
    exact (sq_eq_one_iff.mp hj).resolve_right (by linarith [hlam j])
  · have heq := congrArg (fun M ↦ M.submatrix e e) h
    have hk : μ k ^ 2 = 1 := by
      simpa [diagonal_apply_eq] using
        congrFun (congrFun heq (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl k))
    exact sq_eq_one_iff.mp hk
  · have hl_eq : (fun j ↦ lam j ^ 2) = 1 := funext fun j ↦ by simp [hl1 j]
    have hμ_eq : (fun k ↦ μ k ^ 2) = 1 := funext fun k ↦ sq_eq_one_iff.mpr (hμ1 k)
    rw [hl_eq, hμ_eq]

/-- **Real orthogonal canonical block decomposition**: every orthogonal matrix
`A ∈ Matrix.orthogonalGroup n ℝ` is orthogonally similar to a split Schur block matrix of pure
planar rotations `(cos (θ j), sin (θ j))` with `θ j ∈ (0, π)` and diagonal signs `μ k ∈ {1, -1}`. -/
theorem exists_mem_orthogonalGroup_orthogonal_schurBlock {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A ∈ orthogonalGroup n ℝ) :
    ∃ (p r : ℕ) (_ : 2 * p + r = Fintype.card n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
      (Q : Matrix n n ℝ) (θ : Fin p → ℝ) (μ : Fin r → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧
      (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      (∀ k : Fin r, μ k = 1 ∨ μ k = -1) ∧
      A = Q *
        (realNormalSchurBlock (fun j ↦ Real.cos (θ j))
          (fun j ↦ Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ := by
  have hnorm : IsStarNormal A := by
    rw [isStarNormal_real_iff, (mem_orthogonalGroup_iff' _ _).mp hA,
      (mem_orthogonalGroup_iff _ _).mp hA]
  obtain ⟨p, r, hpr, e, Q, lam, θ, μ, hQ, hlam, hθ, hA_eq, _⟩ :=
    exists_mem_orthogonalGroup_realNormalSchurBlock A hnorm
  obtain ⟨hlam1, hμ1⟩ :=
    (mem_orthogonalGroup_realNormalSchurBlock_iff e hQ hlam hA_eq).mp hA
  exact ⟨p, r, hpr, e, Q, θ, μ, hQ, hθ, hμ1, by simpa [hlam1] using hA_eq⟩

end SpecialCases

/-! ### 6. Concrete `3 × 3` Non-Degenerate Sanity Check -/

section SanityCheck

/-- Concrete `3 × 3` real normal matrix combining a `2 × 2` rotation-scaling block (`a = 1, b = 1`)
across indices `{0, 2}` with a real eigenvalue `2` at index `1`. -/
def sampleRealNormalFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -1], ![0, 2, 0], ![1, 0, 1]]

/-- Definitional expansion of `Matrix.sampleRealNormalFin3`. -/
theorem sampleRealNormalFin3_def :
    sampleRealNormalFin3 = Matrix.of ![![1, 0, -1], ![0, 2, 0], ![1, 0, 1]] := by rfl

/-- `Matrix.sampleRealNormalFin3` is normal, neither symmetric nor skew-symmetric, has real
characteristic root multiset `{2}`, and forces `p = 1` and `r = 1` in any real normal Schur
decomposition. -/
theorem sampleRealNormalFin3_spec :
    IsStarNormal sampleRealNormalFin3 ∧
    ¬ sampleRealNormalFin3.IsSymm ∧
    sampleRealNormalFin3ᵀ ≠ -sampleRealNormalFin3 ∧
    sampleRealNormalFin3.charpoly.roots = {2} ∧
    ∃ (p r : ℕ) (hpr : 2 * p + r = 3)
      (Q : Matrix (Fin 3) (Fin 3) ℝ) (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
      p = 1 ∧ r = 1 ∧
      Q ∈ orthogonalGroup (Fin 3) ℝ ∧
      (∀ j : Fin p, 0 < lam j) ∧
      (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      sampleRealNormalFin3 = Q *
        (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
          (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix
          (finThreeBlockEquiv hpr).symm (finThreeBlockEquiv hpr).symm * Qᵀ := by
  have hpr0 : 2 * 1 + 1 = 3 := rfl
  let e₀ := finThreeBlockEquiv hpr0
  have h0 : e₀.symm 0 = Sum.inl 0 := e₀.symm_apply_eq.mpr rfl
  have h1 : e₀.symm 1 = Sum.inr (Sum.inl 0) := e₀.symm_apply_eq.mpr rfl
  have h2 : e₀.symm 2 = Sum.inr (Sum.inr 0) := e₀.symm_apply_eq.mpr rfl
  have heq_blk : sampleRealNormalFin3 = reindex e₀ e₀ (realNormalSchurBlock ![1] ![1] ![2]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleRealNormalFin3, h0, h1, h2]
  have hnorm : IsStarNormal sampleRealNormalFin3 := by
    rw [heq_blk]
    exact isStarNormal_submatrix e₀.symm (realNormalSchurBlock_isStarNormal ![1] ![1] ![2])
  have hnsymm : ¬ sampleRealNormalFin3.IsSymm := fun h ↦ by
    have h02 := congrFun (congrFun h.eq 0) 2; simp [sampleRealNormalFin3] at h02; norm_num at h02
  have hnskew : sampleRealNormalFin3ᵀ ≠ -sampleRealNormalFin3 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [sampleRealNormalFin3] at h00; norm_num at h00
  have hroots : sampleRealNormalFin3.charpoly.roots = {2} := by
    rw [heq_blk, charpoly_reindex e₀ (realNormalSchurBlock ![1] ![1] ![2]),
      realNormalSchurBlock_roots_eq ![1] ![1] ![2] (fun j ↦ by fin_cases j; norm_num)]
    simp
  obtain ⟨p, r, hpr, Q, lam, θ, μ, hQ, hlam, hθ, hdecomp, hroots_μ⟩ :=
    exists_mem_orthogonalGroup_realNormalSchurBlock_fin sampleRealNormalFin3 hnorm
  have hr1 : r = 1 := by
    have hcard := congrArg Multiset.card hroots_μ
    rw [hroots, Multiset.card_singleton, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  exact ⟨hnorm, hnsymm, hnskew, hroots, p, r, hpr, Q, lam, θ, μ, by omega, hr1, hQ, hlam, hθ,
    hdecomp⟩

end SanityCheck

end Matrix
