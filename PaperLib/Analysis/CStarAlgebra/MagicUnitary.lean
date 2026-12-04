/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Data.Fintype.BigOperators

/-!
# Affine Bistochastic Matrices and Wang's Magic Unitary Matrices

Operator-algebraic foundations of bistochastic matrices and S. Wang's magic unitary matrices
governing classical and quantum permutation groups:

1. **Line-sum-one (affine bistochastic) matrices (`Matrix.IsLineSumOne`)**: square matrices over a
   semiring whose row sums and column sums all equal `1`. Unlike doubly stochastic matrices over
   ordered rings, `Matrix.IsLineSumOne` imposes no entrywise nonnegativity condition and therefore
   applies uniformly to real orthogonal bistochastic groups, complex unitary bistochastic groups,
   and operator-valued quantum bistochastic matrices. It is closed under identity, multiplication,
   transpose, conjugate transpose, and permutation-indicator matrices.
2. **Magic unitary matrices (`Matrix.IsMagicUnitary`)**: square matrices over a unital `StarRing`
   whose entries are self-adjoint projections summing to `1` along every row and column with
   pairwise row and column orthogonality. Every magic unitary satisfies `u * uᴴ = 1` and
   `uᴴ * u = 1`, is closed under transpose, equivalence reindexing, and block-diagonal direct sums,
   and admits a canonical `2 × 2` projection-complement construction `Matrix.twoByTwoMagic`.
3. **Automatic orthogonality in $C^*$-algebras**: in any unital $C^*$-algebra equipped with a
   compatible `StarOrderedRing` structure, two self-adjoint projections satisfying `p + q ≤ 1` are
   automatically orthogonal (`p * q = 0`); hence any matrix of self-adjoint projections with unit
   row and column sums is automatically a magic unitary.
4. **Low-rank commutativity versus rank-$4$ noncommutativity**: every `2 × 2` magic unitary has
   pairwise commuting entries (`Matrix.IsMagicUnitary.commute_entries_fin_two`), whereas at rank `4`
   there exist magic unitaries over `Matrix (Fin 2) (Fin 2) ℂ` with noncommuting entries
   (`Matrix.exists_isMagicUnitary_not_commute_fin_four`).

## Main declarations

* `Matrix.IsLineSumOne`, `Matrix.isLineSumOne_one`, `Matrix.IsLineSumOne.transpose`,
  `Matrix.IsLineSumOne.conjTranspose`, `Matrix.IsLineSumOne.mul`, `Matrix.permIndMatrix`,
  `Matrix.isLineSumOne_permIndMatrix`: affine bistochastic matrices and closure properties.
* `Matrix.IsMagicUnitary`, `Matrix.IsMagicUnitary.isLineSumOne`,
  `Matrix.IsMagicUnitary.mul_conjTranspose`, `Matrix.IsMagicUnitary.conjTranspose_mul`,
  `Matrix.isMagicUnitary_one`, `Matrix.IsMagicUnitary.transpose`,
  `Matrix.IsMagicUnitary.reindex`, `Matrix.IsMagicUnitary.fromBlocks_zero`,
  `Matrix.isMagicUnitary_permIndMatrix`: magic unitaries, unitarity identities, and constructions.
* `Matrix.mul_eq_zero_of_isStarProjection_of_add_le_one`,
  `Matrix.isMagicUnitary_of_isStarProjection_of_isLineSumOne`: automatic projection orthogonality
  and $C^*$-algebraic magic-unitary criterion.
* `Matrix.twoByTwoMagic`, `Matrix.isMagicUnitary_twoByTwoMagic`,
  `Matrix.IsMagicUnitary.commute_entries_fin_two`,
  `Matrix.exists_isMagicUnitary_not_commute_fin_four`: `2 × 2` automatic commutativity versus
  `4 × 4` noncommutativity over $M_2(\mathbb{C})$.
-/

public section

open Finset

namespace Matrix

section LineSumOne

/-- A square matrix `u : Matrix n n A` is affine bistochastic (`IsLineSumOne`) when each row sum
and each column sum equals `1`. -/
def IsLineSumOne {n A : Type*} [Fintype n] [AddCommMonoid A] [One A] (u : Matrix n n A) : Prop :=
  (∀ i : n, ∑ j : n, u i j = 1) ∧ ∀ j : n, ∑ i : n, u i j = 1

/-- Definitional formula for `Matrix.IsLineSumOne`. -/
theorem isLineSumOne_def {n A : Type*} [Fintype n] [AddCommMonoid A] [One A]
    (u : Matrix n n A) :
    u.IsLineSumOne = ((∀ i : n, ∑ j : n, u i j = 1) ∧ ∀ j : n, ∑ i : n, u i j = 1) := by
  rfl

/-- Characterization of `Matrix.IsLineSumOne` by row sums and column sums. -/
@[simp, grind =]
theorem isLineSumOne_iff {n A : Type*} [Fintype n] [AddCommMonoid A] [One A]
    {u : Matrix n n A} :
    u.IsLineSumOne ↔ (∀ i : n, ∑ j : n, u i j = 1) ∧ ∀ j : n, ∑ i : n, u i j = 1 := by
  rfl

/-- Row-sum projection from `Matrix.IsLineSumOne`. -/
theorem IsLineSumOne.row_sum {n A : Type*} [Fintype n] [AddCommMonoid A] [One A]
    {u : Matrix n n A} (hu : u.IsLineSumOne) (i : n) :
    ∑ j : n, u i j = 1 :=
  hu.1 i

/-- Column-sum projection from `Matrix.IsLineSumOne`. -/
theorem IsLineSumOne.col_sum {n A : Type*} [Fintype n] [AddCommMonoid A] [One A]
    {u : Matrix n n A} (hu : u.IsLineSumOne) (j : n) :
    ∑ i : n, u i j = 1 :=
  hu.2 j

/-- The identity matrix has all row sums and column sums equal to `1`. -/
theorem isLineSumOne_one {n A : Type*} [Fintype n] [DecidableEq n] [AddCommMonoid A] [One A] :
    (1 : Matrix n n A).IsLineSumOne := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> simp [Matrix.one_apply]

/-- Transposing an affine bistochastic matrix preserves `IsLineSumOne`. -/
theorem IsLineSumOne.transpose {n A : Type*} [Fintype n] [AddCommMonoid A] [One A]
    {u : Matrix n n A} (hu : u.IsLineSumOne) :
    u.transpose.IsLineSumOne :=
  ⟨hu.2, hu.1⟩

/-- Taking the conjugate transpose over a `StarRing` preserves `IsLineSumOne`. -/
theorem IsLineSumOne.conjTranspose {n A : Type*} [Fintype n] [Semiring A] [StarRing A]
    {u : Matrix n n A} (hu : u.IsLineSumOne) :
    u.conjTranspose.IsLineSumOne := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.conjTranspose_apply, ← star_sum, hu.col_sum i, star_one]
  · simp only [Matrix.conjTranspose_apply, ← star_sum, hu.row_sum j, star_one]

/-- Product of two affine bistochastic matrices is affine bistochastic. -/
theorem IsLineSumOne.mul {n A : Type*} [Fintype n] [Semiring A]
    {u v : Matrix n n A} (hu : u.IsLineSumOne) (hv : v.IsLineSumOne) :
    (u * v).IsLineSumOne := by
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hv.row_sum, mul_one]
    exact hu.row_sum i
  · simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← sum_mul, hu.col_sum, one_mul]
    exact hv.col_sum k

/-- Permutation indicator matrix `(permIndMatrix A σ)_{i, j} = δ_{i, σ(j)}` over `A`. -/
def permIndMatrix (A : Type*) [Zero A] [One A] {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) : Matrix n n A :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

/-- Entry formula for `Matrix.permIndMatrix`. -/
@[simp, grind =]
theorem permIndMatrix_apply (A : Type*) [Zero A] [One A] {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) :
    permIndMatrix A σ i j = if i = σ j then 1 else 0 := by
  rfl

/-- Every permutation indicator matrix has unit row and column sums. -/
theorem isLineSumOne_permIndMatrix (A : Type*) [AddCommMonoid A] [One A]
    {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (permIndMatrix A σ).IsLineSumOne := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hiff : ∀ j : n, (i = σ j) ↔ (j = σ.symm i) :=
      fun j ↦ ⟨fun h ↦ σ.injective (by simpa using h.symm), fun h ↦ by subst h; simp⟩
    simp [permIndMatrix_apply, hiff]
  · simp [permIndMatrix_apply]

end LineSumOne

section MagicUnitary

/-- A matrix `u : Matrix n n A` over a unital `StarRing` is a *magic unitary* (Wang 1998) when all
entries are self-adjoint projections and each row and column consists of pairwise orthogonal
projections summing to `1`. -/
structure IsMagicUnitary {n A : Type*} [Fintype n] [Semiring A] [StarRing A]
    (u : Matrix n n A) : Prop where
  /-- Every matrix entry is a self-adjoint idempotent (`*`-projection). -/
  isStarProjection_entry : ∀ i j : n, IsStarProjection (u i j)
  /-- Every row sums to `1`. -/
  row_sum : ∀ i : n, ∑ j : n, u i j = 1
  /-- Every column sums to `1`. -/
  col_sum : ∀ j : n, ∑ i : n, u i j = 1
  /-- Distinct entries in the same row are orthogonal. -/
  row_ortho : ∀ i j k : n, j ≠ k → u i j * u i k = 0
  /-- Distinct entries in the same column are orthogonal. -/
  col_ortho : ∀ i k j : n, i ≠ k → u i j * u k j = 0

/-- Every magic unitary matrix is affine bistochastic (`IsLineSumOne`). -/
theorem IsMagicUnitary.isLineSumOne {n A : Type*} [Fintype n] [Semiring A] [StarRing A]
    {u : Matrix n n A} (hu : u.IsMagicUnitary) :
    u.IsLineSumOne :=
  ⟨hu.row_sum, hu.col_sum⟩

/-- Every magic unitary satisfies `u * uᴴ = 1`. -/
theorem IsMagicUnitary.mul_conjTranspose {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] {u : Matrix n n A} (hu : u.IsMagicUnitary) :
    u * u.conjTranspose = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hstar : ∀ j : n, star (u k j) = u k j :=
    fun j ↦ (hu.isStarProjection_entry k j).isSelfAdjoint.star_eq
  simp_rw [hstar]
  by_cases hik : i = k
  · subst hik
    have hidem : ∀ j : n, u i j * u i j = u i j :=
      fun j ↦ (hu.isStarProjection_entry i j).isIdempotentElem.eq
    simp_rw [hidem]
    exact hu.row_sum i
  · simp only [hik, ↓reduceIte]
    exact sum_eq_zero fun j _ ↦ hu.col_ortho i k j hik

/-- Every magic unitary satisfies `uᴴ * u = 1`. -/
theorem IsMagicUnitary.conjTranspose_mul {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] {u : Matrix n n A} (hu : u.IsMagicUnitary) :
    u.conjTranspose * u = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hstar : ∀ i : n, star (u i j) = u i j :=
    fun i ↦ (hu.isStarProjection_entry i j).isSelfAdjoint.star_eq
  simp_rw [hstar]
  by_cases hjk : j = k
  · subst hjk
    have hidem : ∀ i : n, u i j * u i j = u i j :=
      fun i ↦ (hu.isStarProjection_entry i j).isIdempotentElem.eq
    simp_rw [hidem]
    exact hu.col_sum j
  · simp only [hjk, ↓reduceIte]
    exact sum_eq_zero fun i _ ↦ hu.row_ortho i j k hjk

/-- The identity matrix over a unital `StarRing` is a magic unitary. -/
theorem isMagicUnitary_one {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] [StarRing A] :
    (1 : Matrix n n A).IsMagicUnitary where
  isStarProjection_entry i j := by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq]
      exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one A⟩
    · simp only [Matrix.one_apply_ne hij]
      exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero A⟩
  row_sum := isLineSumOne_one.1
  col_sum := isLineSumOne_one.2
  row_ortho i j k hjk := by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hjk, mul_zero]
    · simp only [Matrix.one_apply_ne hij, zero_mul]
  col_ortho i k j hik := by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hik.symm, mul_zero]
    · simp only [Matrix.one_apply_ne hij, zero_mul]

/-- Transposing a magic unitary yields a magic unitary. -/
theorem IsMagicUnitary.transpose {n A : Type*} [Fintype n] [Semiring A] [StarRing A]
    {u : Matrix n n A} (hu : u.IsMagicUnitary) :
    u.transpose.IsMagicUnitary where
  isStarProjection_entry i j := hu.isStarProjection_entry j i
  row_sum := hu.col_sum
  col_sum := hu.row_sum
  row_ortho i j k hjk := hu.col_ortho j k i hjk
  col_ortho i k j hik := hu.row_ortho j i k hik

/-- Reindexing rows and columns along `e : m ≃ n` preserves `IsMagicUnitary`. -/
theorem IsMagicUnitary.reindex {m n A : Type*} [Fintype m] [Fintype n] [Semiring A] [StarRing A]
    (e : m ≃ n) {u : Matrix m m A} (hu : u.IsMagicUnitary) :
    (Matrix.reindex e e u).IsMagicUnitary where
  isStarProjection_entry i j := hu.isStarProjection_entry (e.symm i) (e.symm j)
  row_sum i := by
    change ∑ j : n, u (e.symm i) (e.symm j) = 1
    rw [Fintype.sum_equiv e.symm _ (fun j' ↦ u (e.symm i) j') (fun _ ↦ rfl)]
    exact hu.row_sum (e.symm i)
  col_sum j := by
    change ∑ i : n, u (e.symm i) (e.symm j) = 1
    rw [Fintype.sum_equiv e.symm _ (fun i' ↦ u i' (e.symm j)) (fun _ ↦ rfl)]
    exact hu.col_sum (e.symm j)
  row_ortho i j k hjk :=
    hu.row_ortho (e.symm i) (e.symm j) (e.symm k) (fun h ↦ hjk (e.symm.injective h))
  col_ortho i k j hik :=
    hu.col_ortho (e.symm i) (e.symm k) (e.symm j) (fun h ↦ hik (e.symm.injective h))

/-- Block-diagonal direct sum `fromBlocks u 0 0 v` of two magic unitaries is a magic unitary. -/
theorem IsMagicUnitary.fromBlocks_zero {m n A : Type*} [Fintype m] [Fintype n]
    [Semiring A] [StarRing A] {u : Matrix m m A} {v : Matrix n n A}
    (hu : u.IsMagicUnitary) (hv : v.IsMagicUnitary) :
    (Matrix.fromBlocks u 0 0 v).IsMagicUnitary where
  isStarProjection_entry
    | Sum.inl i, Sum.inl j => hu.isStarProjection_entry i j
    | Sum.inl _, Sum.inr _ => ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero A⟩
    | Sum.inr _, Sum.inl _ => ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero A⟩
    | Sum.inr i, Sum.inr j => hv.isStarProjection_entry i j
  row_sum
    | Sum.inl i => by simp [Fintype.sum_sum_type, hu.row_sum i]
    | Sum.inr i => by simp [Fintype.sum_sum_type, hv.row_sum i]
  col_sum
    | Sum.inl j => by simp [Fintype.sum_sum_type, hu.col_sum j]
    | Sum.inr j => by simp [Fintype.sum_sum_type, hv.col_sum j]
  row_ortho i j k hjk := by
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        zero_mul]
    · exact hu.row_ortho i j k (fun h ↦ hjk (congrArg Sum.inl h))
    · exact hv.row_ortho i j k (fun h ↦ hjk (congrArg Sum.inr h))
  col_ortho i k j hik := by
    rcases i with i | i <;> rcases k with k | k <;> rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        zero_mul]
    · exact hu.col_ortho i k j (fun h ↦ hik (congrArg Sum.inl h))
    · exact hv.col_ortho i k j (fun h ↦ hik (congrArg Sum.inr h))

/-- Every permutation indicator matrix `permIndMatrix A σ` over a unital `StarRing` is a magic
unitary. -/
theorem isMagicUnitary_permIndMatrix (A : Type*) [Semiring A] [StarRing A]
    {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (permIndMatrix A σ).IsMagicUnitary where
  isStarProjection_entry i j := by
    rw [permIndMatrix_apply]
    split_ifs
    · exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one A⟩
    · exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero A⟩
  row_sum := (isLineSumOne_permIndMatrix A σ).1
  col_sum := (isLineSumOne_permIndMatrix A σ).2
  row_ortho i j k hjk := by
    rw [permIndMatrix_apply, permIndMatrix_apply]
    split_ifs with hij hik
    · exact False.elim (hjk (σ.injective (hij.symm.trans hik)))
    · exact mul_zero 1
    · exact zero_mul 1
    · exact zero_mul 0
  col_ortho i k j hik := by
    rw [permIndMatrix_apply, permIndMatrix_apply]
    split_ifs with hij hkj
    · exact False.elim (hik (hij.trans hkj.symm))
    · exact mul_zero 1
    · exact zero_mul 1
    · exact zero_mul 0

/-- Canonical `2 × 2` magic unitary `[[p, 1 - p], [1 - p, p]]` associated to a `*`-projection
`p`. -/
def twoByTwoMagic {A : Type*} [Ring A] (p : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ if i = j then p else 1 - p

/-- Entry evaluation of `Matrix.twoByTwoMagic`. -/
@[simp, grind =]
theorem twoByTwoMagic_apply {A : Type*} [Ring A] (p : A) (i j : Fin 2) :
    twoByTwoMagic p i j = if i = j then p else 1 - p := by
  rfl

/-- For any `*`-projection `p` in a unital `Ring` with `StarRing`, `twoByTwoMagic p` is a magic
unitary. -/
theorem isMagicUnitary_twoByTwoMagic {A : Type*} [Ring A] [StarRing A] {p : A}
    (hp : IsStarProjection p) :
    (twoByTwoMagic p).IsMagicUnitary where
  isStarProjection_entry i j := by
    by_cases hij : i = j
    · simp [twoByTwoMagic_apply, hij, hp]
    · simp only [twoByTwoMagic_apply, hij, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul,
          hp.isIdempotentElem.eq, sub_self, sub_zero]
      · rw [IsSelfAdjoint, star_sub, star_one, hp.isSelfAdjoint.star_eq]
  row_sum i := by
    fin_cases i <;> simp [Fin.sum_univ_two, twoByTwoMagic_apply]
  col_sum j := by
    fin_cases j <;> simp [Fin.sum_univ_two, twoByTwoMagic_apply]
  row_ortho i j k hjk := by
    have hp1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
    have h1p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [twoByTwoMagic_apply, hp1, h1p] at hjk ⊢
  col_ortho i k j hik := by
    have hp1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
    have h1p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [twoByTwoMagic_apply, hp1, h1p] at hik ⊢

end MagicUnitary

section CStarAutomaticOrthogonality

/-- In a unital $C^*$-algebra equipped with a `StarOrderedRing` order, any two `*`-projections
`p, q` satisfying `p + q ≤ 1` are orthogonal (`p * q = 0`). -/
theorem mul_eq_zero_of_isStarProjection_of_add_le_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p + q ≤ 1) :
    p * q = 0 := by
  have hsub : 0 ≤ 1 - p - q := by
    have h1 : q ≤ 1 - p := le_sub_iff_add_le'.mpr hpq
    exact sub_nonneg.mpr h1
  have hconj : 0 ≤ star p * (1 - p - q) * p := star_left_conjugate_nonneg hsub p
  have hp_star : star p = p := hp.isSelfAdjoint.star_eq
  have hq_star : star q = q := hq.isSelfAdjoint.star_eq
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hq_idem : q * q = q := hq.isIdempotentElem.eq
  have hexpand : star p * (1 - p - q) * p = -(p * q * p) := by
    rw [hp_star, mul_sub, mul_sub, mul_one, hp_idem, sub_self, zero_sub, neg_mul]
  rw [hexpand] at hconj
  have hle : p * q * p ≤ 0 := neg_nonneg.mp hconj
  have hsq : star (q * p) * (q * p) = p * q * p := by
    rw [star_mul, hp_star, hq_star, mul_assoc, ← mul_assoc q q p, hq_idem, ← mul_assoc]
  have hge : 0 ≤ p * q * p := hsq ▸ star_mul_self_nonneg (q * p)
  have hzero : star (q * p) * (q * p) = 0 := by rw [hsq]; exact le_antisymm hle hge
  have hqp : q * p = 0 := star_mul_self_eq_zero.mp hzero
  have hstar_qp : star (q * p) = 0 := by rw [hqp, star_zero]
  rwa [star_mul, hp_star, hq_star] at hstar_qp

/-- Wang's automatic-orthogonality theorem: in a unital $C^*$-algebra with `StarOrderedRing`, any
square matrix of `*`-projections whose row sums and column sums equal `1` is automatically a magic
unitary. -/
theorem isMagicUnitary_of_isStarProjection_of_isLineSumOne {n A : Type*} [Fintype n]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u : Matrix n n A} (hproj : ∀ i j : n, IsStarProjection (u i j)) (hline : u.IsLineSumOne) :
    u.IsMagicUnitary where
  isStarProjection_entry := hproj
  row_sum := hline.row_sum
  col_sum := hline.col_sum
  row_ortho i j k hjk := by
    classical
    have hnonneg : ∀ l : n, 0 ≤ u i l := fun l ↦ by
      have h1 := (hproj i l).isSelfAdjoint.star_eq
      have h2 := (hproj i l).isIdempotentElem.eq
      have h3 : star (u i l) * u i l = u i l := by rw [h1, h2]
      exact h3 ▸ star_mul_self_nonneg (u i l)
    have hpair : ({j, k} : Finset n) ⊆ univ := subset_univ _
    have hsum_le : ∑ l ∈ ({j, k} : Finset n), u i l ≤ ∑ l ∈ univ, u i l :=
      sum_le_sum_of_subset_of_nonneg hpair fun l _ _ ↦ hnonneg l
    rw [sum_pair hjk, hline.row_sum i] at hsum_le
    exact mul_eq_zero_of_isStarProjection_of_add_le_one (hproj i j) (hproj i k) hsum_le
  col_ortho i k j hik := by
    classical
    have hnonneg : ∀ l : n, 0 ≤ u l j := fun l ↦ by
      have h1 := (hproj l j).isSelfAdjoint.star_eq
      have h2 := (hproj l j).isIdempotentElem.eq
      have h3 : star (u l j) * u l j = u l j := by rw [h1, h2]
      exact h3 ▸ star_mul_self_nonneg (u l j)
    have hpair : ({i, k} : Finset n) ⊆ univ := subset_univ _
    have hsum_le : ∑ l ∈ ({i, k} : Finset n), u l j ≤ ∑ l ∈ univ, u l j :=
      sum_le_sum_of_subset_of_nonneg hpair fun l _ _ ↦ hnonneg l
    rw [sum_pair hik, hline.col_sum j] at hsum_le
    exact mul_eq_zero_of_isStarProjection_of_add_le_one (hproj i j) (hproj k j) hsum_le

end CStarAutomaticOrthogonality

section RankTwoVsFour

/-- Every `2 × 2` magic unitary over a unital `Ring` with `StarRing` equals `twoByTwoMagic (u 0 0)`
and therefore has pairwise commuting entries. -/
theorem IsMagicUnitary.commute_entries_fin_two {A : Type*} [Ring A] [StarRing A]
    {u : Matrix (Fin 2) (Fin 2) A} (hu : u.IsMagicUnitary) (i j k l : Fin 2) :
    Commute (u i j) (u k l) := by
  have hr0 : u 0 0 + u 0 1 = 1 := by simpa [Fin.sum_univ_two] using hu.row_sum 0
  have hc0 : u 0 0 + u 1 0 = 1 := by simpa [Fin.sum_univ_two] using hu.col_sum 0
  have hr1 : u 1 0 + u 1 1 = 1 := by simpa [Fin.sum_univ_two] using hu.row_sum 1
  have hu01 : u 0 1 = 1 - u 0 0 := eq_sub_of_add_eq' hr0
  have hu10 : u 1 0 = 1 - u 0 0 := eq_sub_of_add_eq' hc0
  have hu11 : u 1 1 = u 0 0 := by
    have h := eq_sub_of_add_eq' hr1
    rw [hu10, sub_sub_cancel] at h
    exact h
  have hcomm_sub : Commute (u 0 0) (1 - u 0 0) := Commute.one_right (u 0 0) |>.sub_right rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, hu01, hu10, hu11]
  all_goals
    first
    | exact Commute.refl _
    | exact hcomm_sub
    | exact hcomm_sub.symm

/-- At rank `4`, there exists a magic unitary over `Matrix (Fin 2) (Fin 2) ℂ` whose entries do not
pairwise commute. -/
theorem exists_isMagicUnitary_not_commute_fin_four :
    ∃ u : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ),
      u.IsMagicUnitary ∧ ∃ i j k l : Fin 4, ¬ Commute (u i j) (u k l) := by
  let p : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0
  let q : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  have hp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [p]
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [p]
  have hq : IsStarProjection q := by
    refine ⟨?_, ?_⟩
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [q] <;> norm_num
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [q]
  let uSum := Matrix.fromBlocks (twoByTwoMagic p) 0 0 (twoByTwoMagic q)
  have huSum : uSum.IsMagicUnitary :=
    (isMagicUnitary_twoByTwoMagic hp).fromBlocks_zero (isMagicUnitary_twoByTwoMagic hq)
  let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let u := Matrix.reindex e4 e4 uSum
  refine ⟨u, huSum.reindex e4, 0, 0, 2, 2, fun hcomm ↦ ?_⟩
  have h00 : u 0 0 = p := by
    have hs0 : e4.symm (0 : Fin 4) = Sum.inl 0 := by decide
    simp [u, uSum, hs0, twoByTwoMagic_apply]
  have h22 : u 2 2 = q := by
    have hs2 : e4.symm (2 : Fin 4) = Sum.inr 0 := by decide
    simp [u, uSum, hs2, twoByTwoMagic_apply]
  rw [h00, h22, Commute, SemiconjBy] at hcomm
  have hentry := congrFun (congrFun hcomm 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hentry
  simp [p, q] at hentry

end RankTwoVsFour

end Matrix
