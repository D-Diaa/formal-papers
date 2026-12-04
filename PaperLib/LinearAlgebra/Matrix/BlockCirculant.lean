/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra

/-!
# Block-Row-Circulant Matrices and Compactification

This module lifts the row-circulant quotient isomorphism `Matrix.adjoinRootEquivRowCirculant` from
`PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra` to `m × m` block matrices of `n × n`
row-circulant blocks indexed by `Fin m × Fin n` over an arbitrary commutative ring `R`.

## Main declarations

- `Matrix.IsBlockRowCirculant`: predicate characterizing matrices in
  `Matrix (Fin m × Fin n) (Fin m × Fin n) R` whose `(r, s)`-blocks are row-circulant, together
  with `Matrix.isBlockRowCirculant_iff_row_zero`.
- `Matrix.blockRowCirculantSubalgebra`: the `R`-subalgebra of block-row-circulant matrices.
- `Matrix.blockDecompactifyHom`, `Matrix.blockDecompactifyEquiv`: `R`-algebra homomorphism and
  isomorphism from `Matrix (Fin m) (Fin m) (AdjoinRoot (X ^ n - 1 : R[X]))` onto
  `Matrix.blockRowCirculantSubalgebra R m n`, together with all-ones and `evalOne` identities
  (`Matrix.blockDecompactifyHom_const_adjoinRootSumOne`, `Matrix.blockDecompactifyHom_allOnes`,
  `Matrix.mul_adjoinRootSumOne_allOnes`, `Matrix.adjoinRootSumOne_allOnes_mul`).
- Concrete `2 × 3` witnesses (`Matrix.blockDecompactifyHom_finTwo_finThree_witness` and
  `Matrix.not_isBlockRowCirculant_single_finTwo_finThree`).
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Matrix

/-! ### 1. Block-row-circulant matrices, compactification, and decompactification -/

section BlockCirculant

private lemma subalgebra_coe_sum {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R A) (s : Finset ι) (f : ι → S) :
    (∑ i ∈ s, f i : S).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Subalgebra.coe_add, ih]

/-- A block matrix `M : Matrix (Fin m × Fin n) (Fin m × Fin n) R` is block-row-circulant if every
`(br, bc)`-block `(i, j) ↦ M (br, i) (bc, j)` is a row-circulant matrix. -/
def IsBlockRowCirculant {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) : Prop :=
  ∀ br bc : Fin m, ∃ a : Fin n → R, (fun i j : Fin n ↦ M (br, i) (bc, j)) = rowCirculant a

/-- Definitional unfolding of `Matrix.IsBlockRowCirculant`. -/
theorem isBlockRowCirculant_def {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M =
      ∀ br bc : Fin m, ∃ a : Fin n → R, (fun i j : Fin n ↦ M (br, i) (bc, j)) = rowCirculant a :=
  rfl

/-- Characterization of `Matrix.IsBlockRowCirculant` as each `(br, bc)`-block equaling
`rowCirculant a`. -/
@[simp, grind =]
theorem isBlockRowCirculant_iff {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M ↔
      ∀ br bc : Fin m, ∃ a : Fin n → R, (fun i j : Fin n ↦ M (br, i) (bc, j)) = rowCirculant a :=
  .rfl

/-- When `[NeZero n]`, a block matrix `M` is block-row-circulant iff every `(br, bc)`-block is
determined by its zeroth row `j ↦ M (br, 0) (bc, j)`. -/
theorem isBlockRowCirculant_iff_row_zero {R : Type*} {m n : ℕ} [NeZero n]
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M ↔
      ∀ br bc : Fin m, (fun i j : Fin n ↦ M (br, i) (bc, j)) =
        rowCirculant (fun j : Fin n ↦ M (br, 0) (bc, j)) := by
  constructor
  · intro h br bc
    obtain ⟨a, ha⟩ := h br bc
    have ha' : a = fun j : Fin n ↦ M (br, 0) (bc, j) := by
      ext j
      have h0j := congrFun (congrFun ha 0) j
      simpa using h0j.symm
    exact ha'.symm ▸ ha
  · intro h br bc
    exact ⟨_, h br bc⟩

/-- The `R`-subalgebra of block-row-circulant matrices inside
`Matrix (Fin m × Fin n) (Fin m × Fin n) R`. -/
def blockRowCirculantSubalgebra (R : Type*) [CommRing R] (m n : ℕ) :
    Subalgebra R (Matrix (Fin m × Fin n) (Fin m × Fin n) R) where
  carrier := {M | IsBlockRowCirculant M}
  mul_mem' := by
    intro M N hM hN br bc
    choose a ha using hM br
    choose b hb using fun k : Fin m ↦ hN k bc
    refine ⟨fun d ↦ ∑ bk : Fin m, ∑ k : Fin n, a bk k * b bk (d - k), ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, rowCirculant_apply]
    refine Finset.sum_congr rfl fun bk _ ↦ ?_
    have hmul : (∑ k : Fin n, M (br, i) (bk, k) * N (bk, k) (bc, j)) =
        (rowCirculant (a bk) * rowCirculant (b bk)) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← congrFun (congrFun (ha bk) i) k, ← congrFun (congrFun (hb bk) k) j]
    rw [hmul, rowCirculant_mul_rowCirculant, rowCirculant_apply]
  one_mem' := by
    intro br bc
    by_cases hrc : br = bc
    · subst hrc
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, Subsingleton.elim _ _⟩
      · have : NeZero n := ⟨hn.ne'⟩
        refine ⟨Pi.single 0 1, ?_⟩
        ext i j
        simp [Matrix.one_apply, Pi.single_apply, sub_eq_zero, eq_comm]
    · refine ⟨0, ?_⟩
      ext i j
      simp [hrc]
  add_mem' := by
    intro M N hM hN br bc
    obtain ⟨a, ha⟩ := hM br bc
    obtain ⟨b, hb⟩ := hN br bc
    refine ⟨a + b, ?_⟩
    ext i j
    have hij := congrFun (congrFun ha i) j
    have hij' := congrFun (congrFun hb i) j
    simp only [Matrix.add_apply, rowCirculant_apply, Pi.add_apply] at hij hij' ⊢
    rw [hij, hij']
  zero_mem' br bc := ⟨0, by ext i j; simp⟩
  algebraMap_mem' r br bc := by
    by_cases hrc : br = bc
    · subst hrc
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, Subsingleton.elim _ _⟩
      · have : NeZero n := ⟨hn.ne'⟩
        refine ⟨Pi.single 0 r, ?_⟩
        ext i j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Pi.single_apply, sub_eq_zero,
          eq_comm]
    · refine ⟨0, ?_⟩
      ext i j
      simp [Algebra.algebraMap_eq_smul_one, hrc]

/-- Membership in `Matrix.blockRowCirculantSubalgebra R m n` holds iff `M` satisfies
`Matrix.IsBlockRowCirculant`. -/
@[simp, grind =]
theorem mem_blockRowCirculantSubalgebra_iff {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    M ∈ blockRowCirculantSubalgebra R m n ↔ IsBlockRowCirculant M :=
  Iff.rfl

/-- Decompactification of an `m × m` matrix `B` over `AdjoinRoot (X ^ n - 1 : R[X])` into the
`m n × m n` block-row-circulant matrix in `Matrix (Fin m × Fin n) (Fin m × Fin n) R`, bundled
as an `R`-algebra homomorphism. -/
noncomputable def blockDecompactifyHom (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) →ₐ[R]
      Matrix (Fin m × Fin n) (Fin m × Fin n) R where
  toFun B := Matrix.of fun p q ↦ (adjoinRootEquivRowCirculant R n (B p.1 q.1)).1 p.2 q.2
  map_one' := by
    ext ⟨br, i⟩ ⟨bc, j⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hbc : br = bc
    · subst hbc; simp [Matrix.one_apply]
    · simp [hbc]
  map_mul' B₁ B₂ := by
    ext ⟨br, i⟩ ⟨bc, j⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Fintype.sum_prod_type]
    rw [subalgebra_coe_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun bk _ ↦ ?_
    rw [Subalgebra.coe_mul, Matrix.mul_apply]
  map_zero' := by
    ext ⟨br, i⟩ ⟨bc, j⟩
    simp
  map_add' B₁ B₂ := by
    ext ⟨br, i⟩ ⟨bc, j⟩
    simp
  commutes' r := by
    ext ⟨br, i⟩ ⟨bc, j⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases hbc : br = bc
    · subst hbc
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hbc]

/-- Entrywise formula for `Matrix.blockDecompactifyHom`: entry `((br, i), (bc, j))` is the
`(i, j)`-entry of the row-circulant image of the `(br, bc)`-block. -/
@[simp, grind =]
theorem blockDecompactifyHom_apply {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])))
    (p q : Fin m × Fin n) :
    blockDecompactifyHom R m n B p q = (adjoinRootEquivRowCirculant R n (B p.1 q.1)).1 p.2 q.2 :=
  rfl

/-- Every decompactified matrix `blockDecompactifyHom R m n B` lies in
`Matrix.blockRowCirculantSubalgebra R m n`. -/
theorem blockDecompactifyHom_mem_subalgebra {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    blockDecompactifyHom R m n B ∈ blockRowCirculantSubalgebra R m n := by
  intro br bc
  obtain ⟨a, ha⟩ := (adjoinRootEquivRowCirculant R n (B br bc)).2
  exact ⟨a, by ext i j; exact congrFun (congrFun ha i) j⟩

/-- `blockDecompactifyHom` is injective. -/
theorem blockDecompactifyHom_injective (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Function.Injective (blockDecompactifyHom R m n) := by
  intro B₁ B₂ h
  ext br bc
  apply (adjoinRootEquivRowCirculant R n).injective
  ext i j
  exact congrFun (congrFun h (br, i)) (bc, j)

/-- Canonical `R`-algebra isomorphism between `Matrix (Fin m) (Fin m) (AdjoinRoot (X ^ n - 1))`
and `Matrix.blockRowCirculantSubalgebra R m n`. Its inverse performs matrix compactification. -/
noncomputable def blockDecompactifyEquiv (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) ≃ₐ[R]
      blockRowCirculantSubalgebra R m n :=
  AlgEquiv.ofBijective
    { toFun := fun B ↦ ⟨blockDecompactifyHom R m n B, blockDecompactifyHom_mem_subalgebra B⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun B₁ B₂ ↦ Subtype.ext (map_mul _ B₁ B₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun B₁ B₂ ↦ Subtype.ext (map_add _ B₁ B₂)
      commutes' := fun r ↦ Subtype.ext ((blockDecompactifyHom R m n).commutes r) }
    ⟨fun _ _ h ↦ blockDecompactifyHom_injective R m n (congrArg Subtype.val h), fun ⟨M, hM⟩ ↦ by
      refine ⟨Matrix.of fun br bc ↦ (adjoinRootEquivRowCirculant R n).symm
        ⟨fun i j ↦ M (br, i) (bc, j), hM br bc⟩, Subtype.ext ?_⟩
      ext ⟨br, i⟩ ⟨bc, j⟩
      simp⟩

/-- Coercion of `Matrix.blockDecompactifyEquiv R m n B` to a matrix coincides with
`Matrix.blockDecompactifyHom R m n B`. -/
@[simp]
theorem coe_blockDecompactifyEquiv {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    (blockDecompactifyEquiv R m n B).1 = blockDecompactifyHom R m n B :=
  rfl

/-- Blockwise inverse formula for `Matrix.blockDecompactifyEquiv`, compactifying each `(br, bc)`
row-circulant block via `(adjoinRootEquivRowCirculant R n).symm`. -/
@[simp]
theorem blockDecompactifyEquiv_symm_apply {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (M : blockRowCirculantSubalgebra R m n) (br bc : Fin m) :
    (blockDecompactifyEquiv R m n).symm M br bc =
      (adjoinRootEquivRowCirculant R n).symm ⟨fun i j ↦ M.1 (br, i) (bc, j), M.2 br bc⟩ := by
  apply (adjoinRootEquivRowCirculant R n).injective
  ext i j
  have h := congrFun (congrFun (congrArg Subtype.val
    ((blockDecompactifyEquiv R m n).apply_symm_apply M)) (br, i)) (bc, j)
  rw [coe_blockDecompactifyEquiv, blockDecompactifyHom_apply] at h
  rw [AlgEquiv.apply_symm_apply]
  exact h

/-- Decompactification sends the constant `adjoinRootSumOne R n` matrix to the `(m * n) × (m * n)`
all-ones matrix. -/
@[simp]
theorem blockDecompactifyHom_const_adjoinRootSumOne (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    blockDecompactifyHom R m n (Matrix.of (fun _ _ : Fin m ↦ adjoinRootSumOne R n)) =
      Matrix.of (fun _ _ : Fin m × Fin n ↦ (1 : R)) := by
  ext ⟨br, i⟩ ⟨bc, j⟩
  simp [blockDecompactifyHom_apply]

/-- Decompactification sends `adjoinRootSumOne R n • J_m` to the `(m * n) × (m * n)` all-ones
matrix. -/
theorem blockDecompactifyHom_allOnes (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    blockDecompactifyHom R m n
      (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) =
      Matrix.of (fun _ _ : Fin m × Fin n ↦ (1 : R)) := by
  ext ⟨br, i⟩ ⟨bc, j⟩
  simp [blockDecompactifyHom_apply]

/-- Right-multiplying a compactified matrix `B` by `q_n • J_m` reduces to entrywise evaluation at
`1`: `B * (q_n • J_m) = q_n • (ev₁(B) * J_m)`. -/
theorem mul_adjoinRootSumOne_allOnes {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    B * (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) =
      adjoinRootSumOne R n •
        ((adjoinRootEvalOneHom R n).mapMatrix B * Matrix.of (fun _ _ : Fin m ↦ (1 : R))).map
          (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    AlgHom.mapMatrix_apply, smul_eq_mul, mul_one, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_adjoinRootSumOne, Algebra.smul_def, mul_comm]

/-- Left-multiplying `q_n • J_m` by a compactified matrix `B` reduces to entrywise evaluation at
`1`: `(q_n • J_m) * B = q_n • (J_m * ev₁(B))`. -/
theorem adjoinRootSumOne_allOnes_mul {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) * B =
      adjoinRootSumOne R n •
        (Matrix.of (fun _ _ : Fin m ↦ (1 : R)) * (adjoinRootEvalOneHom R n).mapMatrix B).map
          (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    AlgHom.mapMatrix_apply, smul_eq_mul, mul_one, one_mul, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (adjoinRootSumOne R n), mul_adjoinRootSumOne, Algebra.smul_def, mul_comm]

end BlockCirculant

/-! ### 2. Concrete witnesses -/

section Witnesses

/-- Positive `2 × 2` block-circulant witness of order `3` over `ℤ`: squaring in
`M_2(ℤ[X] / (X^3 - 1))` matches squaring of the `6 × 6` decompactified matrix. -/
theorem blockDecompactifyHom_finTwo_finThree_witness :
    let B : Matrix (Fin 2) (Fin 2) (AdjoinRoot (Polynomial.X ^ 3 - 1 : ℤ[X])) :=
      Matrix.of fun r s ↦
        if r = s then AdjoinRoot.root _ else AdjoinRoot.mk _ (Polynomial.X ^ 2 + 1)
    let M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ := blockDecompactifyHom ℤ 2 3 B
    IsBlockRowCirculant M ∧ blockDecompactifyHom ℤ 2 3 (B * B) = M * M ∧ M (0, 0) (0, 1) = 1 := by
  intro B M
  refine ⟨blockDecompactifyHom_mem_subalgebra B, map_mul (blockDecompactifyHom ℤ 2 3) B B, ?_⟩
  simp [M, B, blockDecompactifyHom_apply]

/-- Negative witness: a single-entry `6 × 6` matrix on `Fin 2 × Fin 3` over `ℤ` is not
block-row-circulant. -/
theorem not_isBlockRowCirculant_single_finTwo_finThree :
    ¬ IsBlockRowCirculant (Matrix.of fun p q : Fin 2 × Fin 3 ↦
      if p = (0, 0) ∧ q = (0, 0) then (1 : ℤ) else 0) := by
  intro h
  have h0 := (isBlockRowCirculant_iff_row_zero _).mp h 0 0
  have h1 := congrFun (congrFun h0 1) 1
  simp at h1

end Witnesses

end Matrix
