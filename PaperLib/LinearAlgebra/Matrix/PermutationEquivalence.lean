module

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation Equivalence, PET Matrices, and Lovász–Hammack Kronecker Cancellation

This module develops rectangular matrix permutation equivalence (`PaperLib.Matrix.ArePermEquiv`),
matrices permutationally equivalent to their transpose (`PaperLib.Matrix.IsPET`), Kronecker and
block closure properties of rectangular `(0, 1)`-matrices (`Matrix.IsZeroOne`), row- and column-sum
multiset and set obstructions to `PaperLib.Matrix.IsPET`, and the Lovász–Hammack Kronecker product
cancellation theorem for `(0, 1)`-matrices over arbitrary nontrivial semirings via two-sorted
homomorphism and injective-homomorphism counting, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.ArePermEquiv`: permutation equivalence of rectangular matrices via independent
  row and column bijections.
* `PaperLib.Matrix.IsPET`: PET matrices (`A.ArePermEquiv Aᵀ`).
* `PaperLib.Matrix.bipHomCount`: Lovász two-sorted homomorphism count `hom(T, M)` from a binary
  relation `T : Fin a → Fin b → Prop` into a matrix `M`.
* `PaperLib.Matrix.witnessNonPET3`: concrete `3 × 3` `(0, 1)`-matrix over `ℤ` that is not PET.

## Main results

* `PaperLib.Matrix.arePermEquiv_iff_exists_permMatrix`,
  `PaperLib.Matrix.ArePermEquiv.kronecker`, `PaperLib.Matrix.arePermEquiv_kronecker_comm`:
  two-sided permutation-matrix characterization on finite index types, and Kronecker congruence and
  commutation.
* `PaperLib.Matrix.IsPET.card_eq`, `PaperLib.Matrix.ArePermEquiv.isPET_iff`,
  `PaperLib.Matrix.IsPET.kronecker`, `PaperLib.Matrix.IsPET.multiset_rowSum_eq_colSum`,
  `PaperLib.Matrix.IsPET.range_rowSum_eq_colSum`,
  `PaperLib.Matrix.not_isPET_of_range_rowSum_ne_colSum`: structural invariance and row/column-sum
  multiset and range obstructions for PET matrices.
* `PaperLib.Matrix.IsZeroOne.kronecker`, `PaperLib.Matrix.IsZeroOne.arePermEquiv_kronecker_comm`,
  `PaperLib.Matrix.IsZeroOne.fromBlocks`: Kronecker closure, noncommutative Kronecker commutation
  up to permutation equivalence, and `2 × 2` block closure for `(0, 1)`-matrices.
* `PaperLib.Matrix.arePermEquiv_iff_forall_bipHomCount_eq`,
  `PaperLib.Matrix.arePermEquiv_kronecker_left_iff`,
  `PaperLib.Matrix.arePermEquiv_kronecker_right_iff`,
  `PaperLib.Matrix.arePermEquiv_kronecker_transpose_right_iff`,
  `PaperLib.Matrix.isPET_kronecker_iff_of_isPET_left`,
  `PaperLib.Matrix.isPET_kronecker_iff_of_isPET_right`: Lovász two-sorted homomorphism
  determination and Lovász–Hammack Kronecker cancellation for nonzero `(0, 1)`-factors over
  nontrivial semirings.
* `PaperLib.Matrix.not_isPET_witnessNonPET3`,
  `PaperLib.Matrix.not_arePermEquiv_kronecker_witnessNonPET3`,
  `PaperLib.Matrix.arePermEquiv_zero_kronecker_witnessNonPET3`,
  `PaperLib.Matrix.exists_nonZeroOne_kronecker_cancel_counterexample`: non-PET `(0, 1)` witness
  and hypothesis-sharpness counterexamples for `C ≠ 0` and `(0, 1)`-entries.

## References

* L. Lovász, *Operations with structures*, Acta Math. Acad. Sci. Hungar. 18 (1967), 321–328,
  doi:10.1007/bf02280291.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press, 2011,
  ISBN 978-0-429-13059-5, doi:10.1201/b10959.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  ISBN 978-1-4614-1938-9, doi:10.1007/978-1-4614-1939-6.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. Permutation equivalence of rectangular matrices -/

/-- Two matrices `A : Matrix m₁ n₁ R` and `B : Matrix m₂ n₂ R` are *permutationally equivalent*
if `B` is obtained from `A` by independent bijections of the row and column index types. -/
@[expose] def ArePermEquiv {m₁ n₁ m₂ n₂ R : Type*} (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    Prop :=
  ∃ (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁), A.submatrix e₁ e₂ = B

section ArePermEquivBasic
variable {m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ R : Type*}

/-- Definitional expansion of `PaperLib.Matrix.ArePermEquiv`. -/
theorem arePermEquiv_def (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    ArePermEquiv A B = ∃ (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁), A.submatrix e₁ e₂ = B := rfl

/-- Bijection characterization of `PaperLib.Matrix.ArePermEquiv`. -/
theorem arePermEquiv_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    ArePermEquiv A B ↔ ∃ (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁), A.submatrix e₁ e₂ = B := Iff.rfl

/-- Every matrix is permutationally equivalent to itself. -/
@[simp] theorem ArePermEquiv.refl (A : Matrix m₁ n₁ R) : ArePermEquiv A A :=
  ⟨Equiv.refl m₁, Equiv.refl n₁, submatrix_id_id A⟩

/-- Permutation equivalence is symmetric. -/
@[symm] theorem ArePermEquiv.symm {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : ArePermEquiv A B) : ArePermEquiv B A := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  refine ⟨e₁.symm, e₂.symm, ?_⟩
  ext i j; simp

/-- Permutation equivalence is transitive. -/
@[trans] theorem ArePermEquiv.trans {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {C : Matrix m₃ n₃ R}
    (hAB : ArePermEquiv A B) (hBC : ArePermEquiv B C) : ArePermEquiv A C := by
  obtain ⟨e₁, e₂, rfl⟩ := hAB
  obtain ⟨f₁, f₂, rfl⟩ := hBC
  exact ⟨f₁.trans e₁, f₂.trans e₂, rfl⟩

/-- Any matrix is permutationally equivalent to its reindexing along row and column bijections. -/
theorem arePermEquiv_submatrix (A : Matrix m₁ n₁ R) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    ArePermEquiv A (A.submatrix e₁ e₂) := ⟨e₁, e₂, rfl⟩

/-- Reindexing the left matrix along row and column bijections preserves
`PaperLib.Matrix.ArePermEquiv`. -/
theorem ArePermEquiv.submatrix_left {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : ArePermEquiv A B) (e₁ : m₃ ≃ m₁) (e₂ : n₃ ≃ n₁) :
    ArePermEquiv (A.submatrix e₁ e₂) B :=
  (arePermEquiv_submatrix A e₁ e₂).symm.trans h

/-- Reindexing the right matrix along row and column bijections preserves
`PaperLib.Matrix.ArePermEquiv`. -/
theorem ArePermEquiv.submatrix_right {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (h : ArePermEquiv A B) (e₁ : m₃ ≃ m₂) (e₂ : n₃ ≃ n₂) :
    ArePermEquiv A (B.submatrix e₁ e₂) :=
  h.trans (arePermEquiv_submatrix B e₁ e₂)

/-- Permutation equivalence between matrices on finite row types preserves row cardinality. -/
theorem ArePermEquiv.card_rows_eq [Fintype m₁] [Fintype m₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : ArePermEquiv A B) :
    Fintype.card m₁ = Fintype.card m₂ := by
  obtain ⟨e₁, _, _⟩ := h; exact Fintype.card_congr e₁.symm

/-- Permutation equivalence between matrices on finite column types preserves column cardinality. -/
theorem ArePermEquiv.card_cols_eq [Fintype n₁] [Fintype n₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : ArePermEquiv A B) :
    Fintype.card n₁ = Fintype.card n₂ := by
  obtain ⟨_, e₂, _⟩ := h; exact Fintype.card_congr e₂.symm

/-- Transposition preserves permutation equivalence by swapping the row and column bijections. -/
theorem ArePermEquiv.transpose {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : ArePermEquiv A B) :
    ArePermEquiv Aᵀ Bᵀ := by
  obtain ⟨e₁, e₂, rfl⟩ := h; exact ⟨e₂, e₁, rfl⟩

@[simp, grind =] theorem arePermEquiv_transpose_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} :
    ArePermEquiv Aᵀ Bᵀ ↔ ArePermEquiv A B :=
  ⟨ArePermEquiv.transpose, ArePermEquiv.transpose⟩

/-- Kronecker multiplication preserves permutation equivalence componentwise. -/
theorem ArePermEquiv.kronecker [Mul R]
    {A₁ : Matrix m₁ n₁ R} {B₁ : Matrix m₂ n₂ R} {A₂ : Matrix m₃ n₃ R} {B₂ : Matrix m₄ n₄ R}
    (h₁ : ArePermEquiv A₁ B₁) (h₂ : ArePermEquiv A₂ B₂) :
    ArePermEquiv (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  obtain ⟨e₁, e₂, rfl⟩ := h₁
  obtain ⟨f₁, f₂, rfl⟩ := h₂
  exact ⟨e₁.prodCongr f₁, e₂.prodCongr f₂, rfl⟩

/-- If every entry of `A` commutes multiplicatively with every entry of `B`, then `A ⊗ₖ B` and
`B ⊗ₖ A` are permutationally equivalent via `Equiv.prodComm`. -/
theorem arePermEquiv_kronecker_comm_of_commute [Mul R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R)
    (hcomm : ∀ i₁ j₁ i₂ j₂, Commute (A i₁ j₁) (B i₂ j₂)) :
    ArePermEquiv (A ⊗ₖ B) (B ⊗ₖ A) :=
  ⟨Equiv.prodComm m₂ m₁, Equiv.prodComm n₂ n₁, by
    ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩; exact (hcomm i₁ j₁ i₂ j₂).eq⟩

/-- Over a commutative magma, `A ⊗ₖ B` and `B ⊗ₖ A` are permutationally equivalent via
`Equiv.prodComm`. -/
theorem arePermEquiv_kronecker_comm [CommMagma R] (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) :
    ArePermEquiv (A ⊗ₖ B) (B ⊗ₖ A) :=
  arePermEquiv_kronecker_comm_of_commute A B fun _ _ _ _ ↦ Commute.all _ _

end ArePermEquivBasic

section PermMatrix
variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R]

/-- Multiplying `A` on the left by `(σ.permMatrix R)ᵀ` and on the right by `τ.permMatrix R`
reindexes rows along `σ.symm` and columns along `τ.symm`. -/
theorem transpose_permMatrix_mul_mul_permMatrix_eq_submatrix
    (σ : Equiv.Perm m) (τ : Equiv.Perm n) (A : Matrix m n R) :
    (σ.permMatrix R)ᵀ * A * τ.permMatrix R = A.submatrix σ.symm τ.symm := by
  rw [transpose_permMatrix, Equiv.Perm.inv_def, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.id_comp, Function.comp_id]

/-- On finite index types, two matrices `A, B : Matrix m n R` are permutationally equivalent if
and only if `B = (σ.permMatrix R)ᵀ * A * τ.permMatrix R` for permutations `σ` and `τ`. -/
theorem arePermEquiv_iff_exists_permMatrix {A B : Matrix m n R} :
    ArePermEquiv A B ↔
      ∃ (σ : Equiv.Perm m) (τ : Equiv.Perm n), (σ.permMatrix R)ᵀ * A * τ.permMatrix R = B := by
  constructor
  · rintro ⟨e₁, e₂, rfl⟩
    exact ⟨e₁.symm, e₂.symm,
      transpose_permMatrix_mul_mul_permMatrix_eq_submatrix e₁.symm e₂.symm A⟩
  · rintro ⟨σ, τ, rfl⟩
    rw [transpose_permMatrix_mul_mul_permMatrix_eq_submatrix]
    exact arePermEquiv_submatrix A σ.symm τ.symm

end PermMatrix

/-! ### 2. PET matrices and row/column-sum obstructions -/

/-- A matrix `A : Matrix m n R` is a *PET matrix* (permutationally equivalent to its transpose)
if `ArePermEquiv A Aᵀ`. -/
@[expose] def IsPET {m n R : Type*} (A : Matrix m n R) : Prop := ArePermEquiv A Aᵀ

section IsPETBasic
variable {m n m₁ n₁ m₂ n₂ R : Type*}

/-- Definitional expansion of `PaperLib.Matrix.IsPET`. -/
theorem isPET_def (A : Matrix m n R) : IsPET A = ArePermEquiv A Aᵀ := rfl

/-- Characterization of `PaperLib.Matrix.IsPET` as `ArePermEquiv A Aᵀ`. -/
theorem isPET_iff {A : Matrix m n R} : IsPET A ↔ ArePermEquiv A Aᵀ := Iff.rfl

/-- Any PET matrix on finite row and column index types has equal row and column cardinalities. -/
theorem IsPET.card_eq [Fintype m] [Fintype n] {A : Matrix m n R} (h : IsPET A) :
    Fintype.card m = Fintype.card n := h.card_rows_eq

/-- The transpose of a PET matrix is PET. -/
theorem IsPET.transpose {A : Matrix m n R} (h : IsPET A) : IsPET Aᵀ := h.symm

/-- The transpose of `A` is PET if and only if `A` is PET. -/
@[simp, grind =] theorem isPET_transpose_iff {A : Matrix m n R} : IsPET Aᵀ ↔ IsPET A :=
  ⟨IsPET.transpose, IsPET.transpose⟩

/-- Permutation equivalence preserves `PaperLib.Matrix.IsPET`. -/
theorem ArePermEquiv.isPET_iff {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : ArePermEquiv A B) :
    IsPET A ↔ IsPET B :=
  ⟨fun hA ↦ h.symm.trans (hA.trans h.transpose),
   fun hB ↦ h.trans (hB.trans h.symm.transpose)⟩

/-- The Kronecker product of two PET matrices is PET. -/
theorem IsPET.kronecker [Mul R] {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : IsPET A) (hB : IsPET B) : IsPET (A ⊗ₖ B) := by
  rw [IsPET, ← kroneckerMap_transpose]
  exact ArePermEquiv.kronecker hA hB

/-- Every symmetric matrix is a PET matrix. -/
theorem isPET_of_isSymm {A : Matrix n n R} (h : A.IsSymm) : IsPET A := by
  rw [IsPET, h.eq]; exact ArePermEquiv.refl A

/-- Reindexing `A` along row and column bijections preserves `PaperLib.Matrix.IsPET`. -/
@[simp, grind =] theorem isPET_submatrix_equiv_iff {A : Matrix m₁ n₁ R}
    (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) : IsPET (A.submatrix e₁ e₂) ↔ IsPET A :=
  (arePermEquiv_submatrix A e₁ e₂).symm.isPET_iff

/-- On a finite square index type `n`, `A : Matrix n n R` is PET if and only if
`(σ.permMatrix R)ᵀ * A * τ.permMatrix R = Aᵀ` for permutations `σ, τ : Equiv.Perm n`. -/
theorem isPET_iff_exists_permMatrix [Fintype n] [DecidableEq n] [Semiring R] {A : Matrix n n R} :
    IsPET A ↔ ∃ (σ τ : Equiv.Perm n), (σ.permMatrix R)ᵀ * A * τ.permMatrix R = Aᵀ :=
  arePermEquiv_iff_exists_permMatrix

end IsPETBasic

section IsPETRowColSums
variable {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]

/-- For a PET matrix on finite index types, the multiset of row sums equals the multiset of column
sums. -/
theorem IsPET.multiset_rowSum_eq_colSum {A : Matrix m n R} (h : IsPET A) :
    Finset.univ.val.map (fun i : m ↦ ∑ j : n, A i j) =
      Finset.univ.val.map (fun j : n ↦ ∑ i : m, A i j) := by
  obtain ⟨e₁, e₂, heq⟩ := h
  have hentry : ∀ j : n, ∀ i : m, A (e₁ j) (e₂ i) = A i j := fun j i ↦
    congrArg (fun M ↦ M j i) heq
  have huniv : (Finset.univ : Finset m).val = (Finset.univ : Finset n).val.map e₁ := by simp
  rw [huniv, Multiset.map_map]
  congr 1; funext j
  rw [Function.comp_apply, ← e₂.sum_comp (fun k : n ↦ A (e₁ j) k)]
  exact Finset.sum_congr rfl fun i _ ↦ hentry j i

/-- For a PET matrix on finite index types, the set of row sums equals the set of column sums. -/
theorem IsPET.range_rowSum_eq_colSum {A : Matrix m n R} (h : IsPET A) :
    Set.range (fun i : m ↦ ∑ j : n, A i j) = Set.range (fun j : n ↦ ∑ i : m, A i j) := by
  ext x; simpa [Set.mem_range] using congrArg (x ∈ ·) h.multiset_rowSum_eq_colSum

/-- If the set of row sums of `A` differs from its set of column sums, then `A` is not PET. -/
theorem not_isPET_of_range_rowSum_ne_colSum {A : Matrix m n R}
    (hne : Set.range (fun i : m ↦ ∑ j : n, A i j) ≠ Set.range (fun j : n ↦ ∑ i : m, A i j)) :
    ¬ IsPET A :=
  fun h ↦ hne h.range_rowSum_eq_colSum

end IsPETRowColSums

/-! ### 3. Closure of `(0, 1)`-matrices under Kronecker and block operations -/

section IsZeroOneClosure
variable {m₁ n₁ m₂ n₂ R : Type*}

/-- The Kronecker product of two `(0, 1)`-matrices over a `MulZeroOneClass` is a `(0, 1)`-matrix. -/
theorem IsZeroOne.kronecker [MulZeroOneClass R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne) : (A ⊗ₖ B).IsZeroOne := by
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rcases hA i₁ j₁ with h0 | h1
  · exact Or.inl (by simp [h0])
  · rcases hB i₂ j₂ with h0' | h1'
    · exact Or.inl (by simp [h0'])
    · exact Or.inr (by simp [h1, h1'])

/-- Any two `(0, 1)`-matrices over a `MulZeroOneClass` commute in Kronecker products up to
permutation equivalence, without assuming multiplication in `R` is commutative. -/
theorem IsZeroOne.arePermEquiv_kronecker_comm [MulZeroOneClass R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne) : ArePermEquiv (A ⊗ₖ B) (B ⊗ₖ A) := by
  refine arePermEquiv_kronecker_comm_of_commute A B fun i₁ j₁ i₂ j₂ ↦ ?_
  change A i₁ j₁ * B i₂ j₂ = B i₂ j₂ * A i₁ j₁
  rcases hA i₁ j₁ with h | h <;> rcases hB i₂ j₂ with h' | h' <;> simp [h, h']

/-- A `2 × 2` block matrix assembled from four `(0, 1)`-matrices is a `(0, 1)`-matrix. -/
theorem IsZeroOne.fromBlocks [Zero R] [One R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₁ n₂ R} {C : Matrix m₂ n₁ R} {D : Matrix m₂ n₂ R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne)
    (hC : C.IsZeroOne) (hD : D.IsZeroOne) :
    (Matrix.fromBlocks A B C D).IsZeroOne
  | .inl i, .inl j => hA i j
  | .inl i, .inr j => hB i j
  | .inr i, .inl j => hC i j
  | .inr i, .inr j => hD i j

end IsZeroOneClosure

/-! ### 4. Lovász–Hammack Kronecker cancellation for `(0, 1)`-matrices -/

section KroneckerCancellation

/-- Two-sorted homomorphism count `hom(T, M)` from a binary relation `T : Fin a → Fin b → Prop`
into a matrix `M : Matrix X Y R`: the cardinality of pairs `(f, g) : (Fin a → X) × (Fin b → Y)`
such that `M (f u) (g v) = 1` whenever `T u v` holds. -/
@[expose] noncomputable def bipHomCount {R : Type*} [One R] (a b : ℕ) (T : Fin a → Fin b → Prop)
    {X Y : Type*} (M : Matrix X Y R) : ℕ :=
  Nat.card { fg : (Fin a → X) × (Fin b → Y) // ∀ u v, T u v → M (fg.1 u) (fg.2 v) = 1 }

/-- Definitional expansion of `PaperLib.Matrix.bipHomCount`. -/
theorem bipHomCount_def {R : Type*} [One R] (a b : ℕ) (T : Fin a → Fin b → Prop)
    {X Y : Type*} (M : Matrix X Y R) :
    bipHomCount a b T M =
      Nat.card { fg : (Fin a → X) × (Fin b → Y) // ∀ u v, T u v → M (fg.1 u) (fg.2 v) = 1 } :=
  rfl

private noncomputable def bipInjHomCount {R : Type*} [One R] (a b : ℕ) (T : Fin a → Fin b → Prop)
    {X Y : Type*} (M : Matrix X Y R) : ℕ :=
  Nat.card { fg : (Fin a → X) × (Fin b → Y) //
    Function.Injective fg.1 ∧ Function.Injective fg.2 ∧ ∀ u v, T u v → M (fg.1 u) (fg.2 v) = 1 }

/-- Permutation equivalence preserves all two-sorted homomorphism counts `bipHomCount`. -/
theorem ArePermEquiv.bipHomCount_eq {R m₁ n₁ m₂ n₂ : Type*} [One R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : ArePermEquiv A B)
    (a b : ℕ) (T : Fin a → Fin b → Prop) : bipHomCount a b T A = bipHomCount a b T B := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((Equiv.arrowCongr (Equiv.refl (Fin a)) e₁).prodCongr
      (Equiv.arrowCongr (Equiv.refl (Fin b)) e₂)) fun _ ↦ Iff.rfl)

private lemma kronecker_apply_eq_one_iff {R p q X Y : Type*} [MulZeroOneClass R] [Nontrivial R]
    {C : Matrix p q R} {M : Matrix X Y R}
    (hC : C.IsZeroOne) (hM : M.IsZeroOne) (i₁ : p) (i₂ : X) (j₁ : q) (j₂ : Y) :
    (C ⊗ₖ M) (i₁, i₂) (j₁, j₂) = 1 ↔ C i₁ j₁ = 1 ∧ M i₂ j₂ = 1 := by
  rw [kronecker_apply]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h1'⟩ ↦ by rw [h1, h1', one_mul]⟩
  rcases hC i₁ j₁ with h0 | h1
  · rw [h0, zero_mul] at h; exact absurd h zero_ne_one
  · rcases hM i₂ j₂ with h0' | h1'
    · rw [h0', mul_zero] at h; exact absurd h zero_ne_one
    · exact ⟨h1, h1'⟩

/-- Over a nontrivial carrier with `{0, 1}`, two-sorted homomorphism counts multiply across the
Kronecker product of `(0, 1)`-matrices. -/
theorem bipHomCount_kronecker {R p q X Y : Type*} [MulZeroOneClass R] [Nontrivial R]
    {C : Matrix p q R} {M : Matrix X Y R} (hC : C.IsZeroOne) (hM : M.IsZeroOne)
    (a b : ℕ) (T : Fin a → Fin b → Prop) :
    bipHomCount a b T (C ⊗ₖ M) = bipHomCount a b T C * bipHomCount a b T M := by
  rw [bipHomCount, bipHomCount, bipHomCount, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun ⟨fg, h⟩ ↦
        (⟨(fun u ↦ (fg.1 u).1, fun v ↦ (fg.2 v).1), fun u v hT ↦
            ((kronecker_apply_eq_one_iff hC hM _ _ _ _).mp (h u v hT)).1⟩,
         ⟨(fun u ↦ (fg.1 u).2, fun v ↦ (fg.2 v).2), fun u v hT ↦
            ((kronecker_apply_eq_one_iff hC hM _ _ _ _).mp (h u v hT)).2⟩)
      invFun := fun ⟨⟨fg₁, h₁⟩, ⟨fg₂, h₂⟩⟩ ↦
        ⟨(fun u ↦ (fg₁.1 u, fg₂.1 u), fun v ↦ (fg₁.2 v, fg₂.2 v)), fun u v hT ↦
          (kronecker_apply_eq_one_iff hC hM _ _ _ _).mpr ⟨h₁ u v hT, h₂ u v hT⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }

/-- Any nonzero `(0, 1)`-matrix on finite index sets admits at least one two-sorted homomorphism
from every `(a, b, T)`. -/
theorem bipHomCount_pos_of_ne_zero {R p q : Type*} [Zero R] [One R] [Finite p] [Finite q]
    {C : Matrix p q R} (hC : C.IsZeroOne) (hC_ne : C ≠ 0)
    (a b : ℕ) (T : Fin a → Fin b → Prop) : 0 < bipHomCount a b T C := by
  have ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, C i₀ j₀ ≠ 0 := by by_contra! h; exact hC_ne (Matrix.ext h)
  have h1 : C i₀ j₀ = 1 := (hC i₀ j₀).resolve_left hij
  have : Nonempty { fg : (Fin a → p) × (Fin b → q) // ∀ u v, T u v → C (fg.1 u) (fg.2 v) = 1 } :=
    ⟨⟨(fun _ ↦ i₀, fun _ ↦ j₀), fun _ _ _ ↦ h1⟩⟩
  exact Nat.card_pos

/-- Homomorphism count of `(1, 0, ∅)` into `M : Matrix X Y R` equals `Nat.card X`. -/
@[simp] theorem bipHomCount_one_zero {R X Y : Type*} [One R] (M : Matrix X Y R) :
    bipHomCount 1 0 (fun _ _ ↦ False) M = Nat.card X :=
  Nat.card_congr
    { toFun := fun fg ↦ fg.val.1 0
      invFun := fun x ↦ ⟨(fun _ ↦ x, Fin.elim0), fun _ v ↦ Fin.elim0 v⟩
      left_inv := fun ⟨⟨f, _⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (funext fun u ↦ congrArg f (Fin.eq_zero u).symm) (funext fun v ↦ Fin.elim0 v)
      right_inv := fun _ ↦ rfl }

/-- Homomorphism count of `(0, 1, ∅)` into `M : Matrix X Y R` equals `Nat.card Y`. -/
@[simp] theorem bipHomCount_zero_one {R X Y : Type*} [One R] (M : Matrix X Y R) :
    bipHomCount 0 1 (fun _ _ ↦ False) M = Nat.card Y :=
  Nat.card_congr
    { toFun := fun fg ↦ fg.val.2 0
      invFun := fun y ↦ ⟨(Fin.elim0, fun _ ↦ y), fun u _ ↦ Fin.elim0 u⟩
      left_inv := fun ⟨⟨_, g⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (funext fun u ↦ Fin.elim0 u) (funext fun v ↦ congrArg g (Fin.eq_zero v).symm)
      right_inv := fun _ ↦ rfl }

private lemma bipHomCount_one_one {R X Y : Type*} [One R] (M : Matrix X Y R) :
    bipHomCount 1 1 (fun _ _ ↦ True) M = Nat.card { ij : X × Y // M ij.1 ij.2 = 1 } :=
  Nat.card_congr
    { toFun := fun fg ↦ ⟨(fg.val.1 0, fg.val.2 0), fg.prop 0 0 trivial⟩
      invFun := fun ij ↦ ⟨(fun _ ↦ ij.val.1, fun _ ↦ ij.val.2), fun _ _ _ ↦ ij.prop⟩
      left_inv := fun ⟨⟨f, g⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (funext fun u ↦ congrArg f (Fin.eq_zero u).symm)
        (funext fun v ↦ congrArg g (Fin.eq_zero v).symm)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private noncomputable def kerFinset {k : ℕ} {Z : Type*} (f : Fin k → Z) :
    Finset (Fin k × Fin k) := by
  classical exact Finset.univ.filter fun uv ↦ f uv.1 = f uv.2

private lemma mem_kerFinset {k : ℕ} {Z : Type*} (f : Fin k → Z) (uv : Fin k × Fin k) :
    uv ∈ kerFinset f ↔ f uv.1 = f uv.2 := by
  classical simp [kerFinset]

private def diagFinset (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun uv ↦ uv.1 = uv.2

private lemma kerFinset_eq_diagFinset_iff {k : ℕ} {Z : Type*} (f : Fin k → Z) :
    kerFinset f = diagFinset k ↔ Function.Injective f := by
  refine ⟨fun h u₁ u₂ hfu ↦ ?_, fun hf ↦ ?_⟩
  · have huv : (u₁, u₂) ∈ diagFinset k := h ▸ (mem_kerFinset f (u₁, u₂)).mpr hfu
    simpa [diagFinset] using huv
  · ext ⟨u₁, u₂⟩; simp [mem_kerFinset, diagFinset, hf.eq_iff]

private lemma equivalence_of_kerFinset_eq {k : ℕ} {Z : Type*} {f : Fin k → Z}
    {E : Finset (Fin k × Fin k)} (hf : kerFinset f = E) :
    Equivalence (fun u₁ u₂ ↦ (u₁, u₂) ∈ E) := by
  subst hf
  exact ⟨fun u ↦ (mem_kerFinset f (u, u)).mpr rfl,
    fun h ↦ (mem_kerFinset f _).mpr ((mem_kerFinset f _).mp h).symm,
    fun h₁ h₂ ↦ (mem_kerFinset f _).mpr (((mem_kerFinset f _).mp h₁).trans
      ((mem_kerFinset f _).mp h₂))⟩

private lemma exists_surj_quotient_kerFinset {k : ℕ} {E : Finset (Fin k × Fin k)}
    (heq : Equivalence (fun u₁ u₂ ↦ (u₁, u₂) ∈ E)) :
    ∃ (k' : ℕ) (q : Fin k → Fin k'),
      Function.Surjective q ∧ kerFinset q = E ∧ k' ≤ k ∧ (k' = k → E = diagFinset k) := by
  classical
  let s : Setoid (Fin k) := ⟨fun u₁ u₂ ↦ (u₁, u₂) ∈ E, heq⟩
  let eQ : Quotient s ≃ Fin (Fintype.card (Quotient s)) := Fintype.equivFin (Quotient s)
  let q : Fin k → Fin (Fintype.card (Quotient s)) := fun u ↦ eQ (Quotient.mk s u)
  have hq_surj : Function.Surjective q := eQ.surjective.comp Quotient.mk_surjective
  have hq_ker : kerFinset q = E := by
    ext ⟨u₁, u₂⟩
    rw [mem_kerFinset]
    exact eQ.injective.eq_iff.trans Quotient.eq
  have hk' : Fintype.card (Quotient s) ≤ k := by
    simpa using Fintype.card_le_of_surjective q hq_surj
  refine ⟨Fintype.card (Quotient s), q, hq_surj, hq_ker, hk', fun heq_card ↦ ?_⟩
  have hbij : Function.Bijective q :=
    (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hq_surj, by simp [heq_card]⟩
  rw [← hq_ker, (kerFinset_eq_diagFinset_iff q).mpr hbij.1]

private noncomputable def equivKerFinsetOfSurj {k k' : ℕ} {Z : Type*}
    {q : Fin k → Fin k'} {E : Finset (Fin k × Fin k)}
    (hq_surj : Function.Surjective q) (hq_ker : kerFinset q = E) :
    { f' : Fin k' → Z // Function.Injective f' } ≃ { f : Fin k → Z // kerFinset f = E } where
  toFun f' := ⟨f'.val ∘ q, by
    ext ⟨u₁, u₂⟩
    rw [mem_kerFinset, Function.comp_apply, Function.comp_apply, f'.prop.eq_iff,
      ← mem_kerFinset, hq_ker]⟩
  invFun f := ⟨f.val ∘ Function.surjInv hq_surj, fun w₁ w₂ hw ↦ by
    have hmem : (Function.surjInv hq_surj w₁, Function.surjInv hq_surj w₂) ∈ kerFinset q := by
      rw [hq_ker, ← f.prop, mem_kerFinset]; exact hw
    simpa [mem_kerFinset, Function.surjInv_eq hq_surj] using hmem⟩
  left_inv _ := Subtype.ext <| funext fun w ↦ by simp [Function.surjInv_eq hq_surj]
  right_inv f := Subtype.ext <| funext fun u ↦ by
    have hmem : (Function.surjInv hq_surj (q u), u) ∈ kerFinset f.val := by
      rw [f.prop, ← hq_ker, mem_kerFinset, Function.surjInv_eq hq_surj]
    exact (mem_kerFinset f.val _).mp hmem

private abbrev BipHomFiber {R : Type*} [One R] (a b : ℕ) (T : Fin a → Fin b → Prop)
    {X Y : Type*} (M : Matrix X Y R)
    (E : Finset (Fin a × Fin a) × Finset (Fin b × Fin b)) : Type _ :=
  { fg : (Fin a → X) × (Fin b → Y) //
    kerFinset fg.1 = E.1 ∧ kerFinset fg.2 = E.2 ∧ ∀ u v, T u v → M (fg.1 u) (fg.2 v) = 1 }

private lemma bipHomCount_eq_add_sum_erase {R X Y : Type*} [One R] [Finite X] [Finite Y]
    (a b : ℕ) (T : Fin a → Fin b → Prop) (M : Matrix X Y R) :
    bipHomCount a b T M =
      bipInjHomCount a b T M +
        ∑ E ∈ Finset.univ.erase (diagFinset a, diagFinset b),
          Nat.card (BipHomFiber a b T M E) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have hsigma :
      bipHomCount a b T M =
        ∑ E : Finset (Fin a × Fin a) × Finset (Fin b × Fin b),
          Nat.card (BipHomFiber a b T M E) := by
    have hequiv :
        (Σ E : Finset (Fin a × Fin a) × Finset (Fin b × Fin b), BipHomFiber a b T M E) ≃
          { fg : (Fin a → X) × (Fin b → Y) // ∀ u v, T u v → M (fg.1 u) (fg.2 v) = 1 } :=
      { toFun := fun ⟨_, ⟨fg, _, _, hT⟩⟩ ↦ ⟨fg, hT⟩
        invFun := fun ⟨fg, hT⟩ ↦ ⟨(kerFinset fg.1, kerFinset fg.2), ⟨fg, rfl, rfl, hT⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl, rfl, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [bipHomCount, ← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    exact (Nat.card_eq_fintype_card (α := BipHomFiber a b T M E)).symm
  have hdiag :
      Nat.card (BipHomFiber a b T M (diagFinset a, diagFinset b)) = bipInjHomCount a b T M := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun fg ↦ ?_)
    simp [kerFinset_eq_diagFinset_iff]
  rw [hsigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ (diagFinset a, diagFinset b)), hdiag]

private lemma card_bipHomFiber_eq_bipInjHomCount_of_equiv {R X Y : Type*} [One R]
    {a b : ℕ} {T : Fin a → Fin b → Prop} (M : Matrix X Y R)
    {E : Finset (Fin a × Fin a) × Finset (Fin b × Fin b)}
    {a' b' : ℕ} {q₁ : Fin a → Fin a'} {q₂ : Fin b → Fin b'}
    (hq₁_surj : Function.Surjective q₁) (hq₁_ker : kerFinset q₁ = E.1)
    (hq₂_surj : Function.Surjective q₂) (hq₂_ker : kerFinset q₂ = E.2) :
    Nat.card (BipHomFiber a b T M E) =
      bipInjHomCount a' b' (fun u' v' ↦ ∃ u v, q₁ u = u' ∧ q₂ v = v' ∧ T u v) M := by
  let e₁ := equivKerFinsetOfSurj (Z := X) hq₁_surj hq₁_ker
  let e₂ := equivKerFinsetOfSurj (Z := Y) hq₂_surj hq₂_ker
  symm
  refine Nat.card_congr
    { toFun := fun ⟨⟨f', g'⟩, hf', hg', hT'⟩ ↦
        ⟨((e₁ ⟨f', hf'⟩).val, (e₂ ⟨g', hg'⟩).val), (e₁ ⟨f', hf'⟩).prop, (e₂ ⟨g', hg'⟩).prop,
          fun u v hT ↦ hT' (q₁ u) (q₂ v) ⟨u, v, rfl, rfl, hT⟩⟩
      invFun := fun ⟨⟨f, g⟩, hf, hg, hT⟩ ↦
        ⟨((e₁.symm ⟨f, hf⟩).val, (e₂.symm ⟨g, hg⟩).val),
          (e₁.symm ⟨f, hf⟩).prop, (e₂.symm ⟨g, hg⟩).prop, by
          rintro u' v' ⟨u, v, rfl, rfl, huv⟩
          dsimp only
          have hf_eq : (e₁.symm ⟨f, hf⟩).val (q₁ u) = f u :=
            congrFun (congrArg Subtype.val (e₁.apply_symm_apply ⟨f, hf⟩)) u
          have hg_eq : (e₂.symm ⟨g, hg⟩).val (q₂ v) = g v :=
            congrFun (congrArg Subtype.val (e₂.apply_symm_apply ⟨g, hg⟩)) v
          rw [hf_eq, hg_eq]
          exact hT u v huv⟩
      left_inv := fun ⟨⟨f', g'⟩, hf', hg', _⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (e₁.symm_apply_apply ⟨f', hf'⟩))
        (congrArg Subtype.val (e₂.symm_apply_apply ⟨g', hg'⟩))
      right_inv := fun ⟨⟨f, g⟩, hf, hg, _⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val (e₁.apply_symm_apply ⟨f, hf⟩))
        (congrArg Subtype.val (e₂.apply_symm_apply ⟨g, hg⟩)) }

private lemma bipInjHomCount_eq_of_forall_bipHomCount_eq {R m₁ n₁ m₂ n₂ : Type*} [One R]
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hhom : ∀ a b (T : Fin a → Fin b → Prop), bipHomCount a b T A = bipHomCount a b T B) :
    ∀ a b (T : Fin a → Fin b → Prop), bipInjHomCount a b T A = bipInjHomCount a b T B := by
  have key : ∀ s a b, a + b = s → ∀ T : Fin a → Fin b → Prop,
      bipInjHomCount a b T A = bipInjHomCount a b T B := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hs T
      have hfib :
          ∀ E ∈ Finset.univ.erase (diagFinset a, diagFinset b),
            Nat.card (BipHomFiber a b T A E) = Nat.card (BipHomFiber a b T B E) := by
        intro E hE
        have hne : E ≠ (diagFinset a, diagFinset b) := (Finset.mem_erase.mp hE).1
        by_cases heq₁ : Equivalence (fun u₁ u₂ ↦ (u₁, u₂) ∈ E.1)
        · by_cases heq₂ : Equivalence (fun v₁ v₂ ↦ (v₁, v₂) ∈ E.2)
          · obtain ⟨a', q₁, hq₁_surj, hq₁_ker, ha'_le, ha'_eq⟩ :=
              exists_surj_quotient_kerFinset heq₁
            obtain ⟨b', q₂, hq₂_surj, hq₂_ker, hb'_le, hb'_eq⟩ :=
              exists_surj_quotient_kerFinset heq₂
            have hlt : a' + b' < s := by
              have hne_sum : a' + b' ≠ a + b := fun heq_sum ↦ hne <|
                Prod.ext (ha'_eq (by omega)) (hb'_eq (by omega))
              omega
            rw [card_bipHomFiber_eq_bipInjHomCount_of_equiv A hq₁_surj hq₁_ker hq₂_surj hq₂_ker,
              card_bipHomFiber_eq_bipInjHomCount_of_equiv B hq₁_surj hq₁_ker hq₂_surj hq₂_ker]
            exact ih (a' + b') hlt a' b' rfl _
          · have hA0 : IsEmpty (BipHomFiber a b T A E) :=
              ⟨fun x ↦ heq₂ (equivalence_of_kerFinset_eq x.prop.2.1)⟩
            have hB0 : IsEmpty (BipHomFiber a b T B E) :=
              ⟨fun x ↦ heq₂ (equivalence_of_kerFinset_eq x.prop.2.1)⟩
            simp
        · have hA0 : IsEmpty (BipHomFiber a b T A E) :=
            ⟨fun x ↦ heq₁ (equivalence_of_kerFinset_eq x.prop.1)⟩
          have hB0 : IsEmpty (BipHomFiber a b T B E) :=
            ⟨fun x ↦ heq₁ (equivalence_of_kerFinset_eq x.prop.1)⟩
          simp
      have hsum := Finset.sum_congr (s₁ := Finset.univ.erase (diagFinset a, diagFinset b)) rfl hfib
      have htot := hhom a b T
      rw [bipHomCount_eq_add_sum_erase, bipHomCount_eq_add_sum_erase, hsum] at htot
      exact Nat.add_right_cancel htot
  exact fun a b T ↦ key (a + b) a b rfl T

private lemma arePermEquiv_of_forall_bipHomCount_eq {R m₁ n₁ m₂ n₂ : Type*}
    [MulZeroOneClass R] [Nontrivial R] [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne)
    (hhom : ∀ a b (T : Fin a → Fin b → Prop), bipHomCount a b T A = bipHomCount a b T B) :
    ArePermEquiv A B := by
  classical
  cases nonempty_fintype m₁; cases nonempty_fintype n₁
  cases nonempty_fintype m₂; cases nonempty_fintype n₂
  have hm : Fintype.card m₁ = Fintype.card m₂ := by
    simpa [bipHomCount_one_zero, Nat.card_eq_fintype_card] using hhom 1 0 (fun _ _ ↦ False)
  have hn : Fintype.card n₁ = Fintype.card n₂ := by
    simpa [bipHomCount_zero_one, Nat.card_eq_fintype_card] using hhom 0 1 (fun _ _ ↦ False)
  have hones :
      Nat.card { ij : m₁ × n₁ // A ij.1 ij.2 = 1 } =
        Nat.card { ij : m₂ × n₂ // B ij.1 ij.2 = 1 } := by
    simpa [bipHomCount_one_one] using hhom 1 1 (fun _ _ ↦ True)
  have hinj := bipInjHomCount_eq_of_forall_bipHomCount_eq hhom
  let α : Fin (Fintype.card m₁) ≃ m₁ := (Fintype.equivFin m₁).symm
  let β : Fin (Fintype.card n₁) ≃ n₁ := (Fintype.equivFin n₁).symm
  let TA : Fin (Fintype.card m₁) → Fin (Fintype.card n₁) → Prop := fun u v ↦ A (α u) (β v) = 1
  have hposA : 0 < bipInjHomCount (Fintype.card m₁) (Fintype.card n₁) TA A := by
    have : Nonempty { fg : (Fin (Fintype.card m₁) → m₁) × (Fin (Fintype.card n₁) → n₁) //
        Function.Injective fg.1 ∧ Function.Injective fg.2 ∧
          ∀ u v, TA u v → A (fg.1 u) (fg.2 v) = 1 } :=
      ⟨⟨(α, β), α.injective, β.injective, fun _ _ h ↦ h⟩⟩
    exact Nat.card_pos
  have hposB : 0 < bipInjHomCount (Fintype.card m₁) (Fintype.card n₁) TA B :=
    hinj (Fintype.card m₁) (Fintype.card n₁) TA ▸ hposA
  obtain ⟨⟨⟨f, g⟩, hf_inj, hg_inj, hfg⟩⟩ := (Nat.card_pos_iff.mp hposB).1
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hm]⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hn]⟩
  let φ : m₁ ≃ m₂ := α.symm.trans (Equiv.ofBijective f hf_bij)
  let ψ : n₁ ≃ n₂ := β.symm.trans (Equiv.ofBijective g hg_bij)
  have hfwd : ∀ i j, A i j = 1 → B (φ i) (ψ j) = 1 := fun i j hAij ↦
    hfg (α.symm i) (β.symm j) (by simp [TA, hAij])
  let S₁ : Finset (m₂ × n₂) :=
    (Finset.univ.filter fun ij : m₁ × n₁ ↦ A ij.1 ij.2 = 1).map (φ.prodCongr ψ).toEmbedding
  let S₂ : Finset (m₂ × n₂) := Finset.univ.filter fun ij : m₂ × n₂ ↦ B ij.1 ij.2 = 1
  have hsub : S₁ ⊆ S₂ := by
    intro ij' hij'
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_map.mp hij'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd i j (Finset.mem_filter.mp hij).2⟩
  have hcard : S₂.card ≤ S₁.card := by
    have hc₁ : S₁.card = Nat.card { ij : m₁ × n₁ // A ij.1 ij.2 = 1 } := by
      rw [Finset.card_map, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hc₂ : S₂.card = Nat.card { ij : m₂ × n₂ // B ij.1 ij.2 = 1 } := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    omega
  have hS_eq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub hcard
  have hiff : ∀ i j, A i j = 1 ↔ B (φ i) (ψ j) = 1 := fun i j ↦
    ⟨hfwd i j, fun hBij ↦ by
      have hmem₂ : (φ i, ψ j) ∈ S₁ := hS_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBij⟩
      obtain ⟨⟨i', j'⟩, hij', heq⟩ := Finset.mem_map.mp hmem₂
      cases φ.injective (congrArg Prod.fst heq)
      cases ψ.injective (congrArg Prod.snd heq)
      exact (Finset.mem_filter.mp hij').2⟩
  refine ArePermEquiv.symm ⟨φ, ψ, ?_⟩
  ext i j
  rcases hA i j with hA0 | hA1
  · rcases hB (φ i) (ψ j) with hB0 | hB1
    · exact hB0.trans hA0.symm
    · exact absurd ((hiff i j).mpr hB1) (hA0 ▸ zero_ne_one)
  · exact ((hiff i j).mp hA1).trans hA1.symm

/-- **Lovász Homomorphism Determination for `(0, 1)`-Matrices**: over a nontrivial carrier with
`{0, 1}`, two finite `(0, 1)`-matrices `A` and `B` are permutationally equivalent if and only if
`bipHomCount a b T A = bipHomCount a b T B` for all `a, b : ℕ` and `T : Fin a → Fin b → Prop`. -/
theorem arePermEquiv_iff_forall_bipHomCount_eq {R m₁ n₁ m₂ n₂ : Type*}
    [MulZeroOneClass R] [Nontrivial R] [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne) :
    ArePermEquiv A B ↔
      ∀ a b (T : Fin a → Fin b → Prop), bipHomCount a b T A = bipHomCount a b T B :=
  ⟨fun h a b T ↦ h.bipHomCount_eq a b T, arePermEquiv_of_forall_bipHomCount_eq hA hB⟩

section PublicCancellation
variable {m₁ n₁ m₂ n₂ m n p q R : Type*} [Semiring R] [Nontrivial R]

/-- **Lovász–Hammack Left Kronecker Cancellation**: over any nontrivial semiring `R` and finite
index types, a nonzero `(0, 1)`-matrix `C` cancels on the left of Kronecker products of
`(0, 1)`-matrices `A` and `B` up to permutation equivalence. -/
theorem arePermEquiv_kronecker_left_iff
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] [Finite p] [Finite q]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {C : Matrix p q R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    ArePermEquiv (C ⊗ₖ A) (C ⊗ₖ B) ↔ ArePermEquiv A B := by
  refine ⟨fun h ↦ arePermEquiv_of_forall_bipHomCount_eq hA hB fun a b T ↦ ?_,
    fun h ↦ (ArePermEquiv.refl C).kronecker h⟩
  have hmul : bipHomCount a b T C * bipHomCount a b T A =
      bipHomCount a b T C * bipHomCount a b T B := by
    rw [← bipHomCount_kronecker hC hA, ← bipHomCount_kronecker hC hB]
    exact h.bipHomCount_eq a b T
  exact Nat.eq_of_mul_eq_mul_left (bipHomCount_pos_of_ne_zero hC hC_ne a b T) hmul

/-- **Lovász–Hammack Right Kronecker Cancellation**: over any nontrivial semiring `R` and finite
index types, a nonzero `(0, 1)`-matrix `C` cancels on the right of Kronecker products of
`(0, 1)`-matrices `A` and `B` up to permutation equivalence. -/
theorem arePermEquiv_kronecker_right_iff
    [Finite m₁] [Finite n₁] [Finite m₂] [Finite n₂] [Finite p] [Finite q]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {C : Matrix p q R}
    (hA : A.IsZeroOne) (hB : B.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    ArePermEquiv (A ⊗ₖ C) (B ⊗ₖ C) ↔ ArePermEquiv A B :=
  ⟨fun h ↦ (arePermEquiv_kronecker_left_iff hA hB hC hC_ne).mp <|
      (IsZeroOne.arePermEquiv_kronecker_comm hC hA).trans
        (h.trans (IsZeroOne.arePermEquiv_kronecker_comm hB hC)),
   fun h ↦ h.kronecker (ArePermEquiv.refl C)⟩

/-- Over a nontrivial semiring and finite index types, for `(0, 1)`-matrices `A` and `C` with
`C ≠ 0`, `C ⊗ₖ A` is permutationally equivalent to `C ⊗ₖ Aᵀ` if and only if `A` is PET. -/
theorem arePermEquiv_kronecker_transpose_right_iff
    [Finite m] [Finite n] [Finite p] [Finite q]
    {A : Matrix m n R} {C : Matrix p q R}
    (hA : A.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    ArePermEquiv (C ⊗ₖ A) (C ⊗ₖ Aᵀ) ↔ IsPET A :=
  arePermEquiv_kronecker_left_iff hA hA.transpose hC hC_ne

/-- Over a nontrivial semiring and finite index types, for `(0, 1)`-matrices `A` and `C` with
`C ≠ 0`, `A ⊗ₖ C` is permutationally equivalent to `Aᵀ ⊗ₖ C` if and only if `A` is PET. -/
theorem arePermEquiv_kronecker_transpose_left_iff
    [Finite m] [Finite n] [Finite p] [Finite q]
    {A : Matrix m n R} {C : Matrix p q R}
    (hA : A.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    ArePermEquiv (A ⊗ₖ C) (Aᵀ ⊗ₖ C) ↔ IsPET A :=
  arePermEquiv_kronecker_right_iff hA hA.transpose hC hC_ne

/-- Over a nontrivial semiring and finite index types, if `C` is a nonzero PET `(0, 1)`-matrix and
`A` is a `(0, 1)`-matrix, then `C ⊗ₖ A` is PET if and only if `A` is PET. -/
theorem isPET_kronecker_iff_of_isPET_left
    [Finite m] [Finite n] [Finite p] [Finite q]
    {A : Matrix m n R} {C : Matrix p q R}
    (hC_pet : IsPET C) (hA : A.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    IsPET (C ⊗ₖ A) ↔ IsPET A := by
  refine ⟨fun h ↦ ?_, fun hA_pet ↦ hC_pet.kronecker hA_pet⟩
  rw [IsPET, ← kroneckerMap_transpose] at h
  exact (arePermEquiv_kronecker_transpose_right_iff hA hC hC_ne).mp
    (h.trans (hC_pet.symm.kronecker (ArePermEquiv.refl Aᵀ)))

/-- Over a nontrivial semiring and finite index types, if `C` is a nonzero PET `(0, 1)`-matrix and
`A` is a `(0, 1)`-matrix, then `A ⊗ₖ C` is PET if and only if `A` is PET. -/
theorem isPET_kronecker_iff_of_isPET_right
    [Finite m] [Finite n] [Finite p] [Finite q]
    {A : Matrix m n R} {C : Matrix p q R}
    (hC_pet : IsPET C) (hA : A.IsZeroOne) (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    IsPET (A ⊗ₖ C) ↔ IsPET A := by
  rw [(IsZeroOne.arePermEquiv_kronecker_comm hA hC).isPET_iff]
  exact isPET_kronecker_iff_of_isPET_left hC_pet hA hC hC_ne

end PublicCancellation

end KroneckerCancellation

/-! ### 5. Concrete `Fin 3` witness and sharpness counterexamples -/

/-- Concrete `3 × 3` `(0, 1)`-matrix `[[1, 1, 0], [1, 0, 1], [1, 0, 0]]` over `ℤ`, whose row sums
are `2, 2, 1` while its column sums are `3, 1, 1`. -/
@[expose] def witnessNonPET3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 => 1
    | _, _ => 0

/-- Definitional expansion of `PaperLib.Matrix.witnessNonPET3`. -/
theorem witnessNonPET3_def :
    witnessNonPET3 =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 => 1
        | _, _ => 0 := rfl

/-- Entrywise formula for `PaperLib.Matrix.witnessNonPET3`. -/
theorem witnessNonPET3_apply (i j : Fin 3) :
    witnessNonPET3 i j =
      match i.val, j.val with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 => 1
      | _, _ => 0 := rfl

/-- `PaperLib.Matrix.witnessNonPET3` is a `(0, 1)`-matrix over `ℤ`. -/
theorem isZeroOne_witnessNonPET3 : witnessNonPET3.IsZeroOne := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- The set of row sums of `PaperLib.Matrix.witnessNonPET3` is `{1, 2}`. -/
theorem range_rowSum_witnessNonPET3 :
    Set.range (fun i : Fin 3 ↦ ∑ j : Fin 3, witnessNonPET3 i j) = {1, 2} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> decide
  · rintro (rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩

/-- The set of column sums of `PaperLib.Matrix.witnessNonPET3` is `{1, 3}`. -/
theorem range_colSum_witnessNonPET3 :
    Set.range (fun j : Fin 3 ↦ ∑ i : Fin 3, witnessNonPET3 i j) = {1, 3} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩; fin_cases j <;> decide
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩

/-- `PaperLib.Matrix.witnessNonPET3` is not a PET matrix, as its row-sum set `{1, 2}` differs from
its column-sum set `{1, 3}` (`3` is a column sum at column `0` while row sums are `2, 2, 1`). -/
theorem not_isPET_witnessNonPET3 : ¬ IsPET witnessNonPET3 := by
  apply not_isPET_of_range_rowSum_ne_colSum
  rw [range_rowSum_witnessNonPET3, range_colSum_witnessNonPET3]
  intro h
  have hmem : (3 : ℤ) ∈ ({1, 2} : Set ℤ) := h ▸ Set.mem_insert_of_mem 1 rfl
  rcases hmem with h1 | h1 <;> revert h1 <;> decide

/-- For every nonzero `(0, 1)`-matrix `C` on finite index types over `ℤ`, `C ⊗ₖ witnessNonPET3` is
not permutationally equivalent to `C ⊗ₖ witnessNonPET3ᵀ`. -/
theorem not_arePermEquiv_kronecker_witnessNonPET3 {p q : Type*} [Finite p] [Finite q]
    {C : Matrix p q ℤ} (hC : C.IsZeroOne) (hC_ne : C ≠ 0) :
    ¬ ArePermEquiv (C ⊗ₖ witnessNonPET3) (C ⊗ₖ witnessNonPET3ᵀ) := by
  rw [arePermEquiv_kronecker_transpose_right_iff isZeroOne_witnessNonPET3 hC hC_ne]
  exact not_isPET_witnessNonPET3

/-- Left Kronecker multiplication by the zero matrix collapses any two matrices of the same shape
to permutationally equivalent zero matrices. -/
theorem arePermEquiv_zero_kronecker {m n p q R : Type*} [MulZeroClass R] (A B : Matrix m n R) :
    ArePermEquiv ((0 : Matrix p q R) ⊗ₖ A) ((0 : Matrix p q R) ⊗ₖ B) := by
  rw [zero_kronecker, zero_kronecker]; exact ArePermEquiv.refl 0

/-- **Sharpness of `C ≠ 0`**: for `C = 0 : Matrix (Fin 1) (Fin 1) ℤ`, `C ⊗ₖ witnessNonPET3` and
`C ⊗ₖ witnessNonPET3ᵀ` are permutationally equivalent even though `witnessNonPET3` is not PET. -/
theorem arePermEquiv_zero_kronecker_witnessNonPET3 :
    ArePermEquiv ((0 : Matrix (Fin 1) (Fin 1) ℤ) ⊗ₖ witnessNonPET3)
        ((0 : Matrix (Fin 1) (Fin 1) ℤ) ⊗ₖ witnessNonPET3ᵀ) ∧
      ¬ IsPET witnessNonPET3 :=
  ⟨arePermEquiv_zero_kronecker witnessNonPET3 witnessNonPET3ᵀ, not_isPET_witnessNonPET3⟩

/-- **Sharpness of `IsZeroOne`**: over `ℤ`, there exist a nonzero `1 × 2` matrix `C` and
`1 × 1` matrices `A, B` (with entries in `{-1, 1}`) such that `ArePermEquiv (C ⊗ₖ A) (C ⊗ₖ B)`
holds while `¬ ArePermEquiv A B`. -/
theorem exists_nonZeroOne_kronecker_cancel_counterexample :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℤ) (A B : Matrix (Fin 1) (Fin 1) ℤ),
      C ≠ 0 ∧ ArePermEquiv (C ⊗ₖ A) (C ⊗ₖ B) ∧ ¬ ArePermEquiv A B := by
  let C : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ -1
  refine ⟨C, A, B, ?_, ?_, ?_⟩
  · intro h0
    have h1 : C 0 0 = 0 := congrArg (fun M ↦ M 0 0) h0
    revert h1; decide
  · refine ⟨Equiv.refl _, (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin 1)), ?_⟩
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> (fin_cases j₂; decide)
  · rintro ⟨e₁, e₂, heq⟩
    have h1 : (A.submatrix e₁ e₂) 0 0 = B 0 0 := congrArg (fun M ↦ M 0 0) heq
    have hA1 : (A.submatrix e₁ e₂) 0 0 = 1 := rfl
    have hB1 : B 0 0 = -1 := rfl
    omega

end PaperLib.Matrix
