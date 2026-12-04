module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness of Rank-`(L, L, 1)` Block Term Decompositions

This module develops block concatenation (`Matrix.blockConcat`), block Kruskal rank
(`Matrix.blockKruskalRank`), mode-3 slice tensors of rank-`(L, L, 1)` block term decompositions
(`Matrix.btdSlice`), essential uniqueness (`Matrix.IsEssentiallyUniqueBTD`), invertible block
factor recovery (`Matrix.exists_factor_units_of_mul_transpose_eq`), and all five uniqueness
theorems of De Lathauwer (2008, Part II, SIAM J. Matrix Anal. Appl. 30(3), 1022–1066) in Lean
with standard axioms, together with concrete `L = 2, R = 2` positive and sharpness witnesses over
`ℚ`.

## Main declarations

- `Matrix.blockConcat`, `Matrix.blockConcat_def`, `Matrix.blockConcat_apply`.
- `Matrix.blockKruskalRank`, `Matrix.blockKruskalRank_def`, `Matrix.blockKruskalRank_le_card`,
  `Matrix.linearIndependent_of_card_le_blockKruskalRank`, `Matrix.le_blockKruskalRank_iff`,
  `Matrix.blockKruskalRank_eq_card_iff`, `Matrix.linearIndependent_col_of_one_le_blockKruskalRank`,
  `Matrix.blockKruskalRank_eq_kruskalRank`, `Matrix.rank_blockConcat_ge_min_blockKruskalRank`.
- `Matrix.btdSlice`, `Matrix.btdSlice_def`, `Matrix.btdSlice_apply`, `Matrix.btdSlice_transpose`.
- `Matrix.IsEssentiallyUniqueBTD`, `Matrix.isEssentiallyUniqueBTD_iff`,
  `Matrix.isEssentiallyUniqueBTD_swap`, `Matrix.exists_factor_units_of_mul_transpose_eq`.
- `Matrix.isEssentiallyUniqueBTD_of_full_col_rank`, `Matrix.isEssentiallyUniqueBTD_of_kruskal`,
  `Matrix.isEssentiallyUniqueBTD_of_full_C`, `Matrix.isEssentiallyUniqueBTD_of_full_A`,
  `Matrix.isEssentiallyUniqueBTD_of_full_B`.
- `Matrix.exists_isEssentiallyUniqueBTD_fin_two_rat`,
  `Matrix.exists_not_isEssentiallyUniqueBTD_fin_two_rat`.
-/

@[expose] public section

namespace Matrix

/-! ### Block concatenation and block Kruskal rank -/

section BlockConcat

/-- Horizontal block concatenation of a family `A : n → Matrix m l K` into a single
`Matrix m (n × l) K` whose `(i, (r, t))`-entry is `A r i t`. -/
def blockConcat {K m n l : Type*} (A : n → Matrix m l K) : Matrix m (n × l) K :=
  Matrix.of fun i p ↦ A p.1 i p.2

/-- Unfolding definition of `Matrix.blockConcat`. -/
theorem blockConcat_def {K m n l : Type*} (A : n → Matrix m l K) :
    blockConcat A = Matrix.of fun i p ↦ A p.1 i p.2 := rfl

/-- Entrywise evaluation of `Matrix.blockConcat`. -/
@[simp]
theorem blockConcat_apply {K m n l : Type*} (A : n → Matrix m l K) (i : m) (p : n × l) :
    blockConcat A i p = A p.1 i p.2 := rfl

end BlockConcat

section BlockKruskalRank

/-- The block Kruskal rank (`k'`-rank) of a finite family of matrices `A : n → Matrix m l K`
over a division ring `K`: the largest `r ≤ Fintype.card n` such that for every `r`-element
subset `S : Finset n`, the concatenated columns `(p : S × l) ↦ (i ↦ A p.1.1 i p.2)` are
`K`-linearly independent. -/
noncomputable def blockKruskalRank {K m n l : Type*} [DivisionRing K] [Fintype n]
    (A : n → Matrix m l K) : ℕ :=
  sSup {r : ℕ | r ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = r →
    LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2)}

variable {K m n l : Type*} [DivisionRing K] [Fintype n]

/-- Unfolding definition of `Matrix.blockKruskalRank`. -/
theorem blockKruskalRank_def (A : n → Matrix m l K) :
    blockKruskalRank A =
      sSup {r : ℕ | r ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = r →
        LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2)} := rfl

private theorem blockKruskalRankSet_bddAbove (A : n → Matrix m l K) :
    BddAbove {r : ℕ | r ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = r →
      LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2)} :=
  ⟨Fintype.card n, fun _ hr ↦ hr.1⟩

private theorem blockKruskalRank_mem_set (A : n → Matrix m l K) :
    blockKruskalRank A ≤ Fintype.card n ∧
      ∀ S : Finset n, S.card = blockKruskalRank A →
        LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2) :=
  Nat.sSup_mem
    (s := {r : ℕ | r ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = r →
      LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2)})
    ⟨0, Nat.zero_le _, fun S hS ↦ by
      have : IsEmpty (S × l) := by
        rw [Finset.card_eq_zero.mp hS]; exact ⟨fun p ↦ Finset.notMem_empty _ p.1.2⟩
      exact linearIndependent_empty_type⟩
    (blockKruskalRankSet_bddAbove A)

/-- The block Kruskal rank of `A : n → Matrix m l K` is at most `Fintype.card n`. -/
theorem blockKruskalRank_le_card (A : n → Matrix m l K) :
    blockKruskalRank A ≤ Fintype.card n :=
  (blockKruskalRank_mem_set A).1

/-- For any finset `S` with `S.card ≤ blockKruskalRank A`, the concatenated columns of `A` on `S`
are `K`-linearly independent. -/
theorem linearIndependent_of_card_le_blockKruskalRank {A : n → Matrix m l K} {S : Finset n}
    (hS : S.card ≤ blockKruskalRank A) :
    LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2) := by
  classical
  have hmem := blockKruskalRank_mem_set A
  obtain ⟨T, hST, _, hTcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS (by simpa using hmem.1)
  refine (hmem.2 T hTcard).comp (fun p : S × l ↦ (⟨p.1.1, hST p.1.2⟩, p.2)) ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hpq
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpq
  exact Prod.ext (Subtype.ext hpq.1) hpq.2

/-- Characterization of `r ≤ blockKruskalRank A`: `r ≤ Fintype.card n` and every `r`-block
subfamily of `A` has `K`-linearly independent concatenated columns. -/
theorem le_blockKruskalRank_iff {A : n → Matrix m l K} {r : ℕ} :
    r ≤ blockKruskalRank A ↔
      r ≤ Fintype.card n ∧ ∀ S : Finset n, S.card = r →
        LinearIndependent K (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2) :=
  ⟨fun hr ↦ ⟨hr.trans (blockKruskalRank_le_card A),
    fun _ hS ↦ linearIndependent_of_card_le_blockKruskalRank (hS ▸ hr)⟩,
   fun hr ↦ le_csSup (blockKruskalRankSet_bddAbove A) hr⟩

/-- `blockKruskalRank A = Fintype.card n` holds iff all `Fintype.card n * Fintype.card l`
columns of `blockConcat A` are `K`-linearly independent. -/
theorem blockKruskalRank_eq_card_iff {A : n → Matrix m l K} :
    blockKruskalRank A = Fintype.card n ↔
      LinearIndependent K (fun p : n × l ↦ fun i : m ↦ A p.1 i p.2) := by
  constructor
  · intro h
    refine (linearIndependent_of_card_le_blockKruskalRank (A := A) (S := Finset.univ)
      (by rw [Finset.card_univ, h])).comp
      (fun p : n × l ↦ (⟨p.1, Finset.mem_univ p.1⟩, p.2)) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ hpq; simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2
  · intro h
    refine le_antisymm (blockKruskalRank_le_card A)
      (le_blockKruskalRank_iff.mpr ⟨le_rfl, fun S _ ↦ h.comp (fun p : S × l ↦ (p.1.1, p.2)) ?_⟩)
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hpq; simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Subtype.ext hpq.1) hpq.2

/-- If `1 ≤ blockKruskalRank A`, then every block `A r` has `K`-linearly independent columns. -/
theorem linearIndependent_col_of_one_le_blockKruskalRank {A : n → Matrix m l K}
    (h1 : 1 ≤ blockKruskalRank A) (r : n) : LinearIndependent K (A r)ᵀ :=
  (linearIndependent_of_card_le_blockKruskalRank (A := A) (S := {r}) (by simpa using h1)).comp
    (fun t : l ↦ (⟨r, Finset.mem_singleton_self r⟩, t)) (fun _ _ ht ↦ congrArg Prod.snd ht)

/-- When each block has a single column (`Unique l`), the block Kruskal rank of `A` coincides with
the ordinary Kruskal rank `Module.kruskalRank` of the column family `r ↦ (i ↦ A r i default)`. -/
theorem blockKruskalRank_eq_kruskalRank [Unique l] (A : n → Matrix m l K) :
    blockKruskalRank A = Module.kruskalRank K (fun r i ↦ A r i default) := by
  refine le_antisymm ?_ ?_
  · rw [Module.le_kruskalRank_iff]
    refine ⟨blockKruskalRank_le_card A, fun S hS ↦ ?_⟩
    refine (linearIndependent_of_card_le_blockKruskalRank (A := A) hS.le).comp
      (fun x : ↥(S : Set n) ↦ (⟨x.1, x.2⟩, default)) ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ hxy; simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    exact Subtype.ext hxy.1
  · rw [le_blockKruskalRank_iff]
    refine ⟨Module.kruskalRank_le_card _, fun S hS ↦ ?_⟩
    have hcomp := (Module.linearIndepOn_of_card_le_kruskalRank (K := K)
      (u := fun r i ↦ A r i default) hS.le).comp
      (fun p : S × l ↦ (⟨p.1.1, p.1.2⟩ : ↥(S : Set n))) (by
        rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ hpq; simp only [Subtype.mk.injEq] at hpq
        exact Prod.ext (Subtype.ext hpq) (Subsingleton.elim _ _))
    have heq : (fun p : S × l ↦ fun i : m ↦ A p.1.1 i p.2) =
        (fun x : ↥(S : Set n) ↦ fun i : m ↦ A x.1 i default) ∘
          (fun p : S × l ↦ (⟨p.1.1, p.1.2⟩ : ↥(S : Set n))) := by
      funext p i; rw [Subsingleton.elim p.2 default]; rfl
    exact heq ▸ hcomp

end BlockKruskalRank

section BlockConcatRank

private lemma mulVec_eq_sum_col {K m l : Type*} [CommSemiring K] [Fintype l]
    (A : Matrix m l K) (v : l → K) : A *ᵥ v = ∑ t : l, v t • Aᵀ t := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma range_mulVecLin_eq_span_cols {K m l : Type*} [CommSemiring K] [Fintype l]
    (A : Matrix m l K) : LinearMap.range A.mulVecLin = Submodule.span K (Set.range Aᵀ) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩; refine ⟨Pi.single t 1, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- For any subset `S : Finset n`, the rank of the concatenated block submatrix on `S` is at least
`min (blockKruskalRank A) S.card * Fintype.card l`. -/
theorem rank_blockConcat_ge_min_blockKruskalRank {K m n l : Type*} [Field K] [Fintype n]
    [Fintype l] (A : n → Matrix m l K) (S : Finset n) :
    min (blockKruskalRank A) S.card * Fintype.card l ≤
      (blockConcat (fun r : S ↦ A r.1)).rank := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (min_le_right (blockKruskalRank A) S.card)
  have hli := linearIndependent_of_card_le_blockKruskalRank (A := A)
    (hTcard.le.trans (min_le_left _ _))
  rw [Matrix.rank, range_mulVecLin_eq_span_cols]
  have : Module.Finite K (Submodule.span K (Set.range (blockConcat (fun r : S ↦ A r.1))ᵀ)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hsub : Submodule.span K (Set.range (fun p : T × l ↦ fun i : m ↦ A p.1.1 i p.2)) ≤
      Submodule.span K (Set.range (blockConcat (fun r : S ↦ A r.1))ᵀ) :=
    Submodule.span_mono fun _ ⟨⟨⟨r, hr⟩, t⟩, h⟩ ↦ ⟨(⟨r, hTS hr⟩, t), h⟩
  have hdim : Module.finrank K
      (Submodule.span K (Set.range (fun p : T × l ↦ fun i : m ↦ A p.1.1 i p.2))) =
      T.card * Fintype.card l := by
    rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_coe]
  rw [← hTcard, ← hdim]; exact Submodule.finrank_mono hsub

end BlockConcatRank

/-! ### BTD mode-3 slices, essential uniqueness, and factor recovery -/

section BTDSlice

/-- The `k`-th mode-3 matrix slice of a rank-`(L, L, 1)` block term decomposition with block
factors `A : n → Matrix m₁ l K`, `B : n → Matrix m₂ l K`, and loading matrix
`C : Matrix m₃ n K`: `∑ r : n, C k r • (A r * (B r)ᵀ)`. -/
def btdSlice {K m₁ m₂ m₃ n l : Type*} [CommSemiring K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (k : m₃) :
    Matrix m₁ m₂ K :=
  ∑ r : n, C k r • (A r * (B r)ᵀ)

/-- Unfolding definition of `Matrix.btdSlice`. -/
theorem btdSlice_def {K m₁ m₂ m₃ n l : Type*} [CommSemiring K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (k : m₃) :
    btdSlice A B C k = ∑ r : n, C k r • (A r * (B r)ᵀ) := rfl

/-- Entrywise evaluation of `Matrix.btdSlice`. -/
@[simp]
theorem btdSlice_apply {K m₁ m₂ m₃ n l : Type*} [CommSemiring K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (k : m₃)
    (i : m₁) (j : m₂) :
    btdSlice A B C k i j = ∑ r : n, C k r * ∑ t : l, A r i t * B r j t := by
  simp [btdSlice, Matrix.sum_apply, Matrix.mul_apply]

/-- Transposing a BTD mode-3 slice swaps the block factor families `A` and `B`. -/
theorem btdSlice_transpose {K m₁ m₂ m₃ n l : Type*} [CommSemiring K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (k : m₃) :
    (btdSlice A B C k)ᵀ = btdSlice B A C k := by
  ext j i; simp [mul_comm]

/-- Essential uniqueness of a rank-`(L, L, 1)` block term decomposition `(A, B, C)`: any other
triple `(A', B', C')` generating the same mode-3 slices agrees with `(A, B, C)` up to a block
permutation `σ : Equiv.Perm n` and nonzero per-block scalars `d : n → K`. -/
def IsEssentiallyUniqueBTD {K m₁ m₂ m₃ n l : Type*} [Field K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) : Prop :=
  ∀ (A' : n → Matrix m₁ l K) (B' : n → Matrix m₂ l K) (C' : Matrix m₃ n K),
    (∀ k, btdSlice A' B' C' k = btdSlice A B C k) →
    ∃ (σ : Equiv.Perm n) (d : n → K), (∀ r, d r ≠ 0) ∧
      (∀ k r, C' k r = d r * C k (σ r)) ∧
      (∀ r, A' r * (B' r)ᵀ = (d r)⁻¹ • (A (σ r) * (B (σ r))ᵀ))

/-- Logical characterization of `Matrix.IsEssentiallyUniqueBTD`. -/
theorem isEssentiallyUniqueBTD_iff {K m₁ m₂ m₃ n l : Type*} [Field K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) :
    IsEssentiallyUniqueBTD A B C ↔
      ∀ (A' : n → Matrix m₁ l K) (B' : n → Matrix m₂ l K) (C' : Matrix m₃ n K),
        (∀ k, btdSlice A' B' C' k = btdSlice A B C k) →
        ∃ (σ : Equiv.Perm n) (d : n → K), (∀ r, d r ≠ 0) ∧
          (∀ k r, C' k r = d r * C k (σ r)) ∧
          (∀ r, A' r * (B' r)ᵀ = (d r)⁻¹ • (A (σ r) * (B (σ r))ᵀ)) := Iff.rfl

private lemma isEssentiallyUniqueBTD_swap_imp {K m₁ m₂ m₃ n l : Type*} [Field K] [Fintype n]
    [Fintype l] {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (h : IsEssentiallyUniqueBTD A B C) : IsEssentiallyUniqueBTD B A C := fun A' B' C' hEq ↦ by
  obtain ⟨σ, d, hd, hC, hAB⟩ := h B' A' C' fun k ↦ by
    rw [← btdSlice_transpose, hEq k, btdSlice_transpose]
  exact ⟨σ, d, hd, hC, fun r ↦ by
    simpa [Matrix.transpose_mul, Matrix.transpose_smul] using congrArg Matrix.transpose (hAB r)⟩

/-- Essential uniqueness of a BTD is symmetric under swapping the two block factor families
`A` and `B`. -/
theorem isEssentiallyUniqueBTD_swap {K m₁ m₂ m₃ n l : Type*} [Field K] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) :
    IsEssentiallyUniqueBTD A B C ↔ IsEssentiallyUniqueBTD B A C :=
  ⟨isEssentiallyUniqueBTD_swap_imp, isEssentiallyUniqueBTD_swap_imp⟩

end BTDSlice

/-! ### Linear-algebraic helpers and factor-matrix recovery -/

section Helpers

private lemma mul_diagonal_mul_transpose_apply {K m₁ m₂ ι : Type*} [CommSemiring K]
    [Fintype ι] [DecidableEq ι] (A : Matrix m₁ ι K) (d : ι → K) (B : Matrix m₂ ι K)
    (i : m₁) (j : m₂) :
    (A * Matrix.diagonal d * Bᵀ) i j = ∑ p : ι, A i p * d p * B j p := by
  rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal]

private lemma mulVecLin_injective_of_linearIndependent_transpose {K m l : Type*} [Field K]
    [Fintype l] {A : Matrix m l K} (hA : LinearIndependent K Aᵀ) :
    Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_sum_col] at hv
  exact funext fun t ↦ Fintype.linearIndependent_iff.mp hA v hv t

private lemma mul_mul_transpose_eq_zero_imp {K m₁ m₂ l₁ l₂ : Type*} [Field K]
    [Fintype l₁] [Fintype l₂] {A : Matrix m₁ l₁ K} {B : Matrix m₂ l₂ K} {X : Matrix l₁ l₂ K}
    (hA : LinearIndependent K Aᵀ) (hB : LinearIndependent K Bᵀ) (hEq : A * X * Bᵀ = 0) :
    X = 0 := by
  have hA_inj := mulVecLin_injective_of_linearIndependent_transpose hA
  have hB_inj := mulVecLin_injective_of_linearIndependent_transpose hB
  have hXB : ∀ j : m₂, X *ᵥ (B j) = 0 := fun j ↦ by
    apply hA_inj; rw [map_zero, Matrix.mulVecLin_apply]; ext i
    have hij := congrArg (fun M : Matrix m₁ m₂ K ↦ M i j) hEq
    rw [Matrix.mul_assoc] at hij
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
  ext s t
  have hrow : B.mulVecLin (X s) = 0 := by
    ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (fun v : l₁ → K ↦ v s) (hXB j)
  exact congrArg (fun v : l₂ → K ↦ v t) (hB_inj (hrow.trans (map_zero B.mulVecLin).symm))

private lemma mul_mul_transpose_cancel {K m₁ m₂ l₁ l₂ : Type*} [Field K]
    [Fintype l₁] [Fintype l₂] {A : Matrix m₁ l₁ K} {B : Matrix m₂ l₂ K} {X Y : Matrix l₁ l₂ K}
    (hA : LinearIndependent K Aᵀ) (hB : LinearIndependent K Bᵀ)
    (hEq : A * X * Bᵀ = A * Y * Bᵀ) : X = Y :=
  sub_eq_zero.mp (mul_mul_transpose_eq_zero_imp hA hB
    (by rw [Matrix.mul_sub, Matrix.sub_mul, hEq, sub_self]))

/-- **Factor-matrix recovery for full-column-rank outer products.** If `A₀ : Matrix m₁ l K` and
`B₀ : Matrix m₂ l K` have linearly independent columns over a field `K`, and
`A₁ * B₁ᵀ = c • (A₀ * B₀ᵀ)` with `c ≠ 0`, then there exist invertible `l × l` matrices `P` and `Q`
such that `P * Qᵀ = c • 1`, `A₁ = A₀ * P`, and `B₁ = B₀ * Q`. -/
theorem exists_factor_units_of_mul_transpose_eq {K m₁ m₂ l : Type*} [Field K] [Fintype l]
    [DecidableEq l] {A₀ A₁ : Matrix m₁ l K} {B₀ B₁ : Matrix m₂ l K} {c : K} (hc : c ≠ 0)
    (hA₀ : LinearIndependent K A₀ᵀ) (hB₀ : LinearIndependent K B₀ᵀ)
    (hEq : A₁ * B₁ᵀ = c • (A₀ * B₀ᵀ)) :
    ∃ (P Q : Matrix l l K), IsUnit P ∧ IsUnit Q ∧
      P * Qᵀ = c • (1 : Matrix l l K) ∧ A₁ = A₀ * P ∧ B₁ = B₀ * Q := by
  obtain ⟨L, hL⟩ := A₀.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (mulVecLin_injective_of_linearIndependent_transpose hA₀))
  obtain ⟨R, hR⟩ := B₀.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (mulVecLin_injective_of_linearIndependent_transpose hB₀))
  have hLA₀ : ∀ v : l → K, L (A₀ *ᵥ v) = v := fun v ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hL v
  have hRB₀ : ∀ v : l → K, R (B₀ *ᵥ v) = v := fun v ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hR v
  let P : Matrix l l K := Matrix.of fun r t ↦ L (A₁ᵀ t) r
  let Q : Matrix l l K := Matrix.of fun s t ↦ R (B₁ᵀ t) s
  have hLP : ∀ v : l → K, L (A₁ *ᵥ v) = P *ᵥ v := fun v ↦ by
    rw [mulVec_eq_sum_col, map_sum]; ext r; simp [P, Matrix.mulVec, dotProduct, mul_comm]
  have hRQ : ∀ v : l → K, R (B₁ *ᵥ v) = Q *ᵥ v := fun v ↦ by
    rw [mulVec_eq_sum_col, map_sum]; ext s; simp [Q, Matrix.mulVec, dotProduct, mul_comm]
  have hA₁Q : A₁ * Qᵀ = c • A₀ := by
    ext i s
    have hrow : B₁ *ᵥ (A₁ i) = B₀ *ᵥ (c • A₀ i) := by
      ext j; have hij := congrArg (fun M : Matrix m₁ m₂ K ↦ M i j) hEq
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum] at hij
      simpa [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using hij
    have hRrow := congrArg R hrow; rw [hRQ, hRB₀] at hRrow
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : l → K ↦ v s) hRrow
  have hB₁P : B₁ * Pᵀ = c • B₀ := by
    ext j r
    have hcol : A₁ *ᵥ (B₁ j) = A₀ *ᵥ (c • B₀ j) := by
      ext i; have hij := congrArg (fun M : Matrix m₁ m₂ K ↦ M i j) hEq
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum] at hij
      simpa [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using hij
    have hLcol := congrArg L hcol; rw [hLP, hLA₀] at hLcol
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : l → K ↦ v r) hLcol
  have hPQ : P * Qᵀ = c • (1 : Matrix l l K) := by
    ext r s
    have hcol : A₁ *ᵥ (Q s) = A₀ *ᵥ (c • Pi.single s (1 : K)) := by
      ext i; have his := congrArg (fun M : Matrix m₁ l K ↦ M i s) hA₁Q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at his
      simpa [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply] using his
    have hLcol := congrArg L hcol; rw [hLP, hLA₀] at hLcol
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrArg (fun v : l → K ↦ v r) hLcol
  have hPmul : P * (c⁻¹ • Qᵀ) = 1 := by
    rw [Matrix.mul_smul, hPQ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hQmul : (c⁻¹ • Qᵀ) * P = 1 := _root_.mul_eq_one_comm.mp hPmul
  have hPunit : IsUnit P := _root_.isUnit_iff_exists_inv.mpr ⟨c⁻¹ • Qᵀ, hPmul⟩
  have hQtunit : IsUnit Qᵀ :=
    _root_.isUnit_iff_exists_inv.mpr ⟨c⁻¹ • P, by rw [Matrix.mul_smul, ← Matrix.smul_mul, hQmul]⟩
  have hQunit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det] at hQtunit ⊢; rwa [Matrix.det_transpose] at hQtunit
  have hA₁ : A₁ = A₀ * P := by
    calc A₁ = A₁ * ((c⁻¹ • Qᵀ) * P) := by rw [hQmul, Matrix.mul_one]
      _ = (c⁻¹ • (A₁ * Qᵀ)) * P := by simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = A₀ * P := by rw [hA₁Q, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hB₁ : B₁ = B₀ * Q := by
    have hPtQ : (c⁻¹ • Pᵀ) * Q = 1 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] using
        congrArg Matrix.transpose hQmul
    calc B₁ = B₁ * ((c⁻¹ • Pᵀ) * Q) := by rw [hPtQ, Matrix.mul_one]
      _ = (c⁻¹ • (B₁ * Pᵀ)) * Q := by simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = B₀ * Q := by rw [hB₁P, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact ⟨P, Q, hPunit, hQunit, hPQ, hA₁, hB₁⟩

private lemma sum_smul_mul_transpose_eq_blockConcat {K m₁ m₂ n l : Type*} [Field K]
    [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (c : n → K) (T : Finset n)
    (hzero : ∀ r, r ∉ T → c r = 0) :
    ∑ r : n, c r • (A r * (B r)ᵀ) =
      blockConcat (fun r : T ↦ A r.1) * Matrix.diagonal (fun p : T × l ↦ c p.1.1) *
        (blockConcat (fun r : T ↦ B r.1))ᵀ := by
  ext i j
  rw [mul_diagonal_mul_transpose_apply, Fintype.sum_prod_type, Finset.univ_eq_attach]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, blockConcat_apply]
  rw [← Finset.sum_subset (Finset.subset_univ T) fun r _ hr ↦ by simp [hzero r hr],
    ← Finset.sum_attach T]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma sum_smul_btdSlice_eq_sum {K m₁ m₂ m₃ n l : Type*} [CommSemiring K]
    [Fintype m₃] [Fintype n] [Fintype l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (w : m₃ → K) :
    ∑ k : m₃, w k • btdSlice A B C k =
      ∑ r : n, (∑ k : m₃, w k * C k r) • (A r * (B r)ᵀ) := by
  simp_rw [btdSlice_def, Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

private lemma sum_smul_btdSlice_eq_blockConcat {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Fintype m₃] [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    (A : n → Matrix m₁ l K) (B : n → Matrix m₂ l K) (C : Matrix m₃ n K) (w : m₃ → K) :
    ∑ k : m₃, w k • btdSlice A B C k =
      blockConcat A * Matrix.diagonal (fun p : n × l ↦ ∑ k : m₃, w k * C k p.1) *
        (blockConcat B)ᵀ := by
  rw [sum_smul_btdSlice_eq_sum]
  ext i j
  rw [mul_diagonal_mul_transpose_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, blockConcat_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma linearIndependent_mul_diagonal {K m ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {A : Matrix m ι K} (hA : LinearIndependent K Aᵀ)
    {d : ι → K} (hd : ∀ i, d i ≠ 0) :
    LinearIndependent K (A * Matrix.diagonal d)ᵀ := by
  have hsmul : (A * Matrix.diagonal d)ᵀ = fun p ↦ d p • Aᵀ p := by
    ext p i; simp [Matrix.mul_diagonal, mul_comm]
  rw [hsmul]; exact hA.units_smul (fun p ↦ Units.mk0 (d p) (hd p))

end Helpers

/-! ### Full column rank in both block modes over an infinite field -/

section FullColRank

private lemma exists_dual_weights_nonzero_and_distinct {K m₃ n : Type*} [Field K] [Infinite K]
    [Fintype m₃] [Finite n] {C : Matrix m₃ n K}
    (hC₀ : ∀ r : n, (fun k ↦ C k r) ≠ 0)
    (hC₂ : ∀ r₁ r₂ : n, r₁ ≠ r₂ → ∀ c : K, (fun k ↦ C k r₁) ≠ c • (fun k ↦ C k r₂)) :
    ∃ (w₀ w₁ : m₃ → K),
      (∀ r : n, ∑ k : m₃, w₀ k * C k r ≠ 0) ∧
      Function.Injective (fun r : n ↦ (∑ k : m₃, w₁ k * C k r) / (∑ k : m₃, w₀ k * C k r)) := by
  classical
  let f (r : n) : Module.Dual K (m₃ → K) :=
    { toFun := fun w ↦ ∑ k : m₃, w k * C k r
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨w₀, hw₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun r ↦ by
    obtain ⟨k₀, hk₀⟩ : ∃ k : m₃, C k r ≠ 0 := by
      by_contra hall; push Not at hall; exact hC₀ r (funext hall)
    exact ⟨Pi.single k₀ 1, by simpa [f, Pi.single_apply] using hk₀⟩
  let d₀ (r : n) : K := ∑ k : m₃, w₀ k * C k r
  have hd₀ : ∀ r : n, d₀ r ≠ 0 := hw₀
  let Pidx := {p : n × n // p.1 ≠ p.2}
  let g (p : Pidx) : Module.Dual K (m₃ → K) := d₀ p.1.2 • f p.1.1 - d₀ p.1.1 • f p.1.2
  obtain ⟨w₁, hw₁⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists g fun p ↦ by
    by_contra hall; push Not at hall
    apply hC₂ p.1.1 p.1.2 p.2 ((d₀ p.1.2)⁻¹ * d₀ p.1.1); ext k
    have hk := hall (Pi.single k 1)
    simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, f, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hk
    have hmul : (d₀ p.1.2)⁻¹ * (d₀ p.1.2 * C k p.1.1) = (d₀ p.1.2)⁻¹ * (d₀ p.1.1 * C k p.1.2) :=
      congrArg ((d₀ p.1.2)⁻¹ * ·) hk
    rw [← mul_assoc, inv_mul_cancel₀ (hd₀ p.1.2), one_mul] at hmul
    simpa [mul_assoc] using hmul
  refine ⟨w₀, w₁, hd₀, fun r₁ r₂ hr ↦ ?_⟩
  by_contra hne
  apply hw₁ ⟨(r₁, r₂), hne⟩
  simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, f, LinearMap.coe_mk,
    AddHom.coe_mk, sub_eq_zero]
  rw [div_eq_div_iff (hd₀ r₁) (hd₀ r₂)] at hr; linear_combination hr

private lemma block_monomial_perm_of_comm_diagonal {K n l : Type*} [Field K]
    [Fintype n] [Fintype l] [Nonempty l] [DecidableEq n] [DecidableEq l]
    {P : Matrix (n × l) (n × l) K} (hP : IsUnit P)
    {lam lam' : n → K} (hlam : Function.Injective lam)
    (hcomm : ∀ r s t₁ t₂, P (r, t₁) (s, t₂) * lam' s = lam r * P (r, t₁) (s, t₂)) :
    ∃ σ : Equiv.Perm n,
      (∀ r s t₁ t₂, r ≠ σ s → P (r, t₁) (s, t₂) = 0) ∧
      ∀ s, IsUnit (Matrix.of fun t₁ t₂ : l ↦ P (σ s, t₁) (s, t₂)) := by
  have hP_inj : Function.Injective P.mulVec := Matrix.mulVec_injective_of_isUnit hP
  obtain ⟨t₀⟩ := ‹Nonempty l›
  have hex_r : ∀ s : n, ∃ r : n, lam' s = lam r := fun s ↦ by
    have hcol : P *ᵥ (Pi.single (s, t₀) (1 : K)) ≠ 0 := fun hzero ↦ by
      have hsingle : Pi.single (s, t₀) (1 : K) = 0 :=
        hP_inj (hzero.trans (Matrix.mulVec_zero P).symm)
      exact (one_ne_zero : (1 : K) ≠ 0)
        (by simpa using congrArg (fun v : n × l → K ↦ v (s, t₀)) hsingle)
    obtain ⟨⟨r, t₁⟩, hrt⟩ : ∃ p : n × l, P p (s, t₀) ≠ 0 := by
      by_contra hall; push Not at hall; apply hcol; ext p
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hall p]
    exact ⟨r, mul_left_cancel₀ hrt ((hcomm r s t₁ t₀).trans (mul_comm _ _))⟩
  choose σ₀ hσ₀ using hex_r
  have hzero : ∀ r s t₁ t₂, r ≠ σ₀ s → P (r, t₁) (s, t₂) = 0 := fun r s t₁ t₂ hr ↦ by
    have hdiff : lam' s - lam r ≠ 0 := by
      rw [hσ₀ s, sub_ne_zero]; exact fun heq ↦ hr (hlam heq).symm
    exact (mul_eq_zero.mp (show P (r, t₁) (s, t₂) * (lam' s - lam r) = 0 by
      have h := hcomm r s t₁ t₂; linear_combination h)).resolve_right hdiff
  have hσ₀_inj : Function.Injective σ₀ := fun s₁ s₂ hs ↦ by
    by_contra hne
    let r₀ := σ₀ s₁
    let φ : (Sum l l → K) →ₗ[K] (l → K) :=
      { toFun := fun u t₁ ↦ ∑ t₂ : l, P (r₀, t₁) (s₁, t₂) * u (Sum.inl t₂) +
          ∑ t₂ : l, P (r₀, t₁) (s₂, t₂) * u (Sum.inr t₂)
        map_add' := fun u v ↦ by ext t₁; simp [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c u ↦ by ext t₁; simp [mul_left_comm, ← Finset.mul_sum, ← mul_add] }
    have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
      not_le_of_gt (show Module.finrank K (l → K) < Module.finrank K (Sum l l → K) by
        simp [Fintype.card_pos]) (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
    obtain ⟨u, hu_ker, hu_ne⟩ := hnot_inj
    let x : n × l → K := fun p ↦
      if p.1 = s₁ then u (Sum.inl p.2) else if p.1 = s₂ then u (Sum.inr p.2) else 0
    have hx_ne : x ≠ 0 := fun hx0 ↦ hu_ne (funext fun z ↦ by
      rcases z with t | t
      · simpa [x] using congrArg (fun v : n × l → K ↦ v (s₁, t)) hx0
      · simpa [x, Ne.symm hne] using congrArg (fun v : n × l → K ↦ v (s₂, t)) hx0)
    have hPx : P *ᵥ x = 0 := by
      ext ⟨r, t₁⟩; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({s₁, s₂} : Finset n))]
      · rw [Finset.sum_pair hne]; simp only [x, ↓reduceIte, Ne.symm hne]
        by_cases hr : r = r₀
        · subst hr; exact congrArg (fun v : l → K ↦ v t₁) (LinearMap.mem_ker.mp hu_ker)
        · simp [hzero r s₁ t₁ _ hr, hzero r s₂ t₁ _ (hs ▸ hr)]
      · intro s _ hs_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
        simp [x, hs_not.1, hs_not.2]
    exact hx_ne (hP_inj (hPx.trans (Matrix.mulVec_zero P).symm))
  let σ : Equiv.Perm n := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ₀_inj)
  refine ⟨σ, hzero, fun s ↦ ?_⟩
  let Ps : Matrix l l K := Matrix.of fun t₁ t₂ ↦ P (σ s, t₁) (s, t₂)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  have hvsub : Ps *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  let x : n × l → K := fun p ↦ if p.1 = s then (v₁ - v₂) p.2 else 0
  have hPx : P *ᵥ x = 0 := by
    ext ⟨r, t₁⟩; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({s} : Finset n))]
    · simp only [Finset.sum_singleton, x, ↓reduceIte]
      by_cases hr : r = σ s
      · subst hr; exact congrArg (fun v : l → K ↦ v t₁) hvsub
      · simp [hzero r s t₁ _ hr]
    · intro s' _ hs'; simp [x, Finset.mem_singleton.not.mp hs']
  have hx0 : x = 0 := hP_inj (hPx.trans (Matrix.mulVec_zero P).symm)
  exact funext fun t ↦ sub_eq_zero.mp
    (by simpa [x] using congrArg (fun v : n × l → K ↦ v (s, t)) hx0)

private lemma block_monomial_diag_entry {K n l : Type*} [CommRing K]
    [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    {P Q : Matrix (n × l) (n × l) K} {σ : Equiv.Perm n} {c' c : n → K}
    (hP_zero : ∀ r s t₁ t₂, r ≠ σ s → P (r, t₁) (s, t₂) = 0)
    (hEq : P * Matrix.diagonal (fun p : n × l ↦ c' p.1) * Qᵀ =
      Matrix.diagonal (fun p : n × l ↦ c p.1))
    (s r : n) (t₁ t₂ : l) :
    c' s * ∑ t : l, P (σ s, t₁) (s, t) * Q (r, t₂) (s, t) =
      if (σ s, t₁) = (r, t₂) then c (σ s) else 0 := by
  have he := congrArg (fun M : Matrix (n × l) (n × l) K ↦ M (σ s, t₁) (r, t₂)) hEq
  rw [mul_diagonal_mul_transpose_apply, Fintype.sum_prod_type,
    ← Finset.sum_subset (Finset.subset_univ ({s} : Finset n))] at he
  · simp only [Finset.sum_singleton, Matrix.diagonal_apply] at he
    rw [Finset.mul_sum]; rw [← he]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  · intro s' _ hs'
    simp [hP_zero (σ s) s' t₁ _ fun h ↦ Finset.mem_singleton.not.mp hs' (σ.injective h).symm]

private lemma block_monomial_btd_conclude {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Fintype m₃] [Fintype n] [Fintype l] [Nonempty l] [DecidableEq n] [DecidableEq l]
    {A A' : n → Matrix m₁ l K} {B B' : n → Matrix m₂ l K} {C C' : Matrix m₃ n K}
    {P Q : Matrix (n × l) (n × l) K} {σ : Equiv.Perm n} {d₀ d'₀ : n → K}
    (hd₀ : ∀ r, d₀ r ≠ 0) (hd'₀ : ∀ s, d'₀ s ≠ 0)
    (hA'P : blockConcat A' = blockConcat A * P) (hB'Q : blockConcat B' = blockConcat B * Q)
    (hP_zero : ∀ r s t₁ t₂, r ≠ σ s → P (r, t₁) (s, t₂) = 0)
    (hPs_unit : ∀ s, IsUnit (Matrix.of fun t₁ t₂ : l ↦ P (σ s, t₁) (s, t₂)))
    (hPDQ : ∀ w : m₃ → K,
      P * Matrix.diagonal (fun p : n × l ↦ ∑ k : m₃, w k * C' k p.1) * Qᵀ =
        Matrix.diagonal (fun p : n × l ↦ ∑ k : m₃, w k * C k p.1))
    (hPD₀Q : P * Matrix.diagonal (fun p : n × l ↦ d'₀ p.1) * Qᵀ =
      Matrix.diagonal (fun p : n × l ↦ d₀ p.1)) :
    ∃ (σ : Equiv.Perm n) (d : n → K), (∀ r, d r ≠ 0) ∧
      (∀ k r, C' k r = d r * C k (σ r)) ∧
      (∀ r, A' r * (B' r)ᵀ = (d r)⁻¹ • (A (σ r) * (B (σ r))ᵀ)) := by
  let Ps (s : n) : Matrix l l K := Matrix.of fun t₁ t₂ ↦ P (σ s, t₁) (s, t₂)
  let Qs (s : n) : Matrix l l K := Matrix.of fun t₁ t₂ ↦ Q (σ s, t₁) (s, t₂)
  have hQ_zero : ∀ r s t₁ t₂, r ≠ σ s → Q (r, t₁) (s, t₂) = 0 := fun r s t₁ t₂ hr ↦ by
    have hvec : Ps s *ᵥ (fun t ↦ Q (r, t₁) (s, t)) = 0 := by
      ext t₃
      have he := block_monomial_diag_entry hP_zero hPD₀Q s r t₃ t₁
      simp only [Prod.mk.injEq, hr.symm, false_and, ↓reduceIte] at he
      exact (mul_eq_zero.mp he).resolve_left (hd'₀ s)
    exact congrArg (fun v : l → K ↦ v t₂)
      (Matrix.mulVec_injective_of_isUnit (hPs_unit s) (hvec.trans (Matrix.mulVec_zero _).symm))
  have hPsQs : ∀ s : n, Ps s * (Qs s)ᵀ = (d₀ (σ s) / d'₀ s) • (1 : Matrix l l K) := fun s ↦ by
    ext t₁ t₂
    have he := block_monomial_diag_entry hP_zero hPD₀Q s (σ s) t₁ t₂
    simp only [Prod.mk.injEq, true_and] at he
    have hdiv := congrArg ((d'₀ s)⁻¹ * ·) he
    simp only [← mul_assoc, inv_mul_cancel₀ (hd'₀ s), one_mul] at hdiv
    simp only [Ps, Qs, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [hdiv]; split_ifs with ht <;> simp [ht, div_eq_inv_mul]
  let d (s : n) : K := d'₀ s / d₀ (σ s)
  refine ⟨σ, d, fun s ↦ div_ne_zero (hd'₀ s) (hd₀ (σ s)), fun k s ↦ ?_, fun s ↦ ?_⟩
  · let _ : DecidableEq m₃ := Classical.decEq m₃
    obtain ⟨t₀⟩ := ‹Nonempty l›
    have hsum_single : ∀ (M : Matrix m₃ n K) (r : n),
        ∑ k' : m₃, (Pi.single k (1 : K) : m₃ → K) k' * M k' r = M k r := fun M r ↦ by
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hPDQ_k : P * Matrix.diagonal (fun p : n × l ↦ C' k p.1) * Qᵀ =
        Matrix.diagonal (fun p : n × l ↦ C k p.1) := by
      have hk := hPDQ (Pi.single k 1)
      simp_rw [hsum_single] at hk
      exact hk
    have he := block_monomial_diag_entry hP_zero hPDQ_k s (σ s) t₀ t₀
    simp only [↓reduceIte] at he
    have hPsQs_entry : ∑ t : l, P (σ s, t₀) (s, t) * Q (σ s, t₀) (s, t) = d₀ (σ s) / d'₀ s := by
      simpa [Ps, Qs, Matrix.mul_apply] using
        congrArg (fun M : Matrix l l K ↦ M t₀ t₀) (hPsQs s)
    rw [hPsQs_entry] at he
    have hmul := congrArg (· * d s) he
    have hcancel : d₀ (σ s) / d'₀ s * d s = 1 := by simp only [d]; field_simp [hd'₀ s, hd₀ (σ s)]
    rw [mul_assoc, hcancel, mul_one] at hmul; rw [hmul, mul_comm]
  · have hA's : A' s = A (σ s) * Ps s := by
      ext i t₂; have he := congrArg (fun M : Matrix m₁ (n × l) K ↦ M i (s, t₂)) hA'P
      simp only [blockConcat_apply, Matrix.mul_apply] at he
      rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({σ s} : Finset n))] at he
      · simpa [Ps, Matrix.mul_apply] using he
      · intro r _ hr; simp [hP_zero r s _ t₂ (Finset.mem_singleton.not.mp hr)]
    have hB's : B' s = B (σ s) * Qs s := by
      ext j t₂; have he := congrArg (fun M : Matrix m₂ (n × l) K ↦ M j (s, t₂)) hB'Q
      simp only [blockConcat_apply, Matrix.mul_apply] at he
      rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({σ s} : Finset n))] at he
      · simpa [Qs, Matrix.mul_apply] using he
      · intro r _ hr; simp [hQ_zero r s _ t₂ (Finset.mem_singleton.not.mp hr)]
    rw [hA's, hB's, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ps s), hPsQs s,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    congr 1; simp [d, inv_div]

/-- **Full-column-rank block term decomposition uniqueness over an infinite field.** If both block
factor families `A` and `B` have full block Kruskal rank `Fintype.card n` over an infinite field
`K`, and the columns of the loading matrix `C` are all nonzero and pairwise non-proportional, then
the rank-`(L, L, 1)` block term decomposition `(A, B, C)` is essentially unique. -/
theorem isEssentiallyUniqueBTD_of_full_col_rank
    {K m₁ m₂ m₃ n l : Type*} [Field K] [Infinite K]
    [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (hA : blockKruskalRank A = Fintype.card n)
    (hB : blockKruskalRank B = Fintype.card n)
    (hC₀ : ∀ r : n, (fun k ↦ C k r) ≠ 0)
    (hC₂ : ∀ r₁ r₂ : n, r₁ ≠ r₂ → ∀ c : K, (fun k ↦ C k r₁) ≠ c • (fun k ↦ C k r₂)) :
    IsEssentiallyUniqueBTD A B C := by
  classical
  let _ : Fintype m₃ := Fintype.ofFinite m₃
  intro A' B' C' hEq
  obtain ⟨w₀, w₁, hd₀, hlam_inj⟩ := exists_dual_weights_nonzero_and_distinct hC₀ hC₂
  let d₀ (r : n) : K := ∑ k : m₃, w₀ k * C k r
  let d'₀ (s : n) : K := ∑ k : m₃, w₀ k * C' k s
  let D (w : m₃ → K) : Matrix (n × l) (n × l) K := Matrix.diagonal fun p ↦ ∑ k : m₃, w k * C k p.1
  let D' (w : m₃ → K) : Matrix (n × l) (n × l) K := Matrix.diagonal fun p ↦ ∑ k : m₃, w k * C' k p.1
  have hM : ∀ w : m₃ → K,
      blockConcat A' * D' w * (blockConcat B')ᵀ = blockConcat A * D w * (blockConcat B)ᵀ :=
    fun w ↦ by
      rw [← sum_smul_btdSlice_eq_blockConcat, ← sum_smul_btdSlice_eq_blockConcat]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hEq k]
  have hA_li : LinearIndependent K (blockConcat A)ᵀ := blockKruskalRank_eq_card_iff.mp hA
  have hB_li : LinearIndependent K (blockConcat B)ᵀ := blockKruskalRank_eq_card_iff.mp hB
  have hM₀ : blockConcat A' * (blockConcat B' * D' w₀)ᵀ =
      (1 : K) • (blockConcat A * (blockConcat B * D w₀)ᵀ) := by
    rw [one_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact hM w₀
  obtain ⟨P, Qt, hP_unit, hQt_unit, _, hA'P, hB'D'⟩ := exists_factor_units_of_mul_transpose_eq
    one_ne_zero hA_li (linearIndependent_mul_diagonal hB_li (fun p ↦ hd₀ p.1)) hM₀
  have hD₀_unit : IsUnit (D w₀) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hd₀ p.1))
  have hd'₀ : ∀ s : n, d'₀ s ≠ 0 := fun s hs ↦ by
    obtain ⟨t₀⟩ := ‹Nonempty l›
    have hcol0 : (blockConcat B' * D' w₀).mulVecLin (Pi.single (s, t₀) (1 : K)) = 0 := by
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs' : ∑ k : m₃, w₀ k * C' k s = 0 := hs
      simp [D', hs']
    rw [hB'D', Matrix.mul_assoc, Matrix.mulVecLin_mul] at hcol0
    have hDQt0 : (D w₀ * Qt) *ᵥ Pi.single (s, t₀) (1 : K) = 0 := by
      rw [← Matrix.mulVecLin_apply]
      exact mulVecLin_injective_of_linearIndependent_transpose hB_li
        (hcol0.trans (map_zero _).symm)
    have hsingle : Pi.single (s, t₀) (1 : K) = 0 :=
      Matrix.mulVec_injective_of_isUnit (hD₀_unit.mul hQt_unit)
        (hDQt0.trans (Matrix.mulVec_zero _).symm)
    exact (one_ne_zero : (1 : K) ≠ 0)
      (by simpa using congrArg (fun v : n × l → K ↦ v (s, t₀)) hsingle)
  let D'₀_inv : Matrix (n × l) (n × l) K := Matrix.diagonal fun p ↦ (d'₀ p.1)⁻¹
  let D₀_inv : Matrix (n × l) (n × l) K := Matrix.diagonal fun p ↦ (d₀ p.1)⁻¹
  have hD'₀_mul : D' w₀ * D'₀_inv = 1 := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [D', D'₀_inv, d'₀, mul_inv_cancel₀ (hd'₀ p.1)]
    · simp [D', D'₀_inv, hpq]
  have hD₀_inv_mul : D₀_inv * D w₀ = 1 := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [D, D₀_inv, d₀, inv_mul_cancel₀ (hd₀ p.1)]
    · simp [D, D₀_inv, hpq]
  let Q : Matrix (n × l) (n × l) K := D w₀ * Qt * D'₀_inv
  have hB'Q : blockConcat B' = blockConcat B * Q := by
    calc blockConcat B' = blockConcat B' * (D' w₀ * D'₀_inv) := by rw [hD'₀_mul, Matrix.mul_one]
      _ = (blockConcat B' * D' w₀) * D'₀_inv := (Matrix.mul_assoc _ _ _).symm
      _ = blockConcat B * Q := by rw [hB'D']; simp only [Q, D, Matrix.mul_assoc]
  have hPDQ : ∀ w : m₃ → K, P * D' w * Qᵀ = D w := fun w ↦
    mul_mul_transpose_cancel hA_li hB_li (by
      have hMw := hM w; rw [hA'P, hB'Q, Matrix.transpose_mul] at hMw
      simpa [Matrix.mul_assoc] using hMw)
  have hcomm_mat : P * (D' w₁ * D'₀_inv) = (D w₁ * D₀_inv) * P := by
    have hD'inv : D'₀_inv * D' w₀ = 1 := _root_.mul_eq_one_comm.mp hD'₀_mul
    have h1 : P * (D' w₁ * D'₀_inv) * (D' w₀ * Qᵀ) = (D w₁ * D₀_inv) * P * (D' w₀ * Qᵀ) := by
      calc P * (D' w₁ * D'₀_inv) * (D' w₀ * Qᵀ)
          = P * D' w₁ * (D'₀_inv * D' w₀) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = D w₁ := by rw [hD'inv, Matrix.mul_one, hPDQ w₁]
        _ = (D w₁ * D₀_inv) * (P * D' w₀ * Qᵀ) := by rw [hPDQ w₀, Matrix.mul_assoc, hD₀_inv_mul,
              Matrix.mul_one]
        _ = (D w₁ * D₀_inv) * P * (D' w₀ * Qᵀ) := by simp only [Matrix.mul_assoc]
    have hD'₀_u : IsUnit (D' w₀) := _root_.isUnit_iff_exists_inv.mpr ⟨D'₀_inv, hD'₀_mul⟩
    have hQt_u : IsUnit Qᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        ((hD₀_unit.mul hQt_unit).mul (_root_.isUnit_iff_exists_inv.mpr ⟨D' w₀, hD'inv⟩))
    obtain ⟨U, hU⟩ := hD'₀_u.mul hQt_u
    rw [← hU] at h1
    simpa [Matrix.mul_assoc] using congrArg (· * (↑U⁻¹ : Matrix (n × l) (n × l) K)) h1
  let lam (r : n) : K := (∑ k : m₃, w₁ k * C k r) / d₀ r
  let lam' (s : n) : K := (∑ k : m₃, w₁ k * C' k s) / d'₀ s
  have hcomm_entry : ∀ r s t₁ t₂, P (r, t₁) (s, t₂) * lam' s = lam r * P (r, t₁) (s, t₂) := by
    intro r s t₁ t₂
    simpa [D, D', D₀_inv, D'₀_inv, lam, lam', div_eq_mul_inv, Matrix.diagonal_mul_diagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul] using
      congrArg (fun M : Matrix (n × l) (n × l) K ↦ M (r, t₁) (s, t₂)) hcomm_mat
  obtain ⟨σ, hP_zero, hPs_unit⟩ := block_monomial_perm_of_comm_diagonal hP_unit hlam_inj hcomm_entry
  exact block_monomial_btd_conclude hd₀ hd'₀ hA'P hB'Q hP_zero hPs_unit hPDQ (hPDQ w₀)

end FullColRank

/-! ### Generalized Kruskal uniqueness theorem and full-rank specializations -/

section KruskalBTD

private lemma finrank_iSup_finset_le {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (s : Finset ι) (W : ι → Submodule K V) :
    Module.finrank K ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank K ↥(W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, W i) = W a ⊔ ⨆ i ∈ s, W i :=
      le_antisymm (iSup₂_le fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j ∈ s) ↦ W j) i his))
        (sup_le (le_iSup₂ (f := fun j (_ : j ∈ insert a s) ↦ W j) a (Finset.mem_insert_self a s))
          (iSup₂_mono' fun i hi ↦ ⟨i, Finset.mem_insert_of_mem hi, le_rfl⟩))
    rw [hsup]
    have := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    omega

private lemma rank_sum_le {K m₁ m₂ ι : Type*} [Field K] [Finite m₁] [Fintype m₂]
    (s : Finset ι) (f : ι → Matrix m₁ m₂ K) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  have hle : LinearMap.range (∑ i ∈ s, f i).mulVecLin ≤
      ⨆ i ∈ s, LinearMap.range (f i).mulVecLin := by
    rintro _ ⟨x, rfl⟩; simp only [Matrix.mulVecLin_apply, Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨x, rfl⟩)
  exact (Submodule.finrank_mono hle).trans
    (finrank_iSup_finset_le s fun i ↦ LinearMap.range (f i).mulVecLin)

private lemma rank_smul_le {K m₁ m₂ : Type*} [Field K] [Fintype m₂]
    (c : K) (M : Matrix m₁ m₂ K) : (c • M).rank ≤ M.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc)]

private lemma range_blockConcat_eq_iSup {K m n l : Type*} [Field K] [Fintype l]
    (A : n → Matrix m l K) (T : Finset n) :
    LinearMap.range (blockConcat (fun r : T ↦ A r.1)).mulVecLin =
      ⨆ r ∈ T, LinearMap.range (A r).mulVecLin := by
  classical
  refine le_antisymm ?_ (iSup₂_le fun r hr _ ⟨v, hv⟩ ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    have hsum : blockConcat (fun r : T ↦ A r.1) *ᵥ x = ∑ r : T, A r.1 *ᵥ (fun t ↦ x (r, t)) := by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.mem_iSup_of_mem r.1 (Submodule.mem_iSup_of_mem r.2 ⟨fun t ↦ x (r, t), rfl⟩)
  · refine ⟨fun p : T × l ↦ if p.1.1 = r then v p.2 else 0, ?_⟩
    rw [← hv]; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blockConcat_apply]
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({⟨r, hr⟩} : Finset T))]
    · simp
    · intro r' _ hr'
      simp [show r'.1 ≠ r from fun h ↦ Finset.mem_singleton.not.mp hr' (Subtype.ext h)]

private lemma iSup_inf_iSup_eq_of_card_union_le_blockKruskalRank
    {K m n l : Type*} [Field K] [Fintype n] [Fintype l] [DecidableEq n]
    {A : n → Matrix m l K} {S₁ S₂ : Finset n}
    (hU : (S₁ ∪ S₂).card ≤ blockKruskalRank A) :
    (⨆ r ∈ S₁, LinearMap.range (A r).mulVecLin) ⊓
        (⨆ r ∈ S₂, LinearMap.range (A r).mulVecLin) =
      ⨆ r ∈ (S₁ ∩ S₂), LinearMap.range (A r).mulVecLin := by
  refine le_antisymm ?_ (le_inf
    (iSup₂_mono' fun r hr ↦ ⟨r, (Finset.mem_inter.mp hr).1, le_rfl⟩)
    (iSup₂_mono' fun r hr ↦ ⟨r, (Finset.mem_inter.mp hr).2, le_rfl⟩))
  intro x ⟨hx₁, hx₂⟩
  rw [← range_blockConcat_eq_iSup A S₁] at hx₁; rw [← range_blockConcat_eq_iSup A S₂] at hx₂
  obtain ⟨u, hu⟩ := hx₁; obtain ⟨v, hv⟩ := hx₂
  let U : Finset n := S₁ ∪ S₂
  let diff : U × l → K := fun p ↦
    (if h1 : p.1.1 ∈ S₁ then u (⟨p.1.1, h1⟩, p.2) else 0) -
    (if h2 : p.1.1 ∈ S₂ then v (⟨p.1.1, h2⟩, p.2) else 0)
  have hsum_eq : ∀ (S : Finset n) (w : S × l → K) (i : m),
      (blockConcat (fun r : S ↦ A r.1) *ᵥ w) i =
        ∑ r ∈ S, ∑ t : l, A r i t * (if h : r ∈ S then w (⟨r, h⟩, t) else 0) := fun S w i ↦ by
    simp only [Matrix.mulVec, dotProduct, blockConcat_apply]
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach, ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      simp only [r.2, ↓reduceDIte]
  have hzero : blockConcat (fun r : U ↦ A r.1) *ᵥ diff = 0 := by
    ext i
    have hxi1 : ∑ r ∈ U, ∑ t : l, A r i t * (if h1 : r ∈ S₁ then u (⟨r, h1⟩, t) else 0) = x i := by
      rw [← congrArg (fun z : m → K ↦ z i) hu, Matrix.mulVecLin_apply, hsum_eq S₁ u i]
      exact (Finset.sum_subset Finset.subset_union_left fun r _ hr ↦ by simp [hr]).symm
    have hxi2 : ∑ r ∈ U, ∑ t : l, A r i t * (if h2 : r ∈ S₂ then v (⟨r, h2⟩, t) else 0) = x i := by
      rw [← congrArg (fun z : m → K ↦ z i) hv, Matrix.mulVecLin_apply, hsum_eq S₂ v i]
      exact (Finset.sum_subset Finset.subset_union_right fun r _ hr ↦ by simp [hr]).symm
    simp only [Matrix.mulVec, dotProduct, blockConcat_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach]
    have hsp : ∑ r ∈ U.attach, ∑ t : l, A r.1 i t * diff (r, t) =
        (∑ r ∈ U, ∑ t : l, A r i t * (if h1 : r ∈ S₁ then u (⟨r, h1⟩, t) else 0)) -
        (∑ r ∈ U, ∑ t : l, A r i t * (if h2 : r ∈ S₂ then v (⟨r, h2⟩, t) else 0)) := by
      simp_rw [diff, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_attach U (fun r ↦ ∑ t : l, A r i t *
          (if h1 : r ∈ S₁ then u (⟨r, h1⟩, t) else 0)),
        Finset.sum_attach U (fun r ↦ ∑ t : l, A r i t *
          (if h2 : r ∈ S₂ then v (⟨r, h2⟩, t) else 0))]
    rw [hsp, hxi1, hxi2, sub_self]
  have hdiff0 : diff = 0 := mulVecLin_injective_of_linearIndependent_transpose
    (linearIndependent_of_card_le_blockKruskalRank hU) (hzero.trans (map_zero _).symm)
  rw [← range_blockConcat_eq_iSup A (S₁ ∩ S₂)]
  refine ⟨fun p : ↥(S₁ ∩ S₂) × l ↦ u (⟨p.1.1, (Finset.mem_inter.mp p.1.2).1⟩, p.2), ?_⟩
  ext i
  rw [Matrix.mulVecLin_apply, hsum_eq (S₁ ∩ S₂), ← congrArg (fun z : m → K ↦ z i) hu,
    Matrix.mulVecLin_apply, hsum_eq S₁]
  have hrew : ∑ r ∈ S₁ ∩ S₂, ∑ t : l, A r i t *
      (if h : r ∈ S₁ ∩ S₂ then u (⟨r, (Finset.mem_inter.mp h).1⟩, t) else 0) =
      ∑ r ∈ S₁ ∩ S₂, ∑ t : l, A r i t * (if h1 : r ∈ S₁ then u (⟨r, h1⟩, t) else 0) :=
    Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun t _ ↦ by
      simp only [hr, (Finset.mem_inter.mp hr).1, ↓reduceDIte]
  rw [hrew]
  refine Finset.sum_subset Finset.inter_subset_left fun r hr1 hrnot ↦
    Finset.sum_eq_zero fun t _ ↦ ?_
  have hr2 : r ∉ S₂ := fun h2 ↦ hrnot (Finset.mem_inter.mpr ⟨hr1, h2⟩)
  have hd0 := congrArg (fun f : U × l → K ↦ f (⟨r, Finset.mem_union_left S₂ hr1⟩, t)) hdiff0
  simp only [diff, hr1, ↓reduceDIte, hr2, sub_zero, Pi.zero_apply] at hd0
  simp [hr1, hd0]

private lemma exists_weight_support_subset_with_mem {K m₃ n : Type*} [Field K]
    [Fintype m₃] [Fintype n] {C : Matrix m₃ n K} {S : Finset n} {r₀ : n}
    (hr₀ : r₀ ∈ S) (hS : Fintype.card n - Module.kruskalRank K Cᵀ + 1 ≤ S.card) :
    ∃ w : m₃ → K, (∑ k : m₃, w k * C k r₀ ≠ 0) ∧
      ∀ r : n, r ∉ S → ∑ k : m₃, w k * C k r = 0 := by
  classical
  let Sc : Finset n := Finset.univ \ S
  have hSc_card : Sc.card + S.card = Fintype.card n := by
    simpa [Sc] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hr₀_not : r₀ ∉ Sc := by simp [Sc, hr₀]
  have hins_card : (insert r₀ Sc).card ≤ Module.kruskalRank K Cᵀ := by
    rw [Finset.card_insert_of_notMem hr₀_not]
    have hkC : Module.kruskalRank K Cᵀ ≤ Fintype.card n := Module.kruskalRank_le_card _
    omega
  have hnotmem : Cᵀ r₀ ∉ Submodule.span K (Cᵀ '' (Sc : Set n)) := fun hmem ↦ by
    have hli := Module.linearIndepOn_of_card_le_kruskalRank (u := Cᵀ) hins_card
    rw [Finset.coe_insert] at hli
    exact (linearIndepOn_insert (by simpa using hr₀_not)).mp hli |>.2 hmem
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero (Submodule.span K (Cᵀ '' (Sc : Set n)))).not.mpr hnotmem)
  let f : Module.Dual K (m₃ → K) := g.comp (Submodule.span K (Cᵀ '' (Sc : Set n))).mkQ
  let w : m₃ → K := fun k ↦ f (Pi.single k 1)
  have hfwC : ∀ r : n, ∑ k : m₃, w k * C k r = f (Cᵀ r) := fun r ↦ by
    conv_rhs => rw [show Cᵀ r = ∑ k : m₃, C k r • Pi.single k (1 : K) by
      ext k; simp [Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, by rw [hfwC r₀]; simp [f, hg], fun r hr ↦ ?_⟩
  rw [hfwC r]
  have hmem : Cᵀ r ∈ Submodule.span K (Cᵀ '' (Sc : Set n)) :=
    Submodule.subset_span ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩
  simp [f, (Submodule.Quotient.mk_eq_zero _).mpr hmem]

private lemma range_mulVecLin_le_of_btd_eq {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Fintype m₂] [Fintype m₃] [Fintype n] [Fintype l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    {V : n → Matrix m₁ m₂ K}
    (hkC2 : 2 ≤ Module.kruskalRank K Cᵀ)
    (hmA : Fintype.card n - Module.kruskalRank K Cᵀ + 2 ≤ blockKruskalRank A)
    (hmB : Fintype.card n - Module.kruskalRank K Cᵀ + 2 ≤ blockKruskalRank B)
    (hV_rank : ∀ r : n, (V r).rank ≤ Fintype.card l)
    (hEq : ∀ w : m₃ → K,
      ∑ r : n, (∑ k : m₃, w k * C k r) • (A r * (B r)ᵀ) =
        ∑ r : n, (∑ k : m₃, w k * C k r) • V r) :
    ∀ r₀ : n, LinearMap.range (V r₀).mulVecLin ≤ LinearMap.range (A r₀).mulVecLin := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁
  set R := Fintype.card n; set kC := Module.kruskalRank K Cᵀ
  have hkC_le : kC ≤ R := Module.kruskalRank_le_card _
  let m := R - kC + 1
  let W (r : n) : Submodule K (m₁ → K) := LinearMap.range (A r).mulVecLin
  intro r₀
  have hbase : ∀ S : Finset n, r₀ ∈ S → S.card = m →
      LinearMap.range (V r₀).mulVecLin ≤ ⨆ r ∈ S, W r := by
    intro S hr₀S hScard
    obtain ⟨w, hwr₀, hwzero⟩ := exists_weight_support_subset_with_mem (C := C) hr₀S (by omega)
    let c (r : n) : K := ∑ k : m₃, w k * C k r
    let T : Finset n := Finset.univ.filter fun r : n ↦ c r ≠ 0
    have hr₀T : r₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hwr₀⟩
    have hTS : T ⊆ S := fun r hr ↦ by
      by_contra hnot; exact (Finset.mem_filter.mp hr).2 (hwzero r hnot)
    have hTcard_le : T.card ≤ m := (Finset.card_le_card hTS).trans_eq hScard
    let M : Matrix m₁ m₂ K := ∑ r : n, c r • (A r * (B r)ᵀ)
    let A_T := blockConcat (fun r : T ↦ A r.1); let B_T := blockConcat (fun r : T ↦ B r.1)
    let D_T : Matrix (T × l) (T × l) K := Matrix.diagonal fun p ↦ c p.1.1
    have hM_fac : M = A_T * D_T * B_Tᵀ :=
      sum_smul_mul_transpose_eq_blockConcat A B c T fun r hr ↦ by simpa [T] using hr
    have hAT_inj : Function.Injective A_T.mulVecLin :=
      mulVecLin_injective_of_linearIndependent_transpose
        (linearIndependent_of_card_le_blockKruskalRank (by omega))
    have hBT_inj : Function.Injective B_T.mulVecLin :=
      mulVecLin_injective_of_linearIndependent_transpose
        (linearIndependent_of_card_le_blockKruskalRank (by omega))
    have hBTt_top : LinearMap.range B_Tᵀ.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [← Matrix.rank, Matrix.rank_transpose, Matrix.rank,
          LinearMap.finrank_range_of_inj hBT_inj])
    have hDT_top : LinearMap.range D_T.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (by
          rw [Matrix.det_diagonal]
          exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦
            (Finset.mem_filter.mp p.1.2).2))))
    have hrange_M : LinearMap.range M.mulVecLin = LinearMap.range A_T.mulVecLin := by
      rw [hM_fac, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, hBTt_top,
        Submodule.map_top, LinearMap.range_comp, hDT_top, Submodule.map_top]
    have hfinrank_M : Module.finrank K (LinearMap.range M.mulVecLin) =
        T.card * Fintype.card l := by
      rw [hrange_M, LinearMap.finrank_range_of_inj hAT_inj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_coe]
    have hM_V : M = ∑ r ∈ T, c r • V r := by
      rw [show M = ∑ r : n, c r • V r from hEq w]
      exact (Finset.sum_subset (Finset.subset_univ T) fun r _ hr ↦ by
        have hcr : c r = 0 := by simpa [T] using hr
        simp [hcr]).symm
    have hle_V : LinearMap.range M.mulVecLin ≤ ⨆ r ∈ T, LinearMap.range (V r).mulVecLin := by
      rintro _ ⟨x, rfl⟩; rw [hM_V, Matrix.mulVecLin_apply, Matrix.sum_mulVec]
      exact Submodule.sum_mem _ fun r hr ↦ by
        rw [Matrix.smul_mulVec]
        exact Submodule.smul_mem _ (c r)
          (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr ⟨x, rfl⟩))
    have hdim_V : Module.finrank K ↥(⨆ r ∈ T, LinearMap.range (V r).mulVecLin) ≤
        T.card * Fintype.card l :=
      (finrank_iSup_finset_le T fun r ↦ LinearMap.range (V r).mulVecLin).trans
        ((Finset.sum_le_sum fun r _ ↦ hV_rank r).trans_eq (by simp))
    have heq_V : LinearMap.range M.mulVecLin = ⨆ r ∈ T, LinearMap.range (V r).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle_V
        (le_antisymm (Submodule.finrank_mono hle_V) (hdim_V.trans_eq hfinrank_M.symm))
    calc LinearMap.range (V r₀).mulVecLin
        ≤ ⨆ r ∈ T, LinearMap.range (V r).mulVecLin :=
          le_iSup₂ (f := fun r (_ : r ∈ T) ↦ LinearMap.range (V r).mulVecLin) r₀ hr₀T
      _ = LinearMap.range A_T.mulVecLin := heq_V.symm.trans hrange_M
      _ = ⨆ r ∈ T, W r := range_blockConcat_eq_iSup A T
      _ ≤ ⨆ r ∈ S, W r := iSup₂_mono' fun r hr ↦ ⟨r, hTS hr, le_rfl⟩
  have hdown : ∀ k : ℕ, k < m → ∀ S : Finset n, r₀ ∈ S → S.card = m - k →
      LinearMap.range (V r₀).mulVecLin ≤ ⨆ r ∈ S, W r := by
    intro k; induction k with
    | zero => intro _ S hr₀S hScard; exact hbase S hr₀S (by simpa using hScard)
    | succ k ih =>
      intro hk S hr₀S hScard
      have hSc_card : 1 < (Finset.univ \ S).card := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simp only [Finset.card_univ] at hadd; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hSc_card
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2; have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      let S₁ : Finset n := insert x S; let S₂ : Finset n := insert y S
      have h1 := ih (by omega) S₁ (Finset.mem_insert_of_mem hr₀S)
        (by rw [Finset.card_insert_of_notMem hxS]; omega)
      have h2 := ih (by omega) S₂ (Finset.mem_insert_of_mem hr₀S)
        (by rw [Finset.card_insert_of_notMem hyS]; omega)
      have hinter : S₁ ∩ S₂ = S := by
        ext r; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert]
        exact ⟨by
            rintro ⟨rfl | hr, rfl | hr'⟩ <;> first | exact (hxy rfl).elim | exact hr | exact hr',
          fun hr ↦ ⟨Or.inr hr, Or.inr hr⟩⟩
      have hunion_card : (S₁ ∪ S₂).card ≤ blockKruskalRank A := by
        have hle : (S₁ ∪ S₂).card ≤ S.card + 2 := by
          rw [show S₁ ∪ S₂ = insert x (insert y S) by ext r; simp [S₁, S₂]; tauto]
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
        omega
      have hinf := iSup_inf_iSup_eq_of_card_union_le_blockKruskalRank hunion_card
      rw [hinter] at hinf; exact hinf ▸ le_inf h1 h2
  simpa [W] using hdown (m - 1) (by omega) {r₀} (Finset.mem_singleton_self r₀) (by simp; omega)

private lemma exists_left_factor_of_range_le {K m₁ m₂ l : Type*} [Field K]
    [Fintype m₁] [Fintype m₂] [Fintype l]
    {A : Matrix m₁ l K} {V : Matrix m₁ m₂ K}
    (hA : LinearIndependent K Aᵀ)
    (hVA : LinearMap.range V.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ Lmat : Matrix l m₁ K, A * Lmat * V = V := by
  classical
  obtain ⟨L, hL⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (mulVecLin_injective_of_linearIndependent_transpose hA))
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
  obtain ⟨y, hy⟩ := hVA ⟨x, rfl⟩
  have hLy : L (V.mulVecLin x) = y := by
    rw [← hy]; simpa [LinearMap.comp_apply] using LinearMap.congr_fun hL y
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
    LinearMap.comp_apply, LinearMap.comp_apply, ← Matrix.toLin'_apply' (LinearMap.toMatrix' L),
    Matrix.toLin'_toMatrix', hLy, hy]

private lemma factor_through_left_right_range {K m₁ m₂ l : Type*} [Field K]
    [Fintype m₁] [Fintype m₂] [Fintype l]
    {A : Matrix m₁ l K} {B : Matrix m₂ l K} {V : Matrix m₁ m₂ K}
    (hA : LinearIndependent K Aᵀ) (hB : LinearIndependent K Bᵀ)
    (hVA : LinearMap.range V.mulVecLin ≤ LinearMap.range A.mulVecLin)
    (hVB : LinearMap.range Vᵀ.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ M : Matrix l l K, V = A * M * Bᵀ := by
  obtain ⟨Lmat, hLAV⟩ := exists_left_factor_of_range_le hA hVA
  obtain ⟨Rmat, hRBVt⟩ := exists_left_factor_of_range_le hB hVB
  have hVRB : V * Rmatᵀ * Bᵀ = V := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hRBVt
  exact ⟨Lmat * V * Rmatᵀ, by
    calc V = (A * Lmat * V) * Rmatᵀ * Bᵀ := by rw [hLAV, hVRB]
      _ = A * (Lmat * V * Rmatᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]⟩

private lemma kruskal_btd_loading_perm {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A A' : n → Matrix m₁ l K} {B B' : n → Matrix m₂ l K} {C C' : Matrix m₃ n K}
    (hK : 2 * Fintype.card n + 2 ≤
      blockKruskalRank A + blockKruskalRank B + Module.kruskalRank K Cᵀ)
    (hEq : ∀ k, btdSlice A' B' C' k = btdSlice A B C k) :
    ∃ (σ : Equiv.Perm n) (d : n → K), (∀ s, d s ≠ 0) ∧ ∀ k s, C' k s = d s * C k (σ s) := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁; let _ : Fintype m₂ := Fintype.ofFinite m₂
  let _ : Fintype m₃ := Fintype.ofFinite m₃
  set R := Fintype.card n; set kA := blockKruskalRank A
  set kB := blockKruskalRank B; set kC := Module.kruskalRank K Cᵀ; set L := Fintype.card l
  have hkA_le : kA ≤ R := blockKruskalRank_le_card A
  have hkB_le : kB ≤ R := blockKruskalRank_le_card B
  have hkC_le : kC ≤ R := Module.kruskalRank_le_card Cᵀ
  have hL_pos : 0 < L := Fintype.card_pos
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let J : Finset n := Finset.univ.filter fun s : n ↦ C'ᵀ s ≠ 0
  have hJ_le : J.card ≤ R := (Finset.card_le_univ J).trans_eq Finset.card_univ
  let e : Fin R ≃ n := (Fintype.equivFin n).symm
  let e' : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let a : Fin R → (m₃ → K) := fun i ↦ Cᵀ (e i)
  let b : Fin J.card → (m₃ → K) := fun j ↦ C'ᵀ (e' j).1
  have ha_ne : ∀ i : Fin R, a i ≠ 0 := fun i ↦
    Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ kC) (e i)
  have hb_ne : ∀ j : Fin J.card, b j ≠ 0 := fun j ↦ (Finset.mem_filter.mp (e' j).2).2
  have hkC_le_d : kC ≤ Module.finrank K (Submodule.span K (Set.range a)) := by
    have hsp : Submodule.span K (Set.range a) = Submodule.span K (Set.range Cᵀ) := by
      congr 1; ext v
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by simpa [a] using hr⟩⟩
    rw [hsp]; exact Module.kruskalRank_le_finrank_span Cᵀ
  have hd_le_R : Module.finrank K (Submodule.span K (Set.range a)) ≤ R :=
    (finrank_span_le_card (R := K) (Set.range a)).trans (by
      rw [Set.toFinset_card]; simpa using Fintype.card_range_le a)
  have hsupp : ∀ f : Module.Dual K (m₃ → K),
      {j : Fin J.card | f (b j) ≠ 0}.ncard ≤
        R - Module.finrank K (Submodule.span K (Set.range a)) + 1 →
      {i : Fin R | f (a i) ≠ 0}.ncard ≤ {j : Fin J.card | f (b j) ≠ 0}.ncard := by
    intro f hf
    let w : m₃ → K := fun k ↦ f (Pi.single k 1)
    have hfw : ∀ v : m₃ → K, f v = ∑ k : m₃, w k * v k := fun v ↦ by
      conv_lhs => rw [show v = ∑ k : m₃, v k • Pi.single k (1 : K) by ext k; simp [Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let c (r : n) : K := ∑ k : m₃, w k * C k r; let c' (s : n) : K := ∑ k : m₃, w k * C' k s
    let S : Finset n := Finset.univ.filter fun r : n ↦ c r ≠ 0
    let S' : Finset n := Finset.univ.filter fun s : n ↦ c' s ≠ 0
    have ha_card : {i : Fin R | f (a i) ≠ 0}.ncard = S.card := by
      rw [show {i : Fin R | f (a i) ≠ 0} = ((Finset.univ.filter fun i : Fin R ↦ f (a i) ≠ 0) :
        Set (Fin R)) by ext i; simp, Set.ncard_coe_finset]
      refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
        simpa [c, a, hfw] using hi
      · intro r hr; refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hr ⊢
        simpa [c, a, hfw] using hr
    have hb_card : {j : Fin J.card | f (b j) ≠ 0}.ncard = S'.card := by
      rw [show {j : Fin J.card | f (b j) ≠ 0} =
        ((Finset.univ.filter fun j : Fin J.card ↦ f (b j) ≠ 0) : Set (Fin J.card)) by
        ext j; simp, Set.ncard_coe_finset]
      refine Finset.card_bij (fun j _ ↦ (e' j).1) ?_
        (fun _ _ _ _ h ↦ e'.injective (Subtype.ext h)) ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S'] at hj ⊢
        simpa [c', b, hfw] using hj
      · intro s hs
        have hcs : c' s ≠ 0 := (Finset.mem_filter.mp hs).2
        have hsJ : s ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun h0 ↦ hcs (by
          have hk0 : ∀ k, C' k s = 0 := fun k ↦ congrArg (fun v : m₃ → K ↦ v k) h0
          simp [c', hk0])⟩
        refine ⟨e'.symm ⟨s, hsJ⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa [c', b, hfw] using hcs
    rw [hb_card] at hf; rw [ha_card, hb_card]
    let M : Matrix m₁ m₂ K := ∑ k : m₃, w k • btdSlice A B C k
    let A_S := blockConcat (fun r : S ↦ A r.1); let B_S := blockConcat (fun r : S ↦ B r.1)
    let D_S : Matrix (S × l) (S × l) K := Matrix.diagonal fun p ↦ c p.1.1
    have hM_A : M = A_S * D_S * B_Sᵀ :=
      (sum_smul_btdSlice_eq_sum A B C w).trans
        (sum_smul_mul_transpose_eq_blockConcat A B c S fun r hr ↦ by simpa [S] using hr)
    have hM_le : M.rank ≤ S'.card * L := by
      have hM_A' : M = ∑ s ∈ S', c' s • (A' s * (B' s)ᵀ) := by
        calc M = ∑ k : m₃, w k • btdSlice A' B' C' k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hEq k]
          _ = ∑ s : n, c' s • (A' s * (B' s)ᵀ) := sum_smul_btdSlice_eq_sum A' B' C' w
          _ = ∑ s ∈ S', c' s • (A' s * (B' s)ᵀ) :=
              (Finset.sum_subset (Finset.subset_univ S') fun s _ hs ↦ by
                have hcs : c' s = 0 := by simpa [S'] using hs
                simp [hcs]).symm
      rw [hM_A']
      exact (rank_sum_le S' fun s ↦ c' s • (A' s * (B' s)ᵀ)).trans
        ((Finset.sum_le_sum fun s _ ↦ (rank_smul_le _ _).trans
          ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))).trans_eq
          (by simp [L]))
    have hDS_det : D_S.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ (Finset.mem_filter.mp p.1.2).2
    have hsylv := Matrix.rank_mul_ge (A_S * D_S) B_Sᵀ
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero D_S A_S hDS_det, Matrix.rank_transpose, ← hM_A,
      Fintype.card_prod, Fintype.card_coe] at hsylv
    have hmul_ineq : (min kA S.card + min kB S.card) * L ≤ (S'.card + S.card) * L := by
      calc (min kA S.card + min kB S.card) * L
          = min kA S.card * L + min kB S.card * L := add_mul _ _ _
        _ ≤ A_S.rank + B_S.rank := Nat.add_le_add (rank_blockConcat_ge_min_blockKruskalRank A S)
            (rank_blockConcat_ge_min_blockKruskalRank B S)
        _ ≤ M.rank + S.card * L := hsylv
        _ ≤ (S'.card + S.card) * L := by rw [add_mul]; exact Nat.add_le_add_right hM_le _
    have hkey : min kA S.card + min kB S.card ≤ S'.card + S.card :=
      Nat.le_of_mul_le_mul_right hmul_ineq hL_pos
    have hS_le_R : S.card ≤ R := (Finset.card_le_univ S).trans_eq Finset.card_univ
    omega
  obtain ⟨hJ_eq_R, σ₀, hσ₀⟩ :=
    Module.exists_equiv_mem_span_of_support_le hJ_le ha_ne hb_ne hsupp
  have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J hJ_eq_R
  let eJ : J ≃ n := ⟨Subtype.val, fun s ↦ ⟨s, hJ_univ ▸ Finset.mem_univ s⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let τ : Equiv.Perm n := e.symm.trans (σ₀.trans (e'.trans eJ))
  have hex_mu : ∀ r : n, ∃ μ : K, μ ≠ 0 ∧ Cᵀ r = μ • C'ᵀ (τ r) := fun r ↦ by
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (by simpa [a, b, τ, eJ] using hσ₀ (e.symm r))
    exact ⟨μ, fun h0 ↦ Module.one_le_kruskalRank_iff.mp (by omega : 1 ≤ kC) r
      (by rw [← hμ, h0, zero_smul]), hμ.symm⟩
  choose μ hμ_ne hμ_eq using hex_mu
  refine ⟨τ.symm, fun s ↦ (μ (τ.symm s))⁻¹, fun s ↦ inv_ne_zero (hμ_ne _), fun k s ↦ ?_⟩
  have hvec := congrArg (fun v : m₃ → K ↦ (μ (τ.symm s))⁻¹ • v) (hμ_eq (τ.symm s))
  rw [inv_smul_smul₀ (hμ_ne (τ.symm s)), Equiv.apply_symm_apply] at hvec
  simpa using (congrArg (fun v : m₃ → K ↦ v k) hvec).symm

private lemma kruskal_btd_block_eq {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Fintype m₃] [Fintype n] [Fintype l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    {V : n → Matrix m₁ m₂ K} {M_fac : n → Matrix l l K}
    (hkC1 : 1 ≤ Module.kruskalRank K Cᵀ)
    (hmA : Fintype.card n - Module.kruskalRank K Cᵀ + 1 ≤ blockKruskalRank A)
    (hmB : Fintype.card n - Module.kruskalRank K Cᵀ + 1 ≤ blockKruskalRank B)
    (hV_w : ∀ w : m₃ → K,
      ∑ r : n, (∑ k : m₃, w k * C k r) • (A r * (B r)ᵀ) =
        ∑ r : n, (∑ k : m₃, w k * C k r) • V r)
    (hM_fac : ∀ r : n, V r = A r * M_fac r * (B r)ᵀ) (r₀ : n) :
    V r₀ = A r₀ * (B r₀)ᵀ := by
  classical
  have hkC_le : Module.kruskalRank K Cᵀ ≤ Fintype.card n := Module.kruskalRank_le_card Cᵀ
  have hm_le : Fintype.card n - Module.kruskalRank K Cᵀ ≤ (Finset.univ.erase r₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]; omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hm_le
  let S : Finset n := insert r₀ S'
  have hScard : S.card = Fintype.card n - Module.kruskalRank K Cᵀ + 1 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hS'sub h)).1 rfl), hS'card]
  obtain ⟨w, hwr₀, hwzero⟩ := exists_weight_support_subset_with_mem (C := C)
    (Finset.mem_insert_self r₀ S') hScard.ge
  let c (r : n) : K := ∑ k : m₃, w k * C k r
  let T : Finset n := Finset.univ.filter fun r : n ↦ c r ≠ 0
  have hr₀T : r₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hwr₀⟩
  have hTcard : T.card ≤ Fintype.card n - Module.kruskalRank K Cᵀ + 1 :=
    (Finset.card_le_card fun r hr ↦ by
      by_contra hnot; exact (Finset.mem_filter.mp hr).2 (hwzero r hnot)).trans_eq hScard
  let A_T := blockConcat (fun r : T ↦ A r.1); let B_T := blockConcat (fun r : T ↦ B r.1)
  let X : Matrix (T × l) (T × l) K := Matrix.of fun p q ↦
    if p.1 = q.1 then c p.1.1 * ((1 : Matrix l l K) - M_fac p.1.1) p.2 q.2 else 0
  have hAXB : A_T * X * B_Tᵀ = 0 := by
    have hdiff : ∑ r ∈ T, c r • (A r * (1 - M_fac r) * (B r)ᵀ) = 0 := by
      have hsum_eq := hV_w w
      have hsub : ∀ U : n → Matrix m₁ m₂ K, ∑ r : n, c r • U r = ∑ r ∈ T, c r • U r := fun U ↦
        (Finset.sum_subset (Finset.subset_univ T) fun r _ hr ↦ by
          have : c r = 0 := by simpa [T] using hr
          simp [this]).symm
      rw [hsub, hsub, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hsum_eq
      rw [← hsum_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← smul_sub, hM_fac r, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [← hdiff]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A_T, B_T, X, blockConcat_apply,
      Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ ({r} : Finset T))]
    · simp only [Finset.sum_singleton, ↓reduceIte, Matrix.sub_apply]
      rw [← mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun t₁ _ ↦ by ring
    · intro r' _ hr'; simp [Finset.mem_singleton.not.mp hr']
  have hX0 : X = 0 := mul_mul_transpose_eq_zero_imp
    (linearIndependent_of_card_le_blockKruskalRank (hTcard.trans hmA))
    (linearIndependent_of_card_le_blockKruskalRank (hTcard.trans hmB)) hAXB
  have hM1 : M_fac r₀ = 1 := by
    ext t₁ t₂
    have h0 := congrArg (fun Z : Matrix (T × l) (T × l) K ↦ Z (⟨r₀, hr₀T⟩, t₁) (⟨r₀, hr₀T⟩, t₂)) hX0
    simp only [X, Matrix.of_apply, ↓reduceIte, Matrix.sub_apply, Matrix.zero_apply] at h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hwr₀)).symm
  rw [hM_fac r₀, hM1, Matrix.mul_one]

/-- **De Lathauwer's generalized Kruskal uniqueness theorem for rank-`(L, L, 1)` block term
decompositions.** Over any field `K`, if
`blockKruskalRank A + blockKruskalRank B + Module.kruskalRank K Cᵀ ≥ 2 * Fintype.card n + 2`
and `Nonempty l`, then `(A, B, C)` is essentially unique. -/
theorem isEssentiallyUniqueBTD_of_kruskal
    {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (hK : 2 * Fintype.card n + 2 ≤
      blockKruskalRank A + blockKruskalRank B + Module.kruskalRank K Cᵀ) :
    IsEssentiallyUniqueBTD A B C := by
  classical
  let _ : Fintype m₁ := Fintype.ofFinite m₁; let _ : Fintype m₂ := Fintype.ofFinite m₂
  let _ : Fintype m₃ := Fintype.ofFinite m₃
  have hkA_le : blockKruskalRank A ≤ Fintype.card n := blockKruskalRank_le_card A
  have hkB_le : blockKruskalRank B ≤ Fintype.card n := blockKruskalRank_le_card B
  have hkC_le : Module.kruskalRank K Cᵀ ≤ Fintype.card n := Module.kruskalRank_le_card Cᵀ
  intro A' B' C' hEq
  obtain ⟨σ, d, hd, hC_eq⟩ := kruskal_btd_loading_perm hK hEq
  let V (r : n) : Matrix m₁ m₂ K := d (σ.symm r) • (A' (σ.symm r) * (B' (σ.symm r))ᵀ)
  have hV_rank : ∀ r : n, (V r).rank ≤ Fintype.card l := fun r ↦
    (rank_smul_le _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  have hV_slice : ∀ k : m₃, ∑ r : n, C k r • (A r * (B r)ᵀ) = ∑ r : n, C k r • V r := fun k ↦ by
    rw [← btdSlice_def, ← hEq k, btdSlice_def]
    refine (Equiv.sum_comp σ.symm fun s ↦ C' k s • (A' s * (B' s)ᵀ)).symm.trans ?_
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [V, hC_eq k (σ.symm r), Equiv.apply_symm_apply, smul_smul, mul_comm]
  have hV_w : ∀ w : m₃ → K,
      ∑ r : n, (∑ k : m₃, w k * C k r) • (A r * (B r)ᵀ) =
        ∑ r : n, (∑ k : m₃, w k * C k r) • V r := fun w ↦ by
    have hl : ∀ U : n → Matrix m₁ m₂ K,
        ∑ r : n, (∑ k : m₃, w k * C k r) • U r = ∑ k : m₃, w k • ∑ r : n, C k r • U r := fun U ↦ by
      simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm
    rw [hl, hl]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hV_slice k]
  have hVA : ∀ r : n, LinearMap.range (V r).mulVecLin ≤ LinearMap.range (A r).mulVecLin :=
    range_mulVecLin_le_of_btd_eq (C := C) (by omega) (by omega) (by omega) hV_rank hV_w
  have hVB : ∀ r : n, LinearMap.range (V r)ᵀ.mulVecLin ≤ LinearMap.range (B r).mulVecLin := by
    refine range_mulVecLin_le_of_btd_eq (B := A) (C := C) (by omega) (by omega) (by omega)
      (fun r ↦ by rw [Matrix.rank_transpose]; exact hV_rank r) fun w ↦ ?_
    simpa [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul] using
      congrArg Matrix.transpose (hV_w w)
  choose M_fac hM_fac using fun r ↦ factor_through_left_right_range
    (linearIndependent_col_of_one_le_blockKruskalRank (by omega) r)
    (linearIndependent_col_of_one_le_blockKruskalRank (by omega) r) (hVA r) (hVB r)
  refine ⟨σ, d, hd, hC_eq, fun s ↦ ?_⟩
  have hEqs := kruskal_btd_block_eq (C := C) (by omega) (by omega) (by omega) hV_w hM_fac (σ s)
  simp only [V, Equiv.symm_apply_apply] at hEqs
  have hsmul := congrArg ((d s)⁻¹ • ·) hEqs
  rwa [inv_smul_smul₀ (hd s)] at hsmul

/-- **Full-rank loading matrix uniqueness for rank-`(L, L, 1)` BTD.** Over any field `K`, if `C`
has full column rank (`Module.kruskalRank K Cᵀ = Fintype.card n`) and
`blockKruskalRank A + blockKruskalRank B ≥ Fintype.card n + 2`, then `(A, B, C)` is essentially
unique. -/
theorem isEssentiallyUniqueBTD_of_full_C
    {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (hC : Module.kruskalRank K Cᵀ = Fintype.card n)
    (hAB : Fintype.card n + 2 ≤ blockKruskalRank A + blockKruskalRank B) :
    IsEssentiallyUniqueBTD A B C :=
  isEssentiallyUniqueBTD_of_kruskal (by omega)

/-- **Full-rank first block mode uniqueness for rank-`(L, L, 1)` BTD.** Over any field `K`, if `A`
has full block column rank (`blockKruskalRank A = Fintype.card n`) and
`blockKruskalRank B + Module.kruskalRank K Cᵀ ≥ Fintype.card n + 2`, then `(A, B, C)` is
essentially unique. -/
theorem isEssentiallyUniqueBTD_of_full_A
    {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (hA : blockKruskalRank A = Fintype.card n)
    (hBC : Fintype.card n + 2 ≤ blockKruskalRank B + Module.kruskalRank K Cᵀ) :
    IsEssentiallyUniqueBTD A B C :=
  isEssentiallyUniqueBTD_of_kruskal (by omega)

/-- **Full-rank second block mode uniqueness for rank-`(L, L, 1)` BTD.** Over any field `K`, if `B`
has full block column rank (`blockKruskalRank B = Fintype.card n`) and
`blockKruskalRank A + Module.kruskalRank K Cᵀ ≥ Fintype.card n + 2`, then `(A, B, C)` is
essentially unique. -/
theorem isEssentiallyUniqueBTD_of_full_B
    {K m₁ m₂ m₃ n l : Type*} [Field K]
    [Finite m₁] [Finite m₂] [Finite m₃] [Fintype n] [Fintype l] [Nonempty l]
    {A : n → Matrix m₁ l K} {B : n → Matrix m₂ l K} {C : Matrix m₃ n K}
    (hB : blockKruskalRank B = Fintype.card n)
    (hAC : Fintype.card n + 2 ≤ blockKruskalRank A + Module.kruskalRank K Cᵀ) :
    IsEssentiallyUniqueBTD A B C :=
  isEssentiallyUniqueBTD_of_kruskal (by omega)

end KruskalBTD

/-! ### Concrete `L = 2, R = 2` positive and sharpness witnesses over `ℚ` -/

section Witnesses

private def stdBlockFactorRat (r : Fin 2) : Matrix (Fin 4) (Fin 2) ℚ :=
  Matrix.of fun i t ↦ if i.1 = 2 * r.1 + t.1 then 1 else 0

private lemma blockKruskalRank_stdBlockFactorRat :
    blockKruskalRank stdBlockFactorRat = 2 := by
  change blockKruskalRank stdBlockFactorRat = Fintype.card (Fin 2)
  rw [blockKruskalRank_eq_card_iff, Fintype.linearIndependent_iff]
  intro f hf ⟨r, t⟩
  have h := congrArg (fun v : Fin 4 → ℚ ↦ v ⟨2 * r.1 + t.1, by omega⟩) hf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdBlockFactorRat,
    Matrix.of_apply] at h
  rw [Finset.sum_eq_single (r, t)] at h
  · simpa using h
  · intro ⟨r', t'⟩ _ hne
    have hneq : 2 * r.1 + t.1 ≠ 2 * r'.1 + t'.1 := fun heq ↦ by
      have hr : r = r' := Fin.ext (by omega)
      have ht : t = t' := Fin.ext (by omega)
      exact hne (by rw [hr, ht])
    simp [hneq]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma kruskalRank_one_fin_two_rat :
    Module.kruskalRank ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = 2 := by
  change Module.kruskalRank ℚ (fun r k : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℚ) k r) =
    Fintype.card (Fin 2)
  rw [Module.kruskalRank_eq_card_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro f hf r
  have h := congrArg (fun v : Fin 2 → ℚ ↦ v r) hf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.one_apply] at h
  simpa using h

/-- Concrete positive witness: over `ℚ`, the standard `4 × 4 × 2` rank-`(2, 2, 1)` block term
decomposition with full block Kruskal rank `2` in both block modes and identity loading matrix
`1 : Matrix (Fin 2) (Fin 2) ℚ` is essentially unique. -/
theorem exists_isEssentiallyUniqueBTD_fin_two_rat :
    ∃ (A B : Fin 2 → Matrix (Fin 4) (Fin 2) ℚ) (C : Matrix (Fin 2) (Fin 2) ℚ),
      blockKruskalRank A = 2 ∧ blockKruskalRank B = 2 ∧
      Module.kruskalRank ℚ Cᵀ = 2 ∧ IsEssentiallyUniqueBTD A B C :=
  ⟨stdBlockFactorRat, stdBlockFactorRat, (1 : Matrix (Fin 2) (Fin 2) ℚ),
    blockKruskalRank_stdBlockFactorRat, blockKruskalRank_stdBlockFactorRat,
    kruskalRank_one_fin_two_rat,
    isEssentiallyUniqueBTD_of_kruskal (by
      rw [blockKruskalRank_stdBlockFactorRat, kruskalRank_one_fin_two_rat]; simp)⟩

/-- Sharpness witness: over `ℚ`, keeping `blockKruskalRank A = blockKruskalRank B = 2` while
taking a rank-`1` loading matrix `C` with proportional columns yields
`blockKruskalRank A + blockKruskalRank B + Module.kruskalRank ℚ Cᵀ = 5 = 2 * R + 1` and fails
essential uniqueness (`¬ IsEssentiallyUniqueBTD A B C`). -/
theorem exists_not_isEssentiallyUniqueBTD_fin_two_rat :
    ∃ (A B : Fin 2 → Matrix (Fin 4) (Fin 2) ℚ) (C : Matrix (Fin 2) (Fin 2) ℚ),
      blockKruskalRank A = 2 ∧ blockKruskalRank B = 2 ∧
      ¬ IsEssentiallyUniqueBTD A B C := by
  let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun k _ ↦ if k = 0 then 1 else 0
  refine ⟨stdBlockFactorRat, stdBlockFactorRat, C,
    blockKruskalRank_stdBlockFactorRat, blockKruskalRank_stdBlockFactorRat, fun huniq ↦ ?_⟩
  let A' : Fin 2 → Matrix (Fin 4) (Fin 2) ℚ := fun r ↦
    Matrix.of fun i t ↦ if i.1 = r.1 + 2 * t.1 then 1 else 0
  have hslice : ∀ k : Fin 2,
      btdSlice A' A' C k = btdSlice stdBlockFactorRat stdBlockFactorRat C k := fun k ↦ by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [btdSlice_apply, A', stdBlockFactorRat, C, Fin.sum_univ_two]
  obtain ⟨σ, d, _, _, hAB⟩ := huniq A' A' C hslice
  have h0 := hAB 0
  match hσ0 : σ 0 with
  | ⟨0, _⟩ =>
    rw [hσ0] at h0
    have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 2 2) h0
    simp [A', stdBlockFactorRat, Matrix.mul_apply, Fin.sum_univ_two] at h22
  | ⟨1, _⟩ =>
    rw [hσ0] at h0
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 0 0) h0
    simp [A', stdBlockFactorRat, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses

end Matrix
