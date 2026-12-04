module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Projectivization.Spread
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Symmetric Rank-Metric Codes, Block Products, and Odd-Dimension Propagation

This module defines symmetric and additive symmetric rank-metric codes over fields $F$, their
extremal cardinalities over finite fields, the symmetric block-product construction, explicit
$2 \times 2$ additive symmetric $2$-codes over every finite field, and odd-dimension propagation
from $3 \times 3$ seeds.

## Main declarations

* `RankMetric.IsSymmCode`, `RankMetric.isSymmCode_def`, `RankMetric.isSymmCode_iff`,
  `RankMetric.IsAdditiveSymmCode`, `RankMetric.isAdditiveSymmCode_def`,
  `RankMetric.isAdditiveSymmCode_iff`, `RankMetric.isAdditiveSymmCode_iff_forall_ne_zero`,
  `RankMetric.maxSymmCodeCard`, `RankMetric.maxAdditiveSymmCodeCard`: symmetric and additive
  symmetric rank-metric codes and their extremal cardinalities over finite fields.
* `RankMetric.symmCodeBlockProduct`, `RankMetric.addSubgroupSymmBlockProduct`,
  `RankMetric.isSymmCode_symmCodeBlockProduct`, `RankMetric.ncard_symmCodeBlockProduct`,
  `RankMetric.le_maxSymmCodeCard_add`, `RankMetric.isAdditiveSymmCode_addSubgroupSymmBlockProduct`,
  `RankMetric.ncard_addSubgroupSymmBlockProduct`, `RankMetric.le_maxAdditiveSymmCodeCard_add`:
  symmetric block-product construction and supermultiplicativity bounds.
* `RankMetric.symmTwoBlockSubgroup`, `RankMetric.exists_irreducible_quadratic_over_finite`,
  `RankMetric.exists_isAdditiveSymmCode_two_two`, `RankMetric.exists_isSymmCode_add_two`,
  `RankMetric.le_maxSymmCodeCard_add_two`, `RankMetric.le_maxSymmCodeCard_odd_of_seed`:
  explicit $2 \times 2$ additive symmetric $2$-code and odd-dimension propagation.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

section Definitions

/-- A set $C \subseteq M_n(F)$ is a *symmetric rank-metric $d$-code* if every matrix in $C$ is
symmetric and every pair of distinct matrices $A, B \in C$ satisfies $d \le \mathrm{rank}(A - B)$.
-/
def IsSymmCode (F : Type*) [Field F] (n d : ℕ) (C : Set (Matrix (Fin n) (Fin n) F)) : Prop :=
  (∀ A ∈ C, A.IsSymm) ∧ (∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank)

/-- Definitional unfolding of `RankMetric.IsSymmCode`. -/
lemma isSymmCode_def {F : Type*} [Field F] {n d : ℕ} {C : Set (Matrix (Fin n) (Fin n) F)} :
    IsSymmCode F n d C ↔
      (∀ A ∈ C, A.IsSymm) ∧ (∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank) := Iff.rfl

/-- Unfolding characterization of `RankMetric.IsSymmCode`. -/
@[simp, grind =] lemma isSymmCode_iff {F : Type*} [Field F] {n d : ℕ}
    {C : Set (Matrix (Fin n) (Fin n) F)} :
    IsSymmCode F n d C ↔
      (∀ A ∈ C, A.IsSymm) ∧ (∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank) := Iff.rfl

/-- An additive subgroup $C \le M_n(F)$ is an *additive symmetric rank-metric $d$-code* if its
underlying set is a symmetric rank-metric $d$-code. -/
def IsAdditiveSymmCode (F : Type*) [Field F] (n d : ℕ)
    (C : AddSubgroup (Matrix (Fin n) (Fin n) F)) : Prop :=
  IsSymmCode F n d (C : Set (Matrix (Fin n) (Fin n) F))

/-- Definitional unfolding of `RankMetric.IsAdditiveSymmCode`. -/
lemma isAdditiveSymmCode_def {F : Type*} [Field F] {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) F)} :
    IsAdditiveSymmCode F n d C ↔ IsSymmCode F n d (C : Set (Matrix (Fin n) (Fin n) F)) := Iff.rfl

/-- Unfolding characterization of `RankMetric.IsAdditiveSymmCode`. -/
@[simp, grind =] lemma isAdditiveSymmCode_iff {F : Type*} [Field F] {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) F)} :
    IsAdditiveSymmCode F n d C ↔ IsSymmCode F n d (C : Set (Matrix (Fin n) (Fin n) F)) := Iff.rfl

/-- An additive subgroup $C \le M_n(F)$ is an additive symmetric $d$-code if and only if every
element of $C$ is symmetric and every nonzero element of $C$ has rank at least $d$. -/
theorem isAdditiveSymmCode_iff_forall_ne_zero {F : Type*} [Field F] {n d : ℕ}
    {C : AddSubgroup (Matrix (Fin n) (Fin n) F)} :
    IsAdditiveSymmCode F n d C ↔
      (∀ A ∈ C, A.IsSymm) ∧ (∀ A ∈ C, A ≠ 0 → d ≤ A.rank) := by
  refine ⟨fun ⟨hsymm, hdist⟩ ↦ ⟨hsymm, fun A hA hne ↦ ?_⟩,
    fun ⟨hsymm, hrank⟩ ↦ ⟨hsymm, fun A hA B hB hne ↦ ?_⟩⟩
  · simpa using hdist A hA 0 C.zero_mem hne
  · exact hrank (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hne)

/-- The supremum of cardinalities of symmetric rank-metric $d$-codes in $M_n(F)$ (attained as the
maximum cardinality when $F$ is finite). -/
noncomputable def maxSymmCodeCard (F : Type*) [Field F] (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Set (Matrix (Fin n) (Fin n) F), IsSymmCode F n d C ∧ C.ncard = k}

/-- Definitional unfolding of `RankMetric.maxSymmCodeCard`. -/
lemma maxSymmCodeCard_def (F : Type*) [Field F] (n d : ℕ) :
    maxSymmCodeCard F n d =
      sSup {k : ℕ | ∃ C : Set (Matrix (Fin n) (Fin n) F), IsSymmCode F n d C ∧ C.ncard = k} :=
  rfl

private lemma bddAbove_symmCodeCard_set (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    BddAbove {k : ℕ | ∃ C : Set (Matrix (Fin n) (Fin n) F), IsSymmCode F n d C ∧ C.ncard = k} :=
  ⟨Nat.card (Matrix (Fin n) (Fin n) F), fun _ ⟨C, _, h⟩ ↦
    h ▸ (Set.ncard_le_ncard (Set.subset_univ C)).trans_eq (Set.ncard_univ _)⟩

private lemma nonempty_symmCodeCard_set (F : Type*) [Field F] (n d : ℕ) :
    {k : ℕ | ∃ C : Set (Matrix (Fin n) (Fin n) F), IsSymmCode F n d C ∧ C.ncard = k}.Nonempty :=
  ⟨0, ∅, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩, Set.ncard_empty _⟩

/-- Every symmetric $d$-code has cardinality at most `maxSymmCodeCard F n d`. -/
theorem le_maxSymmCodeCard_of_isSymmCode {F : Type*} [Field F] [Finite F] {n d : ℕ}
    {C : Set (Matrix (Fin n) (Fin n) F)} (hC : IsSymmCode F n d C) :
    C.ncard ≤ maxSymmCodeCard F n d :=
  le_csSup (bddAbove_symmCodeCard_set F n d) ⟨C, hC, rfl⟩

/-- Over a finite field $F$, there exists a symmetric $d$-code attaining `maxSymmCodeCard F n d`.
-/
theorem exists_isSymmCode_ncard_eq_maxSymmCodeCard (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    ∃ C : Set (Matrix (Fin n) (Fin n) F),
      IsSymmCode F n d C ∧ C.ncard = maxSymmCodeCard F n d :=
  Nat.sSup_mem (nonempty_symmCodeCard_set F n d) (bddAbove_symmCodeCard_set F n d)

/-- `maxSymmCodeCard F n d ≤ M` if and only if every symmetric $d$-code has cardinality at most
$M$. -/
theorem maxSymmCodeCard_le_iff {F : Type*} [Field F] [Finite F] {n d M : ℕ} :
    maxSymmCodeCard F n d ≤ M ↔
      ∀ C : Set (Matrix (Fin n) (Fin n) F), IsSymmCode F n d C → C.ncard ≤ M :=
  ⟨fun h _ hC ↦ (le_maxSymmCodeCard_of_isSymmCode hC).trans h, fun h ↦ by
    obtain ⟨C, hC, hcard⟩ := exists_isSymmCode_ncard_eq_maxSymmCodeCard F n d
    exact hcard ▸ h C hC⟩

/-- The supremum of cardinalities of additive symmetric rank-metric $d$-codes in $M_n(F)$ (attained
as the maximum cardinality when $F$ is finite). -/
noncomputable def maxAdditiveSymmCodeCard (F : Type*) [Field F] (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
    IsAdditiveSymmCode F n d C ∧ (C : Set (Matrix (Fin n) (Fin n) F)).ncard = k}

/-- Definitional unfolding of `RankMetric.maxAdditiveSymmCodeCard`. -/
lemma maxAdditiveSymmCodeCard_def (F : Type*) [Field F] (n d : ℕ) :
    maxAdditiveSymmCodeCard F n d =
      sSup {k : ℕ | ∃ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
        IsAdditiveSymmCode F n d C ∧ (C : Set (Matrix (Fin n) (Fin n) F)).ncard = k} := rfl

private lemma bddAbove_additiveSymmCodeCard_set (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    BddAbove {k : ℕ | ∃ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
      IsAdditiveSymmCode F n d C ∧ (C : Set (Matrix (Fin n) (Fin n) F)).ncard = k} :=
  ⟨Nat.card (Matrix (Fin n) (Fin n) F), fun _ ⟨_, _, h⟩ ↦
    h ▸ (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ _)⟩

/-- The trivial additive subgroup `⊥` is an additive symmetric rank-metric $d$-code. -/
lemma isAdditiveSymmCode_bot (F : Type*) [Field F] (n d : ℕ) :
    IsAdditiveSymmCode F n d (⊥ : AddSubgroup (Matrix (Fin n) (Fin n) F)) :=
  isAdditiveSymmCode_iff_forall_ne_zero.mpr
    ⟨fun _ hA ↦ (AddSubgroup.mem_bot.mp hA).symm ▸ Matrix.isSymm_zero,
     fun _ hA hne ↦ (hne (AddSubgroup.mem_bot.mp hA)).elim⟩

private lemma nonempty_additiveSymmCodeCard_set (F : Type*) [Field F] (n d : ℕ) :
    {k : ℕ | ∃ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
      IsAdditiveSymmCode F n d C ∧ (C : Set (Matrix (Fin n) (Fin n) F)).ncard = k}.Nonempty :=
  ⟨1, ⊥, isAdditiveSymmCode_bot F n d, by simp⟩

/-- Every additive symmetric $d$-code has cardinality at most `maxAdditiveSymmCodeCard F n d`. -/
theorem le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode {F : Type*} [Field F] [Finite F]
    {n d : ℕ} {C : AddSubgroup (Matrix (Fin n) (Fin n) F)} (hC : IsAdditiveSymmCode F n d C) :
    (C : Set (Matrix (Fin n) (Fin n) F)).ncard ≤ maxAdditiveSymmCodeCard F n d :=
  le_csSup (bddAbove_additiveSymmCodeCard_set F n d) ⟨C, hC, rfl⟩

/-- Over a finite field $F$, there exists an additive symmetric $d$-code attaining
`maxAdditiveSymmCodeCard F n d`. -/
theorem exists_isAdditiveSymmCode_ncard_eq_maxAdditiveSymmCodeCard (F : Type*) [Field F] [Finite F]
    (n d : ℕ) :
    ∃ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
      IsAdditiveSymmCode F n d C ∧
        (C : Set (Matrix (Fin n) (Fin n) F)).ncard = maxAdditiveSymmCodeCard F n d :=
  Nat.sSup_mem (nonempty_additiveSymmCodeCard_set F n d) (bddAbove_additiveSymmCodeCard_set F n d)

/-- `maxAdditiveSymmCodeCard F n d ≤ M` if and only if every additive symmetric $d$-code has
cardinality at most $M$. -/
theorem maxAdditiveSymmCodeCard_le_iff {F : Type*} [Field F] [Finite F] {n d M : ℕ} :
    maxAdditiveSymmCodeCard F n d ≤ M ↔
      ∀ C : AddSubgroup (Matrix (Fin n) (Fin n) F),
        IsAdditiveSymmCode F n d C → (C : Set (Matrix (Fin n) (Fin n) F)).ncard ≤ M :=
  ⟨fun h _ hC ↦ (le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode hC).trans h, fun h ↦ by
    obtain ⟨C, hC, hcard⟩ := exists_isAdditiveSymmCode_ncard_eq_maxAdditiveSymmCodeCard F n d
    exact hcard ▸ h C hC⟩

/-- The additive symmetric maximum is bounded above by the general symmetric maximum. -/
theorem maxAdditiveSymmCodeCard_le_maxSymmCodeCard (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    maxAdditiveSymmCodeCard F n d ≤ maxSymmCodeCard F n d :=
  maxAdditiveSymmCodeCard_le_iff.mpr fun _ hC ↦ le_maxSymmCodeCard_of_isSymmCode hC

/-- The symmetric block product of $C \subseteq M_{n_1}(F)$ and $D \subseteq M_{n_2}(F)$,
consisting of all matrices $\begin{pmatrix} A & X \\ X^\top & B \end{pmatrix}$ with $A \in C$,
$B \in D$, and $X \in M_{n_1 \times n_2}(F)$, reindexed on `Fin (n₁ + n₂)` via `finSumFinEquiv`. -/
def symmCodeBlockProduct {F : Type*} (n₁ n₂ : ℕ)
    (C : Set (Matrix (Fin n₁) (Fin n₁) F)) (D : Set (Matrix (Fin n₂) (Fin n₂) F)) :
    Set (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F) :=
  {M | ∃ A ∈ C, ∃ B ∈ D, ∃ X : Matrix (Fin n₁) (Fin n₂) F,
    M = (Matrix.fromBlocks A X Xᵀ B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm}

/-- Definitional unfolding of `RankMetric.symmCodeBlockProduct`. -/
lemma symmCodeBlockProduct_def {F : Type*} (n₁ n₂ : ℕ)
    (C : Set (Matrix (Fin n₁) (Fin n₁) F)) (D : Set (Matrix (Fin n₂) (Fin n₂) F)) :
    symmCodeBlockProduct n₁ n₂ C D =
      {M | ∃ A ∈ C, ∃ B ∈ D, ∃ X : Matrix (Fin n₁) (Fin n₂) F,
        M = (Matrix.fromBlocks A X Xᵀ B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm} :=
  rfl

/-- Membership characterization of `RankMetric.symmCodeBlockProduct`. -/
@[simp, grind =] lemma mem_symmCodeBlockProduct_iff {F : Type*} {n₁ n₂ : ℕ}
    {C : Set (Matrix (Fin n₁) (Fin n₁) F)} {D : Set (Matrix (Fin n₂) (Fin n₂) F)}
    {M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F} :
    M ∈ symmCodeBlockProduct n₁ n₂ C D ↔
      ∃ A ∈ C, ∃ B ∈ D, ∃ X : Matrix (Fin n₁) (Fin n₂) F,
        M = (Matrix.fromBlocks A X Xᵀ B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  Iff.rfl

/-- The additive-subgroup version of `symmCodeBlockProduct` for additive subgroups
$C \le M_{n_1}(F)$ and $D \le M_{n_2}(F)$. -/
def addSubgroupSymmBlockProduct {F : Type*} [AddGroup F] (n₁ n₂ : ℕ)
    (C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F))
    (D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)) :
    AddSubgroup (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F) where
  carrier := symmCodeBlockProduct n₁ n₂ (C : Set _) (D : Set _)
  zero_mem' := ⟨0, C.zero_mem, 0, D.zero_mem, 0, by ext i j; simp [Matrix.fromBlocks_zero]⟩
  add_mem' := by
    rintro _ _ ⟨A₁, hA₁, B₁, hB₁, X₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, X₂, rfl⟩
    refine ⟨A₁ + A₂, C.add_mem hA₁ hA₂, B₁ + B₂, D.add_mem hB₁ hB₂, X₁ + X₂, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  neg_mem' := by
    rintro _ ⟨A, hA, B, hB, X, rfl⟩
    refine ⟨-A, C.neg_mem hA, -B, D.neg_mem hB, -X, ?_⟩
    ext i j
    simp only [Matrix.neg_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Definitional carrier of `RankMetric.addSubgroupSymmBlockProduct`. -/
lemma addSubgroupSymmBlockProduct_def {F : Type*} [AddGroup F] (n₁ n₂ : ℕ)
    (C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F))
    (D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)) :
    (addSubgroupSymmBlockProduct n₁ n₂ C D : Set (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F)) =
      symmCodeBlockProduct n₁ n₂ (C : Set _) (D : Set _) :=
  rfl

/-- Underlying set of `RankMetric.addSubgroupSymmBlockProduct`. -/
@[simp, grind =] lemma coe_addSubgroupSymmBlockProduct {F : Type*} [AddGroup F] (n₁ n₂ : ℕ)
    (C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F))
    (D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)) :
    (addSubgroupSymmBlockProduct n₁ n₂ C D : Set (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F)) =
      symmCodeBlockProduct n₁ n₂ (C : Set _) (D : Set _) :=
  rfl

/-- Membership characterization of `RankMetric.addSubgroupSymmBlockProduct`. -/
@[simp, grind =] lemma mem_addSubgroupSymmBlockProduct_iff {F : Type*} [AddGroup F] {n₁ n₂ : ℕ}
    {C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F)}
    {D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)}
    {M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F} :
    M ∈ addSubgroupSymmBlockProduct n₁ n₂ C D ↔
      ∃ A ∈ C, ∃ B ∈ D, ∃ X : Matrix (Fin n₁) (Fin n₂) F,
        M = (Matrix.fromBlocks A X Xᵀ B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  Iff.rfl

end Definitions

section BlockProduct

private lemma fromBlocks_symm_injective {F : Type*} {n₁ n₂ : ℕ} :
    Function.Injective (fun p : (Matrix (Fin n₁) (Fin n₁) F × Matrix (Fin n₂) (Fin n₂) F) ×
      Matrix (Fin n₁) (Fin n₂) F ↦
      (Matrix.fromBlocks p.1.1 p.2 p.2ᵀ p.1.2).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) := by
  rintro ⟨⟨A₁, B₁⟩, X₁⟩ ⟨⟨A₂, B₂⟩, X₂⟩ h
  have hblk : Matrix.fromBlocks A₁ X₁ X₁ᵀ B₁ = Matrix.fromBlocks A₂ X₂ X₂ᵀ B₂ := by
    ext i j
    have hij := congr_fun (congr_fun h (finSumFinEquiv i)) (finSumFinEquiv j)
    simpa [Matrix.submatrix_apply] using hij
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext i j; simpa using congr_fun (congr_fun hblk (Sum.inl i)) (Sum.inl j)
  · ext i j; simpa using congr_fun (congr_fun hblk (Sum.inr i)) (Sum.inr j)
  · ext i j; simpa using congr_fun (congr_fun hblk (Sum.inl i)) (Sum.inr j)

/-- **Block-product theorem for symmetric $2$-codes**: if $C \subseteq M_{n_1}(F)$ and
$D \subseteq M_{n_2}(F)$ are symmetric $2$-codes over a field $F$, then their symmetric block
product `symmCodeBlockProduct n₁ n₂ C D` is a symmetric $2$-code in $M_{n_1 + n_2}(F)$. -/
theorem isSymmCode_symmCodeBlockProduct {F : Type*} [Field F] {n₁ n₂ : ℕ}
    {C : Set (Matrix (Fin n₁) (Fin n₁) F)} {D : Set (Matrix (Fin n₂) (Fin n₂) F)}
    (hC : IsSymmCode F n₁ 2 C) (hD : IsSymmCode F n₂ 2 D) :
    IsSymmCode F (n₁ + n₂) 2 (symmCodeBlockProduct n₁ n₂ C D) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, B, hB, X, rfl⟩
    rw [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
      (hC.1 A hA).eq, (hD.1 B hB).eq, Matrix.transpose_transpose]
  · rintro _ ⟨A₁, hA₁, B₁, hB₁, X₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, X₂, rfl⟩ hne
    have hsub :
        (Matrix.fromBlocks A₁ X₁ X₁ᵀ B₁).submatrix finSumFinEquiv.symm finSumFinEquiv.symm -
          (Matrix.fromBlocks A₂ X₂ X₂ᵀ B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
          (Matrix.fromBlocks (A₁ - A₂) (X₁ - X₂) (X₁ - X₂)ᵀ (B₁ - B₂)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
    rw [hsub, Matrix.rank_submatrix]
    set A := A₁ - A₂; set B := B₁ - B₂; set X := X₁ - X₂
    set M := Matrix.fromBlocks A X Xᵀ B
    by_cases hA : A₁ ≠ A₂
    · have h2 : M.submatrix Sum.inl Sum.inl = A := by ext i j; simp [M]
      have hle : (M.submatrix Sum.inl Sum.inl).rank ≤ M.rank :=
        Matrix.rank_submatrix_le M Sum.inl Sum.inl
      rw [h2] at hle
      exact (hC.2 A₁ hA₁ A₂ hA₂ hA).trans hle
    · push Not at hA
      by_cases hB : B₁ ≠ B₂
      · have h2 : M.submatrix Sum.inr Sum.inr = B := by ext i j; simp [M]
        have hle : (M.submatrix Sum.inr Sum.inr).rank ≤ M.rank :=
          Matrix.rank_submatrix_le M Sum.inr Sum.inr
        rw [h2] at hle
        exact (hD.2 B₁ hB₁ B₂ hB₂ hB).trans hle
      · push Not at hB
        have hA0 : A = 0 := sub_eq_zero.mpr hA
        have hB0 : B = 0 := sub_eq_zero.mpr hB
        have hX0 : X ≠ 0 := fun hX ↦ hne (by rw [hA, hB, sub_eq_zero.mp hX])
        obtain ⟨i, j, hij⟩ : ∃ i : Fin n₁, ∃ j : Fin n₂, X i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hX0 (Matrix.ext fun i j ↦ hall i j)
        let idx : Fin 2 → Fin n₁ ⊕ Fin n₂ := fun k ↦ if k = 0 then Sum.inl i else Sum.inr j
        set N : Matrix (Fin 2) (Fin 2) F := M.submatrix idx idx
        have hdet : N.det ≠ 0 := by
          rw [Matrix.det_fin_two]; simp [N, M, idx, hA0, hB0, hij]
        have hrankN : N.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
        have hle : N.rank ≤ M.rank := Matrix.rank_submatrix_le M idx idx
        omega

/-- Exact cardinality of the symmetric block product (over any type $F$; when $F$ is infinite and
$n_1 n_2 > 0$, `Nat.card F = 0` gives `0` unless a factor is empty). -/
theorem ncard_symmCodeBlockProduct {F : Type*} (n₁ n₂ : ℕ)
    (C : Set (Matrix (Fin n₁) (Fin n₁) F)) (D : Set (Matrix (Fin n₂) (Fin n₂) F)) :
    (symmCodeBlockProduct n₁ n₂ C D).ncard = (Nat.card F) ^ (n₁ * n₂) * C.ncard * D.ncard := by
  let f : (Matrix (Fin n₁) (Fin n₁) F × Matrix (Fin n₂) (Fin n₂) F) × Matrix (Fin n₁) (Fin n₂) F →
      Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F :=
    fun p ↦ (Matrix.fromBlocks p.1.1 p.2 p.2ᵀ p.1.2).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have himg : symmCodeBlockProduct n₁ n₂ C D =
      f '' ((C ×ˢ D) ×ˢ (Set.univ : Set (Matrix (Fin n₁) (Fin n₂) F))) := by
    ext M
    simp only [mem_symmCodeBlockProduct_iff, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
      Prod.exists, f]
    exact ⟨fun ⟨A, hA, B, hB, X, h⟩ ↦ ⟨A, B, X, ⟨hA, hB⟩, h.symm⟩,
      fun ⟨A, B, X, ⟨hA, hB⟩, h⟩ ↦ ⟨A, hA, B, hB, X, h.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ fromBlocks_symm_injective,
    Set.ncard_prod, Set.ncard_prod, Set.ncard_univ]
  have hmat : Nat.card (Matrix (Fin n₁) (Fin n₂) F) = (Nat.card F) ^ (n₁ * n₂) := by
    rw [Matrix, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
  rw [hmat]; ring

/-- Supermultiplicativity of `maxSymmCodeCard` at minimum distance $2$. -/
theorem le_maxSymmCodeCard_add (F : Type*) [Field F] [Finite F] (n₁ n₂ : ℕ) :
    (Nat.card F) ^ (n₁ * n₂) * maxSymmCodeCard F n₁ 2 * maxSymmCodeCard F n₂ 2 ≤
      maxSymmCodeCard F (n₁ + n₂) 2 := by
  obtain ⟨C, hC, hCcard⟩ := exists_isSymmCode_ncard_eq_maxSymmCodeCard F n₁ 2
  obtain ⟨D, hD, hDcard⟩ := exists_isSymmCode_ncard_eq_maxSymmCodeCard F n₂ 2
  calc
    (Nat.card F) ^ (n₁ * n₂) * maxSymmCodeCard F n₁ 2 * maxSymmCodeCard F n₂ 2
      = (Nat.card F) ^ (n₁ * n₂) * C.ncard * D.ncard := by rw [hCcard, hDcard]
    _ = (symmCodeBlockProduct n₁ n₂ C D).ncard := (ncard_symmCodeBlockProduct n₁ n₂ C D).symm
    _ ≤ maxSymmCodeCard F (n₁ + n₂) 2 :=
      le_maxSymmCodeCard_of_isSymmCode (isSymmCode_symmCodeBlockProduct hC hD)

/-- Additive counterpart of `isSymmCode_symmCodeBlockProduct`. -/
theorem isAdditiveSymmCode_addSubgroupSymmBlockProduct {F : Type*} [Field F] {n₁ n₂ : ℕ}
    {C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F)}
    {D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)}
    (hC : IsAdditiveSymmCode F n₁ 2 C) (hD : IsAdditiveSymmCode F n₂ 2 D) :
    IsAdditiveSymmCode F (n₁ + n₂) 2 (addSubgroupSymmBlockProduct n₁ n₂ C D) :=
  isSymmCode_symmCodeBlockProduct hC hD

/-- Exact `Set.ncard` of `addSubgroupSymmBlockProduct` over an additive group $F$. -/
theorem ncard_addSubgroupSymmBlockProduct {F : Type*} [AddGroup F] (n₁ n₂ : ℕ)
    (C : AddSubgroup (Matrix (Fin n₁) (Fin n₁) F))
    (D : AddSubgroup (Matrix (Fin n₂) (Fin n₂) F)) :
    (addSubgroupSymmBlockProduct n₁ n₂ C D : Set (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F)).ncard =
      (Nat.card F) ^ (n₁ * n₂) *
        (C : Set (Matrix (Fin n₁) (Fin n₁) F)).ncard *
        (D : Set (Matrix (Fin n₂) (Fin n₂) F)).ncard :=
  ncard_symmCodeBlockProduct n₁ n₂ (C : Set (Matrix (Fin n₁) (Fin n₁) F))
    (D : Set (Matrix (Fin n₂) (Fin n₂) F))

/-- Supermultiplicativity of `maxAdditiveSymmCodeCard` at minimum distance $2$. -/
theorem le_maxAdditiveSymmCodeCard_add (F : Type*) [Field F] [Finite F] (n₁ n₂ : ℕ) :
    (Nat.card F) ^ (n₁ * n₂) * maxAdditiveSymmCodeCard F n₁ 2 * maxAdditiveSymmCodeCard F n₂ 2 ≤
      maxAdditiveSymmCodeCard F (n₁ + n₂) 2 := by
  obtain ⟨C, hC, hCcard⟩ := exists_isAdditiveSymmCode_ncard_eq_maxAdditiveSymmCodeCard F n₁ 2
  obtain ⟨D, hD, hDcard⟩ := exists_isAdditiveSymmCode_ncard_eq_maxAdditiveSymmCodeCard F n₂ 2
  calc
    (Nat.card F) ^ (n₁ * n₂) * maxAdditiveSymmCodeCard F n₁ 2 * maxAdditiveSymmCodeCard F n₂ 2
      = (Nat.card F) ^ (n₁ * n₂) *
          (C : Set (Matrix (Fin n₁) (Fin n₁) F)).ncard *
          (D : Set (Matrix (Fin n₂) (Fin n₂) F)).ncard := by rw [hCcard, hDcard]
    _ = (addSubgroupSymmBlockProduct n₁ n₂ C D :
          Set (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F)).ncard :=
          (ncard_addSubgroupSymmBlockProduct n₁ n₂ C D).symm
    _ ≤ maxAdditiveSymmCodeCard F (n₁ + n₂) 2 :=
      le_maxAdditiveSymmCodeCard_of_isAdditiveSymmCode
        (isAdditiveSymmCode_addSubgroupSymmBlockProduct hC hD)

end BlockProduct

section TwoByTwoAndPropagation

private lemma det_ne_zero_of_two_le_rank {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}
    (h2 : 2 ≤ M.rank) : M.det ≠ 0 := by
  have hfull : M.rank = Fintype.card (Fin 2) :=
    le_antisymm (by simpa using Matrix.rank_le_width M) h2
  have hsurj : Function.Surjective M.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull
  have hinj : Function.Injective M.mulVec := LinearMap.injective_iff_surjective.mpr hsurj
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- The additive subgroup $H_{\alpha, \beta} \le M_2(F)$ of symmetric $2 \times 2$ matrices
$\begin{pmatrix} x & y \\ y & \alpha x + \beta y \end{pmatrix}$ for $x, y \in F$. -/
def symmTwoBlockSubgroup {F : Type*} [Ring F] (α β : F) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | M 0 1 = M 1 0 ∧ M 1 1 = α * M 0 0 + β * M 0 1}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨hA01, hA11⟩ ⟨hB01, hB11⟩
    exact ⟨by simp [hA01, hB01], by simp only [Matrix.add_apply, hA11, hB11, mul_add]; abel⟩
  neg_mem' := by
    rintro A ⟨hA01, hA11⟩
    exact ⟨by simp [hA01], by simp only [Matrix.neg_apply, hA11, mul_neg]; abel⟩

/-- Definitional carrier of `RankMetric.symmTwoBlockSubgroup`. -/
lemma symmTwoBlockSubgroup_def {F : Type*} [Ring F] (α β : F) :
    (symmTwoBlockSubgroup α β : Set (Matrix (Fin 2) (Fin 2) F)) =
      {M | M 0 1 = M 1 0 ∧ M 1 1 = α * M 0 0 + β * M 0 1} :=
  rfl

/-- Membership characterization of `RankMetric.symmTwoBlockSubgroup`. -/
@[simp, grind =] lemma mem_symmTwoBlockSubgroup_iff {F : Type*} [Ring F] {α β : F}
    {M : Matrix (Fin 2) (Fin 2) F} :
    M ∈ symmTwoBlockSubgroup α β ↔ M 0 1 = M 1 0 ∧ M 1 1 = α * M 0 0 + β * M 0 1 :=
  Iff.rfl

/-- Over any ring $F$, `symmTwoBlockSubgroup α β` has `Set.ncard` equal to `(Nat.card F) ^ 2`. -/
theorem ncard_symmTwoBlockSubgroup {F : Type*} [Ring F] (α β : F) :
    (symmTwoBlockSubgroup α β : Set (Matrix (Fin 2) (Fin 2) F)).ncard = (Nat.card F) ^ 2 := by
  let f : F × F → Matrix (Fin 2) (Fin 2) F := fun p ↦
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => p.1 | 0, 1 => p.2 | 1, 0 => p.2 | _, _ => α * p.1 + β * p.2
  have hinj : Function.Injective f := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    exact Prod.ext (by simpa [f] using congr_fun (congr_fun h 0) 0)
      (by simpa [f] using congr_fun (congr_fun h 0) 1)
  have himg : (symmTwoBlockSubgroup α β : Set (Matrix (Fin 2) (Fin 2) F)) =
      f '' (Set.univ : Set (F × F)) := by
    ext M
    rw [symmTwoBlockSubgroup_def]
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.exists, f]
    refine ⟨fun ⟨h01, h11⟩ ↦ ⟨M 0 0, M 0 1, ?_⟩, fun ⟨x, y, h⟩ ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
    · subst h; simp
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod, sq]

/-- `symmTwoBlockSubgroup α β` is an additive symmetric $2$-code over a field $F$ if and only if
the quadratic polynomial $t^2 - \beta t - \alpha$ has no root in $F$. -/
theorem isAdditiveSymmCode_symmTwoBlockSubgroup_iff {F : Type*} [Field F] (α β : F) :
    IsAdditiveSymmCode F 2 2 (symmTwoBlockSubgroup α β) ↔
      ∀ t : F, t ^ 2 - β * t - α ≠ 0 := by
  rw [isAdditiveSymmCode_iff_forall_ne_zero]
  constructor
  · rintro ⟨-, hrank⟩ t ht
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 1 | 0, 1 => t | 1, 0 => t | _, _ => α + β * t
    have hM_mem : M ∈ symmTwoBlockSubgroup α β := by
      rw [mem_symmTwoBlockSubgroup_iff]; simp [M]
    have hM_ne : M ≠ 0 := fun h0 ↦ by simpa [M] using congr_fun (congr_fun h0 0) 0
    have hdet : M.det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Fin.val_zero, Fin.val_one, one_mul]
      linear_combination -ht
    exact det_ne_zero_of_two_le_rank (hrank M hM_mem hM_ne) hdet
  · intro hno
    refine ⟨fun M hM ↦ ?_, fun M hM hne ↦ ?_⟩
    · rw [mem_symmTwoBlockSubgroup_iff] at hM
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM.1]
    · rw [mem_symmTwoBlockSubgroup_iff] at hM
      have hdet : M.det ≠ 0 := by
        rw [Matrix.det_fin_two, hM.2, ← hM.1]
        by_cases hx : M 0 0 = 0
        · have hy : M 0 1 ≠ 0 := fun hy0 ↦ hne <| by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy0, ← hM.1, hM.2]
          simp [hx, hy]
        · intro h0
          apply hno (M 0 1 / M 0 0)
          have hmul : (M 0 0) ^ 2 * ((M 0 1 / M 0 0) ^ 2 - β * (M 0 1 / M 0 0) - α) = 0 := by
            field_simp [hx]; linear_combination -h0
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hx)
      exact (by simpa using Matrix.rank_of_det_ne_zero hdet : M.rank = 2).ge

/-- Over every finite field $F$, there exists a monic irreducible quadratic polynomial
$X^2 + a X + b \in F[X]$ (in particular, with no root in $F$). -/
theorem exists_irreducible_quadratic_over_finite (F : Type*) [Field F] [Finite F] :
    ∃ a b : F, Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) ∧
      ∀ t : F, t ^ 2 + a * t + b ≠ 0 := by
  classical
  obtain ⟨E, _, _, _, hfinE⟩ :=
    Projectivization.exists_finiteField_extension_finrank F (by decide : 1 ≤ 2)
  have hnot_surj : ¬ Function.Surjective (algebraMap F E) := fun hsurj ↦ by
    have htop : Submodule.span F {(1 : E)} = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨c, rfl⟩ := hsurj x
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hle : Module.finrank F E ≤ 1 := by
      rw [← finrank_top F E, ← htop]; exact (finrank_span_le_card _).trans (by simp)
    omega
  obtain ⟨θ, hθ⟩ : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra hall; push Not at hall; exact hnot_surj hall
  have hdep : ¬ LinearIndependent F (![(1 : E), θ, θ ^ 2] : Fin 3 → E) := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank; simp only [Fintype.card_fin, hfinE] at hle; omega
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hdep
  rw [Fin.sum_univ_three] at hc_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc_sum
  have hc2 : c 2 ≠ 0 := fun hc20 ↦ by
    rw [hc20, zero_smul, add_zero] at hc_sum
    by_cases hc10 : c 1 = 0
    · rw [hc10, zero_smul, add_zero] at hc_sum
      have hc00 : c 0 = 0 := (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp
        (by simpa [Algebra.algebraMap_eq_smul_one] using hc_sum)
      fin_cases i₀ <;> contradiction
    · apply hθ; refine ⟨-(c 0) / c 1, ?_⟩
      have h1 : algebraMap F E (c 0) + algebraMap F E (c 1) * θ = 0 := by
        simpa [Algebra.smul_def] using hc_sum
      have hc1E : algebraMap F E (c 1) ≠ 0 :=
        (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc10
      rw [map_div₀, map_neg, div_eq_iff hc1E]; linear_combination -h1
  set a : F := c 1 / c 2; set b : F := c 0 / c 2
  have hrootE : θ ^ 2 + algebraMap F E a * θ + algebraMap F E b = 0 := by
    have h1 : algebraMap F E (c 0) + algebraMap F E (c 1) * θ +
        algebraMap F E (c 2) * θ ^ 2 = 0 := by simpa [Algebra.smul_def] using hc_sum
    have hc2E : algebraMap F E (c 2) ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc2
    exact (mul_eq_zero.mp (by
      simp only [a, b, map_div₀]; field_simp [hc2E]; linear_combination h1)).resolve_left hc2E
  have hno : ∀ t : F, t ^ 2 + a * t + b ≠ 0 := fun t ht ↦ by
    have htE : (algebraMap F E t) ^ 2 + algebraMap F E a * algebraMap F E t +
        algebraMap F E b = 0 := by
      simpa only [map_add, map_mul, map_pow, map_zero] using congrArg (algebraMap F E) ht
    have hfac : (θ - algebraMap F E t) * (θ + algebraMap F E (t + a)) = 0 := by
      rw [map_add]; linear_combination hrootE - htE
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hθ ⟨t, (sub_eq_zero.mp h1).symm⟩
    · exact hθ ⟨-(t + a), by rw [map_neg]; linear_combination -h2⟩
  refine ⟨a, b, ?_, hno⟩
  set p : Polynomial F := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : p.natDegree = 2 := by
    rw [show p = Polynomial.X ^ 2 + (Polynomial.C a * Polynomial.X + Polynomial.C b) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by simp))
      exact h2.trans_lt (by simp)
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hp_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hp_ne)
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  by_cases hg0 : g.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree hg_ne).trans (by simp [hg0])))
  · by_cases hh0 : h.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_natDegree hh_ne).trans (by simp [hh0])))
    · have hg1 : g.natDegree = 1 := by omega
      have hlc : g.coeff 1 ≠ 0 := by
        rw [← hg1, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have hgr : g.eval (-g.coeff 0 / g.coeff 1) = 0 := by
        rw [Polynomial.eval_eq_sum_range, hg1, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one]; field_simp [hlc]; ring
      exact (hno (-g.coeff 0 / g.coeff 1) (by
        simpa [p] using show p.eval (-g.coeff 0 / g.coeff 1) = 0 by
          rw [hgh, Polynomial.eval_mul, hgr, zero_mul])).elim

/-- Over every finite field $F$, there exist $\alpha, \beta \in F$ such that
`symmTwoBlockSubgroup α β` is an additive symmetric $2$-code of cardinality $|F|^2$. -/
theorem exists_isAdditiveSymmCode_two_two (F : Type*) [Field F] [Finite F] :
    ∃ α β : F, IsAdditiveSymmCode F 2 2 (symmTwoBlockSubgroup α β) ∧
      (symmTwoBlockSubgroup α β : Set (Matrix (Fin 2) (Fin 2) F)).ncard = (Nat.card F) ^ 2 := by
  obtain ⟨a, b, -, hno⟩ := exists_irreducible_quadratic_over_finite F
  refine ⟨-b, -a, ?_, ncard_symmTwoBlockSubgroup (-b) (-a)⟩
  rw [isAdditiveSymmCode_symmTwoBlockSubgroup_iff]
  intro t; simpa [sub_neg_eq_add, neg_mul] using hno t

/-- Concrete two-dimensional step construction: any symmetric $2$-code $C \subseteq M_n(F)$ over a
finite field $F$ lifts to a symmetric $2$-code in $M_{n + 2}(F)$ of cardinality
$|F|^{2n + 2} \cdot |C|$. -/
theorem exists_isSymmCode_add_two {F : Type*} [Field F] [Finite F] {n : ℕ}
    {C : Set (Matrix (Fin n) (Fin n) F)} (hC : IsSymmCode F n 2 C) :
    ∃ C' : Set (Matrix (Fin (n + 2)) (Fin (n + 2)) F),
      IsSymmCode F (n + 2) 2 C' ∧ C'.ncard = (Nat.card F) ^ (2 * n + 2) * C.ncard := by
  obtain ⟨α, β, hH, hHcard⟩ := exists_isAdditiveSymmCode_two_two F
  have hH' : IsSymmCode F 2 2 (symmTwoBlockSubgroup α β : Set (Matrix (Fin 2) (Fin 2) F)) := hH
  refine ⟨symmCodeBlockProduct n 2 C (symmTwoBlockSubgroup α β : Set _),
    isSymmCode_symmCodeBlockProduct hC hH', ?_⟩
  rw [ncard_symmCodeBlockProduct, hHcard, pow_add, mul_comm n 2]; ring

/-- Two-dimensional recursion for `maxSymmCodeCard` at minimum distance $2$. -/
theorem le_maxSymmCodeCard_add_two (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (Nat.card F) ^ (2 * n + 2) * maxSymmCodeCard F n 2 ≤ maxSymmCodeCard F (n + 2) 2 := by
  obtain ⟨α, β, hH, hHcard⟩ := exists_isAdditiveSymmCode_two_two F
  have h2 : (Nat.card F) ^ 2 ≤ maxSymmCodeCard F 2 2 :=
    hHcard ▸ le_maxSymmCodeCard_of_isSymmCode hH
  calc
    (Nat.card F) ^ (2 * n + 2) * maxSymmCodeCard F n 2
      = (Nat.card F) ^ (n * 2) * maxSymmCodeCard F n 2 * (Nat.card F) ^ 2 := by
          rw [pow_add, mul_comm n 2]; ring
    _ ≤ (Nat.card F) ^ (n * 2) * maxSymmCodeCard F n 2 * maxSymmCodeCard F 2 2 := by gcongr
    _ ≤ maxSymmCodeCard F (n + 2) 2 := le_maxSymmCodeCard_add F n 2

/-- **Odd-dimension propagation**: any symmetric $2$-code $C \subseteq M_3(F)$ over a finite field
$F$ propagates to all odd dimensions $n \ge 3$, giving
$|F|^{(n^2 - 9)/2} |C| \le M^{\mathrm{sym}}(n, 2)$. -/
theorem le_maxSymmCodeCard_odd_of_seed {F : Type*} [Field F] [Finite F]
    {C : Set (Matrix (Fin 3) (Fin 3) F)} (hC : IsSymmCode F 3 2 C) {n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) :
    (Nat.card F) ^ ((n ^ 2 - 9) / 2) * C.ncard ≤ maxSymmCodeCard F n 2 := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hstep : ∀ j : ℕ,
      (Nat.card F) ^ (((2 * (j + 1) + 1) ^ 2 - 9) / 2) * C.ncard ≤
        maxSymmCodeCard F (2 * (j + 1) + 1) 2 := by
    intro j
    induction j with
    | zero => simpa using le_maxSymmCodeCard_of_isSymmCode hC
    | succ j ih =>
      set d := 2 * (j + 1) + 1
      have hd_eq : 2 * (j + 1 + 1) + 1 = d + 2 := by omega
      have hexp : ((d + 2) ^ 2 - 9) / 2 = (2 * d + 2) + (d ^ 2 - 9) / 2 := by
        have h9 : 9 ≤ d ^ 2 := by nlinarith
        have hnum : (d + 2) ^ 2 - 9 = 2 * (2 * d + 2) + (d ^ 2 - 9) := by
          have : (d + 2) ^ 2 = 2 * (2 * d + 2) + d ^ 2 := by ring
          omega
        rw [hnum, Nat.mul_add_div (by decide : 0 < 2)]
      rw [hd_eq, hexp, pow_add, mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (le_maxSymmCodeCard_add_two F d)
  exact hstep k

end TwoByTwoAndPropagation

end RankMetric
