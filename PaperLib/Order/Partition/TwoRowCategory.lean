/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.Pairing
public import Mathlib.LinearAlgebra.Matrix.Notation

import PaperLib.Order.Partition.Mobius
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Two-Row Set Partitions, Partition Categories, and Kronecker Partition Matrices

Combinatorial and linear-algebraic foundations of Banica–Speicher partition categories and
partition Gram matrices. All proofs use only standard Lean axioms.

1. **Kronecker block-constant indicators and partition Gram matrices**: for any finite index type
   `ι` and partition `P : _root_.Finpartition (univ : Finset ι)`, the indicator
   `PaperLib.Finpartition.kroneckerInd` detects tuples `s : ι → α` constant on the blocks of `P`
   (`P ≤ ker s`). Multiplying two indicators corresponds to the lattice join `P ⊔ Q`, and summing
   over `s : ι → α` yields the partition Gram matrix entry
   `PaperLib.Finpartition.gramEntry R q P Q = q ^ #(P ⊔ Q).parts` at `q = Fintype.card α`, together
   with its upper-lower refinement factorization indexed by exact kernel partitions `ker s = τ` of
   weight `N.descFactorial #τ.parts`.
2. **Two-row partitions and categorical operations**: on `PaperLib.Finpartition.TwoRow m n`
   (partitions of `univ : Finset (Fin m ⊕ Fin n)`), we construct the upside-down involution
   `PaperLib.Finpartition.TwoRow.flip`, horizontal concatenation
   `PaperLib.Finpartition.TwoRow.hconcat`, vertical composition
   `PaperLib.Finpartition.TwoRow.vcomp` via the three-row equivalence-relation join, and the
   erased middle-loop count `PaperLib.Finpartition.TwoRow.middleLoops`, along with fundamental
   generators (`idPartition`, `pairCap`, `pairCup`, `swapPartition`).
3. **Kronecker partition matrices and categorical functoriality**:
   `PaperLib.Finpartition.TwoRow.partitionMatrix` maps each two-row partition `π` to a matrix
   `(Fin n → Fin N) × (Fin m → Fin N) → R` satisfying identity preservation, transpose symmetry
   under `flip`, and the middle-loop vertical composition law
   `partitionMatrix R N σ * partitionMatrix R N π =
   (N : R) ^ middleLoops π σ • partitionMatrix R N (vcomp π σ)`.
4. **Categories of partitions and classical families**: factoring the crossing swap axiom separates
   general Banica–Speicher categories `PaperLib.Finpartition.TwoRow.IsPartitionCategory` from
   `PaperLib.Finpartition.TwoRow.IsClassicalPartitionCategory`, instantiated on all partitions `P`,
   even-block partitions `P_even`, and pair partitions `P_2` (with strict inclusion
   `evenPartitions 1 1 ≠ allPartitions 1 1`); noncrossing categories `NC` and `NC_2` are developed
   in `PaperLib.Order.Partition.TwoRowNoncrossing`.

## Main declarations

* `PaperLib.Finpartition.kroneckerInd`, `PaperLib.Finpartition.kroneckerInd_mul`,
  `PaperLib.Finpartition.card_subtype_le_ker`, `PaperLib.Finpartition.sum_kroneckerInd`,
  `PaperLib.Finpartition.gramEntry`, `PaperLib.Finpartition.sum_kroneckerInd_mul_eq_gramEntry_card`,
  `PaperLib.Finpartition.sum_kroneckerInd_mul_eq_gramEntry`,
  `PaperLib.Finpartition.card_filter_ker_eq`,
  `PaperLib.Finpartition.gramEntry_eq_sum_descFactorial`:
  Kronecker block indicators, partition Gram matrix formula, exact-kernel descending-factorial
  count, and Lindström triangular factorization.
* `PaperLib.Finpartition.TwoRow`, `PaperLib.Finpartition.TwoRow.flip`,
  `PaperLib.Finpartition.TwoRow.hconcat`, `PaperLib.Finpartition.TwoRow.vcomp`,
  `PaperLib.Finpartition.TwoRow.middleLoops`, `PaperLib.Finpartition.TwoRow.idPartition`,
  `PaperLib.Finpartition.TwoRow.pairCap`, `PaperLib.Finpartition.TwoRow.pairCup`,
  `PaperLib.Finpartition.TwoRow.swapPartition`: two-row partitions and categorical operations.
* `PaperLib.Finpartition.TwoRow.kroneckerDelta`, `PaperLib.Finpartition.TwoRow.partitionMatrix`,
  `PaperLib.Finpartition.TwoRow.partitionMatrix_idPartition`,
  `PaperLib.Finpartition.TwoRow.transpose_partitionMatrix`,
  `PaperLib.Finpartition.TwoRow.partitionMatrix_vcomp`: Kronecker partition matrices and categorical
  functoriality.
* `PaperLib.Finpartition.TwoRow.IsPartitionCategory`,
  `PaperLib.Finpartition.TwoRow.IsClassicalPartitionCategory`,
  `PaperLib.Finpartition.TwoRow.allPartitions`, `PaperLib.Finpartition.TwoRow.evenPartitions`,
  `PaperLib.Finpartition.TwoRow.pairPartitions`: general and classical partition categories and
  strict separation witness.

## References

* T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*, Adv. Math. **222** (2009),
  1461–1501, doi:10.1016/j.aim.2009.06.009.
* R. Brauer, *On algebras which are connected with the semisimple continuous groups*, Ann. of Math.
  **38** (1937), 857–872, doi:10.2307/1968843.
* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, LMS Lecture Note
  Series 335, Cambridge University Press, 2006, doi:10.1017/cbo9780511735127.
-/

open Finset Finpartition

namespace PaperLib.Finpartition

public section

section GramMatrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- Block-constant Kronecker indicator of a partition `P` evaluated on an index tuple `s : ι → α`,
equal to `1` when `s` is constant on every block of `P` (`P ≤ ker s`) and `0` otherwise. -/
def kroneckerInd (R : Type*) [Zero R] [One R] (P : _root_.Finpartition (univ : Finset ι))
    (s : ι → α) : R :=
  if P ≤ ker s then 1 else 0

/-- Definitional expansion of `PaperLib.Finpartition.kroneckerInd`. -/
theorem kroneckerInd_def (R : Type*) [Zero R] [One R]
    (P : _root_.Finpartition (univ : Finset ι)) (s : ι → α) :
    kroneckerInd R P s = if P ≤ ker s then 1 else 0 := by
  rfl

/-- Evaluation of `PaperLib.Finpartition.kroneckerInd` when `P ≤ ker s`. -/
@[simp, grind =]
theorem kroneckerInd_of_le (R : Type*) [Zero R] [One R]
    {P : _root_.Finpartition (univ : Finset ι)} {s : ι → α} (h : P ≤ ker s) :
    kroneckerInd R P s = 1 := by
  simp [kroneckerInd_def, h]

/-- Evaluation of `PaperLib.Finpartition.kroneckerInd` when `¬ P ≤ ker s`. -/
@[simp, grind =]
theorem kroneckerInd_of_not_le (R : Type*) [Zero R] [One R]
    {P : _root_.Finpartition (univ : Finset ι)} {s : ι → α} (h : ¬ P ≤ ker s) :
    kroneckerInd R P s = 0 := by
  simp [kroneckerInd_def, h]

/-- The discrete singleton partition `⊥` evaluates to `1` on every tuple `s`. -/
@[grind =]
theorem kroneckerInd_bot (R : Type*) [Zero R] [One R] (s : ι → α) :
    kroneckerInd R (⊥ : _root_.Finpartition (univ : Finset ι)) s = 1 :=
  kroneckerInd_of_le R bot_le

/-- Pointwise product of two Kronecker partition indicators equals the indicator of their join
`P ⊔ Q`. -/
theorem kroneckerInd_mul {R : Type*} [MulZeroOneClass R]
    (P Q : _root_.Finpartition (univ : Finset ι)) (s : ι → α) :
    kroneckerInd R P s * kroneckerInd R Q s = kroneckerInd R (P ⊔ Q) s := by
  by_cases hP : P ≤ ker s <;> by_cases hQ : Q ≤ ker s
  · simp [hP, hQ, sup_le hP hQ]
  · have hPQ : ¬ P ⊔ Q ≤ ker s := fun h ↦ hQ (le_sup_right.trans h)
    simp [hP, hQ, hPQ]
  · have hPQ : ¬ P ⊔ Q ≤ ker s := fun h ↦ hP (le_sup_left.trans h)
    simp [hP, hQ, hPQ]
  · have hPQ : ¬ P ⊔ Q ≤ ker s := fun h ↦ hP (le_sup_left.trans h)
    simp [hP, hQ, hPQ]

/-- The number of tuples `s : ι → α` constant on every block of `P` equals `(card α) ^ #P.parts`. -/
theorem card_subtype_le_ker [Fintype α] (P : _root_.Finpartition (univ : Finset ι)) :
    Fintype.card {s : ι → α // P ≤ ker s} = (Fintype.card α) ^ #P.parts := by
  rw [Fintype.card_congr (P.constOnPartsEquiv (α := α)), Fintype.card_fun, Fintype.card_coe]

/-- Summing the Kronecker indicator of `P` over all tuples `s : ι → α` evaluates to
`(card α : R) ^ #P.parts`. -/
theorem sum_kroneckerInd [Fintype α] {R : Type*} [Semiring R]
    (P : _root_.Finpartition (univ : Finset ι)) :
    ∑ s : ι → α, kroneckerInd R P s = (Fintype.card α : R) ^ #P.parts := by
  simp only [kroneckerInd_def, sum_boole]
  have hcard : #(univ.filter fun s : ι → α ↦ P ≤ ker s) = (Fintype.card α) ^ #P.parts := by
    rw [← Fintype.card_subtype]
    exact card_subtype_le_ker P
  rw [hcard, Nat.cast_pow]

/-- Entry `q ^ #(P ⊔ Q).parts` of the partition Gram matrix associated to loop parameter `q : R`. -/
noncomputable def gramEntry (R : Type*) [Semiring R] (q : R)
    (P Q : _root_.Finpartition (univ : Finset ι)) : R :=
  q ^ #(P ⊔ Q).parts

/-- Definitional formula for `PaperLib.Finpartition.gramEntry`. -/
theorem gramEntry_def (R : Type*) [Semiring R] (q : R)
    (P Q : _root_.Finpartition (univ : Finset ι)) :
    gramEntry R q P Q = q ^ #(P ⊔ Q).parts := by
  rfl

/-- Symmetry of `PaperLib.Finpartition.gramEntry` in `P` and `Q`. -/
@[grind =]
theorem gramEntry_comm (R : Type*) [Semiring R] (q : R)
    (P Q : _root_.Finpartition (univ : Finset ι)) :
    gramEntry R q P Q = gramEntry R q Q P := by
  simp only [gramEntry_def, sup_comm]

/-- Inner product of the Kronecker vectors of `P` and `Q` over `ι → α` equals
`gramEntry R (Fintype.card α : R) P Q`. -/
theorem sum_kroneckerInd_mul_eq_gramEntry_card [Fintype α] {R : Type*} [Semiring R]
    (P Q : _root_.Finpartition (univ : Finset ι)) :
    ∑ s : ι → α, kroneckerInd R P s * kroneckerInd R Q s =
      gramEntry R (Fintype.card α : R) P Q := by
  simp_rw [kroneckerInd_mul]
  rw [sum_kroneckerInd, gramEntry_def]

/-- Inner product of the Kronecker vectors of `P` and `Q` over `ι → Fin N` equals
`gramEntry R (N : R) P Q = (N : R) ^ #(P ⊔ Q).parts`. -/
theorem sum_kroneckerInd_mul_eq_gramEntry {R : Type*} [Semiring R] (N : ℕ)
    (P Q : _root_.Finpartition (univ : Finset ι)) :
    ∑ s : ι → Fin N, kroneckerInd R P s * kroneckerInd R Q s = gramEntry R (N : R) P Q := by
  rw [sum_kroneckerInd_mul_eq_gramEntry_card, Fintype.card_fin]

/-- The number of tuples `s : ι → α` whose exact kernel partition equals `τ` is the descending
factorial `(card α).descFactorial #τ.parts`. -/
theorem card_filter_ker_eq [Fintype α] (τ : _root_.Finpartition (univ : Finset ι)) :
    #(univ.filter fun s : ι → α ↦ ker s = τ) = (Fintype.card α).descFactorial #τ.parts := by
  rw [← Fintype.card_subtype]
  have heq : {s : ι → α // ker s = τ} ≃ (τ.parts ↪ α) :=
    { toFun := fun s ↦
        ⟨fun B ↦ s.1 (τ.partRep B.2), fun B₁ B₂ hval ↦ by
          by_contra hne
          have hne' : (B₁ : Finset ι) ≠ B₂ := fun h ↦ hne (Subtype.ext h)
          have hker1 : (B₁ : Finset ι) ∈ (ker s.1).parts := s.2.symm ▸ B₁.2
          have hker2 : (B₂ : Finset ι) ∈ (ker s.1).parts := s.2.symm ▸ B₂.2
          exact ne_of_mem_parts_ker_of_ne hker1 hker2 hne'
            (τ.partRep_mem B₁.2) (τ.partRep_mem B₂.2) hval⟩
      invFun := fun f ↦
        ⟨fun i ↦ f ⟨τ.part i, τ.part_mem.2 (mem_univ i)⟩, by
          apply le_antisymm
          · rw [le_iff_sameBlock]
            intro i _ j _ hij
            rw [sameBlock_iff_mem_part, mem_part_ker_iff] at hij
            have hsub := f.injective hij
            have hpart : τ.part i = τ.part j := (congrArg Subtype.val hsub).symm
            exact (sameBlock_iff_part_eq (mem_univ j)).2 hpart
          · exact τ.le_ker_comp_part f⟩
      left_inv := fun s ↦ Subtype.ext <| funext fun i ↦ by
        have hle : τ ≤ ker s.1 := s.2.symm.le
        exact (apply_eq_apply_partRep_of_le_ker hle
          (τ.part_mem.2 (mem_univ i)) (τ.mem_part (mem_univ i))).symm
      right_inv := fun f ↦ by
        ext B
        exact congrArg f (Subtype.ext (τ.part_partRep B.2)) }
  rw [Fintype.card_congr heq, Fintype.card_embedding_eq, Fintype.card_coe]

/-- Upper-lower refinement triangular factorization of the partition Gram matrix entry
`gramEntry R (N : R) P Q = ∑ τ, [P ≤ τ] * (N.descFactorial #τ.parts) * [Q ≤ τ]`. -/
theorem gramEntry_eq_sum_descFactorial {R : Type*} [Semiring R] (N : ℕ)
    (P Q : _root_.Finpartition (univ : Finset ι)) :
    gramEntry R (N : R) P Q =
      ∑ τ : _root_.Finpartition (univ : Finset ι),
        (if P ≤ τ then (1 : R) else 0) * (N.descFactorial #τ.parts : R) *
          (if Q ≤ τ then 1 else 0) := by
  rw [← sum_kroneckerInd_mul_eq_gramEntry, sum_univ_ker]
  refine sum_congr rfl fun τ _ ↦ ?_
  have hcongr :
      ∑ s ∈ univ.filter (fun s : ι → Fin N ↦ ker s = τ),
          kroneckerInd R P s * kroneckerInd R Q s =
        ∑ _s ∈ univ.filter (fun s : ι → Fin N ↦ ker s = τ),
          (if P ≤ τ then (1 : R) else 0) * (if Q ≤ τ then 1 else 0) := by
    refine sum_congr rfl fun s hs ↦ ?_
    simp only [kroneckerInd_def, (mem_filter.mp hs).2]
  rw [hcongr, sum_const, card_filter_ker_eq, Fintype.card_fin]
  by_cases hP : P ≤ τ <;> by_cases hQ : Q ≤ τ <;> simp [hP, hQ]

end GramMatrix

/-- A two-row set partition between an upper row of `m` points and a lower row of `n` points,
represented as a finite partition of `univ : Finset (Fin m ⊕ Fin n)`. -/
abbrev TwoRow (m n : ℕ) : Type :=
  _root_.Finpartition (univ : Finset (Fin m ⊕ Fin n))

namespace TwoRow

section BasicOps

private def swapSetEquiv (m n : ℕ) :
    (univ : Finset (Fin m ⊕ Fin n)) ≃ (univ : Finset (Fin n ⊕ Fin m)) where
  toFun x := ⟨(Equiv.sumComm (Fin m) (Fin n)) x.1, mem_univ _⟩
  invFun y := ⟨(Equiv.sumComm (Fin n) (Fin m)) y.1, mem_univ _⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Upside-down involution (`π*`) turning a two-row partition in `TwoRow m n` into a two-row
partition in `TwoRow n m` by swapping the upper and lower rows. -/
def flip {m n : ℕ} (π : TwoRow m n) : TwoRow n m :=
  mapSetEquiv (swapSetEquiv m n) π

/-- Same-block relation of `flip π` via `Sum.swap`. -/
@[grind =]
theorem sameBlock_flip_iff {m n : ℕ} (π : TwoRow m n) (u v : Fin n ⊕ Fin m) :
    (flip π).SameBlock u v ↔ π.SameBlock u.swap v.swap := by
  simp only [flip, sameBlock_iff, mapSetEquiv_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, hu, hv⟩
    rw [mem_mapBlock] at hu hv
    rcases hu with ⟨_, hu⟩
    rcases hv with ⟨_, hv⟩
    exact ⟨B, hB, by simpa [swapSetEquiv] using hu, by simpa [swapSetEquiv] using hv⟩
  · rintro ⟨B, hB, hu, hv⟩
    refine ⟨mapBlock (swapSetEquiv m n) B, ⟨B, hB, rfl⟩, ?_, ?_⟩
    · exact (mem_mapBlock (swapSetEquiv m n)).2
        ⟨mem_univ _, by simpa [swapSetEquiv] using hu⟩
    · exact (mem_mapBlock (swapSetEquiv m n)).2
        ⟨mem_univ _, by simpa [swapSetEquiv] using hv⟩

/-- Upside-down turning `flip` is an involution. -/
@[simp, grind =]
theorem flip_flip {m n : ℕ} (π : TwoRow m n) :
    flip (flip π) = π := by
  apply toSetoid_injective
  ext u v
  rw [toSetoid_r_iff, toSetoid_r_iff, sameBlock_flip_iff, sameBlock_flip_iff]
  simp

/-- Upside-down turning preserves the number of blocks. -/
@[simp, grind =]
theorem card_parts_flip {m n : ℕ} (π : TwoRow m n) :
    #(flip π).parts = #π.parts := by
  exact card_parts_mapSetEquiv (swapSetEquiv m n) π

/-- Left index embedding used in `PaperLib.Finpartition.TwoRow.hconcat`. -/
def hconcatEmbL (m₁ n₁ m₂ n₂ : ℕ) :
    (Fin m₁ ⊕ Fin n₁) ↪ (Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂)) :=
  ⟨Sum.map (Fin.castAdd m₂) (Fin.castAdd n₂),
    Sum.map_injective.2 ⟨Fin.castAdd_injective m₁ m₂, Fin.castAdd_injective n₁ n₂⟩⟩

/-- Right index embedding used in `PaperLib.Finpartition.TwoRow.hconcat`. -/
def hconcatEmbR (m₁ n₁ m₂ n₂ : ℕ) :
    (Fin m₂ ⊕ Fin n₂) ↪ (Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂)) :=
  ⟨Sum.map (Fin.natAdd m₁) (Fin.natAdd n₁),
    Sum.map_injective.2 ⟨Fin.natAdd_injective m₂ m₁, Fin.natAdd_injective n₂ n₁⟩⟩

/-- Evaluation of `hconcatEmbL` on upper indices. -/
@[simp]
theorem hconcatEmbL_inl (m₁ n₁ m₂ n₂ : ℕ) (i : Fin m₁) :
    hconcatEmbL m₁ n₁ m₂ n₂ (Sum.inl i) = Sum.inl (Fin.castAdd m₂ i) := by
  rfl

/-- Evaluation of `hconcatEmbL` on lower indices. -/
@[simp]
theorem hconcatEmbL_inr (m₁ n₁ m₂ n₂ : ℕ) (j : Fin n₁) :
    hconcatEmbL m₁ n₁ m₂ n₂ (Sum.inr j) = Sum.inr (Fin.castAdd n₂ j) := by
  rfl

/-- Evaluation of `hconcatEmbR` on upper indices. -/
@[simp]
theorem hconcatEmbR_inl (m₁ n₁ m₂ n₂ : ℕ) (i : Fin m₂) :
    hconcatEmbR m₁ n₁ m₂ n₂ (Sum.inl i) = Sum.inl (Fin.natAdd m₁ i) := by
  rfl

/-- Evaluation of `hconcatEmbR` on lower indices. -/
@[simp]
theorem hconcatEmbR_inr (m₁ n₁ m₂ n₂ : ℕ) (j : Fin n₂) :
    hconcatEmbR m₁ n₁ m₂ n₂ (Sum.inr j) = Sum.inr (Fin.natAdd n₁ j) := by
  rfl

private lemma hconcatEmbL_ne_hconcatEmbR {m₁ n₁ m₂ n₂ : ℕ}
    (a : Fin m₁ ⊕ Fin n₁) (b : Fin m₂ ⊕ Fin n₂) :
    hconcatEmbL m₁ n₁ m₂ n₂ a ≠ hconcatEmbR m₁ n₁ m₂ n₂ b := by
  intro hab
  rcases a with a | a <;> rcases b with b | b
  · have hEq : Fin.castAdd m₂ a = Fin.natAdd m₁ b := Sum.inl.inj hab
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  · nomatch hab
  · nomatch hab
  · have hEq : Fin.castAdd n₂ a = Fin.natAdd n₁ b := Sum.inr.inj hab
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega

/-- Horizontal concatenation `[π σ]` placing `π : TwoRow m₁ n₁` to the left of
`σ : TwoRow m₂ n₂`. -/
def hconcat {m₁ n₁ m₂ n₂ : ℕ} (π : TwoRow m₁ n₁) (σ : TwoRow m₂ n₂) :
    TwoRow (m₁ + m₂) (n₁ + n₂) where
  parts := π.parts.image (Finset.map (hconcatEmbL m₁ n₁ m₂ n₂)) ∪
    σ.parts.image (Finset.map (hconcatEmbR m₁ n₁ m₂ n₂))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    change Disjoint A B
    simp only [Finset.mem_coe, mem_union, mem_image] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩ | ⟨A₀, hA₀, rfl⟩ <;>
      rcases hB with ⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
    · have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg _ h)
      exact (Finset.disjoint_map _).2 (π.disjoint hA₀ hB₀ hne)
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨a, _, rfl⟩ := mem_map.1 hzA
      obtain ⟨b, _, hab⟩ := mem_map.1 hzB
      exact hconcatEmbL_ne_hconcatEmbR a b hab.symm
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨a, _, rfl⟩ := mem_map.1 hzA
      obtain ⟨b, _, hab⟩ := mem_map.1 hzB
      exact hconcatEmbL_ne_hconcatEmbR b a hab
    · have hne : A₀ ≠ B₀ := fun h ↦ hAB (congrArg _ h)
      exact (Finset.disjoint_map _).2 (σ.disjoint hA₀ hB₀ hne)
  sup_parts := by
    ext z
    simp only [mem_sup, id_eq, mem_union, mem_image, mem_univ, iff_true]
    rcases z with i | j
    · by_cases hi : i.1 < m₁
      · let iL : Fin m₁ := ⟨i.1, hi⟩
        obtain ⟨B, hB, hiB⟩ := π.exists_mem (mem_univ (Sum.inl iL))
        refine ⟨B.map (hconcatEmbL m₁ n₁ m₂ n₂), Or.inl ⟨B, hB, rfl⟩, ?_⟩
        exact mem_map.2 ⟨Sum.inl iL, hiB, by simp [hconcatEmbL, iL]⟩
      · let iR : Fin m₂ := ⟨i.1 - m₁, by omega⟩
        obtain ⟨B, hB, hiB⟩ := σ.exists_mem (mem_univ (Sum.inl iR))
        refine ⟨B.map (hconcatEmbR m₁ n₁ m₂ n₂), Or.inr ⟨B, hB, rfl⟩, ?_⟩
        refine mem_map.2 ⟨Sum.inl iR, hiB, ?_⟩
        simp only [hconcatEmbR, Function.Embedding.coeFn_mk, Sum.map_inl]
        congr 1; ext; simp [iR]; omega
    · by_cases hj : j.1 < n₁
      · let jL : Fin n₁ := ⟨j.1, hj⟩
        obtain ⟨B, hB, hjB⟩ := π.exists_mem (mem_univ (Sum.inr jL))
        refine ⟨B.map (hconcatEmbL m₁ n₁ m₂ n₂), Or.inl ⟨B, hB, rfl⟩, ?_⟩
        exact mem_map.2 ⟨Sum.inr jL, hjB, by simp [hconcatEmbL, jL]⟩
      · let jR : Fin n₂ := ⟨j.1 - n₁, by omega⟩
        obtain ⟨B, hB, hjB⟩ := σ.exists_mem (mem_univ (Sum.inr jR))
        refine ⟨B.map (hconcatEmbR m₁ n₁ m₂ n₂), Or.inr ⟨B, hB, rfl⟩, ?_⟩
        refine mem_map.2 ⟨Sum.inr jR, hjB, ?_⟩
        simp only [hconcatEmbR, Function.Embedding.coeFn_mk, Sum.map_inr]
        congr 1; ext; simp [jR]; omega
  bot_notMem := by
    simp only [bot_eq_empty, mem_union, mem_image, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB, hempty⟩
      exact π.ne_bot hB (Finset.map_eq_empty.1 hempty)
    · rintro ⟨B, hB, hempty⟩
      exact σ.ne_bot hB (Finset.map_eq_empty.1 hempty)

/-- Same-block characterization of horizontal concatenation `hconcat π σ`. -/
@[grind =]
theorem sameBlock_hconcat_iff {m₁ n₁ m₂ n₂ : ℕ} (π : TwoRow m₁ n₁) (σ : TwoRow m₂ n₂)
    (x y : Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂)) :
    (hconcat π σ).SameBlock x y ↔
      (∃ u v : Fin m₁ ⊕ Fin n₁,
        hconcatEmbL m₁ n₁ m₂ n₂ u = x ∧ hconcatEmbL m₁ n₁ m₂ n₂ v = y ∧ π.SameBlock u v) ∨
      (∃ u v : Fin m₂ ⊕ Fin n₂,
        hconcatEmbR m₁ n₁ m₂ n₂ u = x ∧ hconcatEmbR m₁ n₁ m₂ n₂ v = y ∧ σ.SameBlock u v) := by
  simp only [sameBlock_iff, hconcat, mem_union, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩), hx, hy⟩
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      exact Or.inl ⟨u, v, rfl, rfl, ⟨A, hA, hu, hv⟩⟩
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      exact Or.inr ⟨u, v, rfl, rfl, ⟨B, hB, hu, hv⟩⟩
  · rintro (⟨u, v, rfl, rfl, A, hA, hu, hv⟩ | ⟨u, v, rfl, rfl, B, hB, hu, hv⟩)
    · exact ⟨A.map (hconcatEmbL m₁ n₁ m₂ n₂), Or.inl ⟨A, hA, rfl⟩,
        mem_map_of_mem _ hu, mem_map_of_mem _ hv⟩
    · exact ⟨B.map (hconcatEmbR m₁ n₁ m₂ n₂), Or.inr ⟨B, hB, rfl⟩,
        mem_map_of_mem _ hu, mem_map_of_mem _ hv⟩

/-- The number of blocks of `hconcat π σ` is `#π.parts + #σ.parts`. -/
@[simp, grind =]
theorem card_parts_hconcat {m₁ n₁ m₂ n₂ : ℕ}
    (π : TwoRow m₁ n₁) (σ : TwoRow m₂ n₂) :
    #(hconcat π σ).parts = #π.parts + #σ.parts := by
  have hdisj :
      Disjoint (π.parts.image (Finset.map (hconcatEmbL m₁ n₁ m₂ n₂)))
        (σ.parts.image (Finset.map (hconcatEmbR m₁ n₁ m₂ n₂))) := by
    rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 hA
    obtain ⟨B₀, _, hEq⟩ := mem_image.1 hB
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hA₀
    have hx' : hconcatEmbL m₁ n₁ m₂ n₂ x ∈ B₀.map (hconcatEmbR m₁ n₁ m₂ n₂) :=
      hEq ▸ mem_map_of_mem _ hx
    obtain ⟨y, _, hy⟩ := mem_map.1 hx'
    exact hconcatEmbL_ne_hconcatEmbR x y hy.symm
  change #(π.parts.image (Finset.map (hconcatEmbL m₁ n₁ m₂ n₂)) ∪
    σ.parts.image (Finset.map (hconcatEmbR m₁ n₁ m₂ n₂))) = #π.parts + #σ.parts
  rw [card_union_of_disjoint hdisj, card_image_of_injective, card_image_of_injective]
  · intro B₁ B₂ h; ext x
    exact ⟨fun hx ↦ (mem_map' _).1 (h ▸ (mem_map' _).2 hx),
      fun hx ↦ (mem_map' _).1 (h.symm ▸ (mem_map' _).2 hx)⟩
  · intro A₁ A₂ h; ext x
    exact ⟨fun hx ↦ (mem_map' _).1 (h ▸ (mem_map' _).2 hx),
      fun hx ↦ (mem_map' _).1 (h.symm ▸ (mem_map' _).2 hx)⟩

end BasicOps

section VerticalComposition

/-- Three-row index set `Fin m ⊕ Fin k ⊕ Fin n` used for vertical composition across a middle row
of `k` points. -/
abbrev ThreeRow (m k n : ℕ) : Type :=
  Fin m ⊕ (Fin k ⊕ Fin n)

/-- Embedding of the upper/middle rows `Fin m ⊕ Fin k` into `ThreeRow m k n`. -/
def topMidIncl {m k n : ℕ} : Fin m ⊕ Fin k → ThreeRow m k n
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr (Sum.inl j)

/-- Evaluation of `topMidIncl` on upper indices. -/
@[simp]
theorem topMidIncl_inl {m k n : ℕ} (i : Fin m) :
    (topMidIncl (k := k) (n := n) (Sum.inl i) : ThreeRow m k n) = Sum.inl i := by rfl

/-- Evaluation of `topMidIncl` on middle indices. -/
@[simp]
theorem topMidIncl_inr {m k n : ℕ} (j : Fin k) :
    (topMidIncl (m := m) (n := n) (Sum.inr j) : ThreeRow m k n) = Sum.inr (Sum.inl j) := by rfl

private lemma topMidIncl_injective {m k n : ℕ} :
    Function.Injective (topMidIncl (m := m) (k := k) (n := n)) := by
  rintro (i | j) (i' | j') h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · nomatch h
  · nomatch h
  · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

/-- Embedding of the middle/lower rows `Fin k ⊕ Fin n` into `ThreeRow m k n`. -/
def midBotIncl {m k n : ℕ} : Fin k ⊕ Fin n → ThreeRow m k n := Sum.inr

/-- Evaluation of `midBotIncl` on middle indices. -/
@[simp]
theorem midBotIncl_inl {m k n : ℕ} (j : Fin k) :
    (midBotIncl (m := m) (Sum.inl j) : ThreeRow m k n) = Sum.inr (Sum.inl j) := by rfl

/-- Evaluation of `midBotIncl` on lower indices. -/
@[simp]
theorem midBotIncl_inr {m k n : ℕ} (l : Fin n) :
    (midBotIncl (m := m) (Sum.inr l) : ThreeRow m k n) = Sum.inr (Sum.inr l) := by rfl

private lemma midBotIncl_injective {m k n : ℕ} :
    Function.Injective (midBotIncl (m := m) (k := k) (n := n)) :=
  Sum.inr_injective

/-- Embedding of the outer boundary `Fin m ⊕ Fin n` into `ThreeRow m k n`. -/
def outerIncl {m k n : ℕ} : Fin m ⊕ Fin n → ThreeRow m k n
  | Sum.inl i => Sum.inl i
  | Sum.inr j => Sum.inr (Sum.inr j)

/-- Evaluation of `outerIncl` on upper indices. -/
@[simp]
theorem outerIncl_inl {m k n : ℕ} (i : Fin m) :
    (outerIncl (k := k) (n := n) (Sum.inl i) : ThreeRow m k n) = Sum.inl i := by rfl

/-- Evaluation of `outerIncl` on lower indices. -/
@[simp]
theorem outerIncl_inr {m k n : ℕ} (l : Fin n) :
    (outerIncl (m := m) (k := k) (Sum.inr l) : ThreeRow m k n) = Sum.inr (Sum.inr l) := by rfl

/-- Injectivity of `PaperLib.Finpartition.TwoRow.outerIncl`. -/
theorem outerIncl_injective {m k n : ℕ} :
    Function.Injective (outerIncl (m := m) (k := k) (n := n)) := by
  rintro (i | j) (i' | j') h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · nomatch h
  · nomatch h
  · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

private def relTopMid {m k n : ℕ} (π : TwoRow m k) : Setoid (ThreeRow m k n) where
  r a b := a = b ∨ ∃ u v : Fin m ⊕ Fin k, topMidIncl u = a ∧ topMidIncl v = b ∧ π.SameBlock u v
  iseqv :=
    { refl := fun a ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨u, v, rfl, rfl, huv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v, u, rfl, rfl, huv.symm⟩
      trans := by
        rintro a b c (rfl | ⟨u, v, rfl, hb, huv⟩) (rfl | ⟨v', w, rfl, rfl, hvw⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v', w, rfl, rfl, hvw⟩
        · exact Or.inr ⟨u, v, rfl, hb, huv⟩
        · obtain rfl := topMidIncl_injective hb.symm
          exact Or.inr ⟨u, w, rfl, rfl, huv.trans hvw⟩ }

private def relMidBot {m k n : ℕ} (σ : TwoRow k n) : Setoid (ThreeRow m k n) where
  r a b := a = b ∨ ∃ u v : Fin k ⊕ Fin n, midBotIncl u = a ∧ midBotIncl v = b ∧ σ.SameBlock u v
  iseqv :=
    { refl := fun a ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨u, v, rfl, rfl, huv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v, u, rfl, rfl, huv.symm⟩
      trans := by
        rintro a b c (rfl | ⟨u, v, rfl, hb, huv⟩) (rfl | ⟨v', w, rfl, rfl, hvw⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v', w, rfl, rfl, hvw⟩
        · exact Or.inr ⟨u, v, rfl, hb, huv⟩
        · obtain rfl := midBotIncl_injective hb.symm
          exact Or.inr ⟨u, w, rfl, rfl, huv.trans hvw⟩ }

/-- Combined three-row equivalence relation generated by `π` on the upper/middle rows and `σ` on
the middle/lower rows. -/
def jointSetoid {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    Setoid (ThreeRow m k n) :=
  relTopMid π ⊔ relMidBot σ

/-- Upper-middle blocks embed into `jointSetoid π σ`. -/
theorem jointSetoid_topMid {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    {u v : Fin m ⊕ Fin k} (h : π.SameBlock u v) :
    jointSetoid π σ (topMidIncl u) (topMidIncl v) :=
  Setoid.le_def.1 le_sup_left (Or.inr ⟨u, v, rfl, rfl, h⟩)

/-- Middle-lower blocks embed into `jointSetoid π σ`. -/
theorem jointSetoid_midBot {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    {u v : Fin k ⊕ Fin n} (h : σ.SameBlock u v) :
    jointSetoid π σ (midBotIncl u) (midBotIncl v) :=
  Setoid.le_def.1 le_sup_right (Or.inr ⟨u, v, rfl, rfl, h⟩)

/-- Universal property of `jointSetoid π σ ≤ R`. -/
theorem jointSetoid_le_iff {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    (R : Setoid (ThreeRow m k n)) :
    jointSetoid π σ ≤ R ↔
      (∀ u v : Fin m ⊕ Fin k, π.SameBlock u v → R (topMidIncl u) (topMidIncl v)) ∧
        (∀ u v : Fin k ⊕ Fin n, σ.SameBlock u v → R (midBotIncl u) (midBotIncl v)) := by
  rw [jointSetoid, sup_le_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h u v huv ↦ h (Or.inr ⟨u, v, rfl, rfl, huv⟩), fun h a b hab ↦ ?_⟩
    rcases hab with rfl | ⟨u, v, rfl, rfl, huv⟩
    · exact R.refl' _
    · exact h u v huv
  · refine ⟨fun h u v huv ↦ h (Or.inr ⟨u, v, rfl, rfl, huv⟩), fun h a b hab ↦ ?_⟩
    rcases hab with rfl | ⟨u, v, rfl, rfl, huv⟩
    · exact R.refl' _
    · exact h u v huv

/-- Combined three-row partition on `univ : Finset (ThreeRow m k n)` induced by `π` and `σ`. -/
noncomputable def jointPartition {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    _root_.Finpartition (univ : Finset (ThreeRow m k n)) :=
  ofSubtypeSetoid univ ((jointSetoid π σ).comap Subtype.val)

/-- Same-block characterization for `PaperLib.Finpartition.TwoRow.jointPartition`. -/
@[grind =]
theorem sameBlock_jointPartition_iff {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    (a b : ThreeRow m k n) :
    (jointPartition π σ).SameBlock a b ↔ jointSetoid π σ a b := by
  have h := congrArg (fun r : Setoid ↥(univ : Finset (ThreeRow m k n)) ↦
    r ⟨a, mem_univ a⟩ ⟨b, mem_univ b⟩)
    (toSetoid_ofSubtypeSetoid (univ : Finset (ThreeRow m k n))
      ((jointSetoid π σ).comap Subtype.val))
  exact Eq.to_iff h

/-- Vertical composition `vcomp π σ` (`[^π_σ]`) obtained by restricting `jointSetoid π σ` to the
outer boundary `Fin m ⊕ Fin n`. -/
noncomputable def vcomp {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    TwoRow m n :=
  ofSubtypeSetoid univ (((jointSetoid π σ).comap outerIncl).comap Subtype.val)

/-- Two outer boundary points lie in the same block of `vcomp π σ` if and only if their images in
`ThreeRow m k n` are equivalent under `jointSetoid π σ`. -/
@[grind =]
theorem sameBlock_vcomp_iff {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    (u v : Fin m ⊕ Fin n) :
    (vcomp π σ).SameBlock u v ↔ jointSetoid π σ (outerIncl u) (outerIncl v) := by
  have h := congrArg (fun r : Setoid ↥(univ : Finset (Fin m ⊕ Fin n)) ↦
    r ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩)
    (toSetoid_ofSubtypeSetoid (univ : Finset (Fin m ⊕ Fin n))
      (((jointSetoid π σ).comap outerIncl).comap Subtype.val))
  exact Eq.to_iff h

/-- Blocks of `jointPartition π σ` that are disjoint from the outer rows (erased middle-row
connected components). -/
noncomputable def middleLoopBlocks {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    Finset (Finset (ThreeRow m k n)) :=
  (jointPartition π σ).parts.filter fun B ↦ Disjoint B (univ.image outerIncl)

/-- Definitional formula for `PaperLib.Finpartition.TwoRow.middleLoopBlocks`. -/
theorem middleLoopBlocks_def {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    middleLoopBlocks π σ =
      (jointPartition π σ).parts.filter fun B ↦ Disjoint B (univ.image outerIncl) := by rfl

/-- Membership characterization for `PaperLib.Finpartition.TwoRow.middleLoopBlocks`. -/
theorem mem_middleLoopBlocks_iff {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n)
    (B : Finset (ThreeRow m k n)) :
    B ∈ middleLoopBlocks π σ ↔
      B ∈ (jointPartition π σ).parts ∧ Disjoint B (univ.image outerIncl) := by
  simp [middleLoopBlocks_def]

/-- Number `c(π, σ)` of erased middle-row connected components formed during vertical composition
of `π` and `σ`. -/
noncomputable def middleLoops {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) : ℕ :=
  #(middleLoopBlocks π σ)

/-- Definitional formula for `PaperLib.Finpartition.TwoRow.middleLoops`. -/
theorem middleLoops_def {m k n : ℕ} (π : TwoRow m k) (σ : TwoRow k n) :
    middleLoops π σ = #(middleLoopBlocks π σ) := by rfl

/-- Identity partition `| ... |` in `TwoRow n n` pairing each upper index `i` with the matching
lower index `i`. -/
def idPartition (n : ℕ) : TwoRow n n := ker (Sum.elim id id)

/-- Semicircle cap partition `∩` in `TwoRow 0 2` joining the two lower points into one block. -/
def pairCap : TwoRow 0 2 := ⊤

/-- Semicircle cup partition `∪` in `TwoRow 2 0` joining the two upper points into one block. -/
def pairCup : TwoRow 2 0 := ⊤

/-- Definitional equality `pairCap = ⊤` for the semicircle cap partition. -/
theorem pairCap_eq_top : pairCap = ⊤ := by rfl

/-- Definitional equality `pairCup = ⊤` for the semicircle cup partition. -/
theorem pairCup_eq_top : pairCup = ⊤ := by rfl

/-- Same-block characterization for `pairCap`: every pair of points shares the single block. -/
theorem sameBlock_pairCap (u v : Fin 0 ⊕ Fin 2) : pairCap.SameBlock u v := by
  have hne : (univ : Finset (Fin 0 ⊕ Fin 2)) ≠ ⊥ := by simp [bot_eq_empty, univ_nonempty.ne_empty]
  rw [pairCap_eq_top, sameBlock_iff]
  exact ⟨univ, by rw [parts_top hne]; simp, mem_univ _, mem_univ _⟩

/-- Same-block characterization for `pairCup`: every pair of points shares the single block. -/
theorem sameBlock_pairCup (u v : Fin 2 ⊕ Fin 0) : pairCup.SameBlock u v := by
  have hne : (univ : Finset (Fin 2 ⊕ Fin 0)) ≠ ⊥ := by simp [bot_eq_empty, univ_nonempty.ne_empty]
  rw [pairCup_eq_top, sameBlock_iff]
  exact ⟨univ, by rw [parts_top hne]; simp, mem_univ _, mem_univ _⟩

/-- Turning the cap `pairCap` upside down yields the cup `pairCup`. -/
@[simp]
theorem flip_pairCap : flip pairCap = pairCup := by
  rw [flip, pairCap_eq_top, ← orderIsoOfSetEquiv_apply, OrderIso.map_top, pairCup_eq_top]

/-- Turning the cup `pairCup` upside down yields the cap `pairCap`. -/
@[simp]
theorem flip_pairCup : flip pairCup = pairCap := by
  rw [← flip_pairCap, flip_flip]

/-- Crossing swap partition in `TwoRow 2 2` pairing upper `0` with lower `1` and upper `1` with
lower `0`. -/
def swapPartition : TwoRow 2 2 :=
  ker (Sum.elim id (Equiv.swap (0 : Fin 2) 1))

/-- Same-block characterization for `idPartition n`. -/
@[grind =]
theorem sameBlock_idPartition_iff {n : ℕ} (u v : Fin n ⊕ Fin n) :
    (idPartition n).SameBlock u v ↔ Sum.elim id id u = Sum.elim id id v := by
  rw [idPartition, sameBlock_iff_mem_part, mem_part_ker_iff]
  exact eq_comm

/-- Same-block characterization for `swapPartition`. -/
@[grind =]
theorem sameBlock_swapPartition_iff (u v : Fin 2 ⊕ Fin 2) :
    swapPartition.SameBlock u v ↔
      Sum.elim id (Equiv.swap (0 : Fin 2) 1) u =
        Sum.elim id (Equiv.swap (0 : Fin 2) 1) v := by
  rw [swapPartition, sameBlock_iff_mem_part, mem_part_ker_iff]
  exact eq_comm

/-- Universal characterization of `jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z))`. -/
theorem jointPartition_le_ker_iff {α : Type*} [DecidableEq α] {m k n : ℕ}
    (π : TwoRow m k) (σ : TwoRow k n)
    (x : Fin m → α) (y : Fin k → α) (z : Fin n → α) :
    jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z)) ↔
      π ≤ ker (Sum.elim x y) ∧ σ ≤ ker (Sum.elim y z) := by
  have hsetoid :
      jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z)) ↔
        jointSetoid π σ ≤ Setoid.ker (Sum.elim x (Sum.elim y z)) := by
    rw [le_ker_iff]
    refine ⟨fun h a b hab ↦ ?_, fun h B hB a ha b hb ↦ ?_⟩
    · obtain ⟨B, hB, ha, hb⟩ :=
        (sameBlock_iff _ a b).1 ((sameBlock_jointPartition_iff π σ a b).2 hab)
      exact h B hB a ha b hb
    · exact h ((sameBlock_jointPartition_iff π σ a b).1 ((sameBlock_iff _ a b).2 ⟨B, hB, ha, hb⟩))
  rw [hsetoid, jointSetoid_le_iff]
  refine and_congr ?_ ?_
  · rw [le_ker_iff]
    refine ⟨fun h B hB u hu v hv ↦ ?_, fun h u v huv ↦ ?_⟩
    · have heq := h u v ((sameBlock_iff _ u v).2 ⟨B, hB, hu, hv⟩)
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq
    · obtain ⟨B, hB, hu, hv⟩ := (sameBlock_iff _ u v).1 huv
      have heq := h B hB u hu v hv
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq
  · rw [le_ker_iff]
    refine ⟨fun h B hB u hu v hv ↦ ?_, fun h u v huv ↦ ?_⟩
    · have heq := h u v ((sameBlock_iff _ u v).2 ⟨B, hB, hu, hv⟩)
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq
    · obtain ⟨B, hB, hu, hv⟩ := (sameBlock_iff _ u v).1 huv
      have heq := h B hB u hu v hv
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq

/-- Left identity law for vertical composition with `idPartition`. -/
@[simp, grind =]
theorem vcomp_idPartition_left {m n : ℕ} (π : TwoRow m n) :
    vcomp (idPartition m) π = π := by
  apply toSetoid_injective
  ext u v
  rw [toSetoid_r_iff, toSetoid_r_iff, sameBlock_vcomp_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let proj : ThreeRow m m n → Fin m ⊕ Fin n
      | Sum.inl i => Sum.inl i
      | Sum.inr (Sum.inl i) => Sum.inl i
      | Sum.inr (Sum.inr j) => Sum.inr j
    let sπ : Setoid (Fin m ⊕ Fin n) :=
      { r := π.SameBlock
        iseqv := ⟨fun x ↦ π.sameBlock_refl (mem_univ x), fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
    have hle : jointSetoid (idPartition m) π ≤ sπ.comap proj := (jointSetoid_le_iff _ _ _).2
      ⟨fun x y hxy ↦ by
        rw [sameBlock_idPartition_iff] at hxy
        rcases x with x | x <;> rcases y with y | y <;>
          dsimp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hxy <;> subst hxy <;>
          exact π.sameBlock_refl (mem_univ _),
       fun x y hxy ↦ by rcases x with x | x <;> rcases y with y | y <;> exact hxy⟩
    have hout : π.SameBlock (proj (outerIncl u.1)) (proj (outerIncl v.1)) := hle h
    have hpu : proj (outerIncl u.1) = u.1 := by rcases u with ⟨u | u, _⟩ <;> rfl
    have hpv : proj (outerIncl v.1) = v.1 := by rcases v with ⟨v | v, _⟩ <;> rfl
    rwa [hpu, hpv] at hout
  · have hmid : ∀ x : Fin m ⊕ Fin n,
        jointSetoid (idPartition m) π (outerIncl x) (midBotIncl x) := by
      rintro (i | j)
      · exact jointSetoid_topMid _ _ ((sameBlock_idPartition_iff (Sum.inl i) (Sum.inr i)).2 rfl)
      · exact Setoid.refl' _ _
    exact Setoid.trans' _ (hmid u.1)
      (Setoid.trans' _ (jointSetoid_midBot _ _ h) (Setoid.symm' _ (hmid v.1)))

/-- Right identity law for vertical composition with `idPartition`. -/
@[simp, grind =]
theorem vcomp_idPartition_right {m n : ℕ} (π : TwoRow m n) :
    vcomp π (idPartition n) = π := by
  apply toSetoid_injective
  ext u v
  rw [toSetoid_r_iff, toSetoid_r_iff, sameBlock_vcomp_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let proj : ThreeRow m n n → Fin m ⊕ Fin n
      | Sum.inl i => Sum.inl i
      | Sum.inr (Sum.inl j) => Sum.inr j
      | Sum.inr (Sum.inr j) => Sum.inr j
    let sπ : Setoid (Fin m ⊕ Fin n) :=
      { r := π.SameBlock
        iseqv := ⟨fun x ↦ π.sameBlock_refl (mem_univ x), fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
    have hle : jointSetoid π (idPartition n) ≤ sπ.comap proj := (jointSetoid_le_iff _ _ _).2
      ⟨fun x y hxy ↦ by rcases x with x | x <;> rcases y with y | y <;> exact hxy,
       fun x y hxy ↦ by
        rw [sameBlock_idPartition_iff] at hxy
        rcases x with x | x <;> rcases y with y | y <;>
          dsimp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hxy <;> subst hxy <;>
          exact π.sameBlock_refl (mem_univ _)⟩
    have hout : π.SameBlock (proj (outerIncl u.1)) (proj (outerIncl v.1)) := hle h
    have hpu : proj (outerIncl u.1) = u.1 := by rcases u with ⟨u | u, _⟩ <;> rfl
    have hpv : proj (outerIncl v.1) = v.1 := by rcases v with ⟨v | v, _⟩ <;> rfl
    rwa [hpu, hpv] at hout
  · have htop : ∀ x : Fin m ⊕ Fin n,
        jointSetoid π (idPartition n) (outerIncl x) (topMidIncl x) := by
      rintro (i | j)
      · exact Setoid.refl' _ _
      · exact jointSetoid_midBot _ _ ((sameBlock_idPartition_iff (Sum.inr j) (Sum.inl j)).2 rfl)
    exact Setoid.trans' _ (htop u.1)
      (Setoid.trans' _ (jointSetoid_topMid _ _ h) (Setoid.symm' _ (htop v.1)))

end VerticalComposition

section PartitionMatrix

/-- Two-row Kronecker symbol `δ_π(i, j) ∈ {0, 1}` evaluating to `1` when `(i, j)` is constant on
every block of `π` and `0` otherwise. -/
def kroneckerDelta (R : Type*) [Zero R] [One R] {m n N : ℕ}
    (π : TwoRow m n) (i : Fin m → Fin N) (j : Fin n → Fin N) : R :=
  kroneckerInd R π (Sum.elim i j)

/-- Definitional formula for `PaperLib.Finpartition.TwoRow.kroneckerDelta`. -/
theorem kroneckerDelta_def (R : Type*) [Zero R] [One R] {m n N : ℕ}
    (π : TwoRow m n) (i : Fin m → Fin N) (j : Fin n → Fin N) :
    kroneckerDelta R π i j = kroneckerInd R π (Sum.elim i j) := by
  rfl

/-- Linear operator matrix `T_π : Matrix (Fin n → Fin N) (Fin m → Fin N) R` associated to a
two-row partition `π`, with entry `(T_π)_{j, i} = δ_π(i, j)`. -/
def partitionMatrix (R : Type*) [Zero R] [One R] (N : ℕ) {m n : ℕ}
    (π : TwoRow m n) : Matrix (Fin n → Fin N) (Fin m → Fin N) R :=
  Matrix.of fun j i ↦ kroneckerDelta R π i j

/-- Entry evaluation of `PaperLib.Finpartition.TwoRow.partitionMatrix`. -/
@[simp, grind =]
theorem partitionMatrix_apply (R : Type*) [Zero R] [One R] (N : ℕ) {m n : ℕ}
    (π : TwoRow m n) (j : Fin n → Fin N) (i : Fin m → Fin N) :
    partitionMatrix R N π j i = kroneckerDelta R π i j := by
  rfl

/-- The partition matrix of `idPartition n` is the identity matrix. -/
@[simp, grind =]
theorem partitionMatrix_idPartition (R : Type*) [Zero R] [One R] (N n : ℕ) :
    partitionMatrix R N (idPartition n) = 1 := by
  ext j i
  simp only [partitionMatrix_apply, kroneckerDelta_def, kroneckerInd_def, Matrix.one_apply]
  have hiff : idPartition n ≤ ker (Sum.elim i j) ↔ j = i := by
    rw [le_ker_iff]
    refine ⟨fun h ↦ funext fun r ↦ ?_, fun h B hB u hu v hv ↦ ?_⟩
    · have hsame : (idPartition n).SameBlock (Sum.inr r) (Sum.inl r) :=
        (sameBlock_idPartition_iff _ _).2 rfl
      obtain ⟨B, hB, hr1, hr2⟩ := (sameBlock_iff _ _ _).1 hsame
      exact h B hB (Sum.inr r) hr1 (Sum.inl r) hr2
    · subst h
      have hsame : (idPartition n).SameBlock u v := (sameBlock_iff _ u v).2 ⟨B, hB, hu, hv⟩
      rw [sameBlock_idPartition_iff] at hsame
      rcases u with u | u <;> rcases v with v | v <;>
        (dsimp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hsame ⊢; rw [hsame])
  by_cases hji : j = i
  · subst hji
    have hle : idPartition n ≤ ker (Sum.elim j j) := hiff.2 rfl
    simp [hle]
  · have hnle : ¬ idPartition n ≤ ker (Sum.elim i j) := fun h ↦ hji (hiff.1 h)
    simp [hji, hnle]

/-- Transposing `partitionMatrix R N π` equals `partitionMatrix R N (flip π)`. -/
@[simp, grind =]
theorem transpose_partitionMatrix (R : Type*) [Zero R] [One R] (N : ℕ) {m n : ℕ}
    (π : TwoRow m n) :
    (partitionMatrix R N π).transpose = partitionMatrix R N (flip π) := by
  ext i j
  simp only [Matrix.transpose_apply, partitionMatrix_apply, kroneckerDelta_def, kroneckerInd_def]
  have hiff : π ≤ ker (Sum.elim i j) ↔ flip π ≤ ker (Sum.elim j i) := by
    simp only [le_ker_iff]
    refine ⟨fun h B hB u hu v hv ↦ ?_, fun h B hB u hu v hv ↦ ?_⟩
    · have hsame : (flip π).SameBlock u v := (sameBlock_iff _ u v).2 ⟨B, hB, hu, hv⟩
      rw [sameBlock_flip_iff] at hsame
      obtain ⟨B', hB', hu', hv'⟩ := (sameBlock_iff _ _ _).1 hsame
      have heq := h B' hB' u.swap hu' v.swap hv'
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq
    · have hsame : (flip π).SameBlock u.swap v.swap := by
        rw [sameBlock_flip_iff]
        rcases u with u | u <;> rcases v with v | v <;>
          exact (sameBlock_iff _ _ _).2 ⟨B, hB, hu, hv⟩
      obtain ⟨B', hB', hu', hv'⟩ := (sameBlock_iff _ _ _).1 hsame
      have heq := h B' hB' u.swap hu' v.swap hv'
      rcases u with u | u <;> rcases v with v | v <;> simpa using heq
  by_cases h : π ≤ ker (Sum.elim i j)
  · have hf : flip π ≤ ker (Sum.elim j i) := hiff.1 h
    simp [h, hf]
  · have hnf : ¬ flip π ≤ ker (Sum.elim j i) := fun hf ↦ h (hiff.2 hf)
    simp [h, hnf]

/-- Categorical vertical composition law for Kronecker partition matrices:
`T_σ * T_π = N ^ middleLoops π σ • T_{vcomp π σ}`. -/
theorem partitionMatrix_vcomp (R : Type*) [Semiring R] (N : ℕ) {m k n : ℕ}
    (π : TwoRow m k) (σ : TwoRow k n) :
    partitionMatrix R N σ * partitionMatrix R N π =
      ((N : R) ^ middleLoops π σ) • partitionMatrix R N (vcomp π σ) := by
  classical
  ext z x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, partitionMatrix_apply,
    kroneckerDelta_def]
  have hterm : ∀ y : Fin k → Fin N,
      kroneckerInd R σ (Sum.elim y z) * kroneckerInd R π (Sum.elim x y) =
        if jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z)) then 1 else 0 := fun y ↦ by
    by_cases hπ : π ≤ ker (Sum.elim x y) <;> by_cases hσ : σ ≤ ker (Sum.elim y z) <;>
      simp [hπ, hσ, jointPartition_le_ker_iff]
  simp_rw [hterm, sum_boole]
  by_cases hxz : vcomp π σ ≤ ker (Sum.elim x z)
  · rw [kroneckerInd_of_le R hxz, mul_one]
    have hcard :
        #(univ.filter fun y : Fin k → Fin N ↦
            jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z))) =
          N ^ middleLoops π σ := by
      rw [← Fintype.card_subtype, middleLoops_def]
      let J := jointPartition π σ
      have hbdry : ∀ {B : Finset (ThreeRow m k n)}, B ∈ J.parts →
          ∀ {u₁ u₂ : Fin m ⊕ Fin n}, outerIncl u₁ ∈ B → outerIncl u₂ ∈ B →
            Sum.elim x z u₁ = Sum.elim x z u₂ := by
        intro B hB u₁ u₂ hu₁ hu₂
        have hsameV : (vcomp π σ).SameBlock u₁ u₂ :=
          (sameBlock_vcomp_iff π σ u₁ u₂).2
            ((sameBlock_jointPartition_iff π σ _ _).1 ((sameBlock_iff _ _ _).2 ⟨B, hB, hu₁, hu₂⟩))
        obtain ⟨Bv, hBv, hv₁, hv₂⟩ := (sameBlock_iff _ _ _).1 hsameV
        exact le_ker_iff.1 hxz Bv hBv u₁ hv₁ u₂ hv₂
      have hexOuter : ∀ {B : Finset (ThreeRow m k n)},
          ¬ Disjoint B (univ.image outerIncl) → ∃ u : Fin m ⊕ Fin n, outerIncl u ∈ B := by
        intro B hnd
        obtain ⟨w, hwB, hwImg⟩ := Finset.not_disjoint_iff.1 hnd
        obtain ⟨u, _, rfl⟩ := mem_image.1 hwImg
        exact ⟨u, hwB⟩
      let valOf (f : middleLoopBlocks π σ → Fin N) (B : J.parts) : Fin N :=
        if hd : Disjoint B.1 (univ.image outerIncl) then
          f ⟨B.1, by
            change B.1 ∈ J.parts.filter fun A ↦ Disjoint A (univ.image outerIncl)
            exact mem_filter.2 ⟨B.2, hd⟩⟩
        else
          Sum.elim x z (Classical.choose (hexOuter hd))
      have heq :
          {y : Fin k → Fin N // J ≤ ker (Sum.elim x (Sum.elim y z))} ≃
            (middleLoopBlocks π σ → Fin N) :=
        { toFun := fun y B ↦
            have hBJ : B.1 ∈ J.parts := by
              have hmem : B.1 ∈ J.parts.filter fun A ↦ Disjoint A (univ.image outerIncl) := B.2
              exact (mem_filter.1 hmem).1
            (Sum.elim x (Sum.elim y.1 z)) (J.partRep hBJ)
          invFun := fun f ↦
            ⟨fun j ↦ valOf f ⟨J.part (Sum.inr (Sum.inl j)), J.part_mem.2 (mem_univ _)⟩, by
              have houter : ∀ u : Fin m ⊕ Fin n,
                  valOf f ⟨J.part (outerIncl u), J.part_mem.2 (mem_univ _)⟩ = Sum.elim x z u :=
                fun u ↦ by
                  have hmem : outerIncl u ∈ J.part (outerIncl u) := J.mem_part (mem_univ _)
                  have hnd : ¬ Disjoint (J.part (outerIncl u)) (univ.image outerIncl) :=
                    Finset.not_disjoint_iff.2 ⟨outerIncl u, hmem,
                      mem_image_of_mem outerIncl (mem_univ _)⟩
                  dsimp only [valOf]
                  rw [dite_eq_right hnd]
                  exact hbdry (J.part_mem.2 (mem_univ _))
                    (Classical.choose_spec (hexOuter hnd)) hmem
              have hfun : Sum.elim x (Sum.elim (fun j ↦
                    valOf f ⟨J.part (Sum.inr (Sum.inl j)), J.part_mem.2 (mem_univ _)⟩) z) =
                  fun w ↦ valOf f ⟨J.part w, J.part_mem.2 (mem_univ w)⟩ := by
                funext w
                rcases w with i | (j | l)
                · exact (houter (Sum.inl i)).symm
                · rfl
                · exact (houter (Sum.inr l)).symm
              rw [hfun]
              exact J.le_ker_comp_part (valOf f)⟩
          left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
            set w : ThreeRow m k n := Sum.inr (Sum.inl j)
            have hw : w ∈ J.part w := J.mem_part (mem_univ w)
            have hBw : J.part w ∈ J.parts := J.part_mem.2 (mem_univ w)
            dsimp only [valOf]
            split_ifs with hd
            · exact (apply_eq_apply_partRep_of_le_ker y.2 hBw hw).symm
            · have heqJ := le_ker_iff.1 y.2 (J.part w) hBw
                (outerIncl (Classical.choose (hexOuter hd)))
                (Classical.choose_spec (hexOuter hd)) w hw
              rcases hch : Classical.choose (hexOuter hd) with i | l <;>
                · rw [hch] at heqJ; exact heqJ
          right_inv := fun f ↦ funext fun B ↦ by
            have hBmem : B.1 ∈ J.parts.filter fun A ↦ Disjoint A (univ.image outerIncl) := B.2
            have hB : B.1 ∈ J.parts := (mem_filter.1 hBmem).1
            have hd : Disjoint B.1 (univ.image outerIncl) := (mem_filter.1 hBmem).2
            have hw : J.partRep hB ∈ B.1 := J.partRep_mem hB
            rcases hw_eq : J.partRep hB with i | (j | l)
            · rw [hw_eq] at hw
              exact False.elim (Finset.disjoint_left.1 hd hw
                (mem_image_of_mem outerIncl (mem_univ (Sum.inl i))))
            · dsimp only
              rw [hw_eq]
              dsimp only [Sum.elim_inr, Sum.elim_inl]
              have hpart : J.part (Sum.inr (Sum.inl j)) = B.1 := by
                rw [← hw_eq]; exact J.part_partRep hB
              have hsub :
                  (⟨J.part (Sum.inr (Sum.inl j)), J.part_mem.2 (mem_univ _)⟩ : J.parts) =
                    ⟨B.1, hB⟩ := Subtype.ext hpart
              rw [hsub]
              dsimp only [valOf]
              split_ifs
              rfl
            · rw [hw_eq] at hw
              exact False.elim (Finset.disjoint_left.1 hd hw
                (mem_image_of_mem outerIncl (mem_univ (Sum.inr l)))) }
      rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard, Nat.cast_pow]
  · rw [kroneckerInd_of_not_le R hxz, mul_zero]
    have hempty :
        (univ.filter fun y : Fin k → Fin N ↦
            jointPartition π σ ≤ ker (Sum.elim x (Sum.elim y z))) = ∅ := by
      rw [filter_eq_empty_iff]
      intro y _ hy
      apply hxz
      rw [le_ker_iff]
      intro B hB u hu v hv
      have hsame : (vcomp π σ).SameBlock u v := (sameBlock_iff _ u v).2 ⟨B, hB, hu, hv⟩
      have hsameJ : (jointPartition π σ).SameBlock (outerIncl u) (outerIncl v) :=
        (sameBlock_jointPartition_iff π σ _ _).2 ((sameBlock_vcomp_iff π σ u v).1 hsame)
      obtain ⟨BJ, hBJ, huJ, hvJ⟩ := (sameBlock_iff _ _ _).1 hsameJ
      have heq := le_ker_iff.1 hy BJ hBJ (outerIncl u) huJ (outerIncl v) hvJ
      rcases u with u | u <;> rcases v with v | v <;> simpa [outerIncl] using heq
    rw [hempty, card_empty, Nat.cast_zero]

end PartitionMatrix

section PartitionCategory

/-- A Banica–Speicher category of partitions is a bigraded family of subsets `D m n ⊆ TwoRow m n`
containing the identity strand and semicircle cap and closed under horizontal concatenation,
vertical composition, and upside-down involution. -/
structure IsPartitionCategory (D : ∀ m n : ℕ, Set (TwoRow m n)) : Prop where
  /-- The single vertical strand `idPartition 1` belongs to `D 1 1`. -/
  id_mem : idPartition 1 ∈ D 1 1
  /-- The semicircle cap `pairCap` belongs to `D 0 2`. -/
  pairCap_mem : pairCap ∈ D 0 2
  /-- Closure under horizontal concatenation. -/
  hconcat_mem : ∀ {m₁ n₁ m₂ n₂ : ℕ} {π : TwoRow m₁ n₁} {σ : TwoRow m₂ n₂},
    π ∈ D m₁ n₁ → σ ∈ D m₂ n₂ → hconcat π σ ∈ D (m₁ + m₂) (n₁ + n₂)
  /-- Closure under vertical composition. -/
  vcomp_mem : ∀ {m k n : ℕ} {π : TwoRow m k} {σ : TwoRow k n},
    π ∈ D m k → σ ∈ D k n → vcomp π σ ∈ D m n
  /-- Closure under upside-down involution. -/
  flip_mem : ∀ {m n : ℕ} {π : TwoRow m n}, π ∈ D m n → flip π ∈ D n m

/-- A classical category of partitions is a category of partitions additionally containing the
crossing swap `swapPartition ∈ D 2 2`. -/
structure IsClassicalPartitionCategory (D : ∀ m n : ℕ, Set (TwoRow m n)) : Prop extends
    IsPartitionCategory D where
  /-- The crossing swap `swapPartition` belongs to `D 2 2`. -/
  swap_mem : swapPartition ∈ D 2 2

/-- Bigraded family `P` of all two-row set partitions. -/
def allPartitions (m n : ℕ) : Set (TwoRow m n) := Set.univ

/-- Bigraded family `P_even` of two-row set partitions whose blocks all have even cardinality. -/
def evenPartitions (m n : ℕ) : Set (TwoRow m n) := {π | ∀ B ∈ π.parts, Even #B}

/-- Bigraded family `P_2` of two-row pair partitions (every block has cardinality `2`). -/
def pairPartitions (m n : ℕ) : Set (TwoRow m n) := {π | π.IsPairing}

/-- Every two-row partition belongs to `allPartitions`. -/
@[simp]
theorem mem_allPartitions (m n : ℕ) (π : TwoRow m n) : π ∈ allPartitions m n := by exact trivial

/-- Membership in `evenPartitions m n` means every block has even cardinality. -/
@[grind =]
theorem mem_evenPartitions_iff {m n : ℕ} (π : TwoRow m n) :
    π ∈ evenPartitions m n ↔ ∀ B ∈ π.parts, Even #B := by rfl

/-- Membership in `pairPartitions m n` means `π.IsPairing`. -/
@[grind =]
theorem mem_pairPartitions_iff {m n : ℕ} (π : TwoRow m n) :
    π ∈ pairPartitions m n ↔ π.IsPairing := by rfl

/-- The full family `allPartitions` forms a classical category of partitions. -/
theorem isClassicalPartitionCategory_allPartitions :
    IsClassicalPartitionCategory allPartitions where
  id_mem := mem_allPartitions _ _ _
  pairCap_mem := mem_allPartitions _ _ _
  hconcat_mem _ _ := mem_allPartitions _ _ _
  vcomp_mem _ _ := mem_allPartitions _ _ _
  flip_mem _ := mem_allPartitions _ _ _
  swap_mem := mem_allPartitions _ _ _

/-- The full family `allPartitions` of all two-row partitions forms a category of partitions. -/
theorem isPartitionCategory_allPartitions : IsPartitionCategory allPartitions :=
  isClassicalPartitionCategory_allPartitions.toIsPartitionCategory

private lemma card_mapBlock_swapSetEquiv {m n : ℕ} (A : Finset (Fin m ⊕ Fin n)) :
    #(mapBlock (swapSetEquiv m n) A) = #A := by
  have himg : mapBlock (swapSetEquiv m n) A = A.image (Equiv.sumComm (Fin m) (Fin n)) := by
    ext y
    simp only [mem_mapBlock, mem_image, swapSetEquiv]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨y.swap, by simpa using h, by simp⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨mem_univ _, by simpa using hx⟩⟩
  rw [himg, card_image_of_injective _ (Equiv.sumComm (Fin m) (Fin n)).injective]

private lemma forall_parts_hconcat (P : ℕ → Prop) {m₁ n₁ m₂ n₂ : ℕ}
    {π : TwoRow m₁ n₁} {σ : TwoRow m₂ n₂}
    (hπ : ∀ B ∈ π.parts, P #B) (hσ : ∀ B ∈ σ.parts, P #B) :
    ∀ B ∈ (hconcat π σ).parts, P #B := by
  intro B hB
  rcases mem_union.1 hB with hBL | hBR
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hBL; rw [card_map]; exact hπ A hA
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hBR; rw [card_map]; exact hσ A hA

private noncomputable def pairPartner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : _root_.Finpartition (univ : Finset ι)} (hP : P.IsPairing) (x : ι) : ι :=
  (P.part x).choose (· ≠ x) (hP.existsUnique_mem_part_ne (mem_univ x))

private lemma pairPartner_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : _root_.Finpartition (univ : Finset ι)} (hP : P.IsPairing) (x : ι) :
    pairPartner hP x ≠ x :=
  (Finset.choose_spec (· ≠ x) (P.part x) (hP.existsUnique_mem_part_ne (mem_univ x))).2

private lemma pairPartner_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : _root_.Finpartition (univ : Finset ι)} (hP : P.IsPairing) (x y : ι) :
    pairPartner hP x = y ↔ P.SameBlock x y ∧ y ≠ x := by
  rw [pairPartner, Finset.choose_eq_iff, ← sameBlock_iff_mem_part, sameBlock_comm]

private lemma pairPartner_sameBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : _root_.Finpartition (univ : Finset ι)} (hP : P.IsPairing) (x : ι) :
    P.SameBlock x (pairPartner hP x) :=
  ((pairPartner_eq_iff hP x (pairPartner hP x)).1 rfl).1

private lemma sameBlock_iff_eq_or_pairPartner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : _root_.Finpartition (univ : Finset ι)} (hP : P.IsPairing) (x y : ι) :
    P.SameBlock x y ↔ y = x ∨ y = pairPartner hP x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ((pairPartner_eq_iff hP x y).2 ⟨h, hyx⟩).symm
  · rintro (h | h)
    · rw [h]; exact P.sameBlock_refl (mem_univ x)
    · rw [h]; exact pairPartner_sameBlock hP x

/-- Upside-down involution `flip` preserves `IsPairing`. -/
theorem isPairing_flip {m n : ℕ} {π : TwoRow m n} (hπ : π.IsPairing) :
    (flip π).IsPairing := by
  rw [isPairing_iff] at hπ ⊢
  intro B hB
  rw [flip, mapSetEquiv_def] at hB
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  rw [card_mapBlock_swapSetEquiv]; exact hπ A hA

/-- Horizontal concatenation `hconcat` preserves `IsPairing`. -/
theorem isPairing_hconcat {m₁ n₁ m₂ n₂ : ℕ} {π : TwoRow m₁ n₁} {σ : TwoRow m₂ n₂}
    (hπ : π.IsPairing) (hσ : σ.IsPairing) : (hconcat π σ).IsPairing :=
  isPairing_iff.2 (forall_parts_hconcat (· = 2) (isPairing_iff.1 hπ) (isPairing_iff.1 hσ))

/-- Vertical composition `vcomp` preserves `IsPairing`. -/
theorem isPairing_vcomp {m k n : ℕ} {π : TwoRow m k} {σ : TwoRow k n}
    (hπ : π.IsPairing) (hσ : σ.IsPairing) : (vcomp π σ).IsPairing := by
  classical
  let V := (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin n)
  let α : V → V
    | Sum.inl u => Sum.inl (pairPartner hπ u)
    | Sum.inr v => Sum.inr (pairPartner hσ v)
  have hα_invol : Function.Involutive α := by
    rintro (u | v) <;> dsimp [α]
    · exact congrArg Sum.inl ((pairPartner_eq_iff hπ _ u).2
        ⟨(pairPartner_sameBlock hπ u).symm, (pairPartner_ne hπ u).symm⟩)
    · exact congrArg Sum.inr ((pairPartner_eq_iff hσ _ v).2
        ⟨(pairPartner_sameBlock hσ v).symm, (pairPartner_ne hσ v).symm⟩)
  have hα_ne : ∀ x : V, α x ≠ x := by
    rintro (u | v) h
    exacts [pairPartner_ne hπ u (Sum.inl.inj h), pairPartner_ne hσ v (Sum.inr.inj h)]
  let β : V → V
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  have hβ_invol : Function.Involutive β := by rintro ((i | j) | (j | l)) <;> rfl
  let outerQuad : Fin m ⊕ Fin n → V
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr l => Sum.inr (Sum.inr l)
  have houter_inj : Function.Injective outerQuad := by
    rintro (i | l) (i' | l') h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · nomatch h
    · nomatch h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))
  have hβ_fixed_iff : ∀ x : V, β x = x ↔ ∃ u : Fin m ⊕ Fin n, outerQuad u = x := by
    rintro ((i | j) | (j | l))
    · exact ⟨fun _ ↦ ⟨Sum.inl i, rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ False.elim (by cases h),
        fun ⟨u, hu⟩ ↦ False.elim (by rcases u with u | u <;> cases hu)⟩
    · exact ⟨fun h ↦ False.elim (by cases h),
        fun ⟨u, hu⟩ ↦ False.elim (by rcases u with u | u <;> cases hu)⟩
    · exact ⟨fun _ ↦ ⟨Sum.inr l, rfl⟩, fun _ ↦ rfl⟩
  let Rquad : V → V → Prop := Relation.EqvGen fun x y : V ↦ y = α x ∨ y = β x
  let proj : V → ThreeRow m k n
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  let lift : ThreeRow m k n → V
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  have hR_iff : ∀ u v : Fin m ⊕ Fin n,
      (vcomp π σ).SameBlock u v ↔ Rquad (outerQuad u) (outerQuad v) := by
    intro u v
    rw [sameBlock_vcomp_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · let S3 : Setoid (ThreeRow m k n) :=
        { r := fun a b ↦ Rquad (lift a) (lift b)
          iseqv := ⟨fun _ ↦ Relation.EqvGen.refl _, fun h ↦ Relation.EqvGen.symm _ _ h,
            fun h1 h2 ↦ Relation.EqvGen.trans _ _ _ h1 h2⟩ }
      have hle : jointSetoid π σ ≤ S3 := (jointSetoid_le_iff π σ S3).2
        ⟨fun u1 u2 hu ↦ by
          have hl : ∀ x : Fin m ⊕ Fin k, lift (topMidIncl x) = Sum.inl x := by
            rintro (i | j) <;> rfl
          change Rquad (lift (topMidIncl u1)) (lift (topMidIncl u2))
          rw [hl u1, hl u2]
          rcases (sameBlock_iff_eq_or_pairPartner hπ u1 u2).1 hu with rfl | rfl
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl),
         fun u1 u2 hu ↦ by
          have hl : ∀ x : Fin k ⊕ Fin n, Rquad (lift (midBotIncl x)) (Sum.inr x) := by
            rintro (j | l)
            · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
            · exact Relation.EqvGen.refl _
          have h12 : Rquad (Sum.inr u1) (Sum.inr u2) := by
            rcases (sameBlock_iff_eq_or_pairPartner hσ u1 u2).1 hu with rfl | rfl
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          exact Relation.EqvGen.trans _ _ _ (hl u1)
            (Relation.EqvGen.trans _ _ _ h12 (Relation.EqvGen.symm _ _ (hl u2)))⟩
      have h1 : lift (outerIncl u) = outerQuad u := by rcases u with i | l <;> rfl
      have h2 : lift (outerIncl v) = outerQuad v := by rcases v with i | l <;> rfl
      exact h1 ▸ h2 ▸ hle h
    · have hproj_R : ∀ x y : V, Rquad x y → jointSetoid π σ (proj x) (proj y) := by
        intro x y hxy
        induction hxy with
        | rel x y hr =>
          rcases hr with rfl | rfl
          · rcases x with u | v
            · have hp : proj (Sum.inl u) = topMidIncl u ∧
                  proj (α (Sum.inl u)) = topMidIncl (pairPartner hπ u) :=
                ⟨by rcases u with i | j <;> rfl,
                 by rcases h' : pairPartner hπ u with i | j <;> simp [α, h', proj, topMidIncl]⟩
              rw [hp.1, hp.2]
              exact jointSetoid_topMid π σ (pairPartner_sameBlock hπ u)
            · have hp : proj (Sum.inr v) = midBotIncl v ∧
                  proj (α (Sum.inr v)) = midBotIncl (pairPartner hσ v) :=
                ⟨by rcases v with j | l <;> rfl,
                 by rcases h' : pairPartner hσ v with j | l <;> simp [α, h', proj, midBotIncl]⟩
              rw [hp.1, hp.2]
              exact jointSetoid_midBot π σ (pairPartner_sameBlock hσ v)
          · have hpb : proj (β x) = proj x := by rcases x with ((i | j) | (j | l)) <;> rfl
            rw [hpb]
        | refl _ => exact (jointSetoid π σ).refl' _
        | symm _ _ _ h => exact (jointSetoid π σ).symm' h
        | trans _ _ _ _ _ h1 h2 => exact (jointSetoid π σ).trans' h1 h2
      have hp1 : proj (outerQuad u) = outerIncl u := by rcases u with i | l <;> rfl
      have hp2 : proj (outerQuad v) = outerIncl v := by rcases v with i | l <;> rfl
      exact hp1 ▸ hp2 ▸ hproj_R _ _ h
  let φ : V → V := fun x ↦ α (β x)
  have hφ_inj : Function.Injective φ := hα_invol.injective.comp hβ_invol.injective
  have hφ_iter_conj : ∀ (r : ℕ) (x : V), (φ^[r]) (β ((φ^[r]) x)) = β x := by
    intro r x
    induction r with
    | zero => rfl
    | succ r ih =>
      have hconj : ∀ y : V, φ (β (φ y)) = β y := fun y ↦ by dsimp [φ]; rw [hβ_invol, hα_invol]
      rw [Function.iterate_succ_apply φ r, Function.iterate_succ_apply' φ r x, hconj, ih]
  rw [isPairing_iff]
  intro B hB
  obtain ⟨u, huB⟩ := (vcomp π σ).nonempty_of_mem_parts hB
  let x0 : V := outerQuad u
  have hx0_fix : β x0 = x0 := (hβ_fixed_iff x0).2 ⟨u, rfl⟩
  have hex_per : ∃ L : ℕ, 0 < L ∧ (φ^[L]) x0 = x0 := by
    have hnot : ¬ Function.Injective (fun n : ℕ ↦ (φ^[n]) x0) := not_injective_infinite_finite _
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, Function.Injective.iterate hφ_inj a ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hab.symm
  let L := Nat.find hex_per
  have hL_pos : 0 < L := (Nat.find_spec hex_per).1
  have hL_eq : (φ^[L]) x0 = x0 := (Nat.find_spec hex_per).2
  have hL_min : ∀ r : ℕ, 0 < r → r < L → (φ^[r]) x0 ≠ x0 :=
    fun r hr1 hr2 h ↦ Nat.find_min hex_per hr2 ⟨hr1, h⟩
  have hβ_iter : ∀ r : ℕ, r ≤ L → β ((φ^[r]) x0) = (φ^[L - r]) x0 := fun r hr ↦ by
    apply Function.Injective.iterate hφ_inj r
    rw [hφ_iter_conj r x0, hx0_fix, ← Function.iterate_add_apply, Nat.add_sub_cancel' hr, hL_eq]
  have hL_even : Even L := by
    by_contra hodd
    obtain ⟨h, _⟩ := Nat.not_even_iff_odd.1 hodd
    have hL_sub : L - h = h + 1 := by omega
    have heq := hβ_iter h (by omega)
    rw [hL_sub, Function.iterate_succ_apply'] at heq
    exact hα_ne (β ((φ^[h]) x0)) heq.symm
  obtain ⟨h, hL_even_eq⟩ := hL_even
  have hh_pos : 0 < h := by omega
  let y0 : V := (φ^[h]) x0
  have hy0_fix : β y0 = y0 := by
    have heq := hβ_iter h (by omega)
    rwa [show L - h = h by omega] at heq
  obtain ⟨v, hv⟩ := (hβ_fixed_iff y0).1 hy0_fix
  have hvu : v ≠ u := fun h' ↦
    hL_min h hh_pos (by omega) (by simpa [y0, x0, h'] using hv.symm)
  have hR_iter : ∀ r : ℕ, Rquad x0 ((φ^[r]) x0) := fun r ↦ by
    induction r with
    | zero => exact Relation.EqvGen.refl _
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  have hmod : ∀ r : ℕ, (φ^[r]) x0 = (φ^[r % L]) x0 := fun r ↦ by
    have hmul : ∀ q : ℕ, (φ^[L * q]) x0 = x0 := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hL_eq]
    conv_lhs => rw [(Nat.div_add_mod r L).symm, add_comm, Function.iterate_add_apply, hmul]
  let inOrb : V → Prop := fun z ↦ ∃ r < L, z = (φ^[r]) x0
  have hin_β : ∀ z : V, inOrb z → inOrb (β z) := by
    rintro z ⟨r, hr, rfl⟩
    exact ⟨(L - r) % L, Nat.mod_lt _ hL_pos, by rw [hβ_iter r hr.le, hmod (L - r)]⟩
  have hin_α : ∀ z : V, inOrb z → inOrb (α z) := fun z hz ↦ by
    obtain ⟨r, hr, hzr⟩ := hin_β z hz
    have hαβ : α z = φ (β z) := by dsimp [φ]; rw [hβ_invol]
    exact ⟨(r + 1) % L, Nat.mod_lt _ hL_pos,
      by rw [hαβ, hzr, ← Function.iterate_succ_apply' φ r x0, hmod (r + 1)]⟩
  have hR_orb : ∀ x y : V, Rquad x y → (inOrb x ↔ inOrb y) := fun x y hxy ↦ by
    induction hxy with
    | rel x y hr =>
      rcases hr with rfl | rfl
      · exact ⟨hin_α x, fun hz ↦ by simpa only [hα_invol x] using hin_α (α x) hz⟩
      · exact ⟨hin_β x, fun hz ↦ by simpa only [hβ_invol x] using hin_β (β x) hz⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hB_eq : B = {u, v} := by
    ext w
    rw [mem_insert, mem_singleton, ← (vcomp π σ).part_eq_of_mem hB huB,
      ← sameBlock_iff_mem_part, sameBlock_comm, hR_iff]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hwr⟩ := (hR_orb x0 (outerQuad w) hw).1 ⟨0, hL_pos, rfl⟩
      have hfix_w : β ((φ^[r]) x0) = (φ^[r]) x0 := hwr ▸ (hβ_fixed_iff _).2 ⟨w, rfl⟩
      rw [hβ_iter r hr.le] at hfix_w
      by_cases hr0 : r = 0
      · subst hr0; exact Or.inl (houter_inj hwr)
      · have h_half : r = h := by
          have hstep : ∀ s t : ℕ, 0 < s → s < L → s ≤ t → t < L →
              (φ^[s]) x0 = (φ^[t]) x0 → s = t := fun s t hs _ hle ht heq ↦ by
            by_contra hne
            have hsub : (φ^[t - s]) x0 = x0 := hφ_inj.iterate s
              (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]; exact heq.symm)
            exact hL_min (t - s) (by omega) (by omega) hsub
          rcases le_total r (L - r) with hle | hle
          · have := hstep r (L - r) (by omega) hr hle (by omega) hfix_w.symm; omega
          · have := hstep (L - r) r (by omega) (by omega) hle hr hfix_w; omega
        subst h_half
        exact Or.inr (houter_inj (hwr.trans hv.symm))
    · rintro (rfl | rfl)
      · exact Relation.EqvGen.refl _
      · rw [hv]; exact hR_iter h
  rw [hB_eq, card_pair hvu.symm]

/-- The family `pairPartitions` (`P_2`) of two-row pair partitions forms a classical category of
partitions. -/
theorem isClassicalPartitionCategory_pairPartitions :
    IsClassicalPartitionCategory pairPartitions where
  id_mem := by
    rw [mem_pairPartitions_iff, isPairing_iff]
    intro B hB; obtain ⟨u, rfl⟩ := mem_parts_ker_iff.1 hB
    rcases u with i | i <;> fin_cases i <;> decide
  pairCap_mem := by
    rw [mem_pairPartitions_iff, isPairing_iff]
    intro B hB; rw [mem_singleton.1 (parts_top_subset (univ : Finset (Fin 0 ⊕ Fin 2)) hB)]; decide
  hconcat_mem hπ hσ := isPairing_hconcat hπ hσ
  vcomp_mem hπ hσ := isPairing_vcomp hπ hσ
  flip_mem hπ := isPairing_flip hπ
  swap_mem := by
    rw [mem_pairPartitions_iff, isPairing_iff]
    intro B hB; obtain ⟨u, rfl⟩ := mem_parts_ker_iff.1 hB
    rcases u with i | i <;> fin_cases i <;> decide

/-- The family `pairPartitions` (`P_2`) forms a category of partitions. -/
theorem isPartitionCategory_pairPartitions : IsPartitionCategory pairPartitions :=
  isClassicalPartitionCategory_pairPartitions.toIsPartitionCategory

private lemma even_sum_blocks_of_saturated {α : Type*} [Fintype α] [DecidableEq α]
    {P : _root_.Finpartition (univ : Finset α)} (hP : ∀ B ∈ P.parts, Even #B)
    (S : Finset α) (hS : ∀ u ∈ S, ∀ v : α, P.SameBlock u v → v ∈ S) :
    Even #S := by
  have hbi : S = (P.parts.filter fun B ↦ B ⊆ S).biUnion id := by
    ext u; simp only [mem_biUnion, mem_filter, id_eq]
    exact ⟨fun hu ↦ ⟨P.part u, ⟨P.part_mem.2 (mem_univ u), fun v hv ↦ hS u hu v
        ((sameBlock_iff _ u v).2 ⟨P.part u, P.part_mem.2 (mem_univ u), P.mem_part (mem_univ u),
          hv⟩)⟩, P.mem_part (mem_univ u)⟩,
      fun ⟨B, ⟨_, hBS⟩, huB⟩ ↦ hBS huB⟩
  have hdisj :
      (↑(P.parts.filter fun B ↦ B ⊆ S) : Set (Finset α)).PairwiseDisjoint id :=
    fun A hA B hB hAB ↦ P.disjoint (mem_filter.1 hA).1 (mem_filter.1 hB).1 hAB
  rw [hbi, card_biUnion hdisj]
  exact Finset.even_sum _ fun B hB ↦ hP B (mem_filter.1 hB).1

private lemma isPairing_mem_evenPartitions {m n : ℕ} {π : TwoRow m n}
    (hπ : π ∈ pairPartitions m n) : π ∈ evenPartitions m n :=
  fun B hB ↦ by rw [isPairing_iff.1 ((mem_pairPartitions_iff π).1 hπ) B hB]; exact even_two

/-- The family `evenPartitions` of two-row partitions with all blocks of even size forms a
classical category of partitions. -/
theorem isClassicalPartitionCategory_evenPartitions :
    IsClassicalPartitionCategory evenPartitions where
  id_mem := isPairing_mem_evenPartitions isClassicalPartitionCategory_pairPartitions.id_mem
  pairCap_mem :=
    isPairing_mem_evenPartitions isClassicalPartitionCategory_pairPartitions.pairCap_mem
  swap_mem := isPairing_mem_evenPartitions isClassicalPartitionCategory_pairPartitions.swap_mem
  hconcat_mem hπ hσ := forall_parts_hconcat Even hπ hσ
  vcomp_mem := by
    classical
    intro m k n π σ hπ hσ
    rw [mem_evenPartitions_iff] at hπ hσ ⊢
    intro A hA
    obtain ⟨u₀, hu₀⟩ := (vcomp π σ).nonempty_of_mem_parts hA
    let J := jointPartition π σ
    let C := J.part (outerIncl u₀)
    have hA_eq : A = univ.filter (fun u : Fin m ⊕ Fin n ↦ outerIncl u ∈ C) := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      have hmemA : u ∈ A ↔ (vcomp π σ).SameBlock u u₀ := by
        rw [← (vcomp π σ).part_eq_of_mem hA hu₀, ← sameBlock_iff_mem_part]
      have hmemC : outerIncl u ∈ C ↔ J.SameBlock (outerIncl u) (outerIncl u₀) :=
        (sameBlock_iff_mem_part J (outerIncl u) (outerIncl u₀)).symm
      rw [hmemA, hmemC, sameBlock_vcomp_iff, sameBlock_jointPartition_iff]
    let S₁ : Finset (Fin m ⊕ Fin k) := univ.filter fun u ↦ topMidIncl u ∈ C
    let S₂ : Finset (Fin k ⊕ Fin n) := univ.filter fun u ↦ midBotIncl u ∈ C
    have hS₁ : Even #S₁ := even_sum_blocks_of_saturated hπ S₁ fun u hu v huv ↦ by
      simp only [S₁, mem_filter, mem_univ, true_and] at hu ⊢
      rw [← sameBlock_iff_mem_part J, sameBlock_jointPartition_iff] at hu ⊢
      exact Setoid.trans' _ (jointSetoid_topMid π σ huv.symm) hu
    have hS₂ : Even #S₂ := even_sum_blocks_of_saturated hσ S₂ fun u hu v huv ↦ by
      simp only [S₂, mem_filter, mem_univ, true_and] at hu ⊢
      rw [← sameBlock_iff_mem_part J, sameBlock_jointPartition_iff] at hu ⊢
      exact Setoid.trans' _ (jointSetoid_midBot π σ huv.symm) hu
    let cTop := #(univ.filter fun i : Fin m ↦ (Sum.inl i : ThreeRow m k n) ∈ C)
    let cMid := #(univ.filter fun j : Fin k ↦ (Sum.inr (Sum.inl j) : ThreeRow m k n) ∈ C)
    let cBot := #(univ.filter fun l : Fin n ↦ (Sum.inr (Sum.inr l) : ThreeRow m k n) ∈ C)
    have hcard_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) [DecidablePred p],
        #(univ.filter p) =
          #(univ.filter fun a ↦ p (Sum.inl a)) + #(univ.filter fun b ↦ p (Sum.inr b)) := by
      intro α β _ _ p _; simp only [card_filter, Fintype.sum_sum_type]
    have hcardA : #A = cTop + cBot := by rw [hA_eq, hcard_sum]; rfl
    have hcardS₁ : #S₁ = cTop + cMid := by rw [hcard_sum]; rfl
    have hcardS₂ : #S₂ = cMid + cBot := by rw [hcard_sum]; rfl
    rw [hcardS₁] at hS₁; rw [hcardS₂] at hS₂; rw [hcardA]
    obtain ⟨r₁, hr₁⟩ := hS₁; obtain ⟨r₂, hr₂⟩ := hS₂
    exact ⟨r₁ + r₂ - cMid, by omega⟩
  flip_mem := by
    intro m n π hπ B hB
    rw [flip, mapSetEquiv_def] at hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rw [card_mapBlock_swapSetEquiv]; exact hπ A hA

/-- The family `evenPartitions` forms a category of partitions. -/
theorem isPartitionCategory_evenPartitions : IsPartitionCategory evenPartitions :=
  isClassicalPartitionCategory_evenPartitions.toIsPartitionCategory

/-- Strict inclusion `evenPartitions 1 1 ≠ allPartitions 1 1` witnessed by the discrete singleton
partition `⊥`. -/
theorem evenPartitions_ne_allPartitions :
    evenPartitions 1 1 ≠ allPartitions 1 1 := by
  intro h
  have hbot : (⊥ : TwoRow 1 1) ∈ evenPartitions 1 1 := h.symm ▸ mem_allPartitions 1 1 ⊥
  have hmem : ({Sum.inl (0 : Fin 1)} : Finset (Fin 1 ⊕ Fin 1)) ∈ (⊥ : TwoRow 1 1).parts :=
    mem_bot_iff.2 ⟨Sum.inl 0, mem_univ _, rfl⟩
  have hev := (mem_evenPartitions_iff ⊥).1 hbot _ hmem
  simp at hev

end PartitionCategory

end TwoRow

end

end PaperLib.Finpartition
