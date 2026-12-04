module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Set.Countable

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive Collections, Finitely Supported Sumsets, and Contractions

This module develops finitely supported direct sumset decompositions (`Set.IsAdditiveSystem`) over
arbitrary additive commutative monoids, indexed family sumset equivalences, single-subset
contractions, and partition contractions.

## Main declarations

- `Set.IsAdditiveCollection`, `Set.isAdditiveCollection_def`, `Set.isAdditiveCollection_iff`:
  countable collections of subsets containing `0` and a nonzero element.
- `Set.sumset`, `Set.sumset_def`, `Set.mem_sumset_iff`, `Set.zero_mem_sumset`,
  `Set.subset_sumset_of_mem`, `Set.sumset_mono`, `Set.sumset_empty`, `Set.sumset_singleton`,
  `Set.sumset_insert_of_notMem`, `Set.sumset_pair`: finitely supported sumsets `∑ 𝒜`.
- `Set.IsDirectSumset`, `Set.isDirectSumset_def`, `Set.isDirectSumset_iff`,
  `Set.isDirectSumset_empty`, `Set.isDirectSumset_singleton`, `Set.IsDirectSumset.mono`,
  `Set.isDirectSumset_insert_of_notMem`, `Set.isDirectSumset_pair_iff`,
  `Set.inter_eq_singleton_zero_of_isDirectSumset_pair`: directness (unique representation).
- `Set.IsAdditiveSystem`, `Set.isAdditiveSystem_def`, `Set.isAdditiveSystem_iff`,
  `Set.isAdditiveSystem_univ_singleton`: additive systems covering `M`.
- `Set.indexedSumset`, `Set.IsDirectIndexedSumset`, `Set.IsDirectIndexedSumset.injective`,
  `Set.indexedSumset_eq_sumset_range`, `Set.isDirectIndexedSumset_iff_isDirectSumset_range`,
  `Set.isAdditiveSystem_range_of_indexed`: indexed family direct sumset equivalences.
- `Set.contraction`, `Set.contraction_def`, `Set.mem_contraction_iff`, `Set.sumset_contraction`,
  `Set.IsDirectSumset.sumset_contraction`, `Set.IsDirectSumset.contraction`,
  `Set.IsAdditiveSystem.contraction`: single-subset contractions.
- `Set.IsPartitionContraction`, `Set.isPartitionContraction_def`,
  `Set.isPartitionContraction_iff`, `Set.IsPartitionContraction.refl`,
  `Set.IsPartitionContraction.of_contraction`,
  `Set.IsPartitionContraction.of_contraction_of_isDirectSumset`,
  `Set.IsPartitionContraction.isAdditiveCollection`, `Set.IsPartitionContraction.sumset_eq`,
  `Set.IsPartitionContraction.isDirectSumset`, `Set.IsPartitionContraction.isAdditiveSystem`:
  partition contractions and preservation of additive systems.
-/


@[expose] public section

namespace Set

/-! ### 1. Additive collections, finitely supported sumsets, and direct sumsets -/

section BasicSumset

variable {M : Type*} [AddCommMonoid M]

private def subEmb {α : Type*} {s t : Set α} (h : s ⊆ t) : s ↪ t :=
  ⟨fun x ↦ ⟨x.1, h x.2⟩, fun x y hxy ↦ by cases x; cases y; simpa using hxy⟩

private lemma single_mem_subtype {𝒜 : Set (Set M)} (h0 : ∀ B ∈ 𝒜, (0 : M) ∈ B)
    {A : Set M} (hA : A ∈ 𝒜) {a : M} (ha : a ∈ A) (B : 𝒜) :
    (Finsupp.single ⟨A, hA⟩ a) B ∈ (B : Set M) := by
  classical
  rcases eq_or_ne B ⟨A, hA⟩ with rfl | hB
  · simpa using ha
  · rw [Finsupp.single_eq_of_ne hB]; exact h0 B.1 B.2

/-- A collection `𝒜` of subsets of `M` is an *additive collection* if `𝒜` is countable and every
`A ∈ 𝒜` contains `0` and at least one nonzero element. -/
def IsAdditiveCollection (𝒜 : Set (Set M)) : Prop :=
  𝒜.Countable ∧ ∀ A ∈ 𝒜, (0 : M) ∈ A ∧ ∃ a ∈ A, a ≠ 0

/-- Definitional equivalence unfolding `Set.IsAdditiveCollection`. -/
theorem isAdditiveCollection_def (𝒜 : Set (Set M)) :
    IsAdditiveCollection 𝒜 ↔ 𝒜.Countable ∧ ∀ A ∈ 𝒜, (0 : M) ∈ A ∧ ∃ a ∈ A, a ≠ 0 := Iff.rfl

/-- Characterization of `Set.IsAdditiveCollection`. -/
theorem isAdditiveCollection_iff (𝒜 : Set (Set M)) :
    IsAdditiveCollection 𝒜 ↔ 𝒜.Countable ∧ ∀ A ∈ 𝒜, (0 : M) ∈ A ∧ ∃ a ∈ A, a ≠ 0 := Iff.rfl

/-- Every additive collection is countable. -/
theorem IsAdditiveCollection.countable {𝒜 : Set (Set M)} (h : IsAdditiveCollection 𝒜) :
    𝒜.Countable := h.1

/-- Every set in an additive collection contains `0`. -/
theorem IsAdditiveCollection.zero_mem {𝒜 : Set (Set M)} (h : IsAdditiveCollection 𝒜) {A : Set M}
    (hA : A ∈ 𝒜) : (0 : M) ∈ A := (h.2 A hA).1

/-- Every set in an additive collection contains at least one nonzero element. -/
theorem IsAdditiveCollection.exists_ne_zero {𝒜 : Set (Set M)} (h : IsAdditiveCollection 𝒜)
    {A : Set M} (hA : A ∈ 𝒜) : ∃ a ∈ A, a ≠ 0 := (h.2 A hA).2

/-- The empty collection is vacuously an additive collection. -/
@[simp]
theorem isAdditiveCollection_empty : IsAdditiveCollection (∅ : Set (Set M)) :=
  ⟨Set.countable_empty, fun _ h ↦ h.elim⟩

/-- A singleton `{A}` is an additive collection iff `0 ∈ A` and `A` contains a nonzero element. -/
@[simp]
theorem isAdditiveCollection_singleton_iff (A : Set M) :
    IsAdditiveCollection ({A} : Set (Set M)) ↔ (0 : M) ∈ A ∧ ∃ a ∈ A, a ≠ 0 := by
  simp [isAdditiveCollection_def]

/-- Any subcollection of an additive collection is an additive collection. -/
theorem IsAdditiveCollection.mono {𝒜₁ 𝒜₂ : Set (Set M)} (hsub : 𝒜₁ ⊆ 𝒜₂)
    (h : IsAdditiveCollection 𝒜₂) : IsAdditiveCollection 𝒜₁ :=
  ⟨h.1.mono hsub, fun A hA ↦ h.2 A (hsub hA)⟩

/-- Inserting a subset containing `0` and a nonzero element preserves `Set.IsAdditiveCollection`. -/
theorem IsAdditiveCollection.insert {𝒜 : Set (Set M)} {A : Set M} (h : IsAdditiveCollection 𝒜)
    (h0 : (0 : M) ∈ A) (hne : ∃ a ∈ A, a ≠ 0) : IsAdditiveCollection (insert A 𝒜) :=
  ⟨h.1.insert A, fun B hB ↦ by rcases hB with rfl | hB; exacts [⟨h0, hne⟩, h.2 B hB]⟩

/-- The *finitely supported sumset* of a collection `𝒜` of subsets of `M`. -/
def sumset (𝒜 : Set (Set M)) : Set M :=
  { n : M | ∃ f : 𝒜 →₀ M, (∀ A : 𝒜, f A ∈ (A : Set M)) ∧ f.sum (fun _ x ↦ x) = n }

/-- Definitional unfolding of `Set.sumset`. -/
theorem sumset_def (𝒜 : Set (Set M)) :
    sumset 𝒜 =
      { n : M | ∃ f : 𝒜 →₀ M, (∀ A : 𝒜, f A ∈ (A : Set M)) ∧ f.sum (fun _ x ↦ x) = n } := rfl

/-- Membership characterization for `Set.sumset 𝒜`. -/
@[simp]
theorem mem_sumset_iff {𝒜 : Set (Set M)} {n : M} :
    n ∈ sumset 𝒜 ↔ ∃ f : 𝒜 →₀ M, (∀ A : 𝒜, f A ∈ (A : Set M)) ∧ f.sum (fun _ x ↦ x) = n :=
  Iff.rfl

/-- If every set in `𝒜` contains `0`, then `0` belongs to `Set.sumset 𝒜`. -/
theorem zero_mem_sumset {𝒜 : Set (Set M)} (h0 : ∀ A ∈ 𝒜, (0 : M) ∈ A) : (0 : M) ∈ sumset 𝒜 :=
  ⟨0, fun A ↦ h0 A.1 A.2, Finsupp.sum_zero_index⟩

private lemma liftFinsupp_mem {𝒜₁ 𝒜₂ : Set (Set M)} (hsub : 𝒜₁ ⊆ 𝒜₂)
    (h0 : ∀ B ∈ 𝒜₂, (0 : M) ∈ B) {f : 𝒜₁ →₀ M} (hf : ∀ A : 𝒜₁, f A ∈ (A : Set M))
    (B : 𝒜₂) : (f.embDomain (subEmb hsub)) B ∈ (B : Set M) := by
  by_cases hB : B ∈ Set.range (subEmb hsub)
  · rcases hB with ⟨A, rfl⟩; rw [Finsupp.embDomain_apply_self]; exact hf A
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hB]; exact h0 B.1 B.2

/-- Every member `A ∈ 𝒜` is contained in `Set.sumset 𝒜` when all sets in `𝒜` contain `0`. -/
theorem subset_sumset_of_mem {𝒜 : Set (Set M)} (h0 : ∀ B ∈ 𝒜, (0 : M) ∈ B) {A : Set M}
    (hA : A ∈ 𝒜) : A ⊆ sumset 𝒜 := fun _ ha ↦
  ⟨Finsupp.single ⟨A, hA⟩ _, single_mem_subtype h0 hA ha, Finsupp.sum_single_index rfl⟩

/-- Monotonicity of `Set.sumset` with respect to subcollections when all sets contain `0`. -/
theorem sumset_mono {𝒜₁ 𝒜₂ : Set (Set M)} (hsub : 𝒜₁ ⊆ 𝒜₂) (h0 : ∀ B ∈ 𝒜₂, (0 : M) ∈ B) :
    sumset 𝒜₁ ⊆ sumset 𝒜₂ := fun _ ⟨f, hf, hfx⟩ ↦
  ⟨f.embDomain (subEmb hsub), liftFinsupp_mem hsub h0 hf, Finsupp.sum_embDomain.trans hfx⟩

/-- The sumset of the empty collection is `{0}`. -/
@[simp]
theorem sumset_empty : sumset (∅ : Set (Set M)) = {0} := by
  ext x; simp only [mem_sumset_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨f, _, hf⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, fun A ↦ A.2.elim, Finsupp.sum_zero_index⟩⟩
  rw [Subsingleton.elim f 0, Finsupp.sum_zero_index] at hf; exact hf.symm

/-- The sumset of a singleton `{A}` is `A`. -/
@[simp]
theorem sumset_singleton (A : Set M) : sumset ({A} : Set (Set M)) = A := by
  ext x; simp only [mem_sumset_iff]
  let a₀ : ({A} : Set (Set M)) := ⟨A, rfl⟩
  refine ⟨fun ⟨f, hf, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hsum : f.sum (fun _ y ↦ y) = f a₀ :=
      Finsupp.sum_eq_single (g := fun _ y ↦ y) a₀
        (fun B _ hBA ↦ (hBA (Subsingleton.elim B _)).elim) (fun _ ↦ rfl)
    exact hx ▸ hsum ▸ hf a₀
  · refine ⟨Finsupp.single a₀ x, fun B ↦ ?_, Finsupp.sum_single_index rfl⟩
    rw [Subsingleton.elim B a₀, Finsupp.single_eq_same]; exact hx

private lemma insertFinsupp_split {𝒜 : Set (Set M)} {A : Set M} (hnot : A ∉ 𝒜)
    (f : (insert A 𝒜 : Set (Set M)) →₀ M) :
    let a₀ : (insert A 𝒜 : Set (Set M)) := ⟨A, Set.mem_insert A 𝒜⟩
    let inc := subEmb (Set.subset_insert A 𝒜)
    let g : 𝒜 →₀ M := f.comapDomain inc inc.injective.injOn
    f = Finsupp.single a₀ (f a₀) + g.embDomain inc ∧
      f.sum (fun _ x ↦ x) = f a₀ + g.sum (fun _ x ↦ x) := by
  classical
  intro a₀ inc g
  have ha₀_not : a₀ ∉ Set.range inc := by
    rintro ⟨B, hB⟩; have hBA : B.1 = A := congrArg Subtype.val hB; exact hnot (hBA ▸ B.2)
  have heq : f = Finsupp.single a₀ (f a₀) + g.embDomain inc := by
    ext X
    rcases eq_or_ne X a₀ with rfl | hXa
    · simp [Finsupp.embDomain_of_notMem_range _ _ _ ha₀_not]
    · have hX𝒜 : X.1 ∈ 𝒜 := X.2.resolve_left (fun h ↦ hXa (Subtype.ext h))
      have hX_eq : X = inc ⟨X.1, hX𝒜⟩ := Subtype.ext rfl
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hXa, zero_add, hX_eq,
        Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
  refine ⟨heq, ?_⟩
  conv_lhs => rw [heq]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
    Finsupp.sum_embDomain]

private lemma insertFinsupp_mem {𝒜 : Set (Set M)} {A : Set M} (hnot : A ∉ 𝒜)
    {a : M} (ha : a ∈ A) {g : 𝒜 →₀ M} (hg : ∀ B : 𝒜, g B ∈ (B : Set M)) :
    let a₀ : (insert A 𝒜 : Set (Set M)) := ⟨A, Set.mem_insert A 𝒜⟩
    let inc := subEmb (Set.subset_insert A 𝒜)
    ∀ X : (insert A 𝒜 : Set (Set M)), (Finsupp.single a₀ a + g.embDomain inc) X ∈ X.1 := by
  classical
  intro a₀ inc X
  have ha₀_not : a₀ ∉ Set.range inc := by
    rintro ⟨B, hB⟩; have hBA : B.1 = A := congrArg Subtype.val hB; exact hnot (hBA ▸ B.2)
  rcases eq_or_ne X a₀ with rfl | hXa
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.embDomain_of_notMem_range _ _ _ ha₀_not, add_zero]
    exact ha
  · have hX𝒜 : X.1 ∈ 𝒜 := X.2.resolve_left (fun h ↦ hXa (Subtype.ext h))
    have hX_eq : X = inc ⟨X.1, hX𝒜⟩ := Subtype.ext rfl
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hXa, zero_add, hX_eq,
      Finsupp.embDomain_apply_self]
    exact hg ⟨X.1, hX𝒜⟩

/-- Splitting formula for `Set.sumset (insert A 𝒜)` when `A ∉ 𝒜`. -/
theorem sumset_insert_of_notMem {𝒜 : Set (Set M)} {A : Set M} (_h0A : (0 : M) ∈ A)
    (_h0𝒜 : ∀ B ∈ 𝒜, (0 : M) ∈ B) (hnot : A ∉ 𝒜) :
    sumset (insert A 𝒜) = { x : M | ∃ a ∈ A, ∃ y ∈ sumset 𝒜, a + y = x } := by
  ext x; simp only [mem_sumset_iff, Set.mem_ofPred_eq]
  let a₀ : (insert A 𝒜 : Set (Set M)) := ⟨A, Set.mem_insert A 𝒜⟩
  let inc := subEmb (Set.subset_insert A 𝒜)
  refine ⟨fun ⟨f, hf, hx⟩ ↦ ⟨f a₀, hf a₀, _,
      ⟨f.comapDomain inc inc.injective.injOn, fun B ↦ hf (inc B), rfl⟩,
      by rw [← (insertFinsupp_split hnot f).2, hx]⟩,
    fun ⟨a, ha, y, ⟨g, hg, hy⟩, hxy⟩ ↦
      ⟨Finsupp.single a₀ a + g.embDomain inc, insertFinsupp_mem hnot ha hg, by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_embDomain, hy, hxy]⟩⟩

/-- Binary sumset formula for a pair `{A, B}` of distinct subsets. -/
theorem sumset_pair {A B : Set M} (hAB : A ≠ B) :
    sumset ({A, B} : Set (Set M)) = { x : M | ∃ a ∈ A, ∃ b ∈ B, a + b = x } := by
  classical
  ext x; simp only [mem_sumset_iff, Set.mem_ofPred_eq]
  let a₀ : ({A, B} : Set (Set M)) := ⟨A, by simp⟩
  let b₀ : ({A, B} : Set (Set M)) := ⟨B, by simp⟩
  have hne : a₀ ≠ b₀ := fun h ↦ hAB (congrArg Subtype.val h)
  refine ⟨fun ⟨f, hf, hx⟩ ↦ ⟨f a₀, hf a₀, f b₀, hf b₀, ?_⟩,
      fun ⟨a, ha, b, hb, hxy⟩ ↦ ⟨Finsupp.single a₀ a + Finsupp.single b₀ b, fun X ↦ ?_, ?_⟩⟩
  · have hsum : f.sum (fun _ y ↦ y) = f a₀ + f b₀ := by
      rw [← Finsupp.add_sum_erase' f a₀ (fun _ y ↦ y) (fun _ ↦ rfl)]; congr 1
      refine (Finsupp.sum_eq_single (f := Finsupp.erase a₀ f) (N := M) (g := fun _ y ↦ y) b₀
        (fun X hX hXb ↦ ?_) (fun _ ↦ rfl)).trans (Finsupp.erase_ne hne.symm)
      have hXa : X ≠ a₀ := fun h ↦ by subst h; simp at hX
      rcases X.2 with h1 | h1
      · exact (hXa (Subtype.ext h1)).elim
      · exact (hXb (Subtype.ext h1)).elim
    rw [← hsum, hx]
  · rcases X.2 with h1 | h1
    · have hXa : X = a₀ := Subtype.ext h1; subst hXa
      simpa [Finsupp.single_eq_of_ne hne] using ha
    · have hXb : X = b₀ := Subtype.ext h1; subst hXb
      simpa [Finsupp.single_eq_of_ne hne.symm] using hb
  · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hxy]

/-- A sumset `sumset 𝒜` is *direct* if summation is injective on valid finitely supported maps. -/
def IsDirectSumset (𝒜 : Set (Set M)) : Prop :=
  Set.InjOn (fun f : 𝒜 →₀ M ↦ f.sum (fun _ x ↦ x)) { f : 𝒜 →₀ M | ∀ A : 𝒜, f A ∈ (A : Set M) }

/-- Definitional unfolding of `Set.IsDirectSumset`. -/
theorem isDirectSumset_def (𝒜 : Set (Set M)) :
    IsDirectSumset 𝒜 ↔
      Set.InjOn (fun f : 𝒜 →₀ M ↦ f.sum (fun _ x ↦ x))
        { f : 𝒜 →₀ M | ∀ A : 𝒜, f A ∈ (A : Set M) } := Iff.rfl

/-- Explicit injectivity characterization of `Set.IsDirectSumset`. -/
theorem isDirectSumset_iff (𝒜 : Set (Set M)) :
    IsDirectSumset 𝒜 ↔
      ∀ f₁ f₂ : 𝒜 →₀ M, (∀ A : 𝒜, f₁ A ∈ (A : Set M)) → (∀ A : 𝒜, f₂ A ∈ (A : Set M)) →
        f₁.sum (fun _ x ↦ x) = f₂.sum (fun _ x ↦ x) → f₁ = f₂ :=
  ⟨fun h _ _ hf₁ hf₂ hs ↦ h hf₁ hf₂ hs, fun h _ hf₁ _ hf₂ hs ↦ h _ _ hf₁ hf₂ hs⟩

/-- The empty collection vacuously has direct sumset. -/
@[simp]
theorem isDirectSumset_empty : IsDirectSumset (∅ : Set (Set M)) :=
  fun f₁ _ f₂ _ _ ↦ Subsingleton.elim f₁ f₂

/-- Every singleton collection `{A}` has direct sumset. -/
@[simp]
theorem isDirectSumset_singleton (A : Set M) : IsDirectSumset ({A} : Set (Set M)) := by
  intro f₁ _ f₂ _ hsum
  let a₀ : ({A} : Set (Set M)) := ⟨A, rfl⟩
  refine Finsupp.ext fun B ↦ ?_
  have hfsum : ∀ f : ({A} : Set (Set M)) →₀ M, f.sum (fun _ x ↦ x) = f a₀ := fun f ↦
    Finsupp.sum_eq_single (g := fun _ x ↦ x) a₀
      (fun C _ hCA ↦ (hCA (Subsingleton.elim C _)).elim) (fun _ ↦ rfl)
  rw [Subsingleton.elim B a₀]
  simpa [hfsum] using hsum

/-- Directness of sumsets is inherited by subcollections when all sets contain `0`. -/
theorem IsDirectSumset.mono {𝒜₁ 𝒜₂ : Set (Set M)} (hsub : 𝒜₁ ⊆ 𝒜₂)
    (h0 : ∀ B ∈ 𝒜₂, (0 : M) ∈ B) (hdir : IsDirectSumset 𝒜₂) : IsDirectSumset 𝒜₁ := by
  intro f₁ hf₁ f₂ hf₂ hsum
  have heq := hdir (liftFinsupp_mem hsub h0 hf₁) (liftFinsupp_mem hsub h0 hf₂)
    (by simpa [Finsupp.sum_embDomain] using hsum)
  ext A; simpa [Finsupp.embDomain_apply_self] using DFunLike.congr_fun heq (subEmb hsub A)

/-- Directness criterion for `insert A 𝒜` when `0 ∈ A`, all sets in `𝒜` contain `0`, and `A ∉ 𝒜`. -/
theorem isDirectSumset_insert_of_notMem {𝒜 : Set (Set M)} {A : Set M} (h0A : (0 : M) ∈ A)
    (h0𝒜 : ∀ B ∈ 𝒜, (0 : M) ∈ B) (hnot : A ∉ 𝒜) :
    IsDirectSumset (insert A 𝒜) ↔
      IsDirectSumset 𝒜 ∧
        ∀ a₁ ∈ A, ∀ y₁ ∈ sumset 𝒜, ∀ a₂ ∈ A, ∀ y₂ ∈ sumset 𝒜,
          a₁ + y₁ = a₂ + y₂ → a₁ = a₂ ∧ y₁ = y₂ := by
  classical
  let a₀ : (insert A 𝒜 : Set (Set M)) := ⟨A, Set.mem_insert A 𝒜⟩
  let inc := subEmb (Set.subset_insert A 𝒜)
  have ha₀_not : a₀ ∉ Set.range inc := by
    rintro ⟨B, hB⟩; have hBA : B.1 = A := congrArg Subtype.val hB; exact hnot (hBA ▸ B.2)
  constructor
  · intro hdir
    refine ⟨hdir.mono (Set.subset_insert A 𝒜) (fun B hB ↦ by
        rcases hB with rfl | hB; exacts [h0A, h0𝒜 B hB]),
      fun a₁ ha₁ y₁ ⟨g₁, hg₁, hy₁⟩ a₂ ha₂ y₂ ⟨g₂, hg₂, hy₂⟩ hadd ↦ ?_⟩
    have heq := hdir (insertFinsupp_mem hnot ha₁ hg₁) (insertFinsupp_mem hnot ha₂ hg₂) (by
      change (Finsupp.single a₀ a₁ + g₁.embDomain inc).sum (fun _ x ↦ x) =
        (Finsupp.single a₀ a₂ + g₂.embDomain inc).sum (fun _ x ↦ x)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_embDomain, Finsupp.sum_embDomain, hy₁, hy₂, hadd])
    refine ⟨?_, ?_⟩
    · have h0 := DFunLike.congr_fun heq a₀
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
        Finsupp.embDomain_of_notMem_range _ _ _ ha₀_not,
        Finsupp.embDomain_of_notMem_range _ _ _ ha₀_not, add_zero, add_zero] at h0
      exact h0
    · rw [← hy₁, ← hy₂]; congr 1; ext B
      have hinc_ne : inc B ≠ a₀ := fun h ↦ ha₀_not ⟨B, h⟩
      have hB := DFunLike.congr_fun heq (inc B)
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hinc_ne,
        Finsupp.single_eq_of_ne hinc_ne, zero_add, zero_add,
        Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self] at hB
      exact hB
  · rintro ⟨hdir𝒜, hbin⟩ f₁ hf₁ f₂ hf₂ hsum
    obtain ⟨heq₁, hsum₁⟩ := insertFinsupp_split hnot f₁
    obtain ⟨heq₂, hsum₂⟩ := insertFinsupp_split hnot f₂
    let g₁ : 𝒜 →₀ M := f₁.comapDomain inc inc.injective.injOn
    let g₂ : 𝒜 →₀ M := f₂.comapDomain inc inc.injective.injOn
    have hadd : f₁ a₀ + g₁.sum (fun _ x ↦ x) = f₂ a₀ + g₂.sum (fun _ x ↦ x) := by
      rw [← hsum₁, ← hsum₂]; exact hsum
    obtain ⟨ha_eq, hg_sum⟩ := hbin (f₁ a₀) (hf₁ a₀) (g₁.sum (fun _ x ↦ x))
      ⟨g₁, fun B ↦ hf₁ (inc B), rfl⟩ (f₂ a₀) (hf₂ a₀) (g₂.sum (fun _ x ↦ x))
      ⟨g₂, fun B ↦ hf₂ (inc B), rfl⟩ hadd
    have hg_eq : g₁ = g₂ := hdir𝒜 (fun B ↦ hf₁ (inc B)) (fun B ↦ hf₂ (inc B)) hg_sum
    rw [heq₁, heq₂]; congr 1
    · congr 1
    · congr 1

/-- Directness criterion for a two-set collection `{A, B}` with `A ≠ B`. -/
theorem isDirectSumset_pair_iff {A B : Set M} (hAB : A ≠ B) :
    IsDirectSumset ({A, B} : Set (Set M)) ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  let a₀ : ({A, B} : Set (Set M)) := ⟨A, by simp⟩
  let b₀ : ({A, B} : Set (Set M)) := ⟨B, by simp⟩
  have hne : a₀ ≠ b₀ := fun h ↦ hAB (congrArg Subtype.val h)
  have hsum_eq : ∀ f : ({A, B} : Set (Set M)) →₀ M,
      f.sum (fun _ x ↦ x) = f a₀ + f b₀ := fun f ↦ by
    rw [← Finsupp.add_sum_erase' f a₀ (fun _ y ↦ y) (fun _ ↦ rfl)]; congr 1
    refine (Finsupp.sum_eq_single (f := Finsupp.erase a₀ f) (N := M) (g := fun _ y ↦ y) b₀
      (fun X hX hXb ↦ ?_) (fun _ ↦ rfl)).trans (Finsupp.erase_ne hne.symm)
    have hXa : X ≠ a₀ := fun h ↦ by subst h; simp at hX
    rcases X.2 with h1 | h1
    · exact (hXa (Subtype.ext h1)).elim
    · exact (hXb (Subtype.ext h1)).elim
  constructor
  · intro hdir a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hadd
    have hmem : ∀ a b, a ∈ A → b ∈ B →
        ∀ X : ({A, B} : Set (Set M)), (Finsupp.single a₀ a + Finsupp.single b₀ b) X ∈ X.1 := by
      intro a b ha hb X
      rcases X.2 with h1 | h1
      · have hX : X = a₀ := Subtype.ext h1; subst hX
        simpa [Finsupp.single_eq_of_ne hne] using ha
      · have hX : X = b₀ := Subtype.ext h1; subst hX
        simpa [Finsupp.single_eq_of_ne hne.symm] using hb
    have heq := hdir (hmem a₁ b₁ ha₁ hb₁) (hmem a₂ b₂ ha₂ hb₂) (by
      change (Finsupp.single a₀ a₁ + Finsupp.single b₀ b₁).sum (fun _ x ↦ x) =
        (Finsupp.single a₀ a₂ + Finsupp.single b₀ b₂).sum (fun _ x ↦ x)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hadd])
    exact ⟨by simpa [Finsupp.single_eq_of_ne hne] using DFunLike.congr_fun heq a₀,
      by simpa [Finsupp.single_eq_of_ne hne.symm] using DFunLike.congr_fun heq b₀⟩
  · intro hbin f₁ hf₁ f₂ hf₂ hsum
    change f₁.sum (fun _ x ↦ x) = f₂.sum (fun _ x ↦ x) at hsum
    rw [hsum_eq f₁, hsum_eq f₂] at hsum
    obtain ⟨ha, hb⟩ := hbin (f₁ a₀) (hf₁ a₀) (f₁ b₀) (hf₁ b₀) (f₂ a₀) (hf₂ a₀) (f₂ b₀) (hf₂ b₀)
      hsum
    ext X
    rcases X.2 with h1 | h1
    · have hX : X = a₀ := Subtype.ext h1; subst hX; exact ha
    · have hX : X = b₀ := Subtype.ext h1; subst hX; exact hb

/-- Any two distinct sets containing `0` with direct sumset intersect solely at `{0}`. -/
theorem inter_eq_singleton_zero_of_isDirectSumset_pair {A B : Set M}
    (hdir : IsDirectSumset ({A, B} : Set (Set M))) (hAB : A ≠ B)
    (hA0 : (0 : M) ∈ A) (hB0 : (0 : M) ∈ B) : A ∩ B = {0} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxA, hxB⟩ ↦ ((isDirectSumset_pair_iff hAB).mp hdir x hxA 0 hB0 0 hA0 x hxB
    (by simp)).1, fun hx ↦ hx ▸ ⟨hA0, hB0⟩⟩

/-- A collection `𝒜` is an *additive system* for `M` if it is a direct additive collection
covering `M`. -/
def IsAdditiveSystem (𝒜 : Set (Set M)) : Prop :=
  IsAdditiveCollection 𝒜 ∧ IsDirectSumset 𝒜 ∧ sumset 𝒜 = Set.univ

/-- Definitional unfolding of `Set.IsAdditiveSystem`. -/
theorem isAdditiveSystem_def (𝒜 : Set (Set M)) :
    IsAdditiveSystem 𝒜 ↔ IsAdditiveCollection 𝒜 ∧ IsDirectSumset 𝒜 ∧ sumset 𝒜 = Set.univ :=
  Iff.rfl

/-- Characterization of `Set.IsAdditiveSystem`. -/
theorem isAdditiveSystem_iff (𝒜 : Set (Set M)) :
    IsAdditiveSystem 𝒜 ↔ IsAdditiveCollection 𝒜 ∧ IsDirectSumset 𝒜 ∧ sumset 𝒜 = Set.univ :=
  Iff.rfl

/-- Over any nontrivial additive commutative monoid `M`, `{Set.univ}` is an additive system. -/
theorem isAdditiveSystem_univ_singleton [Nontrivial M] :
    IsAdditiveSystem ({Set.univ} : Set (Set M)) := by
  refine ⟨?_, isDirectSumset_singleton Set.univ, by simp⟩
  rw [isAdditiveCollection_singleton_iff]
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  exact ⟨Set.mem_univ 0, a, Set.mem_univ a, ha⟩

end BasicSumset

/-! ### 2. Indexed families and range equivalence -/

section IndexedSumset

variable {ι M : Type*} [AddCommMonoid M]

/-- The finitely supported sumset of an indexed family `A : ι → Set M`. -/
def indexedSumset (A : ι → Set M) : Set M :=
  { n : M | ∃ f : ι →₀ M, (∀ i, f i ∈ A i) ∧ f.sum (fun _ x ↦ x) = n }

/-- Definitional unfolding of `Set.indexedSumset`. -/
theorem indexedSumset_def (A : ι → Set M) :
    indexedSumset A =
      { n : M | ∃ f : ι →₀ M, (∀ i, f i ∈ A i) ∧ f.sum (fun _ x ↦ x) = n } := rfl

/-- Membership characterization for `Set.indexedSumset A`. -/
@[simp]
theorem mem_indexedSumset_iff {A : ι → Set M} {n : M} :
    n ∈ indexedSumset A ↔ ∃ f : ι →₀ M, (∀ i, f i ∈ A i) ∧ f.sum (fun _ x ↦ x) = n := Iff.rfl

/-- An indexed family `A : ι → Set M` has *direct indexed sumset* if summation is injective. -/
def IsDirectIndexedSumset (A : ι → Set M) : Prop :=
  Set.InjOn (fun f : ι →₀ M ↦ f.sum (fun _ x ↦ x)) { f : ι →₀ M | ∀ i, f i ∈ A i }

/-- Definitional unfolding of `Set.IsDirectIndexedSumset`. -/
theorem isDirectIndexedSumset_def (A : ι → Set M) :
    IsDirectIndexedSumset A ↔
      Set.InjOn (fun f : ι →₀ M ↦ f.sum (fun _ x ↦ x)) { f : ι →₀ M | ∀ i, f i ∈ A i } := Iff.rfl

/-- Explicit injectivity characterization of `Set.IsDirectIndexedSumset`. -/
theorem isDirectIndexedSumset_iff (A : ι → Set M) :
    IsDirectIndexedSumset A ↔
      ∀ f₁ f₂ : ι →₀ M, (∀ i, f₁ i ∈ A i) → (∀ i, f₂ i ∈ A i) →
        f₁.sum (fun _ x ↦ x) = f₂.sum (fun _ x ↦ x) → f₁ = f₂ :=
  ⟨fun h _ _ hf₁ hf₂ hs ↦ h hf₁ hf₂ hs, fun h _ hf₁ _ hf₂ hs ↦ h _ _ hf₁ hf₂ hs⟩

/-- If `A` has direct indexed sumset and every `A i` contains `0` and a nonzero element, then
`i ↦ A i` is injective. -/
theorem IsDirectIndexedSumset.injective {A : ι → Set M}
    (hA : ∀ i, (0 : M) ∈ A i ∧ ∃ a ∈ A i, a ≠ 0) (hdir : IsDirectIndexedSumset A) :
    Function.Injective A := by
  classical
  intro i j hij; by_contra hne
  obtain ⟨a, ha, ha0⟩ := (hA i).2
  have hmem : ∀ (k₀ : ι), a ∈ A k₀ → ∀ k, (Finsupp.single k₀ a) k ∈ A k := fun k₀ hk₀ k ↦ by
    rcases eq_or_ne k k₀ with rfl | hkk₀
    · simpa using hk₀
    · rw [Finsupp.single_eq_of_ne hkk₀]; exact (hA k).1
  have heq := hdir (hmem i ha) (hmem j (hij ▸ ha)) (by simp [Finsupp.sum_single_index])
  have hi := DFunLike.congr_fun heq i
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hi; exact ha0 hi

/-- For an injective family `A`, `Set.indexedSumset A` agrees with `Set.sumset (Set.range A)`. -/
theorem indexedSumset_eq_sumset_range {A : ι → Set M} (hinj : Function.Injective A) :
    indexedSumset A = sumset (Set.range A) := by
  let e : ι ≃ Set.range A := Equiv.ofInjective A hinj
  ext x; simp only [mem_indexedSumset_iff, mem_sumset_iff]
  refine ⟨fun ⟨f, hf, hx⟩ ↦ ⟨f.equivMapDomain e, fun B ↦ ?_, ?_⟩,
      fun ⟨g, hg, hx⟩ ↦ ⟨g.equivMapDomain e.symm, fun i ↦ ?_, ?_⟩⟩
  · have hB : B.1 = A (e.symm B) :=
      (congrArg Subtype.val (e.apply_symm_apply B)).symm.trans
        (congrArg Subtype.val (Equiv.ofInjective_apply A hinj (e.symm B)))
    rw [Finsupp.equivMapDomain_apply, hB]; exact hf (e.symm B)
  · simpa [Finsupp.sum_equivMapDomain] using hx
  · rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]; exact hg (e i)
  · simpa [Finsupp.sum_equivMapDomain] using hx

/-- For an injective family `A`, `Set.IsDirectIndexedSumset A` is equivalent to
`Set.IsDirectSumset (Set.range A)`. -/
theorem isDirectIndexedSumset_iff_isDirectSumset_range {A : ι → Set M}
    (hinj : Function.Injective A) :
    IsDirectIndexedSumset A ↔ IsDirectSumset (Set.range A) := by
  let e : ι ≃ Set.range A := Equiv.ofInjective A hinj
  constructor
  · intro hdir g₁ hg₁ g₂ hg₂ hsum
    have hmem : ∀ g : Set.range A →₀ M, (∀ B : Set.range A, g B ∈ B.1) →
        ∀ i, (g.equivMapDomain e.symm) i ∈ A i := fun g hg i ↦ by
      rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]; exact hg (e i)
    exact (Finsupp.equivCongrLeft e.symm).injective
      (hdir (hmem g₁ hg₁) (hmem g₂ hg₂) (by simpa [Finsupp.sum_equivMapDomain] using hsum))
  · intro hdir f₁ hf₁ f₂ hf₂ hsum
    have hmem : ∀ f : ι →₀ M, (∀ i, f i ∈ A i) →
        ∀ B : Set.range A, (f.equivMapDomain e) B ∈ B.1 := fun f hf B ↦ by
      have hB : B.1 = A (e.symm B) :=
        (congrArg Subtype.val (e.apply_symm_apply B)).symm.trans
          (congrArg Subtype.val (Equiv.ofInjective_apply A hinj (e.symm B)))
      rw [Finsupp.equivMapDomain_apply, hB]; exact hf (e.symm B)
    exact (Finsupp.equivCongrLeft e).injective
      (hdir (hmem f₁ hf₁) (hmem f₂ hf₂) (by simpa [Finsupp.sum_equivMapDomain] using hsum))

/-- Any countable direct indexed family covering `M` whose members contain `0` and a nonzero
element has range forming an additive system for `M`. -/
theorem isAdditiveSystem_range_of_indexed [Countable ι] {A : ι → Set M}
    (hA : ∀ i, (0 : M) ∈ A i ∧ ∃ a ∈ A i, a ≠ 0) (hdir : IsDirectIndexedSumset A)
    (hcov : indexedSumset A = Set.univ) : IsAdditiveSystem (Set.range A) := by
  have hinj := hdir.injective hA
  refine ⟨⟨Set.countable_range A, fun B hB ↦ ?_⟩,
    (isDirectIndexedSumset_iff_isDirectSumset_range hinj).mp hdir,
    (indexedSumset_eq_sumset_range hinj).symm.trans hcov⟩
  rcases hB with ⟨i, rfl⟩; exact hA i

end IndexedSumset

/-! ### 3. Single-subset contractions and partition contractions -/

section Contractions

variable {M : Type*} [AddCommMonoid M]

/-- The *single-subset contraction* `(𝒜 \ ℬ) ∪ {sumset ℬ}` along `ℬ`. -/
def contraction (𝒜 ℬ : Set (Set M)) : Set (Set M) := (𝒜 \ ℬ) ∪ {sumset ℬ}

/-- Definitional unfolding of `Set.contraction`. -/
theorem contraction_def (𝒜 ℬ : Set (Set M)) : contraction 𝒜 ℬ = (𝒜 \ ℬ) ∪ {sumset ℬ} := rfl

/-- Membership characterization for `Set.contraction 𝒜 ℬ`. -/
@[simp]
theorem mem_contraction_iff {𝒜 ℬ : Set (Set M)} {C : Set M} :
    C ∈ contraction 𝒜 ℬ ↔ (C ∈ 𝒜 ∧ C ∉ ℬ) ∨ C = sumset ℬ := Iff.rfl

/-- `IsPartitionContraction 𝒞 𝒜` asserts that `𝒜` is obtained by partitioning `𝒞` into nonempty
fibers `f ⁻¹' {A}` and replacing each fiber by its sumset `A`. -/
def IsPartitionContraction (𝒞 𝒜 : Set (Set M)) : Prop :=
  ∃ f : 𝒞 → Set M,
    Set.range f = 𝒜 ∧ ∀ A ∈ 𝒜, A = sumset { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A }

/-- Definitional unfolding of `Set.IsPartitionContraction`. -/
theorem isPartitionContraction_def (𝒞 𝒜 : Set (Set M)) :
    IsPartitionContraction 𝒞 𝒜 ↔
      ∃ f : 𝒞 → Set M,
        Set.range f = 𝒜 ∧ ∀ A ∈ 𝒜, A = sumset { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A } := Iff.rfl

/-- Characterization of `Set.IsPartitionContraction`. -/
theorem isPartitionContraction_iff (𝒞 𝒜 : Set (Set M)) :
    IsPartitionContraction 𝒞 𝒜 ↔
      ∃ f : 𝒞 → Set M,
        Set.range f = 𝒜 ∧ ∀ A ∈ 𝒜, A = sumset { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A } := Iff.rfl

/-- Reflexivity of `Set.IsPartitionContraction`. -/
theorem IsPartitionContraction.refl (𝒞 : Set (Set M)) : IsPartitionContraction 𝒞 𝒞 := by
  refine ⟨fun C ↦ C.1, by ext A; simp, fun A hA ↦ ?_⟩
  have hfib : { C : Set M | ∃ hC : C ∈ 𝒞, C = A } = {A} := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hA, h⟩⟩
  rw [hfib, sumset_singleton]

/-- Every nonempty single-subset contraction whose contracted sumset does not collide with `𝒞 \ ℬ`
is a partition contraction. -/
theorem IsPartitionContraction.of_contraction {𝒞 ℬ : Set (Set M)} (hℬ : ℬ ⊆ 𝒞)
    (hℬne : ℬ.Nonempty) (hdisj : sumset ℬ ∉ 𝒞 \ ℬ) :
    IsPartitionContraction 𝒞 (contraction 𝒞 ℬ) := by
  classical
  let f : 𝒞 → Set M := fun C ↦ if C.1 ∈ ℬ then sumset ℬ else C.1
  refine ⟨f, ?_, fun A hA ↦ ?_⟩
  · ext A; simp only [Set.mem_range, mem_contraction_iff, Subtype.exists]
    constructor
    · rintro ⟨C, hC, rfl⟩
      by_cases hCB : C ∈ ℬ
      · right; simp [f, hCB]
      · left; dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ (hCB h).elim]; exact ⟨hC, hCB⟩
    · rintro (⟨hC, hCB⟩ | rfl)
      · exact ⟨A, hC, by simp [f, hCB]⟩
      · obtain ⟨B, hB⟩ := hℬne; exact ⟨B, hℬ hB, by simp [f, hB]⟩
  · rcases hA with ⟨hA𝒞, hAℬ⟩ | rfl
    · have hne : A ≠ sumset ℬ := fun h ↦ hdisj ⟨h ▸ hA𝒞, h ▸ hAℬ⟩
      have hfib : { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A } = {A} := by
        ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, hfc⟩
          by_cases hCB : C ∈ ℬ
          · simp only [f, hCB, ite_true] at hfc; exact (hne hfc.symm).elim
          · simpa [f, hCB] using hfc
        · rintro rfl; exact ⟨hA𝒞, by simp [f, hAℬ]⟩
      rw [hfib, sumset_singleton]
    · have hfib : { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = sumset ℬ } = ℬ := by
        ext C; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨hC, hfc⟩ ↦ by_contra fun hCB ↦ by
            simp only [f, hCB, ite_false] at hfc; exact hdisj ⟨hfc ▸ hC, hfc ▸ hCB⟩,
          fun hCB ↦ ⟨hℬ hCB, by simp [f, hCB]⟩⟩
      rw [hfib]

private lemma sumset_notMem_diff_of_isDirectSumset {𝒞 ℬ : Set (Set M)} (hdir : IsDirectSumset 𝒞)
    (hℬ : ℬ ⊆ 𝒞) (hℬne : ℬ.Nonempty) (h0 : ∀ C ∈ 𝒞, (0 : M) ∈ C) :
    sumset ℬ ∉ 𝒞 \ ℬ := by
  classical
  rintro ⟨hsum𝒞, hsumℬ⟩
  have hBne0 : ∃ B ∈ ℬ, B ≠ {0} := by
    by_contra h_all; push Not at h_all
    obtain ⟨B₀, hB₀⟩ := hℬne
    have hsum_eq : sumset ℬ = {0} := by
      ext x; simp only [mem_sumset_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨f, hf, hx⟩ ↦ ?_, fun h ↦ h ▸ zero_mem_sumset (fun B hB ↦ h0 B (hℬ hB))⟩
      have hf0 : f = 0 := by ext B; simpa [h_all B.1 B.2] using hf B
      rw [hf0, Finsupp.sum_zero_index] at hx; exact hx.symm
    exact hsumℬ ((hsum_eq.trans (h_all B₀ hB₀).symm) ▸ hB₀)
  obtain ⟨B, hB, hB0⟩ := hBne0
  have hb_ex : ∃ b ∈ B, b ≠ 0 := by
    by_contra h_none; push Not at h_none
    exact hB0 (by
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨h_none x, fun hx ↦ hx ▸ h0 B (hℬ hB)⟩)
  obtain ⟨b, hbB, hb0⟩ := hb_ex
  have hb_sum : b ∈ sumset ℬ := subset_sumset_of_mem (fun C hC ↦ h0 C (hℬ hC)) hB hbB
  have hne : B ≠ sumset ℬ := fun h ↦ hsumℬ (h ▸ hB)
  have heq := hdir (single_mem_subtype h0 (hℬ hB) hbB) (single_mem_subtype h0 hsum𝒞 hb_sum)
    (by simp [Finsupp.sum_single_index])
  have hC_ne : (⟨B, hℬ hB⟩ : 𝒞) ≠ ⟨sumset ℬ, hsum𝒞⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have hC_eval := DFunLike.congr_fun heq ⟨B, hℬ hB⟩
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hC_ne] at hC_eval
  exact hb0 hC_eval

/-- On a collection with direct sumset whose sets contain `0`, every nonempty single-subset
contraction is a partition contraction. -/
theorem IsPartitionContraction.of_contraction_of_isDirectSumset {𝒞 ℬ : Set (Set M)}
    (hdir : IsDirectSumset 𝒞) (hℬ : ℬ ⊆ 𝒞) (hℬne : ℬ.Nonempty)
    (h0 : ∀ C ∈ 𝒞, (0 : M) ∈ C) :
    IsPartitionContraction 𝒞 (contraction 𝒞 ℬ) :=
  IsPartitionContraction.of_contraction hℬ hℬne
    (sumset_notMem_diff_of_isDirectSumset hdir hℬ hℬne h0)

private lemma contraction_lift_helpers {𝒞 𝒜 : Set (Set M)} (f : 𝒞 → Set M)
    (hf_range : Set.range f = 𝒜)
    (hf_fiber : ∀ A ∈ 𝒜, A = sumset { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A })
    (h0 : ∀ C ∈ 𝒞, (0 : M) ∈ C) :
    (∀ g : 𝒜 →₀ M, (∀ A : 𝒜, g A ∈ A.1) →
      ∃ H : 𝒞 →₀ M, (∀ C : 𝒞, H C ∈ C.1) ∧ H.sum (fun _ x ↦ x) = g.sum (fun _ x ↦ x) ∧
        H.mapDomain (fun c ↦ (⟨f c, hf_range ▸ Set.mem_range_self c⟩ : 𝒜)) = g) ∧
    (∀ (H : 𝒞 →₀ M) (π : 𝒞 → 𝒜), (∀ c, (π c).1 = f c) → (∀ C : 𝒞, H C ∈ C.1) →
      (∀ A : 𝒜, (H.mapDomain π) A ∈ A.1) ∧
        (H.mapDomain π).sum (fun _ x ↦ x) = H.sum (fun _ x ↦ x)) := by
  classical
  let π₀ : 𝒞 → 𝒜 := fun c ↦ ⟨f c, hf_range ▸ Set.mem_range_self c⟩
  let fib (A : 𝒜) : Set (Set M) := { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A.1 }
  let inc (A : 𝒜) : fib A ↪ 𝒞 := subEmb (fun _ ⟨hC, _⟩ ↦ hC)
  constructor
  · intro g hg
    have hchoice : ∀ A ∈ g.support, ∃ h : fib A →₀ M,
        (∀ C : fib A, h C ∈ C.1) ∧ h.sum (fun _ x ↦ x) = g A := fun A _ ↦
      mem_sumset_iff.mp (hf_fiber A.1 A.2 ▸ hg A)
    let hpart : 𝒜 → 𝒞 →₀ M := fun A ↦
      if hA : A ∈ g.support then (Classical.choose (hchoice A hA)).embDomain (inc A) else 0
    refine ⟨∑ A ∈ g.support, hpart A, fun C ↦ ?_, ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      by_cases hmem : π₀ C ∈ g.support
      · rw [Finset.sum_eq_single (π₀ C)]
        · have hC_eq : C = inc (π₀ C) ⟨C.1, ⟨C.2, rfl⟩⟩ := Subtype.ext rfl
          simp only [hpart, hmem, ↓reduceDIte]
          have hev := Finsupp.embDomain_apply_self (inc (π₀ C))
            (Classical.choose (hchoice (π₀ C) hmem)) ⟨C.1, ⟨C.2, rfl⟩⟩
          rw [← hC_eq] at hev
          rw [hev]
          exact (Classical.choose_spec (hchoice (π₀ C) hmem)).1 ⟨C.1, ⟨C.2, rfl⟩⟩
        · intro A _ hAne
          simp only [hpart]; split_ifs
          have hC_not : C ∉ Set.range (inc A) := by
            rintro ⟨D, hD⟩
            have hDC : (⟨D.1, D.2.1⟩ : 𝒞) = C := Subtype.ext (congrArg Subtype.val hD)
            exact hAne (Subtype.ext (D.2.2.symm.trans (congrArg f hDC)))
          exact Finsupp.embDomain_of_notMem_range _ _ _ hC_not
        · exact fun hnot ↦ (hnot hmem).elim
      · rw [Finset.sum_eq_zero]
        · exact h0 C.1 C.2
        · intro A hA
          have hAne : A ≠ π₀ C := fun h ↦ hmem (h ▸ hA)
          simp only [hpart, hA, ↓reduceDIte]
          have hC_not : C ∉ Set.range (inc A) := by
            rintro ⟨D, hD⟩
            have hDC : (⟨D.1, D.2.1⟩ : 𝒞) = C := Subtype.ext (congrArg Subtype.val hD)
            exact hAne (Subtype.ext (D.2.2.symm.trans (congrArg f hDC)))
          exact Finsupp.embDomain_of_notMem_range _ _ _ hC_not
    · rw [Finsupp.sum_finsetSum _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      simp only [hpart, hA, ↓reduceDIte, Finsupp.sum_embDomain]
      exact (Classical.choose_spec (hchoice A hA)).2
    · rw [Finsupp.mapDomain_finsetSum]
      have hmap_single : ∀ A ∈ g.support, (hpart A).mapDomain π₀ = Finsupp.single A (g A) := by
        intro A hA
        simp only [hpart, hA, ↓reduceDIte, Finsupp.mapDomain, Finsupp.sum_embDomain]
        have hconst : ∀ D : fib A, π₀ (inc A D) = A := fun D ↦ Subtype.ext D.2.2
        simp_rw [hconst, ← Finsupp.single_sum]
        rw [(Classical.choose_spec (hchoice A hA)).2]
      rw [Finset.sum_congr rfl hmap_single]; exact Finsupp.sum_single g
  · intro H π hπ hH
    refine ⟨fun A ↦ ?_, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)⟩
    rw [hf_fiber A.1 A.2, mem_sumset_iff]
    let H_A : fib A →₀ M := H.comapDomain (inc A) (inc A).injective.injOn
    refine ⟨H_A, fun D ↦ hH (inc A D), ?_⟩
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    have hlhs : H.sum (fun c m ↦ (Finsupp.single (π c) m) A) =
        ∑ c ∈ H.support.filter (fun c ↦ π c = A), H c := by
      rw [Finsupp.sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hpc : π c = A
      · simp [hpc]
      · simp [hpc, Ne.symm hpc]
    rw [hlhs, Finsupp.sum]
    symm
    refine Finset.sum_bij (M := M)
      (s := H.support.filter (fun c ↦ π c = A)) (t := H_A.support)
      (i := fun c hc ↦
        (⟨c.1, ⟨c.2, (hπ c).symm.trans
          (congrArg Subtype.val (Finset.mem_filter.mp hc).2)⟩⟩ : fib A))
      ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, Finsupp.mem_support_iff] at hc
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]; exact hc.1
    · intro _ _ _ _ h; exact Subtype.ext (congrArg (Subtype.val : fib A → Set M) h)
    · intro D hD
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hD
      exact ⟨inc A D,
        Finset.mem_filter.mpr
          ⟨Finsupp.mem_support_iff.mpr hD, Subtype.ext ((hπ (inc A D)).trans D.2.2)⟩, rfl⟩
    · intro _ _; rfl

/-- Partition contractions preserve `Set.IsAdditiveCollection`. -/
theorem IsPartitionContraction.isAdditiveCollection {𝒞 𝒜 : Set (Set M)}
    (hpart : IsPartitionContraction 𝒞 𝒜) (hcol : IsAdditiveCollection 𝒞) :
    IsAdditiveCollection 𝒜 := by
  obtain ⟨f, hf_range, hf_fiber⟩ := hpart
  have hcnt : Countable 𝒞 := hcol.countable
  refine ⟨hf_range ▸ Set.countable_range f, fun A hA ↦ ?_⟩
  have hfib_sub : { C : Set M | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A } ⊆ 𝒞 := fun _ ⟨hC, _⟩ ↦ hC
  rw [hf_fiber A hA]
  refine ⟨zero_mem_sumset (fun C hC ↦ hcol.zero_mem (hfib_sub hC)), ?_⟩
  obtain ⟨⟨C, hC⟩, rfl⟩ := hf_range ▸ hA
  obtain ⟨a, ha, ha0⟩ := hcol.exists_ne_zero hC
  exact ⟨a, subset_sumset_of_mem (fun D hD ↦ hcol.zero_mem (hfib_sub hD)) ⟨hC, rfl⟩ ha, ha0⟩

/-- Partition contractions preserve `Set.sumset` when every set in `𝒞` contains `0`. -/
theorem IsPartitionContraction.sumset_eq {𝒞 𝒜 : Set (Set M)}
    (hpart : IsPartitionContraction 𝒞 𝒜) (h0 : ∀ C ∈ 𝒞, (0 : M) ∈ C) :
    sumset 𝒜 = sumset 𝒞 := by
  obtain ⟨f, hf_range, hf_fiber⟩ := hpart
  obtain ⟨hlift, hproj⟩ := contraction_lift_helpers f hf_range hf_fiber h0
  ext x; simp only [mem_sumset_iff]
  refine ⟨fun ⟨g, hg, hx⟩ ↦ ?_, fun ⟨H, hH, hx⟩ ↦ ?_⟩
  · obtain ⟨H, hH, hs, _⟩ := hlift g hg; exact ⟨H, hH, hs.trans hx⟩
  · let π : 𝒞 → 𝒜 := fun c ↦ ⟨f c, hf_range ▸ Set.mem_range_self c⟩
    obtain ⟨hm, hs⟩ := hproj H π (fun _ ↦ rfl) hH; exact ⟨H.mapDomain π, hm, hs.trans hx⟩

/-- Partition contractions preserve `Set.IsDirectSumset` when every set in `𝒞` contains `0`. -/
theorem IsPartitionContraction.isDirectSumset {𝒞 𝒜 : Set (Set M)}
    (hpart : IsPartitionContraction 𝒞 𝒜) (hdir : IsDirectSumset 𝒞)
    (h0 : ∀ C ∈ 𝒞, (0 : M) ∈ C) : IsDirectSumset 𝒜 := by
  obtain ⟨f, hf_range, hf_fiber⟩ := hpart
  obtain ⟨hlift, _⟩ := contraction_lift_helpers f hf_range hf_fiber h0
  intro g₁ hg₁ g₂ hg₂ hsum
  obtain ⟨H₁, hH₁, hH₁sum, hmap₁⟩ := hlift g₁ hg₁
  obtain ⟨H₂, hH₂, hH₂sum, hmap₂⟩ := hlift g₂ hg₂
  rw [← hmap₁, ← hmap₂, hdir hH₁ hH₂ (hH₁sum.trans (hsum.trans hH₂sum.symm))]

/-- Partition contractions preserve `Set.IsAdditiveSystem`. -/
theorem IsPartitionContraction.isAdditiveSystem {𝒞 𝒜 : Set (Set M)}
    (hpart : IsPartitionContraction 𝒞 𝒜) (hsys : IsAdditiveSystem 𝒞) :
    IsAdditiveSystem 𝒜 :=
  ⟨hpart.isAdditiveCollection hsys.1,
    hpart.isDirectSumset hsys.2.1 (fun _ hC ↦ hsys.1.zero_mem hC),
    (hpart.sumset_eq (fun _ hC ↦ hsys.1.zero_mem hC)).trans hsys.2.2⟩

/-- Single-subset contraction preserves `Set.sumset` when `sumset ℬ ∉ 𝒜 \ ℬ` and `0 ∈ A` for all
`A ∈ 𝒜`. -/
theorem sumset_contraction {𝒜 ℬ : Set (Set M)} (hℬ : ℬ ⊆ 𝒜) (h0 : ∀ A ∈ 𝒜, (0 : M) ∈ A)
    (hdisj : sumset ℬ ∉ 𝒜 \ ℬ) : sumset (contraction 𝒜 ℬ) = sumset 𝒜 := by
  rcases Set.eq_empty_or_nonempty ℬ with rfl | hℬne
  · by_cases h0_in : ({0} : Set M) ∈ 𝒜
    · have hcon : contraction 𝒜 ∅ = 𝒜 := by
        rw [contraction_def, Set.sdiff_empty, sumset_empty,
          Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h0_in)]
      rw [hcon]
    · have hcon : contraction 𝒜 ∅ = insert ({0} : Set M) 𝒜 := by
        rw [contraction_def, Set.sdiff_empty, sumset_empty, Set.union_comm, Set.singleton_union]
      rw [hcon, sumset_insert_of_notMem rfl h0 h0_in]; ext x; simp [Set.mem_singleton_iff]
  · exact (IsPartitionContraction.of_contraction hℬ hℬne hdisj).sumset_eq h0

/-- On a collection with direct sumset whose sets contain `0`, single-subset contraction preserves
`Set.sumset`. -/
theorem IsDirectSumset.sumset_contraction {𝒜 ℬ : Set (Set M)} (hdir : IsDirectSumset 𝒜)
    (hℬ : ℬ ⊆ 𝒜) (h0 : ∀ A ∈ 𝒜, (0 : M) ∈ A) : sumset (contraction 𝒜 ℬ) = sumset 𝒜 := by
  rcases Set.eq_empty_or_nonempty ℬ with rfl | hℬne
  · by_cases h0_in : ({0} : Set M) ∈ 𝒜
    · have hcon : contraction 𝒜 ∅ = 𝒜 := by
        rw [contraction_def, Set.sdiff_empty, sumset_empty,
          Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h0_in)]
      rw [hcon]
    · exact Set.sumset_contraction hℬ h0 (by simpa using h0_in)
  · exact (IsPartitionContraction.of_contraction_of_isDirectSumset hdir hℬ hℬne h0).sumset_eq h0

/-- On a collection with direct sumset whose sets contain `0`, single-subset contraction preserves
`Set.IsDirectSumset`. -/
theorem IsDirectSumset.contraction {𝒜 ℬ : Set (Set M)} (hdir : IsDirectSumset 𝒜)
    (hℬ : ℬ ⊆ 𝒜) (h0 : ∀ A ∈ 𝒜, (0 : M) ∈ A) : IsDirectSumset (Set.contraction 𝒜 ℬ) := by
  rcases Set.eq_empty_or_nonempty ℬ with rfl | hℬne
  · by_cases h0_in : ({0} : Set M) ∈ 𝒜
    · have hcon : Set.contraction 𝒜 ∅ = 𝒜 := by
        rw [contraction_def, Set.sdiff_empty, sumset_empty,
          Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h0_in)]
      rwa [hcon]
    · have hcon : Set.contraction 𝒜 ∅ = insert ({0} : Set M) 𝒜 := by
        rw [contraction_def, Set.sdiff_empty, sumset_empty, Set.union_comm, Set.singleton_union]
      rw [hcon, isDirectSumset_insert_of_notMem rfl h0 h0_in]
      refine ⟨hdir, fun a₁ ha₁ y₁ _ a₂ ha₂ y₂ _ hadd ↦ ?_⟩
      rw [Set.mem_singleton_iff] at ha₁ ha₂; subst ha₁; subst ha₂; simpa using hadd
  · exact (IsPartitionContraction.of_contraction_of_isDirectSumset
      hdir hℬ hℬne h0).isDirectSumset hdir h0

/-- Any nonempty single-subset contraction of an additive system is an additive system. -/
theorem IsAdditiveSystem.contraction {𝒜 ℬ : Set (Set M)} (hsys : IsAdditiveSystem 𝒜)
    (hℬ : ℬ ⊆ 𝒜) (hℬne : ℬ.Nonempty) : IsAdditiveSystem (Set.contraction 𝒜 ℬ) :=
  (IsPartitionContraction.of_contraction_of_isDirectSumset hsys.2.1 hℬ hℬne
    (fun _ hA ↦ hsys.1.zero_mem hA)).isAdditiveSystem hsys

end Contractions

end Set
