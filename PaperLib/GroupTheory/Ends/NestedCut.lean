module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Almost-Invariant Cuts and Dunwoody's Nested Cut Theorem

This module develops Dunwoody's combinatorial theory of almost-invariant cuts in groups:

1. **Directed edge boundaries and almost-invariant cuts** (`Group.cutBoundary`,
   `Group.IsAlmostInvariant`, `Group.IsProperCut`, `Group.IsProperAlmostInvariant`,
   `Group.minCutSize`, `Group.IsMinimalProperCut`, `Group.AreNestedCuts`, `Group.CrossCuts`,
   `Group.crossingMinimalCuts`): equivariance under complementation and left translation, and
   pointwise edge submodularity
   `(cutBoundary S (A ∩ B)).ncard + (cutBoundary S (A ∪ B)).ncard ≤
    (cutBoundary S A).ncard + (cutBoundary S B).ncard`.
2. **Connectedness, local finiteness, and Dunwoody's nested cut theorem**
   (`Group.IsMinimalProperCut.inducedReachable`, `Group.finite_separatingMinimalCuts`,
   `Group.IsMinimalProperCut.finite_crossingMinimalCuts`,
   `Group.exists_nested_minimalProperCut`, `Group.finite_smul_eq_or_compl`): induced connectedness
   of minimal proper cuts and their complements, ultrafilter finiteness of minimal proper cuts
   separating two group elements, finiteness of the crossing family, existence of a minimal proper
   cut nested with all its left translates, and finiteness of the unoriented cut stabilizer.
3. **Two-ended positive and one-ended negative witnesses**
   (`Group.isMinimalProperCut_intNonnegRay`, `Group.not_exists_isProperAlmostInvariant_z2`):
   minimality of the nonnegative ray `{n ≥ 0}` in `Multiplicative ℤ` of cut size `2`, and absence
   of proper almost-invariant cuts in `Multiplicative (ℤ × ℤ)`.

## Main declarations

* `Group.cutBoundary`, `Group.IsAlmostInvariant`, `Group.IsProperCut`,
  `Group.IsProperAlmostInvariant`, `Group.minCutSize`, `Group.IsMinimalProperCut`
* `Group.AreNestedCuts`, `Group.CrossCuts`, `Group.crossingMinimalCuts`
* `Group.ncard_cutBoundary_inter_add_union_le`,
  `Group.ncard_cutBoundary_diff_add_ncard_cutBoundary_le`,
  `Group.IsMinimalProperCut.inter_compl_or_diff`
* `Group.InducedReachable`, `Group.IsMinimalProperCut.inducedReachable`,
  `Group.eq_or_eq_compl_of_cutBoundary_eq`, `Group.finite_separatingMinimalCuts`,
  `Group.IsMinimalProperCut.finite_crossingMinimalCuts`, `Group.exists_nested_minimalProperCut`,
  `Group.finite_smul_eq_or_compl`
* `Group.intStdSymmGen`, `Group.intNonnegRay`, `Group.isMinimalProperCut_intNonnegRay`,
  `Group.z2StdSymmGen`, `Group.not_exists_isProperAlmostInvariant_z2`
-/

public section

open scoped Pointwise

universe u

namespace Group

section SetCuts

variable {α : Type u}

/-- A subset `A ⊆ α` is a proper cut if both `A` and `Aᶜ` are infinite. -/
def IsProperCut (A : Set α) : Prop :=
  A.Infinite ∧ Aᶜ.Infinite

/-- Characterization of `Group.IsProperCut`. -/
theorem isProperCut_iff (A : Set α) :
    IsProperCut A ↔ A.Infinite ∧ Aᶜ.Infinite := Iff.rfl

/-- `IsProperCut` is invariant under complementation. -/
@[simp, grind =] theorem isProperCut_compl_iff {A : Set α} :
    IsProperCut Aᶜ ↔ IsProperCut A := by
  simp only [IsProperCut, compl_compl, and_comm]

/-- Two cuts `A, B ⊆ α` are nested if at least one of the four corner intersections is empty. -/
def AreNestedCuts (A B : Set α) : Prop :=
  A ⊆ B ∨ A ⊆ Bᶜ ∨ B ⊆ A ∨ Bᶜ ⊆ A

/-- Characterization of `Group.AreNestedCuts`. -/
theorem areNestedCuts_iff (A B : Set α) :
    AreNestedCuts A B ↔ A ⊆ B ∨ A ⊆ Bᶜ ∨ B ⊆ A ∨ Bᶜ ⊆ A := Iff.rfl

/-- Equivalence of `AreNestedCuts` with the four subset inclusions involving `Aᶜ`. -/
theorem areNestedCuts_iff_subset (A B : Set α) :
    AreNestedCuts A B ↔ A ⊆ B ∨ A ⊆ Bᶜ ∨ B ⊆ A ∨ Aᶜ ⊆ B := by
  simp only [AreNestedCuts, Set.compl_subset_comm]

/-- Two cuts `A, B ⊆ α` cross if all four corner intersections are nonempty. -/
def CrossCuts (A B : Set α) : Prop :=
  (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty

/-- Characterization of `Group.CrossCuts`. -/
theorem crossCuts_iff (A B : Set α) :
    CrossCuts A B ↔
      (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty := Iff.rfl

/-- `AreNestedCuts` is symmetric. -/
theorem AreNestedCuts.symm {A B : Set α} (h : AreNestedCuts A B) : AreNestedCuts B A := by
  rcases h with h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl (Set.subset_compl_comm.mp h))
  · exact .inl h
  · exact .inr (.inr (.inr (Set.compl_subset_comm.mp h)))

/-- Every cut is nested with itself. -/
@[simp] theorem areNestedCuts_self (A : Set α) : AreNestedCuts A A :=
  .inl Set.Subset.rfl

/-- Every cut is nested with its complement. -/
@[simp] theorem areNestedCuts_compl_self (A : Set α) : AreNestedCuts A Aᶜ :=
  .inr (.inl (by simp))

/-- `AreNestedCuts` is invariant under complementing the left argument. -/
@[simp, grind =] theorem areNestedCuts_compl_left_iff {A B : Set α} :
    AreNestedCuts Aᶜ B ↔ AreNestedCuts A B := by
  constructor <;> intro h <;> rcases h with h | h | h | h
  · exact .inr (.inr (.inr (Set.compl_subset_compl.mp (by simpa using h))))
  · exact .inr (.inr (.inl (by simpa using Set.compl_subset_compl.mp h)))
  · exact .inr (.inl (Set.subset_compl_comm.mp h))
  · exact .inl (by simpa using Set.compl_subset_compl.mp h)
  · exact .inr (.inr (.inr (Set.compl_subset_compl.mpr h)))
  · exact .inr (.inr (.inl (Set.subset_compl_comm.mp h)))
  · exact .inr (.inl (Set.compl_subset_compl.mpr h))
  · exact .inl (by simpa using Set.compl_subset_compl.mpr h)

/-- `AreNestedCuts` is invariant under complementing the right argument. -/
@[simp, grind =] theorem areNestedCuts_compl_right_iff {A B : Set α} :
    AreNestedCuts A Bᶜ ↔ AreNestedCuts A B := by
  constructor
  · intro h; exact (areNestedCuts_compl_left_iff.mp h.symm).symm
  · intro h; exact (areNestedCuts_compl_left_iff.mpr h.symm).symm

/-- `CrossCuts` is symmetric. -/
theorem CrossCuts.symm {A B : Set α} (h : CrossCuts A B) : CrossCuts B A := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨by rwa [Set.inter_comm], by rwa [Set.inter_comm],
    by rwa [Set.inter_comm], by rwa [Set.inter_comm]⟩

/-- No cut crosses itself. -/
@[simp] theorem not_crossCuts_self (A : Set α) : ¬ CrossCuts A A := by
  intro ⟨_, ⟨x, hx⟩, _⟩
  exact hx.2 hx.1

/-- No cut crosses its complement. -/
@[simp] theorem not_crossCuts_compl_self (A : Set α) : ¬ CrossCuts A Aᶜ := by
  intro ⟨⟨x, hx⟩, _⟩
  exact hx.2 hx.1

/-- `CrossCuts` is invariant under complementing the left argument. -/
@[simp, grind =] theorem crossCuts_compl_left_iff {A B : Set α} :
    CrossCuts Aᶜ B ↔ CrossCuts A B := by
  simp only [CrossCuts, compl_compl]
  tauto

/-- `CrossCuts` is invariant under complementing the right argument. -/
@[simp, grind =] theorem crossCuts_compl_right_iff {A B : Set α} :
    CrossCuts A Bᶜ ↔ CrossCuts A B := by
  simp only [CrossCuts, compl_compl]
  tauto

/-- `CrossCuts` is the exact negation of `AreNestedCuts`. -/
theorem not_areNestedCuts_iff_crossCuts {A B : Set α} :
    ¬ AreNestedCuts A B ↔ CrossCuts A B := by
  constructor
  · intro h
    simp only [AreNestedCuts, not_or, Set.not_subset] at h
    rcases h with ⟨⟨x₁, hx₁A, hx₁B⟩, ⟨x₂, hx₂A, hx₂Bc⟩, ⟨x₃, hx₃B, hx₃A⟩, ⟨x₄, hx₄Bc, hx₄A⟩⟩
    refine ⟨⟨x₂, hx₂A, by simpa using hx₂Bc⟩, ⟨x₁, hx₁A, hx₁B⟩,
      ⟨x₃, hx₃A, hx₃B⟩, ⟨x₄, hx₄A, hx₄Bc⟩⟩
  · intro ⟨⟨x₁, hx₁A, hx₁B⟩, ⟨x₂, hx₂A, hx₂Bc⟩, ⟨x₃, hx₃Ac, hx₃B⟩, ⟨x₄, hx₄Ac, hx₄Bc⟩⟩ h
    rcases h with h | h | h | h
    · exact hx₂Bc (h hx₂A)
    · exact (h hx₁A) hx₁B
    · exact hx₃Ac (h hx₃B)
    · exact hx₄Ac (h hx₄Bc)

/-- `AreNestedCuts` is the exact negation of `CrossCuts`. -/
theorem not_crossCuts_iff_areNestedCuts {A B : Set α} :
    ¬ CrossCuts A B ↔ AreNestedCuts A B := by
  rw [← not_areNestedCuts_iff_crossCuts, not_not]

end SetCuts

section CutBoundary

variable {G : Type u} [Group G]

/-- `IsProperCut` is invariant under left translation. -/
@[simp, grind =] theorem isProperCut_smul_iff (g : G) {A : Set G} :
    IsProperCut (g • A) ↔ IsProperCut A := by
  have hcompl : (g • A)ᶜ = g • Aᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hinf : ∀ X : Set G, (g • X).Infinite ↔ X.Infinite := fun X ↦
    ⟨fun h ↦ by
      have h' : ((fun x : G ↦ g⁻¹ • x) '' (g • X)).Infinite :=
        h.image (MulAction.injective g⁻¹).injOn
      have heq : (fun x : G ↦ g⁻¹ • x) '' (g • X) = X := by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rwa [heq] at h',
     fun h ↦ h.image (MulAction.injective g).injOn⟩
  simp only [IsProperCut, hcompl, hinf]

/-- `AreNestedCuts` is invariant under simultaneous left translation. -/
@[simp, grind =] theorem areNestedCuts_smul_iff (g : G) {A B : Set G} :
    AreNestedCuts (g • A) (g • B) ↔ AreNestedCuts A B := by
  have hcompl : ∀ X : Set G, (g • X)ᶜ = g • Xᶜ := fun X ↦ by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hsub : ∀ X Y : Set G, g • X ⊆ g • Y ↔ X ⊆ Y := fun X Y ↦
    ⟨fun h x hx ↦ by
      have hx' : g • x ∈ g • Y := h (Set.smul_mem_smul_set hx)
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using hx',
     fun h ↦ Set.image_mono h⟩
  simp only [AreNestedCuts, hcompl, hsub]

/-- `CrossCuts` is invariant under simultaneous left translation. -/
@[simp, grind =] theorem crossCuts_smul_iff (g : G) {A B : Set G} :
    CrossCuts (g • A) (g • B) ↔ CrossCuts A B := by
  rw [← not_areNestedCuts_iff_crossCuts, ← not_areNestedCuts_iff_crossCuts, areNestedCuts_smul_iff]

/-- The directed edge boundary `δ_S A` of a subset `A ⊆ G` with respect to `S ⊆ G`, consisting of
pairs `(g, s) ∈ G × G` with `s ∈ S` such that membership in `A` changes across `(g, g * s)`. -/
def cutBoundary (S A : Set G) : Set (G × G) :=
  {p | p.2 ∈ S ∧ ((p.1 ∈ A ∧ p.1 * p.2 ∉ A) ∨ (p.1 ∉ A ∧ p.1 * p.2 ∈ A))}

/-- Membership characterization for `Group.cutBoundary`. -/
@[simp, grind =] theorem mem_cutBoundary_iff {S A : Set G} {g s : G} :
    (g, s) ∈ cutBoundary S A ↔ s ∈ S ∧ ((g ∈ A ∧ g * s ∉ A) ∨ (g ∉ A ∧ g * s ∈ A)) := Iff.rfl

/-- The directed edge boundary of the empty set is empty. -/
@[simp, grind =] theorem cutBoundary_empty (S : Set G) : cutBoundary S ∅ = ∅ := by
  ext ⟨g, s⟩; simp [cutBoundary]

/-- The directed edge boundary of `Set.univ` is empty. -/
@[simp, grind =] theorem cutBoundary_univ (S : Set G) : cutBoundary S Set.univ = ∅ := by
  ext ⟨g, s⟩; simp [cutBoundary]

/-- Complementing a cut leaves its directed edge boundary unchanged. -/
@[simp, grind =] theorem cutBoundary_compl (S A : Set G) : cutBoundary S Aᶜ = cutBoundary S A := by
  ext ⟨g, s⟩
  simp only [mem_cutBoundary_iff, Set.mem_compl_iff, not_not]
  tauto

/-- Complementing a cut preserves the cardinality of its directed edge boundary. -/
@[grind =] theorem ncard_cutBoundary_compl (S A : Set G) :
    (cutBoundary S Aᶜ).ncard = (cutBoundary S A).ncard := by
  rw [cutBoundary_compl]

/-- Left translation acts on `cutBoundary` on the first coordinate. -/
theorem mem_cutBoundary_smul_iff (h : G) {S A : Set G} {g s : G} :
    (g, s) ∈ cutBoundary S (h • A) ↔ (h⁻¹ * g, s) ∈ cutBoundary S A := by
  simp only [mem_cutBoundary_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_assoc]

/-- Left-translating a cut bijects its directed edge boundary via `(g, s) ↦ (h * g, s)`. -/
theorem cutBoundary_smul (h : G) (S A : Set G) :
    cutBoundary S (h • A) = (fun p : G × G ↦ (h * p.1, p.2)) '' cutBoundary S A := by
  ext ⟨g, s⟩
  simp only [mem_cutBoundary_smul_iff, Set.mem_image, Prod.ext_iff]
  constructor
  · intro hp
    exact ⟨(h⁻¹ * g, s), hp, mul_inv_cancel_left h g, rfl⟩
  · rintro ⟨⟨g', s'⟩, hp, rfl, rfl⟩
    simpa [inv_mul_cancel_left] using hp

/-- Left-translating a cut preserves the cardinality of its directed edge boundary. -/
@[simp, grind =] theorem ncard_cutBoundary_smul (h : G) (S A : Set G) :
    (cutBoundary S (h • A)).ncard = (cutBoundary S A).ncard := by
  rw [cutBoundary_smul]
  refine Set.ncard_image_of_injective _ ?_
  intro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ heq
  simp only [Prod.mk.injEq, mul_right_inj] at heq
  exact Prod.ext heq.1 heq.2

/-- Reversing a boundary edge under a symmetric generating set `S⁻¹ ⊆ S`. -/
theorem cutBoundary_symm {S A : Set G} (hS : S⁻¹ ⊆ S) {g s : G}
    (hp : (g, s) ∈ cutBoundary S A) : (g * s, s⁻¹) ∈ cutBoundary S A := by
  refine ⟨hS (Set.inv_mem_inv.mpr hp.1), ?_⟩
  rcases hp.2 with ⟨hg, hgs⟩ | ⟨hg, hgs⟩
  · exact .inr ⟨hgs, by simpa [mul_assoc] using hg⟩
  · exact .inl ⟨hgs, by simpa [mul_assoc] using hg⟩

/-- A subset `A ⊆ G` is `S`-almost invariant if its directed edge boundary `cutBoundary S A` is
finite. -/
def IsAlmostInvariant (S A : Set G) : Prop :=
  (cutBoundary S A).Finite

/-- Characterization of `Group.IsAlmostInvariant`. -/
theorem isAlmostInvariant_iff (S A : Set G) :
    IsAlmostInvariant S A ↔ (cutBoundary S A).Finite := Iff.rfl

/-- Every finite subset is `S`-almost invariant when `S` is finite and symmetric. -/
theorem IsAlmostInvariant.of_finite {S A : Set G} (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S)
    (hA : A.Finite) : IsAlmostInvariant S A := by
  refine ((hA.prod hS_fin).union ((hA.mul hS_fin).prod hS_fin)).subset ?_
  rintro ⟨g, s⟩ hp
  rcases hp.2 with ⟨hg, _⟩ | ⟨_, hgs⟩
  · exact .inl ⟨hg, hp.1⟩
  · refine .inr ⟨⟨g * s, hgs, s⁻¹, hS_symm (Set.inv_mem_inv.mpr hp.1), ?_⟩, hp.1⟩
    simp [mul_assoc]

/-- Complementation preserves `IsAlmostInvariant`. -/
@[simp, grind =] theorem isAlmostInvariant_compl_iff {S A : Set G} :
    IsAlmostInvariant S Aᶜ ↔ IsAlmostInvariant S A := by
  simp only [IsAlmostInvariant, cutBoundary_compl]

/-- Left translation preserves `IsAlmostInvariant`. -/
@[simp, grind =] theorem isAlmostInvariant_smul_iff (g : G) {S A : Set G} :
    IsAlmostInvariant S (g • A) ↔ IsAlmostInvariant S A := by
  simp only [IsAlmostInvariant, cutBoundary_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ h.image _⟩
  refine h.of_finite_image (fun ⟨g₁, s₁⟩ _ ⟨g₂, s₂⟩ _ heq ↦ ?_)
  simp only [Prod.mk.injEq, mul_right_inj] at heq
  exact Prod.ext heq.1 heq.2

/-- A subset `A ⊆ G` is a proper `S`-almost invariant cut if it is both `S`-almost invariant and
a proper cut (`A` and `Aᶜ` are infinite). -/
def IsProperAlmostInvariant (S A : Set G) : Prop :=
  IsAlmostInvariant S A ∧ IsProperCut A

/-- Characterization of `Group.IsProperAlmostInvariant`. -/
theorem isProperAlmostInvariant_iff (S A : Set G) :
    IsProperAlmostInvariant S A ↔ IsAlmostInvariant S A ∧ IsProperCut A := Iff.rfl

/-- Complementation preserves `IsProperAlmostInvariant`. -/
@[simp, grind =] theorem isProperAlmostInvariant_compl_iff {S A : Set G} :
    IsProperAlmostInvariant S Aᶜ ↔ IsProperAlmostInvariant S A := by
  simp only [IsProperAlmostInvariant, isAlmostInvariant_compl_iff, isProperCut_compl_iff]

/-- Left translation preserves `IsProperAlmostInvariant`. -/
@[simp, grind =] theorem isProperAlmostInvariant_smul_iff (g : G) {S A : Set G} :
    IsProperAlmostInvariant S (g • A) ↔ IsProperAlmostInvariant S A := by
  simp only [IsProperAlmostInvariant, isAlmostInvariant_smul_iff, isProperCut_smul_iff]

/-- Pointwise inclusion `cutBoundary S (A ∩ B) ⊆ cutBoundary S A ∪ cutBoundary S B`. -/
theorem cutBoundary_inter_subset (S A B : Set G) :
    cutBoundary S (A ∩ B) ⊆ cutBoundary S A ∪ cutBoundary S B := by
  rintro ⟨g, s⟩ ⟨hs, hmem⟩
  simp only [Set.mem_inter_iff] at hmem
  by_cases hgA : g ∈ A <;> by_cases hgsA : g * s ∈ A <;>
    by_cases hgB : g ∈ B <;> by_cases hgsB : g * s ∈ B <;>
    simp_all [cutBoundary]

/-- Pointwise inclusion `cutBoundary S (A ∪ B) ⊆ cutBoundary S A ∪ cutBoundary S B`. -/
theorem cutBoundary_union_subset (S A B : Set G) :
    cutBoundary S (A ∪ B) ⊆ cutBoundary S A ∪ cutBoundary S B := by
  rintro ⟨g, s⟩ ⟨hs, hmem⟩
  simp only [Set.mem_union] at hmem
  by_cases hgA : g ∈ A <;> by_cases hgsA : g * s ∈ A <;>
    by_cases hgB : g ∈ B <;> by_cases hgsB : g * s ∈ B <;>
    simp_all [cutBoundary]

/-- Doubly-counted boundary edges lie in `cutBoundary S A ∩ cutBoundary S B`. -/
theorem cutBoundary_inter_inter_union_subset (S A B : Set G) :
    cutBoundary S (A ∩ B) ∩ cutBoundary S (A ∪ B) ⊆ cutBoundary S A ∩ cutBoundary S B := by
  rintro ⟨g, s⟩ ⟨⟨hs, h1⟩, ⟨_, h2⟩⟩
  simp only [Set.mem_inter_iff, Set.mem_union] at h1 h2
  by_cases hgA : g ∈ A <;> by_cases hgsA : g * s ∈ A <;>
    by_cases hgB : g ∈ B <;> by_cases hgsB : g * s ∈ B <;>
    simp_all [cutBoundary]

/-- Intersection of two `S`-almost invariant cuts is `S`-almost invariant. -/
theorem IsAlmostInvariant.inter {S A B : Set G}
    (hA : IsAlmostInvariant S A) (hB : IsAlmostInvariant S B) :
    IsAlmostInvariant S (A ∩ B) :=
  Set.Finite.subset (Set.Finite.union hA hB) (cutBoundary_inter_subset S A B)

/-- Union of two `S`-almost invariant cuts is `S`-almost invariant. -/
theorem IsAlmostInvariant.union {S A B : Set G}
    (hA : IsAlmostInvariant S A) (hB : IsAlmostInvariant S B) :
    IsAlmostInvariant S (A ∪ B) :=
  Set.Finite.subset (Set.Finite.union hA hB) (cutBoundary_union_subset S A B)

/-- Set difference of two `S`-almost invariant cuts is `S`-almost invariant. -/
theorem IsAlmostInvariant.diff {S A B : Set G}
    (hA : IsAlmostInvariant S A) (hB : IsAlmostInvariant S B) :
    IsAlmostInvariant S (A \ B) :=
  hA.inter (isAlmostInvariant_compl_iff.mpr hB)

/-- Submodularity of cut-boundary cardinality under intersection and union. -/
theorem ncard_cutBoundary_inter_add_union_le {S A B : Set G}
    (hA : IsAlmostInvariant S A) (hB : IsAlmostInvariant S B) :
    (cutBoundary S (A ∩ B)).ncard + (cutBoundary S (A ∪ B)).ncard ≤
      (cutBoundary S A).ncard + (cutBoundary S B).ncard := by
  have hfinAB : (cutBoundary S A ∪ cutBoundary S B).Finite := Set.Finite.union hA hB
  have hfin_i : (cutBoundary S (A ∩ B)).Finite := hA.inter hB
  have hfin_u : (cutBoundary S (A ∪ B)).Finite := hA.union hB
  have h1 := Set.ncard_union_add_ncard_inter
    (cutBoundary S (A ∩ B)) (cutBoundary S (A ∪ B)) hfin_i hfin_u
  have h2 := Set.ncard_union_add_ncard_inter (cutBoundary S A) (cutBoundary S B) hA hB
  have hu : (cutBoundary S (A ∩ B) ∪ cutBoundary S (A ∪ B)).ncard ≤
      (cutBoundary S A ∪ cutBoundary S B).ncard :=
    Set.ncard_le_ncard
      (Set.union_subset (cutBoundary_inter_subset S A B) (cutBoundary_union_subset S A B)) hfinAB
  have hi : (cutBoundary S (A ∩ B) ∩ cutBoundary S (A ∪ B)).ncard ≤
      (cutBoundary S A ∩ cutBoundary S B).ncard :=
    Set.ncard_le_ncard (cutBoundary_inter_inter_union_subset S A B)
      (Set.Finite.subset hA Set.inter_subset_left)
  omega

/-- Submodularity of cut-boundary cardinality under set differences `A \ B` and `B \ A`. -/
theorem ncard_cutBoundary_diff_add_ncard_cutBoundary_le {S A B : Set G}
    (hA : IsAlmostInvariant S A) (hB : IsAlmostInvariant S B) :
    (cutBoundary S (A \ B)).ncard + (cutBoundary S (B \ A)).ncard ≤
      (cutBoundary S A).ncard + (cutBoundary S B).ncard := by
  have hBA : B \ A = (A ∪ Bᶜ)ᶜ := by ext x; simp [Set.mem_sdiff]; tauto
  have hAB : A \ B = A ∩ Bᶜ := rfl
  rw [hAB, hBA, ncard_cutBoundary_compl, ← ncard_cutBoundary_compl S B]
  exact ncard_cutBoundary_inter_add_union_le hA (isAlmostInvariant_compl_iff.mpr hB)

/-- The minimum boundary size among all proper `S`-almost invariant cuts of `G` (or `0` when none
exist). -/
noncomputable def minCutSize (S : Set G) : ℕ :=
  sInf {k : ℕ | ∃ A : Set G, IsProperAlmostInvariant S A ∧ (cutBoundary S A).ncard = k}

/-- A subset `A ⊆ G` is a minimal proper `S`-cut if it is a proper `S`-almost invariant cut of
minimum boundary size. -/
def IsMinimalProperCut (S A : Set G) : Prop :=
  IsProperAlmostInvariant S A ∧
    ∀ B : Set G, IsProperAlmostInvariant S B → (cutBoundary S A).ncard ≤ (cutBoundary S B).ncard

/-- Characterization of `Group.IsMinimalProperCut`. -/
theorem isMinimalProperCut_iff (S A : Set G) :
    IsMinimalProperCut S A ↔
      IsProperAlmostInvariant S A ∧
        ∀ B : Set G, IsProperAlmostInvariant S B →
          (cutBoundary S A).ncard ≤ (cutBoundary S B).ncard := Iff.rfl

/-- Every minimal proper `S`-cut achieves `minCutSize S`. -/
theorem IsMinimalProperCut.ncard_eq_minCutSize {S A : Set G} (hA : IsMinimalProperCut S A) :
    (cutBoundary S A).ncard = minCutSize S := by
  apply le_antisymm
  · refine le_csInf ⟨(cutBoundary S A).ncard, A, hA.1, rfl⟩ ?_
    rintro k ⟨B, hB, rfl⟩
    exact hA.2 B hB
  · exact Nat.sInf_le ⟨A, hA.1, rfl⟩

/-- Existence of a minimal proper `S`-cut whenever a proper `S`-almost invariant cut exists. -/
theorem exists_isMinimalProperCut {S : Set G} (h : ∃ A : Set G, IsProperAlmostInvariant S A) :
    ∃ A : Set G, IsMinimalProperCut S A := by
  rcases h with ⟨A₀, hA₀⟩
  have hmem : minCutSize S ∈
      {k : ℕ | ∃ A : Set G, IsProperAlmostInvariant S A ∧ (cutBoundary S A).ncard = k} :=
    Nat.sInf_mem ⟨(cutBoundary S A₀).ncard, A₀, hA₀, rfl⟩
  rcases hmem with ⟨A, hA, hcard⟩
  refine ⟨A, hA, fun B hB ↦ ?_⟩
  rw [hcard]
  exact Nat.sInf_le ⟨B, hB, rfl⟩

/-- Complementation preserves `IsMinimalProperCut`. -/
@[simp, grind =] theorem isMinimalProperCut_compl_iff {S A : Set G} :
    IsMinimalProperCut S Aᶜ ↔ IsMinimalProperCut S A := by
  simp only [IsMinimalProperCut, isProperAlmostInvariant_compl_iff, ncard_cutBoundary_compl]

/-- Left translation preserves `IsMinimalProperCut`. -/
@[simp, grind =] theorem isMinimalProperCut_smul_iff (g : G) {S A : Set G} :
    IsMinimalProperCut S (g • A) ↔ IsMinimalProperCut S A := by
  simp only [IsMinimalProperCut, isProperAlmostInvariant_smul_iff, ncard_cutBoundary_smul]

/-- If two minimal proper `S`-cuts `A` and `B` have both `A ∩ B` and `(A ∪ B)ᶜ` infinite, then
`A ∩ B` and `A ∪ B` are minimal proper `S`-cuts. -/
theorem IsMinimalProperCut.inter_or_union {S A B : Set G}
    (hA : IsMinimalProperCut S A) (hB : IsMinimalProperCut S B)
    (hi : (A ∩ B).Infinite) (hu : (A ∪ B)ᶜ.Infinite) :
    IsMinimalProperCut S (A ∩ B) ∧ IsMinimalProperCut S (A ∪ B) := by
  have hprop_i : IsProperAlmostInvariant S (A ∩ B) :=
    ⟨hA.1.1.inter hB.1.1, hi, hA.1.2.2.mono (Set.compl_subset_compl.mpr Set.inter_subset_left)⟩
  have hprop_u : IsProperAlmostInvariant S (A ∪ B) :=
    ⟨hA.1.1.union hB.1.1, hA.1.2.1.mono Set.subset_union_left, hu⟩
  have hle_i : (cutBoundary S A).ncard ≤ (cutBoundary S (A ∩ B)).ncard := hA.2 _ hprop_i
  have hle_u : (cutBoundary S B).ncard ≤ (cutBoundary S (A ∪ B)).ncard := hB.2 _ hprop_u
  have hsub := ncard_cutBoundary_inter_add_union_le hA.1.1 hB.1.1
  have heq_A : (cutBoundary S (A ∩ B)).ncard = (cutBoundary S A).ncard := by omega
  have heq_B : (cutBoundary S (A ∪ B)).ncard = (cutBoundary S B).ncard := by omega
  exact ⟨⟨hprop_i, fun C hC ↦ heq_A ▸ hA.2 C hC⟩, ⟨hprop_u, fun C hC ↦ heq_B ▸ hB.2 C hC⟩⟩

/-- Corner minimality for two minimal proper cuts: either `(A ∩ B)` and `(Aᶜ ∩ Bᶜ)` are minimal
proper cuts, or `(A \ B)` and `(B \ A)` are minimal proper cuts. -/
theorem IsMinimalProperCut.inter_compl_or_diff {S A B : Set G}
    (hA : IsMinimalProperCut S A) (hB : IsMinimalProperCut S B) :
    (IsMinimalProperCut S (A ∩ B) ∧ IsMinimalProperCut S (Aᶜ ∩ Bᶜ)) ∨
      (IsMinimalProperCut S (A \ B) ∧ IsMinimalProperCut S (B \ A)) := by
  by_cases h1 : (A ∩ B).Infinite ∧ (Aᶜ ∩ Bᶜ).Infinite
  · left
    have hu : (A ∪ B)ᶜ.Infinite := by rw [Set.compl_union]; exact h1.2
    rcases hA.inter_or_union hB h1.1 hu with ⟨hm_i, hm_u⟩
    exact ⟨hm_i, by rw [← Set.compl_union]; exact isMinimalProperCut_compl_iff.mpr hm_u⟩
  · right
    rw [not_and_or, Set.not_infinite, Set.not_infinite] at h1
    have hAB_inf : (A \ B).Infinite := by
      rcases h1 with hfin | hfin
      · have heq : A \ B = A \ (A ∩ B) := by ext x; simp [Set.mem_sdiff]
        rw [heq]; exact hA.1.2.1.sdiff hfin
      · have hsub : Bᶜ \ (Aᶜ ∩ Bᶜ) ⊆ A \ B := by
          intro x hx
          rcases hx with ⟨hxBc, hxnot⟩
          refine ⟨?_, hxBc⟩
          by_contra hxA
          exact hxnot ⟨hxA, hxBc⟩
        exact (hB.1.2.2.sdiff hfin).mono hsub
    have hBA_inf : (B \ A).Infinite := by
      rcases h1 with hfin | hfin
      · have heq : B \ A = B \ (A ∩ B) := by ext x; simp [Set.mem_sdiff]
        rw [heq]; exact hB.1.2.1.sdiff hfin
      · have hsub : Aᶜ \ (Aᶜ ∩ Bᶜ) ⊆ B \ A := by
          intro x hx
          rcases hx with ⟨hxAc, hxnot⟩
          refine ⟨?_, hxAc⟩
          by_contra hxB
          exact hxnot ⟨hxAc, hxB⟩
        exact (hA.1.2.2.sdiff hfin).mono hsub
    have hBc : IsMinimalProperCut S Bᶜ := isMinimalProperCut_compl_iff.mpr hB
    have hu : (A ∪ Bᶜ)ᶜ.Infinite := by
      have heq : (A ∪ Bᶜ)ᶜ = B \ A := by ext x; simp [Set.mem_sdiff]; tauto
      rwa [heq]
    rcases hA.inter_or_union hBc hAB_inf hu with ⟨hm1, hm2⟩
    refine ⟨hm1, ?_⟩
    have heq : B \ A = (A ∪ Bᶜ)ᶜ := by ext x; simp [Set.mem_sdiff]; tauto
    rw [heq]
    exact isMinimalProperCut_compl_iff.mpr hm2

/-- The family of minimal proper `S`-cuts crossing a given subset `A ⊆ G`. -/
def crossingMinimalCuts (S A : Set G) : Set (Set G) :=
  {B : Set G | IsMinimalProperCut S B ∧ CrossCuts A B}

/-- Membership characterization for `Group.crossingMinimalCuts`. -/
@[simp, grind =] theorem mem_crossingMinimalCuts_iff {S A B : Set G} :
    B ∈ crossingMinimalCuts S A ↔ IsMinimalProperCut S B ∧ CrossCuts A B := Iff.rfl

/-- `crossingMinimalCuts` is unchanged under complementing `A`. -/
@[simp, grind =] theorem crossingMinimalCuts_compl (S A : Set G) :
    crossingMinimalCuts S Aᶜ = crossingMinimalCuts S A := by
  ext B; simp [crossingMinimalCuts]

/-- `crossingMinimalCuts` is equivariant under left translation, hence its cardinality is invariant
under left translation. -/
@[simp, grind =] theorem ncard_crossingMinimalCuts_smul (g : G) (S A : Set G) :
    (crossingMinimalCuts S (g • A)).ncard = (crossingMinimalCuts S A).ncard := by
  have heq : crossingMinimalCuts S (g • A) =
      (fun B : Set G ↦ g • B) '' crossingMinimalCuts S A := by
    ext B
    simp only [mem_crossingMinimalCuts_iff, Set.mem_image]
    constructor
    · intro ⟨hBm, hcr⟩
      refine ⟨g⁻¹ • B, ⟨by simpa using hBm, ?_⟩, by simp⟩
      have hcr' : CrossCuts (g⁻¹ • (g • A)) (g⁻¹ • B) := crossCuts_smul_iff g⁻¹ |>.mpr hcr
      simpa using hcr'
    · rintro ⟨B₀, ⟨hBm, hcr⟩, rfl⟩
      exact ⟨isMinimalProperCut_smul_iff g |>.mpr hBm, crossCuts_smul_iff g |>.mpr hcr⟩
  rw [heq]
  exact Set.ncard_image_of_injective _ (MulAction.injective g)

end CutBoundary

section LocalFinitenessAndNesting

variable {G : Type u} [Group G]

/-- Induced `S`-reachability inside a subset `X ⊆ G`: `x` and `y` are connected by a finite path
of right `S`-multiplications whose vertices all belong to `X`. -/
inductive InducedReachable (S X : Set G) : G → G → Prop
  | refl {x : G} (hx : x ∈ X) : InducedReachable S X x x
  | step {x y s : G} (hxy : InducedReachable S X x y) (hs : s ∈ S) (hys : y * s ∈ X) :
      InducedReachable S X x (y * s)

theorem InducedReachable.mem_left {S X : Set G} {x y : G} (h : InducedReachable S X x y) :
    x ∈ X := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem InducedReachable.mem_right {S X : Set G} {x y : G} (h : InducedReachable S X x y) :
    y ∈ X := by
  induction h with
  | refl hx => exact hx
  | step _ _ hys => exact hys

theorem InducedReachable.trans {S X : Set G} {x y z : G}
    (h1 : InducedReachable S X x y) (h2 : InducedReachable S X y z) :
    InducedReachable S X x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hs hzs ih => exact .step ih hs hzs

theorem InducedReachable.symm {S X : Set G} (hS : S⁻¹ ⊆ S) {x y : G}
    (h : InducedReachable S X x y) : InducedReachable S X y x := by
  induction h with
  | refl hx => exact .refl hx
  | @step y₀ s hxy hs hys ih =>
    have hstep : InducedReachable S X (y₀ * s) y₀ := by
      have h1 : InducedReachable S X (y₀ * s) ((y₀ * s) * s⁻¹) :=
        .step (.refl hys) (hS (Set.inv_mem_inv.mpr hs)) (by simpa [mul_assoc] using hxy.mem_right)
      simpa [mul_assoc] using h1
    exact hstep.trans ih

theorem InducedReachable.mul_left_univ {S : Set G} (g : G) {x y : G}
    (h : InducedReachable S Set.univ x y) : InducedReachable S Set.univ (g * x) (g * y) := by
  induction h with
  | refl _ => exact .refl (Set.mem_univ _)
  | @step y₀ s _ hs _ ih =>
    simpa [mul_assoc] using InducedReachable.step ih hs (Set.mem_univ _)

/-- In a connected Cayley graph (`Subgroup.closure S = ⊤` with `S⁻¹ ⊆ S`), any two elements of `G`
are `S`-reachable inside `Set.univ`. -/
theorem inducedReachable_univ {S : Set G} (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (x y : G) : InducedReachable S Set.univ x y := by
  suffices h1 : ∀ g : G, InducedReachable S Set.univ 1 g by
    exact (h1 x).symm hS_symm |>.trans (h1 y)
  intro g
  have hg : g ∈ Subgroup.closure S := hS_gen ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (fun s hs ↦ ?_) (.refl (Set.mem_univ 1))
    (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hg
  · simpa using InducedReachable.step (.refl (Set.mem_univ 1)) hs (Set.mem_univ _)
  · exact ha.trans (by simpa using hb.mul_left_univ a)
  · have ha' := ha.mul_left_univ a⁻¹
    simpa using ha'.symm hS_symm

/-- Every cut with nonempty interior and complement in a connected Cayley graph has nonempty
directed edge boundary. -/
theorem cutBoundary_nonempty_of_nonempty_compl {S A : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : (cutBoundary S A).Nonempty := by
  rcases hA with ⟨x, hx⟩
  rcases hAc with ⟨y, hy⟩
  have hreach := inducedReachable_univ hS_symm hS_gen x y
  induction hreach with
  | refl _ => exact absurd hx hy
  | @step z s _ hs _ ih =>
    by_cases hz : z ∈ A
    · exact ⟨(z, s), hs, .inl ⟨hz, hy⟩⟩
    · exact ih hz

/-- Every minimal proper `S`-cut has positive boundary size. -/
theorem IsMinimalProperCut.pos_ncard_cutBoundary {S A : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) : 0 < (cutBoundary S A).ncard :=
  (Set.ncard_pos hA.1.1).mpr
    (cutBoundary_nonempty_of_nonempty_compl hS_symm hS_gen hA.1.2.1.nonempty hA.1.2.2.nonempty)

/-- Both sides of a minimal proper `S`-cut induce connected subgraphs of the Cayley graph. -/
theorem IsMinimalProperCut.inducedReachable {S A : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) {x y : G} (hx : x ∈ A) (hy : y ∈ A) :
    InducedReachable S A x y := by
  by_contra hnot
  set C : Set G := {z : G | InducedReachable S A x z}
  have hC_sub : C ⊆ A := fun z hz ↦ hz.mem_right
  have hxC : x ∈ C := InducedReachable.refl hx
  have hyC : y ∈ A \ C := ⟨hy, hnot⟩
  have hdisj_b : Disjoint (cutBoundary S C) (cutBoundary S (A \ C)) := by
    rw [Set.disjoint_left]
    rintro ⟨g, s⟩ ⟨hs, h1⟩ ⟨_, h2⟩
    rcases h1 with ⟨hgC, hgsC⟩ | ⟨hgC, hgsC⟩
    · have hgsA : g * s ∉ A := fun hgsA ↦ hgsC (InducedReachable.step hgC hs hgsA)
      rcases h2 with ⟨hgAC, _⟩ | ⟨_, hgsAC⟩
      · exact hgAC.2 hgC
      · exact hgsA hgsAC.1
    · have hgsA : g * s ∈ A := hC_sub hgsC
      have hgA : g ∉ A := fun hgA ↦
        hgC (((InducedReachable.step (.refl hgA) hs hgsA).trans
          (InducedReachable.symm hS_symm hgsC)).symm hS_symm)
      rcases h2 with ⟨hgAC, _⟩ | ⟨_, hgsAC⟩
      · exact hgA hgAC.1
      · exact hgsAC.2 hgsC
  have hsub_C : cutBoundary S C ⊆ cutBoundary S A := by
    rintro ⟨g, s⟩ ⟨hs, h1⟩
    refine ⟨hs, ?_⟩
    rcases h1 with ⟨hgC, hgsC⟩ | ⟨hgC, hgsC⟩
    · exact .inl ⟨hC_sub hgC, fun hgsA ↦ hgsC (InducedReachable.step hgC hs hgsA)⟩
    · exact .inr ⟨fun hgA ↦
        hgC (((InducedReachable.step (.refl hgA) hs (hC_sub hgsC)).trans
          (InducedReachable.symm hS_symm hgsC)).symm hS_symm), hC_sub hgsC⟩
  have hsub_AC : cutBoundary S (A \ C) ⊆ cutBoundary S A := by
    rintro ⟨g, s⟩ ⟨hs, h2⟩
    refine ⟨hs, ?_⟩
    rcases h2 with ⟨hgAC, hgsAC⟩ | ⟨hgAC, hgsAC⟩
    · refine .inl ⟨hgAC.1, fun hgsA ↦ hgsAC ⟨hgsA, fun hgsC ↦ hgAC.2 ?_⟩⟩
      exact ((InducedReachable.step (.refl hgAC.1) hs hgsA).trans
        (InducedReachable.symm hS_symm hgsC)).symm hS_symm
    · refine .inr ⟨fun hgA ↦
        hgAC ⟨hgA, fun hgC ↦ hgsAC.2 (InducedReachable.step hgC hs hgsAC.1)⟩, hgsAC.1⟩
  have hfinC_b : (cutBoundary S C).Finite := Set.Finite.subset hA.1.1 hsub_C
  have hfinAC_b : (cutBoundary S (A \ C)).Finite := Set.Finite.subset hA.1.1 hsub_AC
  have hpos_C : 0 < (cutBoundary S C).ncard :=
    (Set.ncard_pos hfinC_b).mpr
      (cutBoundary_nonempty_of_nonempty_compl hS_symm hS_gen ⟨x, hxC⟩
        (hA.1.2.2.mono (Set.compl_subset_compl.mpr hC_sub)).nonempty)
  have hpos_AC : 0 < (cutBoundary S (A \ C)).ncard :=
    (Set.ncard_pos hfinAC_b).mpr
      (cutBoundary_nonempty_of_nonempty_compl hS_symm hS_gen ⟨y, hyC⟩
        ⟨x, fun hxAC ↦ hxAC.2 hxC⟩)
  have hsum_le : (cutBoundary S C).ncard + (cutBoundary S (A \ C)).ncard ≤
      (cutBoundary S A).ncard := by
    rw [← Set.ncard_union_eq hdisj_b hfinC_b hfinAC_b]
    exact Set.ncard_le_ncard (Set.union_subset hsub_C hsub_AC) hA.1.1
  have hnot_inf_C : ¬ C.Infinite := by
    intro hC_inf
    have hpropC : IsProperAlmostInvariant S C :=
      ⟨hfinC_b, hC_inf, hA.1.2.2.mono (Set.compl_subset_compl.mpr hC_sub)⟩
    have hle := hA.2 C hpropC
    omega
  have hnot_inf_AC : ¬ (A \ C).Infinite := by
    intro hAC_inf
    have hpropAC : IsProperAlmostInvariant S (A \ C) :=
      ⟨hfinAC_b, hAC_inf, hA.1.2.2.mono (Set.compl_subset_compl.mpr Set.sdiff_subset)⟩
    have hle := hA.2 (A \ C) hpropAC
    omega
  rw [Set.not_infinite] at hnot_inf_C hnot_inf_AC
  have hA_eq : A = C ∪ (A \ C) := by
    ext z; simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hz ↦ by by_cases hzC : z ∈ C <;> tauto, fun h ↦ h.elim (fun hz ↦ hC_sub hz) And.left⟩
  exact hA.1.2.1 (hA_eq ▸ Set.Finite.union hnot_inf_C hnot_inf_AC)

private theorem eq_of_cutBoundary_eq_of_one_mem_iff {S A B : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (heq : cutBoundary S A = cutBoundary S B) (h1 : (1 : G) ∈ A ↔ (1 : G) ∈ B) : A = B := by
  ext g
  have hreach := inducedReachable_univ hS_symm hS_gen 1 g
  induction hreach with
  | refl _ => exact h1
  | @step z s _ hs _ ih =>
    have hb : (z, s) ∈ cutBoundary S A ↔ (z, s) ∈ cutBoundary S B := by rw [heq]
    simp only [mem_cutBoundary_iff, hs, true_and] at hb
    by_cases hzA : z ∈ A <;> by_cases hzsA : z * s ∈ A <;>
      by_cases hzB : z ∈ B <;> by_cases hzsB : z * s ∈ B <;> tauto

/-- In a connected Cayley graph, two cuts having identical directed edge boundaries are either equal
or complementary. -/
theorem eq_or_eq_compl_of_cutBoundary_eq {S A B : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (heq : cutBoundary S A = cutBoundary S B) : A = B ∨ A = Bᶜ := by
  by_cases h1 : (1 : G) ∈ A ↔ (1 : G) ∈ B
  · exact .inl (eq_of_cutBoundary_eq_of_one_mem_iff hS_symm hS_gen heq h1)
  · refine .inr (eq_of_cutBoundary_eq_of_one_mem_iff hS_symm hS_gen ?_ ?_)
    · rw [cutBoundary_compl, heq]
    · simp only [Set.mem_compl_iff]; tauto

/-- Ultrafilter finiteness theorem: in a group with finite symmetric generating set `S`, for any
`x, y ∈ G`, the set of minimal proper `S`-cuts containing `x` and excluding `y` is finite. -/
theorem finite_separatingMinimalCuts {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤) (x y : G) :
    {B : Set G | IsMinimalProperCut S B ∧ x ∈ B ∧ y ∉ B}.Finite := by
  classical
  set 𝓕 : Set (Set G) := {B : Set G | IsMinimalProperCut S B ∧ x ∈ B ∧ y ∉ B}
  by_contra hnot_fin
  have h𝓕_inf : Infinite 𝓕 := Set.infinite_coe_iff.mpr hnot_fin
  obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter 𝓕)
  set L : Set G := {g : G | {B : 𝓕 | g ∈ B.1} ∈ (U : Filter 𝓕)}
  have hmem_L : ∀ g : G, g ∈ L ↔ {B : 𝓕 | g ∈ B.1} ∈ (U : Filter 𝓕) := fun _ ↦ Iff.rfl
  have hnot_mem_L : ∀ g : G, g ∉ L ↔ {B : 𝓕 | g ∉ B.1} ∈ (U : Filter 𝓕) := by
    intro g
    have hc : ({B : 𝓕 | g ∉ B.1} : Set 𝓕) = ({B : 𝓕 | g ∈ B.1} : Set 𝓕)ᶜ := rfl
    rw [hmem_L, hc]
    exact U.compl_mem_iff_notMem.symm
  have hxL : x ∈ L := by
    rw [hmem_L]
    exact Filter.univ_mem' fun B ↦ B.2.2.1
  have hyL : y ∉ L := by
    rw [hnot_mem_L]
    exact Filter.univ_mem' fun B ↦ B.2.2.2
  have hbnd_mem : ∀ p : G × G, p ∈ cutBoundary S L →
      {B : 𝓕 | p ∈ cutBoundary S B.1} ∈ (U : Filter 𝓕) := by
    rintro ⟨g, s⟩ ⟨hs, hside⟩
    rcases hside with ⟨hgL, hgsL⟩ | ⟨hgL, hgsL⟩
    · refine Filter.mem_of_superset
        (Filter.inter_mem ((hmem_L g).mp hgL) ((hnot_mem_L (g * s)).mp hgsL)) ?_
      intro B ⟨hgB, hgsB⟩
      exact ⟨hs, .inl ⟨hgB, hgsB⟩⟩
    · refine Filter.mem_of_superset
        (Filter.inter_mem ((hnot_mem_L g).mp hgL) ((hmem_L (g * s)).mp hgsL)) ?_
      intro B ⟨hgB, hgsB⟩
      exact ⟨hs, .inr ⟨hgB, hgsB⟩⟩
  have hfin_bound : ∀ F : Finset (G × G), (↑F : Set (G × G)) ⊆ cutBoundary S L →
      F.card ≤ minCutSize S := by
    intro F hF
    have hall : (⋂ p ∈ F, {B : 𝓕 | p ∈ cutBoundary S B.1}) ∈ (U : Filter 𝓕) :=
      (Filter.biInter_finset_mem F).mpr fun p hp ↦ hbnd_mem p (hF hp)
    rcases Filter.nonempty_of_mem hall with ⟨B, hB⟩
    have hsub : (↑F : Set (G × G)) ⊆ cutBoundary S B.1 := fun p hp ↦
      Set.mem_iInter₂.mp hB p hp
    have hcard := Set.ncard_le_ncard hsub B.2.1.1.1
    rw [Set.ncard_coe_finset, B.2.1.ncard_eq_minCutSize] at hcard
    exact hcard
  have hL_fin : (cutBoundary S L).Finite := by
    by_contra hinf_L
    obtain ⟨F, hF_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf_L (minCutSize S + 1)
    have hle := hfin_bound F hF_sub
    omega
  obtain ⟨F₀, hF₀⟩ := hL_fin.exists_finset_coe
  have hL_le : (cutBoundary S L).ncard ≤ minCutSize S := by
    rw [← hF₀, Set.ncard_coe_finset]
    exact hfin_bound F₀ (by rw [hF₀])
  by_cases hL_proper : IsProperCut L
  · have hL_prop : IsProperAlmostInvariant S L := ⟨hL_fin, hL_proper⟩
    rcases Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ (U : Filter 𝓕)) with ⟨B₀, -⟩
    have hmin_le : minCutSize S ≤ (cutBoundary S L).ncard := by
      rw [← B₀.2.1.ncard_eq_minCutSize]
      exact B₀.2.1.2 L hL_prop
    have hL_card : (cutBoundary S L).ncard = minCutSize S := le_antisymm hL_le hmin_le
    have hall : (⋂ p ∈ F₀, {B : 𝓕 | p ∈ cutBoundary S B.1}) ∈ (U : Filter 𝓕) :=
      (Filter.biInter_finset_mem F₀).mpr fun p hp ↦ hbnd_mem p (hF₀ ▸ hp)
    have hsub_two : (⋂ p ∈ F₀, {B : 𝓕 | p ∈ cutBoundary S B.1}) ⊆
        {B : 𝓕 | B.1 = L ∨ B.1 = Lᶜ} := by
      intro B hB
      have hsub : cutBoundary S L ⊆ cutBoundary S B.1 := by
        rw [← hF₀]
        intro p hp
        exact Set.mem_iInter₂.mp hB p hp
      have heq_b : cutBoundary S L = cutBoundary S B.1 :=
        Set.eq_of_subset_of_ncard_le hsub
          (by rw [hL_card, B.2.1.ncard_eq_minCutSize]) B.2.1.1.1
      exact eq_or_eq_compl_of_cutBoundary_eq hS_symm hS_gen heq_b.symm
    have hfin_two : ({B : 𝓕 | B.1 = L ∨ B.1 = Lᶜ} : Set 𝓕).Finite := by
      have himg : (Subtype.val '' ({B : 𝓕 | B.1 = L ∨ B.1 = Lᶜ} : Set 𝓕)) ⊆ {Lᶜ, L} := by
        rintro _ ⟨B, hB, rfl⟩
        exact hB.symm
      exact ((Set.finite_singleton L).insert Lᶜ).subset himg |>.of_finite_image
        Subtype.val_injective.injOn
    have hcompl_mem : ({B : 𝓕 | B.1 = L ∨ B.1 = Lᶜ} : Set 𝓕)ᶜ ∈ (U : Filter 𝓕) :=
      hU_le (Filter.mem_cofinite.mpr (by simpa using hfin_two))
    exact Ultrafilter.compl_notMem_iff.mpr (Filter.mem_of_superset hall hsub_two) hcompl_mem
  · rw [IsProperCut, not_and_or, Set.not_infinite, Set.not_infinite] at hL_proper
    rcases hL_proper with hfin_side | hfin_side
    · obtain ⟨FL, hFL⟩ := hfin_side.exists_finset_coe
      obtain ⟨FS, hFS⟩ := hS_fin.exists_finset_coe
      set Fnbr : Finset G := FL.biUnion fun z ↦ FS.image fun s ↦ z * s
      have hmem_all : ((⋂ z ∈ FL, {B : 𝓕 | z ∈ B.1}) ∩
          (⋂ w ∈ Fnbr \ FL, {B : 𝓕 | w ∉ B.1})) ∈ (U : Filter 𝓕) :=
        Filter.inter_mem
          ((Filter.biInter_finset_mem FL).mpr fun z hz ↦
            (hmem_L z).mp (by rw [← hFL]; exact hz))
          ((Filter.biInter_finset_mem (Fnbr \ FL)).mpr fun w hw ↦
            (hnot_mem_L w).mp (by
              rw [← hFL]; exact Finset.mem_coe.not.mpr (Finset.mem_sdiff.mp hw).2))
      rcases Filter.nonempty_of_mem hmem_all with ⟨B, _, hB₂⟩
      obtain ⟨z₀, hz₀B, hz₀L⟩ := (B.2.1.1.2.1.sdiff hfin_side).nonempty
      have hreach := B.2.1.inducedReachable hS_symm hS_gen B.2.2.1 hz₀B
      have htrap : ∀ u v : G, InducedReachable S B.1 u v → u ∈ L → v ∈ L := by
        intro u v huv huL
        induction huv with
        | refl _ => exact huL
        | @step w s _ hs hwB ih =>
          have hwL : w ∈ L := ih
          have hwFL : w ∈ FL := Finset.mem_coe.mp (hFL.symm ▸ hwL)
          have hsFS : s ∈ FS := Finset.mem_coe.mp (hFS.symm ▸ hs)
          have hws_nbr : w * s ∈ Fnbr :=
            Finset.mem_biUnion.mpr ⟨w, hwFL, Finset.mem_image.mpr ⟨s, hsFS, rfl⟩⟩
          by_contra hwsL
          have hwsFL : w * s ∉ FL := fun hmem ↦ hwsL (hFL ▸ Finset.mem_coe.mpr hmem)
          have hnotB : w * s ∉ B.1 :=
            Set.mem_iInter₂.mp hB₂ (w * s) (Finset.mem_sdiff.mpr ⟨hws_nbr, hwsFL⟩)
          exact hnotB hwB
      exact hz₀L (htrap x z₀ hreach hxL)
    · obtain ⟨FLc, hFLc⟩ := hfin_side.exists_finset_coe
      obtain ⟨FS, hFS⟩ := hS_fin.exists_finset_coe
      set Fnbr : Finset G := FLc.biUnion fun z ↦ FS.image fun s ↦ z * s
      have hmem_all : ((⋂ z ∈ FLc, {B : 𝓕 | z ∉ B.1}) ∩
          (⋂ w ∈ Fnbr \ FLc, {B : 𝓕 | w ∈ B.1})) ∈ (U : Filter 𝓕) :=
        Filter.inter_mem
          ((Filter.biInter_finset_mem FLc).mpr fun z hz ↦
            (hnot_mem_L z).mp (by
              have hz' : z ∈ Lᶜ := hFLc ▸ Finset.mem_coe.mpr hz
              exact hz'))
          ((Filter.biInter_finset_mem (Fnbr \ FLc)).mpr fun w hw ↦
            (hmem_L w).mp (by
              have hw' : w ∉ Lᶜ := fun hmem ↦
                (Finset.mem_sdiff.mp hw).2 (Finset.mem_coe.mp (hFLc.symm ▸ hmem))
              exact Set.not_notMem.mp hw'))
      rcases Filter.nonempty_of_mem hmem_all with ⟨B, _, hB₂⟩
      obtain ⟨z₀, hz₀Bc, hz₀Lc⟩ := (B.2.1.1.2.2.sdiff hfin_side).nonempty
      have hBc_min : IsMinimalProperCut S B.1ᶜ := isMinimalProperCut_compl_iff.mpr B.2.1
      have hreach := hBc_min.inducedReachable hS_symm hS_gen B.2.2.2 hz₀Bc
      have htrap : ∀ u v : G, InducedReachable S B.1ᶜ u v → u ∈ Lᶜ → v ∈ Lᶜ := by
        intro u v huv huLc
        induction huv with
        | refl _ => exact huLc
        | @step w s _ hs hwBc ih =>
          have hwLc : w ∈ Lᶜ := ih
          have hwFLc : w ∈ FLc := Finset.mem_coe.mp (hFLc.symm ▸ hwLc)
          have hsFS : s ∈ FS := Finset.mem_coe.mp (hFS.symm ▸ hs)
          have hws_nbr : w * s ∈ Fnbr :=
            Finset.mem_biUnion.mpr ⟨w, hwFLc, Finset.mem_image.mpr ⟨s, hsFS, rfl⟩⟩
          by_contra hwsLc
          have hwsFLc : w * s ∉ FLc := fun hmem ↦ hwsLc (hFLc ▸ Finset.mem_coe.mpr hmem)
          have hinB : w * s ∈ B.1 :=
            Set.mem_iInter₂.mp hB₂ (w * s) (Finset.mem_sdiff.mpr ⟨hws_nbr, hwsFLc⟩)
          exact hwBc hinB
      exact hz₀Lc (htrap y z₀ hreach hyL)

/-- Every minimal proper `S`-cut crosses only finitely many minimal proper `S`-cuts. -/
theorem IsMinimalProperCut.finite_crossingMinimalCuts {S A : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsMinimalProperCut S A) : (crossingMinimalCuts S A).Finite := by
  set V₁ : Set G := Prod.fst '' cutBoundary S A
  have hV₁_fin : V₁.Finite := hA.1.1.image Prod.fst
  refine (hV₁_fin.biUnion fun x _ ↦ hV₁_fin.biUnion fun y _ ↦
    finite_separatingMinimalCuts hS_fin hS_symm hS_gen x y).subset ?_
  intro B ⟨hB_min, ⟨x₁, hx₁A, hx₁B⟩, ⟨x₂, hx₂A, hx₂Bc⟩, ⟨x₃, hx₃Ac, hx₃B⟩, ⟨x₄, hx₄Ac, hx₄Bc⟩⟩
  have hex_x : ∃ x ∈ V₁, x ∈ B := by
    have hreach := hB_min.inducedReachable hS_symm hS_gen hx₁B hx₃B
    clear hx₁B hx₃B
    induction hreach with
    | refl _ => exact absurd hx₁A hx₃Ac
    | @step z s hxz hs _ ih =>
      by_cases hzA : z ∈ A
      · exact ⟨z, ⟨(z, s), ⟨hs, .inl ⟨hzA, hx₃Ac⟩⟩, rfl⟩, hxz.mem_right⟩
      · exact ih hzA
  have hex_y : ∃ y ∈ V₁, y ∉ B := by
    have hBc_min : IsMinimalProperCut S Bᶜ := isMinimalProperCut_compl_iff.mpr hB_min
    have hreach := hBc_min.inducedReachable hS_symm hS_gen hx₂Bc hx₄Bc
    clear hx₂Bc hx₄Bc
    induction hreach with
    | refl _ => exact absurd hx₂A hx₄Ac
    | @step z s hxz hs _ ih =>
      by_cases hzA : z ∈ A
      · exact ⟨z, ⟨(z, s), ⟨hs, .inl ⟨hzA, hx₄Ac⟩⟩, rfl⟩, hxz.mem_right⟩
      · exact ih hzA
  rcases hex_x with ⟨x, hxV₁, hxB⟩
  rcases hex_y with ⟨y, hyV₁, hyB⟩
  exact Set.mem_biUnion hxV₁ (Set.mem_biUnion hyV₁ ⟨hB_min, hxB, hyB⟩)

omit [Group G] in
/-- If `(Xᶜ ∩ Yᶜ)` is nonempty and `D` crosses `X ∩ Y`, then `D` crosses either `X` or `Y`. -/
theorem crossCuts_left_or_right_of_inter {X Y D : Set G}
    (hne : (Xᶜ ∩ Yᶜ).Nonempty) (h : CrossCuts (X ∩ Y) D) :
    CrossCuts X D ∨ CrossCuts Y D := by
  by_contra hnot
  rw [not_or, not_crossCuts_iff_areNestedCuts, not_crossCuts_iff_areNestedCuts] at hnot
  rcases h with ⟨⟨z₁, hz₁XY, hz₁D⟩, ⟨z₂, hz₂XY, hz₂Dc⟩, ⟨z₃, hz₃c, hz₃D⟩, ⟨z₄, hz₄c, hz₄Dc⟩⟩
  rcases hne with ⟨w, hwXc, hwYc⟩
  rcases hnot with ⟨hX, hY⟩
  have hX' : D ⊆ X ∨ Dᶜ ⊆ X := by
    rcases hX with hX | hX | hX | hX
    · exact absurd (hX hz₂XY.1) hz₂Dc
    · exact absurd hz₁D (hX hz₁XY.1)
    · exact .inl hX
    · exact .inr hX
  have hY' : D ⊆ Y ∨ Dᶜ ⊆ Y := by
    rcases hY with hY | hY | hY | hY
    · exact absurd (hY hz₂XY.2) hz₂Dc
    · exact absurd hz₁D (hY hz₁XY.2)
    · exact .inl hY
    · exact .inr hY
  rcases hX' with hDX | hDcX <;> rcases hY' with hDY | hDcY
  · exact hz₃c ⟨hDX hz₃D, hDY hz₃D⟩
  · by_cases hwD : w ∈ D
    · exact hwXc (hDX hwD)
    · exact hwYc (hDcY hwD)
  · by_cases hwD : w ∈ D
    · exact hwYc (hDY hwD)
    · exact hwXc (hDcX hwD)
  · exact hz₄c ⟨hDcX hz₄Dc, hDcY hz₄Dc⟩

/-- **Dunwoody's Nested Cut Theorem**: if a group `G` with finite symmetric generating set `S`
admits a proper `S`-almost invariant cut, then `G` admits a minimal proper `S`-cut `A` such that
`A` is nested with `g • A` and `g • Aᶜ` for every `g ∈ G`. -/
theorem exists_nested_minimalProperCut {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hex : ∃ A : Set G, IsProperAlmostInvariant S A) :
    ∃ A : Set G, IsMinimalProperCut S A ∧
      (∀ g : G, AreNestedCuts A (g • A)) ∧ (∀ g : G, AreNestedCuts A (g • Aᶜ)) := by
  obtain ⟨A₀, hA₀⟩ := exists_isMinimalProperCut hex
  set S_cr : Set ℕ :=
    {m : ℕ | ∃ A : Set G, IsMinimalProperCut S A ∧ (crossingMinimalCuts S A).ncard = m}
  have hmem : sInf S_cr ∈ S_cr := Nat.sInf_mem ⟨(crossingMinimalCuts S A₀).ncard, A₀, hA₀, rfl⟩
  rcases hmem with ⟨A, hA_min, hA_cr⟩
  have hle_cr : ∀ C : Set G, IsMinimalProperCut S C →
      (crossingMinimalCuts S A).ncard ≤ (crossingMinimalCuts S C).ncard := by
    intro C hC
    rw [hA_cr]
    exact Nat.sInf_le ⟨C, hC, rfl⟩
  have hnested : ∀ g : G, AreNestedCuts A (g • A) := by
    intro g
    by_contra hnot_nest
    have hcr_gA : CrossCuts A (g • A) := not_areNestedCuts_iff_crossCuts.mp hnot_nest
    have hgA_min : IsMinimalProperCut S (g • A) := isMinimalProperCut_smul_iff g |>.mpr hA_min
    have hex_B : ∃ B : Set G, IsMinimalProperCut S B ∧ CrossCuts A B ∧
        (crossingMinimalCuts S B).ncard = (crossingMinimalCuts S A).ncard ∧
        IsMinimalProperCut S (A ∩ B) ∧ IsMinimalProperCut S (Aᶜ ∩ Bᶜ) := by
      rcases hA_min.inter_compl_or_diff hgA_min with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
      · exact ⟨g • A, hgA_min, hcr_gA, ncard_crossingMinimalCuts_smul g S A, hm1, hm2⟩
      · refine ⟨(g • A)ᶜ, isMinimalProperCut_compl_iff.mpr hgA_min,
          crossCuts_compl_right_iff.mpr hcr_gA, ?_, hm1, ?_⟩
        · rw [crossingMinimalCuts_compl, ncard_crossingMinimalCuts_smul]
        · have heq : Aᶜ ∩ (g • A)ᶜᶜ = g • A \ A := by ext x; simp [Set.mem_sdiff]; tauto
          rwa [heq]
    rcases hex_B with ⟨B, hB_min, hcr_AB, hB_cr, hC1_min, hC2_min⟩
    set C₁ : Set G := A ∩ B
    set C₂ : Set G := Aᶜ ∩ Bᶜ
    have hAB_ne : A ≠ B := by
      rintro rfl
      exact not_crossCuts_self A hcr_AB
    have hB_in_A : B ∈ crossingMinimalCuts S A := ⟨hB_min, hcr_AB⟩
    have hA_in_B : A ∈ crossingMinimalCuts S B := ⟨hA_min, hcr_AB.symm⟩
    have hunion_sub : crossingMinimalCuts S C₁ ∪ crossingMinimalCuts S C₂ ⊆
        (crossingMinimalCuts S A ∪ crossingMinimalCuts S B) \ {A, B} := by
      intro D hD
      rcases hD with ⟨hD_min, hD_cr⟩ | ⟨hD_min, hD_cr⟩
      · refine ⟨?_, ?_⟩
        · rcases crossCuts_left_or_right_of_inter hC2_min.1.2.1.nonempty hD_cr with hDA | hDB
          · exact .inl ⟨hD_min, hDA⟩
          · exact .inr ⟨hD_min, hDB⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩ <;> rintro rfl
          · rcases hD_cr.2.1 with ⟨z, hzC1, hzAc⟩
            exact hzAc hzC1.1
          · rcases hD_cr.2.1 with ⟨z, hzC1, hzBc⟩
            exact hzBc hzC1.2
      · refine ⟨?_, ?_⟩
        · have hne' : ((Aᶜ)ᶜ ∩ (Bᶜ)ᶜ).Nonempty := by
            simpa [compl_compl] using hC1_min.1.2.1.nonempty
          rcases crossCuts_left_or_right_of_inter hne' hD_cr with hDAc | hDBc
          · exact .inl ⟨hD_min, crossCuts_compl_left_iff.mp hDAc⟩
          · exact .inr ⟨hD_min, crossCuts_compl_left_iff.mp hDBc⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨?_, ?_⟩ <;> rintro rfl
          · rcases hD_cr.1 with ⟨z, hzC2, hzA⟩
            exact hzC2.1 hzA
          · rcases hD_cr.1 with ⟨z, hzC2, hzB⟩
            exact hzC2.2 hzB
    have hinter_sub : crossingMinimalCuts S C₁ ∩ crossingMinimalCuts S C₂ ⊆
        crossingMinimalCuts S A ∩ crossingMinimalCuts S B := by
      rintro D ⟨⟨hD_min, hD1⟩, ⟨_, hD2⟩⟩
      refine ⟨⟨hD_min, ?_⟩, ⟨hD_min, ?_⟩⟩
      · exact ⟨hD1.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_left),
          hD1.2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_left),
          hD2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_left),
          hD2.2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)⟩
      · exact ⟨hD1.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_right),
          hD1.2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_right),
          hD2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_right),
          hD2.2.1.mono (Set.inter_subset_inter_left _ Set.inter_subset_right)⟩
    have hfinA := hA_min.finite_crossingMinimalCuts hS_fin hS_symm hS_gen
    have hfinB := hB_min.finite_crossingMinimalCuts hS_fin hS_symm hS_gen
    have hfinC1 := hC1_min.finite_crossingMinimalCuts hS_fin hS_symm hS_gen
    have hfinC2 := hC2_min.finite_crossingMinimalCuts hS_fin hS_symm hS_gen
    have hfinAB : (crossingMinimalCuts S A ∪ crossingMinimalCuts S B).Finite :=
      Set.Finite.union hfinA hfinB
    have hpair_sub : ({A, B} : Set (Set G)) ⊆
        crossingMinimalCuts S A ∪ crossingMinimalCuts S B := by
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · exact .inr hA_in_B
      · exact .inl hB_in_A
    have hpair_card : ({A, B} : Set (Set G)).ncard = 2 := Set.ncard_pair hAB_ne
    have hdiff_card : ((crossingMinimalCuts S A ∪ crossingMinimalCuts S B) \ {A, B}).ncard + 2 =
        (crossingMinimalCuts S A ∪ crossingMinimalCuts S B).ncard := by
      rw [← hpair_card]
      exact Set.ncard_sdiff_add_ncard_of_subset hpair_sub hfinAB
    have hu_le := Set.ncard_le_ncard hunion_sub (Set.Finite.subset hfinAB Set.sdiff_subset)
    have hi_le := Set.ncard_le_ncard hinter_sub (Set.Finite.subset hfinA Set.inter_subset_left)
    have h12 := Set.ncard_union_add_ncard_inter
      (crossingMinimalCuts S C₁) (crossingMinimalCuts S C₂) hfinC1 hfinC2
    have hAB := Set.ncard_union_add_ncard_inter
      (crossingMinimalCuts S A) (crossingMinimalCuts S B) hfinA hfinB
    have hle1 : (crossingMinimalCuts S A).ncard ≤ (crossingMinimalCuts S C₁).ncard :=
      hle_cr C₁ hC1_min
    have hle2 : (crossingMinimalCuts S A).ncard ≤ (crossingMinimalCuts S C₂).ncard :=
      hle_cr C₂ hC2_min
    omega
  refine ⟨A, hA_min, hnested, fun g ↦ ?_⟩
  have hcompl : g • Aᶜ = (g • A)ᶜ := by ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [hcompl, areNestedCuts_compl_right_iff]
  exact hnested g

/-- In a connected Cayley graph, the unoriented stabilizer `{g ∈ G | g • A = A ∨ g • A = Aᶜ}` of any
proper `S`-almost invariant cut `A` is finite. -/
theorem finite_smul_eq_or_compl {S A : Set G}
    (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤)
    (hA : IsProperAlmostInvariant S A) :
    {g : G | g • A = A ∨ g • A = Aᶜ}.Finite := by
  obtain ⟨⟨x₀, s₀⟩, hp₀⟩ :=
    cutBoundary_nonempty_of_nonempty_compl hS_symm hS_gen hA.2.1.nonempty hA.2.2.nonempty
  set V₁ : Set G := Prod.fst '' cutBoundary S A
  have hV₁_fin : V₁.Finite := hA.1.image Prod.fst
  have hmap : ∀ g ∈ {g : G | g • A = A ∨ g • A = Aᶜ}, g * x₀ ∈ V₁ := by
    intro g hg
    have hb_eq : cutBoundary S (g • A) = cutBoundary S A := by
      rcases hg with hg | hg
      · rw [hg]
      · rw [hg, cutBoundary_compl]
    have hmem : (g * x₀, s₀) ∈ cutBoundary S (g • A) := by
      rw [cutBoundary_smul]
      exact ⟨(x₀, s₀), hp₀, rfl⟩
    rw [hb_eq] at hmem
    exact ⟨(g * x₀, s₀), hmem, rfl⟩
  refine (hV₁_fin.subset (Set.image_subset_iff.mpr fun g hg ↦ hmap g hg)).of_finite_image ?_
  intro g₁ _ g₂ _ heq
  exact mul_right_cancel heq

end LocalFinitenessAndNesting

section CutWitnesses

/-- The standard symmetric generating set `{1, -1}` of `Multiplicative ℤ`. -/
def intStdSymmGen : Set (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

/-- The nonnegative ray `{n ∈ ℤ | 0 ≤ n}` inside `Multiplicative ℤ`. -/
def intNonnegRay : Set (Multiplicative ℤ) :=
  {x : Multiplicative ℤ | 0 ≤ x.toAdd}

/-- Membership in `intNonnegRay`. -/
@[simp, grind =] theorem mem_intNonnegRay_iff {x : Multiplicative ℤ} :
    x ∈ intNonnegRay ↔ 0 ≤ x.toAdd := Iff.rfl

/-- `intStdSymmGen` is finite, symmetric, and generates `Multiplicative ℤ`. -/
theorem intStdSymmGen_props :
    intStdSymmGen.Finite ∧ intStdSymmGen⁻¹ ⊆ intStdSymmGen ∧
      Subgroup.closure intStdSymmGen = ⊤ := by
  refine ⟨(Set.finite_singleton _).insert _, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_inv, intStdSymmGen, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h | h
    · right; exact inv_eq_iff_eq_inv.mp h
    · left; exact inv_eq_iff_eq_inv.mp h
  · rw [eq_top_iff]
    intro x _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure intStdSymmGen :=
      Subgroup.subset_closure (.inl rfl)
    have hz : x = (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd := by
      ext; simp
    rw [hz]
    exact Subgroup.zpow_mem _ h1 x.toAdd

/-- Positive two-ended witness: the nonnegative ray `intNonnegRay` in `Multiplicative ℤ` is a
minimal proper `intStdSymmGen`-cut with directed edge boundary of cardinality `2`. -/
theorem isMinimalProperCut_intNonnegRay :
    IsMinimalProperCut intStdSymmGen intNonnegRay ∧
      (cutBoundary intStdSymmGen intNonnegRay).ncard = 2 := by
  have hbnd : cutBoundary intStdSymmGen intNonnegRay =
      {(Multiplicative.ofAdd 0, Multiplicative.ofAdd (-1)),
       (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1)} := by
    ext ⟨g, s⟩
    simp only [mem_cutBoundary_iff, intStdSymmGen, intNonnegRay, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, toAdd_mul, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, ⟨hg, hgs⟩ | ⟨hg, hgs⟩⟩
      · simp only [toAdd_ofAdd] at hg hgs; omega
      · right
        simp only [toAdd_ofAdd] at hg hgs
        exact ⟨Multiplicative.toAdd.injective (by simp [toAdd_ofAdd]; omega), rfl⟩
      · left
        simp only [toAdd_ofAdd] at hg hgs
        have h0 : g.toAdd = 0 := by omega
        exact ⟨Multiplicative.toAdd.injective (by rw [h0, toAdd_ofAdd]), rfl⟩
      · simp only [toAdd_ofAdd] at hg hgs; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨.inr rfl, .inl ?_⟩; simp
      · refine ⟨.inl rfl, .inr ?_⟩; simp
  have hne_pair : (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (-1 : ℤ)) ≠
      (Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (1 : ℤ)) := by decide
  have hcard : (cutBoundary intStdSymmGen intNonnegRay).ncard = 2 := by
    rw [hbnd]
    exact Set.ncard_pair hne_pair
  have hfin : IsAlmostInvariant intStdSymmGen intNonnegRay := by
    rw [IsAlmostInvariant, hbnd]
    exact (Set.finite_singleton _).insert _
  have hinf1 : intNonnegRay.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ))
      (fun m n h ↦ by simpa using Multiplicative.ofAdd.injective h) fun n ↦ ?_
    simp [intNonnegRay]
  have hinf2 : intNonnegRayᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ Multiplicative.ofAdd (-(n : ℤ) - 1))
      (fun m n h ↦ by
        have h' := Multiplicative.ofAdd.injective h
        omega) fun n ↦ ?_
    simp [intNonnegRay]
    omega
  have hprop : IsProperAlmostInvariant intStdSymmGen intNonnegRay := ⟨hfin, hinf1, hinf2⟩
  refine ⟨⟨hprop, fun B hB ↦ ?_⟩, hcard⟩
  rw [hcard]
  rcases intStdSymmGen_props with ⟨_, hS_symm, hS_gen⟩
  obtain ⟨⟨g, s⟩, hp⟩ :=
    cutBoundary_nonempty_of_nonempty_compl hS_symm hS_gen hB.2.1.nonempty hB.2.2.nonempty
  have hp_rev : (g * s, s⁻¹) ∈ cutBoundary intStdSymmGen B := cutBoundary_symm hS_symm hp
  have hne : (g, s) ≠ (g * s, s⁻¹) := by
    intro heq
    have hs : s ∈ intStdSymmGen := hp.1
    simp only [Prod.mk.injEq] at heq
    rcases hs with rfl | rfl <;>
    · have h1 := congrArg Multiplicative.toAdd heq.1
      simp at h1
  have hsub : {(g, s), (g * s, s⁻¹)} ⊆ cutBoundary intStdSymmGen B := by
    rintro p (rfl | rfl)
    · exact hp
    · exact hp_rev
  calc 2 = ({(g, s), (g * s, s⁻¹)} : Set _).ncard := (Set.ncard_pair hne).symm
    _ ≤ (cutBoundary intStdSymmGen B).ncard := Set.ncard_le_ncard hsub hB.1

/-- The standard `4`-element symmetric generating set `{(±1, 0), (0, ±1)}` of
`Multiplicative (ℤ × ℤ)`. -/
def z2StdSymmGen : Set (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
   Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, -1)}

private theorem mem_iff_of_no_horizontal_boundary {A : Set (Multiplicative (ℤ × ℤ))}
    {y : ℤ} (hno : ∀ x : ℤ,
      (Multiplicative.ofAdd (x, y), Multiplicative.ofAdd (1, 0)) ∉ cutBoundary z2StdSymmGen A)
    (x₁ x₂ : ℤ) :
    Multiplicative.ofAdd (x₁, y) ∈ A ↔ Multiplicative.ofAdd (x₂, y) ∈ A := by
  suffices hstep : ∀ x : ℤ, ∀ n : ℕ,
      Multiplicative.ofAdd (x, y) ∈ A ↔ Multiplicative.ofAdd (x + n, y) ∈ A by
    rcases le_total x₁ x₂ with hle | hle
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, x₂ = x₁ + n := ⟨(x₂ - x₁).toNat, by omega⟩
      exact hn ▸ hstep x₁ n
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, x₁ = x₂ + n := ⟨(x₁ - x₂).toNat, by omega⟩
      exact hn ▸ (hstep x₂ n).symm
  intro x n
  induction n with
  | zero => simp
  | succ k ih =>
    have hb := hno (x + k)
    have hs : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ∈ z2StdSymmGen := .inl rfl
    have hmul : Multiplicative.ofAdd (x + ↑k, y) * Multiplicative.ofAdd (1, 0) =
        Multiplicative.ofAdd (x + ↑(k + 1), y) := by ext <;> simp [add_assoc]
    rw [mem_cutBoundary_iff, hmul] at hb
    by_cases h1 : Multiplicative.ofAdd (x + ↑k, y) ∈ A <;>
      by_cases h2 : Multiplicative.ofAdd (x + ↑(k + 1), y) ∈ A <;> tauto

private theorem mem_iff_of_no_vertical_boundary_le {A : Set (Multiplicative (ℤ × ℤ))}
    {x y₁ y₂ : ℤ} (hle : y₁ ≤ y₂)
    (hno : ∀ y : ℤ, y₁ ≤ y → y < y₂ →
      (Multiplicative.ofAdd (x, y), Multiplicative.ofAdd (0, 1)) ∉ cutBoundary z2StdSymmGen A) :
    Multiplicative.ofAdd (x, y₁) ∈ A ↔ Multiplicative.ofAdd (x, y₂) ∈ A := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, y₂ = y₁ + k := ⟨(y₂ - y₁).toNat, by omega⟩
  suffices hk : ∀ n : ℕ, n ≤ k →
      (Multiplicative.ofAdd (x, y₁) ∈ A ↔ Multiplicative.ofAdd (x, y₁ + n) ∈ A) from hk k le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hn)
    have hb := hno (y₁ + m) (by omega) (by omega)
    have hs : Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ∈ z2StdSymmGen := .inr (.inr (.inl rfl))
    have hmul : Multiplicative.ofAdd (x, y₁ + ↑m) * Multiplicative.ofAdd (0, 1) =
        Multiplicative.ofAdd (x, y₁ + ↑(m + 1)) := by ext <;> simp [add_assoc]
    rw [mem_cutBoundary_iff, hmul] at hb
    by_cases h1 : Multiplicative.ofAdd (x, y₁ + ↑m) ∈ A <;>
      by_cases h2 : Multiplicative.ofAdd (x, y₁ + ↑(m + 1)) ∈ A <;> tauto

private theorem mem_iff_of_no_vertical_boundary {A : Set (Multiplicative (ℤ × ℤ))}
    {x : ℤ} (hno : ∀ y : ℤ,
      (Multiplicative.ofAdd (x, y), Multiplicative.ofAdd (0, 1)) ∉ cutBoundary z2StdSymmGen A)
    (y₁ y₂ : ℤ) :
    Multiplicative.ofAdd (x, y₁) ∈ A ↔ Multiplicative.ofAdd (x, y₂) ∈ A := by
  rcases le_total y₁ y₂ with hle | hle
  · exact mem_iff_of_no_vertical_boundary_le hle fun y _ _ ↦ hno y
  · exact (mem_iff_of_no_vertical_boundary_le hle fun y _ _ ↦ hno y).symm

/-- Negative one-ended witness: `Multiplicative (ℤ × ℤ)` admits no proper `z2StdSymmGen`-almost
invariant cut. -/
theorem not_exists_isProperAlmostInvariant_z2 :
    ¬ ∃ A : Set (Multiplicative (ℤ × ℤ)), IsProperAlmostInvariant z2StdSymmGen A := by
  rintro ⟨A, hA_fin, hA_inf, hAc_inf⟩
  classical
  obtain ⟨FB, hFB⟩ := hA_fin.exists_finset_coe
  set M : ℤ := (FB.sup fun p ↦ (p.1.toAdd.1.natAbs + p.1.toAdd.2.natAbs : ℕ)) + 1
  have hM_pos : 0 < M := by omega
  have hout : ∀ x y : ℤ, (M ≤ |x| ∨ M ≤ |y|) → ∀ s : Multiplicative (ℤ × ℤ),
      (Multiplicative.ofAdd (x, y), s) ∉ cutBoundary z2StdSymmGen A := by
    intro x y hxy s hmem
    have hmem' : (Multiplicative.ofAdd (x, y), s) ∈ FB := Finset.mem_coe.mp (hFB.symm ▸ hmem)
    have hle := Finset.le_sup (f := fun p : Multiplicative (ℤ × ℤ) × Multiplicative (ℤ × ℤ) ↦
      (p.1.toAdd.1.natAbs + p.1.toAdd.2.natAbs : ℕ)) hmem'
    simp only [toAdd_ofAdd] at hle
    rcases hxy with hx | hy
    · have := Int.abs_eq_natAbs x; omega
    · have := Int.abs_eq_natAbs y; omega
  have hext_const : ∀ x y : ℤ, (M ≤ |x| ∨ M ≤ |y|) →
      (Multiplicative.ofAdd (x, y) ∈ A ↔ Multiplicative.ofAdd (M, M) ∈ A) := by
    have hM_abs : M ≤ |M| := le_abs_self M
    have hrow_M : ∀ x : ℤ, Multiplicative.ofAdd (x, M) ∈ A ↔ Multiplicative.ofAdd (M, M) ∈ A :=
      fun x ↦ mem_iff_of_no_horizontal_boundary (fun x' ↦ hout x' M (.inr hM_abs) _) x M
    have hrow_negM : ∀ x : ℤ,
        Multiplicative.ofAdd (x, -M) ∈ A ↔ Multiplicative.ofAdd (M, M) ∈ A := by
      intro x
      have hneg : M ≤ |-M| := by rw [abs_neg]; exact hM_abs
      rw [mem_iff_of_no_horizontal_boundary (fun x' ↦ hout x' (-M) (.inr hneg) _) x M]
      exact mem_iff_of_no_vertical_boundary (fun y' ↦ hout M y' (.inl hM_abs) _) (-M) M
    intro x y hxy
    rcases hxy with hx | hy
    · rw [mem_iff_of_no_vertical_boundary (fun y' ↦ hout x y' (.inl hx) _) y M]
      exact hrow_M x
    · rcases le_abs.mp hy with hy_pos | hy_neg
      · rw [← mem_iff_of_no_vertical_boundary_le hy_pos
          (fun y' hy₁ _ ↦ hout x y' (.inr (le_trans hy₁ (le_abs_self y'))) _)]
        exact hrow_M x
      · rw [mem_iff_of_no_vertical_boundary_le (show y ≤ -M by omega)
          (fun y' _ hy₂ ↦ hout x y' (.inr (le_trans (by omega) (neg_le_abs y'))) _)]
        exact hrow_negM x
  set N : ℕ := 2 * M.natAbs + 1
  set Box : Set (Multiplicative (ℤ × ℤ)) :=
    Set.range fun p : Fin N × Fin N ↦ Multiplicative.ofAdd ((p.1 : ℤ) - M, (p.2 : ℤ) - M)
  have hBox_fin : Box.Finite := Set.finite_range _
  have hout_box : ∀ g ∉ Box, M ≤ |g.toAdd.1| ∨ M ≤ |g.toAdd.2| := by
    intro g hnot
    by_contra hlt
    rw [not_or, not_le, not_le] at hlt
    rcases abs_lt.mp hlt.1 with ⟨hx1, hx2⟩
    rcases abs_lt.mp hlt.2 with ⟨hy1, hy2⟩
    refine hnot ⟨(⟨_, show (g.toAdd.1 + M).toNat < N by omega⟩,
      ⟨_, show (g.toAdd.2 + M).toNat < N by omega⟩), ?_⟩
    apply Multiplicative.toAdd.injective
    ext <;> simp <;> omega
  by_cases hMM : Multiplicative.ofAdd (M, M) ∈ A
  · refine hAc_inf (hBox_fin.subset fun g hgAc ↦ by_contra fun hnot ↦ hgAc ?_)
    rw [← ofAdd_toAdd g]
    exact (hext_const g.toAdd.1 g.toAdd.2 (hout_box g hnot)).mpr hMM
  · refine hA_inf (hBox_fin.subset fun g hgA ↦ by_contra fun hnot ↦ hMM ?_)
    exact (hext_const g.toAdd.1 g.toAdd.2 (hout_box g hnot)).mp (by simpa using hgA)

end CutWitnesses
end Group
end
