module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Complement

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Direct Sum Decompositions of Subsets of Additive Semigroups

This module develops the algebra of additive direct sum decompositions
`PaperLib.Set.IsAddDirectSum A B C` ($A \oplus B = C$) for subsets $A, B, C$ of an additive
semigroup $\Omega$:

1. **Definition and characterizations**: `PaperLib.Set.IsAddDirectSum A B C` asserts that the
   pointwise sumset `A + B` equals `C` and addition `(a, b) ↦ a + b` is injective on `A ×ˢ B`.
   We ship unfolding lemmas (`isAddDirectSum_def`, `isAddDirectSum_iff`,
   `isAddDirectSum_iff_existsUnique`), bridge to Mathlib's `AddSubgroup.IsComplement` when
   `C = Set.univ`, and translate-partition characterizations (`pairwiseDisjoint_add_right`,
   `pairwiseDisjoint_add_left`, `isAddDirectSum_iff_iUnion_add_right`,
   `isAddDirectSum_iff_iUnion_add_left`).
2. **Operations**: commutativity (`isAddDirectSum_comm`), left and right translation invariance
   (`isAddDirectSum_vadd_left_iff`, `isAddDirectSum_add_right_iff`), disjoint unions over left
   factors (`isAddDirectSum_iUnion_left`), and invariance under injective semigroup homomorphisms
   (`isAddDirectSum_image_iff`, `isAddDirectSum_image_addHom_iff`).
3. **Cartesian products**: exact equivalence between coordinate-wise direct sum decompositions
   `∀ i, PaperLib.Set.IsAddDirectSum (A i) (B i) (C i)` and the product decomposition
   `PaperLib.Set.IsAddDirectSum (Set.univ.pi A) (Set.univ.pi B) (Set.univ.pi C)` for nonempty
   subsets (`isAddDirectSum_univ_pi_iff`), plus the binary product specialization
   (`isAddDirectSum_prod_iff`).
4. **Witnesses and sharpness**: concrete non-degenerate witnesses (`2ℤ ⊕ {0, 1} = ℤ`,
   `[0, 1) ⊕ ℤ = ℝ`), a non-uniqueness negative witness (`{0, 1} + {0, 1} = {0, 1, 2}`), and
   sharpness counterexamples showing why cancellation is needed for translate-disjointness
   sufficiency and why nonemptiness is needed for the reverse product implication.

## Main declarations

- `PaperLib.Set.IsAddDirectSum`, `PaperLib.Set.isAddDirectSum_def`,
  `PaperLib.Set.isAddDirectSum_iff`, `PaperLib.Set.isAddDirectSum_iff_existsUnique`,
  `PaperLib.Set.isAddDirectSum_univ_iff_isAddComplement`.
- `PaperLib.Set.IsAddDirectSum.add_eq`, `PaperLib.Set.IsAddDirectSum.injOn_add`,
  `PaperLib.Set.IsAddDirectSum.pairwiseDisjoint_add_right`,
  `PaperLib.Set.IsAddDirectSum.pairwiseDisjoint_add_left`,
  `PaperLib.Set.isAddDirectSum_iff_iUnion_add_right`,
  `PaperLib.Set.isAddDirectSum_iff_iUnion_add_left`.
- `PaperLib.Set.IsAddDirectSum.symm`, `PaperLib.Set.isAddDirectSum_comm`,
  `PaperLib.Set.isAddDirectSum_vadd_left_iff`, `PaperLib.Set.isAddDirectSum_add_right_iff`,
  `PaperLib.Set.isAddDirectSum_iUnion_left`, `PaperLib.Set.isAddDirectSum_image_iff`,
  `PaperLib.Set.isAddDirectSum_image_addHom_iff`.
- `PaperLib.Set.isAddDirectSum_univ_pi_of_forall`, `PaperLib.Set.isAddDirectSum_univ_pi_iff`,
  `PaperLib.Set.isAddDirectSum_prod_iff`.
- `PaperLib.Set.isAddDirectSum_even_zeroOne_int`, `PaperLib.Set.not_isAddDirectSum_zeroOne_int`,
  `PaperLib.Set.isAddDirectSum_Ico_int_real`,
  `PaperLib.Set.exists_not_isAddDirectSum_of_pairwiseDisjoint_nonCancel`,
  `PaperLib.Set.not_isAddDirectSum_univ_pi_converse_of_empty`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Pointwise

namespace PaperLib.Set

/-! ### 1. Definition, Unfolding, and Basic Characterizations -/

section Basic

variable {Ω : Type*} [Add Ω]

/-- `PaperLib.Set.IsAddDirectSum A B C` ($A \oplus B = C$) holds when the pointwise sumset
`A + B` equals `C` and every element of `C` has a unique representation `a + b` with `a ∈ A` and
`b ∈ B`. -/
@[expose]
def IsAddDirectSum (A B C : Set Ω) : Prop :=
  A + B = C ∧ Set.InjOn (fun p : Ω × Ω ↦ p.1 + p.2) (A ×ˢ B)

/-- Definitional unfolding of `PaperLib.Set.IsAddDirectSum`. -/
theorem isAddDirectSum_def (A B C : Set Ω) :
    IsAddDirectSum A B C ↔ A + B = C ∧ Set.InjOn (fun p : Ω × Ω ↦ p.1 + p.2) (A ×ˢ B) :=
  Iff.rfl

/-- Element-wise characterization of `PaperLib.Set.IsAddDirectSum`. -/
@[grind =]
theorem isAddDirectSum_iff {A B C : Set Ω} :
    IsAddDirectSum A B C ↔
      A + B = C ∧ ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · rintro ⟨hsum, hinj⟩
    refine ⟨hsum, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
    exact Prod.ext_iff.mp (hinj (x₁ := (a₁, b₁)) (x₂ := (a₂, b₂)) ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ heq)
  · rintro ⟨hsum, huniq⟩
    refine ⟨hsum, fun ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ heq ↦ ?_⟩
    obtain ⟨ha, hb⟩ := huniq a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    exact Prod.ext ha hb

/-- Extract the pointwise sumset equality `A + B = C` from `A ⊕ B = C`. -/
theorem IsAddDirectSum.add_eq {A B C : Set Ω} (h : IsAddDirectSum A B C) : A + B = C :=
  h.1

/-- Extract injectivity of addition on `A ×ˢ B` from `A ⊕ B = C`. -/
theorem IsAddDirectSum.injOn_add {A B C : Set Ω} (h : IsAddDirectSum A B C) :
    Set.InjOn (fun p : Ω × Ω ↦ p.1 + p.2) (A ×ˢ B) :=
  h.2

/-- Unique-representation characterization of `Set.IsAddDirectSum`. -/
theorem isAddDirectSum_iff_existsUnique {A B C : Set Ω} :
    IsAddDirectSum A B C ↔
      A + B ⊆ C ∧ ∀ c ∈ C, ∃! p : Ω × Ω, p ∈ A ×ˢ B ∧ p.1 + p.2 = c := by
  rw [isAddDirectSum_def]
  constructor
  · rintro ⟨hsum, hinj⟩
    refine ⟨hsum.subset, fun c hc ↦ ?_⟩
    rw [← hsum] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hc
    exact ⟨(a, b), ⟨⟨ha, hb⟩, rfl⟩, fun q ⟨hq, hqeq⟩ ↦ hinj hq ⟨ha, hb⟩ hqeq⟩
  · rintro ⟨hsub, huniq⟩
    refine ⟨Set.Subset.antisymm hsub fun c hc ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, rfl⟩, _⟩ := huniq c hc
      exact Set.add_mem_add ha hb
    · have hmem : p.1 + p.2 ∈ C := hsub (Set.add_mem_add hp.1 hp.2)
      obtain ⟨r, _, hr⟩ := huniq (p.1 + p.2) hmem
      exact (hr p ⟨hp, rfl⟩).trans (hr q ⟨hq, hpq.symm⟩).symm

/-- Union of right translates equals the pointwise sumset. -/
theorem iUnion_add_right_eq_add (A B : Set Ω) :
    (⋃ b ∈ B, A + {b}) = A + B := by
  ext x
  simp only [Set.mem_iUnion, Set.add_singleton, Set.mem_image, Set.mem_add]
  exact ⟨fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h⟩⟩

/-- Union of left translates equals the pointwise sumset. -/
theorem iUnion_add_left_eq_add (A B : Set Ω) :
    (⋃ a ∈ A, {a} + B) = A + B := by
  ext x
  simp only [Set.mem_iUnion, Set.singleton_add, Set.mem_image, Set.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩

/-- In a direct sum `A ⊕ B = C`, the right translates `{A + {b} | b ∈ B}` are pairwise disjoint. -/
theorem IsAddDirectSum.pairwiseDisjoint_add_right {A B C : Set Ω} (h : IsAddDirectSum A B C) :
    B.PairwiseDisjoint (fun b ↦ A + {b}) := by
  intro b₁ hb₁ b₂ hb₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Set.add_singleton, Set.mem_image] at hx₁ hx₂
  obtain ⟨a₁, ha₁, rfl⟩ := hx₁
  obtain ⟨a₂, ha₂, heq⟩ := hx₂
  exact hne ((isAddDirectSum_iff.mp h).2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq.symm).2

/-- In a direct sum `A ⊕ B = C`, the left translates `{{a} + B | a ∈ A}` are pairwise disjoint. -/
theorem IsAddDirectSum.pairwiseDisjoint_add_left {A B C : Set Ω} (h : IsAddDirectSum A B C) :
    A.PairwiseDisjoint (fun a ↦ {a} + B) := by
  intro a₁ ha₁ a₂ ha₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Set.singleton_add, Set.mem_image] at hx₁ hx₂
  obtain ⟨b₁, hb₁, rfl⟩ := hx₁
  obtain ⟨b₂, hb₂, heq⟩ := hx₂
  exact hne ((isAddDirectSum_iff.mp h).2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq.symm).1

end Basic

/-! ### 2. Bridge to `AddSubgroup.IsComplement` and Translate-Partition Equivalences -/

section CancelAndGroup

/-- In an additive group, `A ⊕ B = univ` is equivalent to `AddSubgroup.IsComplement A B`. -/
theorem isAddDirectSum_univ_iff_isAddComplement {G : Type*} [AddGroup G] (A B : Set G) :
    IsAddDirectSum A B Set.univ ↔ AddSubgroup.IsComplement A B := by
  rw [isAddDirectSum_iff_existsUnique, AddSubgroup.isComplement_iff_existsUnique]
  constructor
  · rintro ⟨_, huniq⟩ g
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, hu⟩ := huniq g trivial
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h' ↦ ?_⟩
    have heq := hu (a', b') ⟨⟨ha', hb'⟩, h'⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
  · intro h
    refine ⟨Set.subset_univ _, fun g _ ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, hu⟩ := h g
    refine ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, fun ⟨a', b'⟩ ⟨⟨ha', hb'⟩, h'⟩ ↦ ?_⟩
    have heq := hu (⟨a', ha'⟩, ⟨b', hb'⟩) h'
    exact Prod.ext (congrArg (fun p ↦ p.1.1) heq) (congrArg (fun p ↦ p.2.1) heq)

/-- In a left-cancellative additive magma, `A + B = C` together with pairwise disjointness of left
translates `{a} + B` implies `A ⊕ B = C`. -/
theorem isAddDirectSum_of_pairwiseDisjoint_add_left {Ω : Type*} [Add Ω] [IsLeftCancelAdd Ω]
    {A B C : Set Ω} (hsum : A + B = C)
    (hdisj : A.PairwiseDisjoint (fun a ↦ {a} + B)) :
    IsAddDirectSum A B C := by
  rw [isAddDirectSum_iff]
  refine ⟨hsum, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
  have ha : a₁ = a₂ := by
    by_contra hne
    have hd := hdisj ha₁ ha₂ hne
    have hmem₁ : a₁ + b₁ ∈ ({a₁} + B : Set Ω) := by
      rw [Set.singleton_add]; exact ⟨b₁, hb₁, rfl⟩
    have hmem₂ : a₁ + b₁ ∈ ({a₂} + B : Set Ω) := by
      rw [Set.singleton_add]; exact ⟨b₂, hb₂, heq.symm⟩
    exact Set.disjoint_left.mp hd hmem₁ hmem₂
  subst ha
  exact ⟨rfl, add_left_cancel heq⟩

/-- In a right-cancellative additive magma, `A + B = C` together with pairwise disjointness of right
translates `A + {b}` implies `A ⊕ B = C`. -/
theorem isAddDirectSum_of_pairwiseDisjoint_add_right {Ω : Type*} [Add Ω] [IsRightCancelAdd Ω]
    {A B C : Set Ω} (hsum : A + B = C)
    (hdisj : B.PairwiseDisjoint (fun b ↦ A + {b})) :
    IsAddDirectSum A B C := by
  rw [isAddDirectSum_iff]
  refine ⟨hsum, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
  have hb : b₁ = b₂ := by
    by_contra hne
    have hd := hdisj hb₁ hb₂ hne
    have hmem₁ : a₁ + b₁ ∈ (A + {b₁} : Set Ω) := by
      rw [Set.add_singleton]; exact ⟨a₁, ha₁, rfl⟩
    have hmem₂ : a₁ + b₁ ∈ (A + {b₂} : Set Ω) := by
      rw [Set.add_singleton]; exact ⟨a₂, ha₂, heq.symm⟩
    exact Set.disjoint_left.mp hd hmem₁ hmem₂
  subst hb
  exact ⟨add_right_cancel heq, rfl⟩

/-- In a right-cancellative additive magma, `A ⊕ B = C` is equivalent to `C = ⋃ b ∈ B, A + {b}`
with the right translates `{A + {b} | b ∈ B}` pairwise disjoint. -/
theorem isAddDirectSum_iff_iUnion_add_right {Ω : Type*} [Add Ω] [IsRightCancelAdd Ω]
    {A B C : Set Ω} :
    IsAddDirectSum A B C ↔
      (⋃ b ∈ B, A + {b}) = C ∧ B.PairwiseDisjoint (fun b ↦ A + {b}) := by
  rw [iUnion_add_right_eq_add]
  exact ⟨fun h ↦ ⟨h.add_eq, h.pairwiseDisjoint_add_right⟩,
    fun ⟨hsum, hdisj⟩ ↦ isAddDirectSum_of_pairwiseDisjoint_add_right hsum hdisj⟩

/-- In a left-cancellative additive magma, `A ⊕ B = C` is equivalent to `C = ⋃ a ∈ A, {a} + B`
with the left translates `{{a} + B | a ∈ A}` pairwise disjoint. -/
theorem isAddDirectSum_iff_iUnion_add_left {Ω : Type*} [Add Ω] [IsLeftCancelAdd Ω]
    {A B C : Set Ω} :
    IsAddDirectSum A B C ↔
      (⋃ a ∈ A, {a} + B) = C ∧ A.PairwiseDisjoint (fun a ↦ {a} + B) := by
  rw [iUnion_add_left_eq_add]
  exact ⟨fun h ↦ ⟨h.add_eq, h.pairwiseDisjoint_add_left⟩,
    fun ⟨hsum, hdisj⟩ ↦ isAddDirectSum_of_pairwiseDisjoint_add_left hsum hdisj⟩

end CancelAndGroup

/-! ### 3. Commutativity, Translation, Disjoint Unions, and Homomorphisms -/

section Operations

/-- Symmetry of `Set.IsAddDirectSum` in a commutative additive magma. -/
theorem IsAddDirectSum.symm {Ω : Type*} [AddCommMagma Ω] {A B C : Set Ω}
    (h : IsAddDirectSum A B C) : IsAddDirectSum B A C := by
  rw [isAddDirectSum_iff] at h ⊢
  refine ⟨?_, fun b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ heq ↦ ?_⟩
  · rw [← h.1]
    ext x
    simp only [Set.mem_add]
    exact ⟨fun ⟨b, hb, a, ha, hab⟩ ↦ ⟨a, ha, b, hb, by rw [add_comm, hab]⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, by rw [add_comm, hab]⟩⟩
  · have hpair := h.2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by rw [add_comm a₁ b₁, add_comm a₂ b₂, heq])
    exact ⟨hpair.2, hpair.1⟩

/-- Commutativity equivalence for `Set.IsAddDirectSum` in a commutative additive magma. -/
theorem isAddDirectSum_comm {Ω : Type*} [AddCommMagma Ω] (A B C : Set Ω) :
    IsAddDirectSum A B C ↔ IsAddDirectSum B A C :=
  ⟨IsAddDirectSum.symm, IsAddDirectSum.symm⟩

private lemma vadd_add_eq {Ω : Type*} [AddSemigroup Ω] (v : Ω) (A B : Set Ω) :
    (v +ᵥ A) + B = v +ᵥ (A + B) := by
  ext x
  simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (add_assoc v a b).symm⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨v + a, ⟨a, ha, rfl⟩, b, hb, add_assoc v a b⟩

/-- Left translation invariance of `Set.IsAddDirectSum` in a left-cancellative additive
semigroup. -/
theorem isAddDirectSum_vadd_left_iff {Ω : Type*} [AddSemigroup Ω] [IsLeftCancelAdd Ω]
    (v : Ω) (A B C : Set Ω) :
    IsAddDirectSum (v +ᵥ A) B (v +ᵥ C) ↔ IsAddDirectSum A B C := by
  rw [isAddDirectSum_iff, isAddDirectSum_iff]
  constructor
  · rintro ⟨hsum, huniq⟩
    refine ⟨?_, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
    · rw [vadd_add_eq] at hsum
      exact Set.image_injective.mpr (fun _ _ h ↦ add_left_cancel h) hsum
    · have hpair := huniq (v + a₁) (Set.vadd_mem_vadd_set ha₁) b₁ hb₁
        (v + a₂) (Set.vadd_mem_vadd_set ha₂) b₂ hb₂ (by simp only [add_assoc, heq])
      exact ⟨add_left_cancel hpair.1, hpair.2⟩
  · rintro ⟨hsum, huniq⟩
    refine ⟨by rw [vadd_add_eq, hsum], ?_⟩
    rintro _ ⟨a₁, ha₁, rfl⟩ b₁ hb₁ _ ⟨a₂, ha₂, rfl⟩ b₂ hb₂ heq
    have hsum' : a₁ + b₁ = a₂ + b₂ :=
      add_left_cancel (by simpa only [vadd_eq_add, add_assoc] using heq)
    obtain ⟨rfl, rfl⟩ := huniq a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
    exact ⟨rfl, rfl⟩

/-- Right translation invariance of `Set.IsAddDirectSum` in a right-cancellative additive
semigroup. -/
theorem isAddDirectSum_add_right_iff {Ω : Type*} [AddSemigroup Ω] [IsRightCancelAdd Ω]
    (v : Ω) (A B C : Set Ω) :
    IsAddDirectSum A (B + {v}) (C + {v}) ↔ IsAddDirectSum A B C := by
  rw [isAddDirectSum_iff, isAddDirectSum_iff]
  constructor
  · rintro ⟨hsum, huniq⟩
    refine ⟨?_, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
    · rw [← add_assoc] at hsum
      simp only [Set.add_singleton] at hsum
      exact Set.image_injective.mpr (fun _ _ h ↦ add_right_cancel h) hsum
    · have hb₁' : b₁ + v ∈ B + {v} := by rw [Set.add_singleton]; exact ⟨b₁, hb₁, rfl⟩
      have hb₂' : b₂ + v ∈ B + {v} := by rw [Set.add_singleton]; exact ⟨b₂, hb₂, rfl⟩
      have hpair := huniq a₁ ha₁ (b₁ + v) hb₁' a₂ ha₂ (b₂ + v) hb₂'
        (by rw [← add_assoc, ← add_assoc, heq])
      exact ⟨hpair.1, add_right_cancel hpair.2⟩
  · rintro ⟨hsum, huniq⟩
    refine ⟨by rw [← add_assoc, hsum], ?_⟩
    intro a₁ ha₁ x₁ hx₁ a₂ ha₂ x₂ hx₂ heq
    rw [Set.add_singleton, Set.mem_image] at hx₁ hx₂
    obtain ⟨b₁, hb₁, rfl⟩ := hx₁
    obtain ⟨b₂, hb₂, rfl⟩ := hx₂
    have hsum' : a₁ + b₁ = a₂ + b₂ :=
      add_right_cancel (by rwa [add_assoc, add_assoc])
    obtain ⟨rfl, rfl⟩ := huniq a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
    exact ⟨rfl, rfl⟩

/-- Direct sums distribute over indexed disjoint unions on the left factor. -/
theorem isAddDirectSum_iUnion_left {Ω ι : Type*} [Add Ω] {A C : ι → Set Ω} {B : Set Ω}
    (hdirect : ∀ i, IsAddDirectSum (A i) B (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    IsAddDirectSum (⋃ i, A i) B (⋃ i, C i) := by
  rw [isAddDirectSum_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_add, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ⟨i, ha⟩, b, hb, rfl⟩
      exact ⟨i, (hdirect i).add_eq ▸ Set.add_mem_add ha hb⟩
    · rintro ⟨i, hx⟩
      rw [← (hdirect i).add_eq] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      exact ⟨a, ⟨i, ha⟩, b, hb, rfl⟩
  · rintro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp ha₁
    obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp ha₂
    have hi : i₁ = i₂ := by
      by_contra hne
      have hmem₁ : a₁ + b₁ ∈ C i₁ := (hdirect i₁).add_eq ▸ Set.add_mem_add hi₁ hb₁
      have hmem₂ : a₁ + b₁ ∈ C i₂ := heq ▸ ((hdirect i₂).add_eq ▸ Set.add_mem_add hi₂ hb₂)
      exact Set.disjoint_left.mp (hdisj hne) hmem₁ hmem₂
    subst hi
    exact (isAddDirectSum_iff.mp (hdirect i₁)).2 a₁ hi₁ b₁ hb₁ a₂ hi₂ b₂ hb₂ heq

/-- Invariance of `Set.IsAddDirectSum` under an arbitrary injective additive map
(`T (x + y) = T x + T y`). -/
theorem isAddDirectSum_image_iff {Ω Ω' : Type*} [Add Ω] [Add Ω']
    {T : Ω → Ω'} (hmap : ∀ x y, T (x + y) = T x + T y) (hinj : Function.Injective T)
    (A B C : Set Ω) :
    IsAddDirectSum (T '' A) (T '' B) (T '' C) ↔ IsAddDirectSum A B C := by
  have himg : T '' (A + B) = T '' A + T '' B := by
    ext z
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨T a, ⟨a, ha, rfl⟩, T b, ⟨b, hb, rfl⟩, (hmap a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, hmap a b⟩
  rw [isAddDirectSum_iff, isAddDirectSum_iff]
  constructor
  · rintro ⟨hsum, huniq⟩
    refine ⟨Set.image_injective.mpr hinj (himg.trans hsum),
      fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
    have hpair := huniq (T a₁) ⟨a₁, ha₁, rfl⟩ (T b₁) ⟨b₁, hb₁, rfl⟩
      (T a₂) ⟨a₂, ha₂, rfl⟩ (T b₂) ⟨b₂, hb₂, rfl⟩
      (by rw [← hmap, ← hmap, heq])
    exact ⟨hinj hpair.1, hinj hpair.2⟩
  · rintro ⟨hsum, huniq⟩
    refine ⟨himg.symm.trans (congrArg (Set.image T) hsum), ?_⟩
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    have hsum' : a₁ + b₁ = a₂ + b₂ := hinj (by rw [hmap, hmap, heq])
    obtain ⟨rfl, rfl⟩ := huniq a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
    exact ⟨rfl, rfl⟩

/-- Invariance of `Set.IsAddDirectSum` under an injective `AddHom`. -/
theorem isAddDirectSum_image_addHom_iff {Ω Ω' : Type*} [Add Ω] [Add Ω']
    (T : AddHom Ω Ω') (hinj : Function.Injective T) (A B C : Set Ω) :
    IsAddDirectSum (T '' A) (T '' B) (T '' C) ↔ IsAddDirectSum A B C :=
  isAddDirectSum_image_iff (fun x y ↦ map_add T x y) hinj A B C

end Operations

/-! ### 4. Cartesian Products of Direct Sums -/

section Products

/-- Forward implication for indexed Cartesian products of direct sums (no nonemptiness needed). -/
theorem isAddDirectSum_univ_pi_of_forall {ι : Type*} {Ω : ι → Type*} [∀ i, Add (Ω i)]
    {A B C : ∀ i, Set (Ω i)} (h : ∀ i, IsAddDirectSum (A i) (B i) (C i)) :
    IsAddDirectSum (Set.univ.pi A) (Set.univ.pi B) (Set.univ.pi C) := by
  rw [isAddDirectSum_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_add, Set.mem_univ_pi]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩ i
      exact (h i).add_eq ▸ Set.add_mem_add (ha i) (hb i)
    · intro hx
      have hcoord : ∀ i, ∃ p : Ω i × Ω i, p.1 ∈ A i ∧ p.2 ∈ B i ∧ p.1 + p.2 = x i := fun i ↦ by
        have hmem : x i ∈ A i + B i := (h i).add_eq.symm ▸ hx i
        obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
        exact ⟨(a, b), ha, hb, hab⟩
      choose p hpA hpB hpadd using hcoord
      refine ⟨fun i ↦ (p i).1, hpA, fun i ↦ (p i).2, hpB, funext fun i ↦ hpadd i⟩
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    have hcoord : ∀ i, a₁ i = a₂ i ∧ b₁ i = b₂ i := fun i ↦
      (isAddDirectSum_iff.mp (h i)).2 (a₁ i) (ha₁ i trivial) (b₁ i) (hb₁ i trivial)
        (a₂ i) (ha₂ i trivial) (b₂ i) (hb₂ i trivial) (congrFun heq i)
    exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

/-- Exact equivalence between coordinate-wise direct sums and the direct sum of indexed Cartesian
products for families of nonempty subsets. -/
theorem isAddDirectSum_univ_pi_iff {ι : Type*} {Ω : ι → Type*} [∀ i, Add (Ω i)]
    {A B C : ∀ i, Set (Ω i)}
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ i, (B i).Nonempty) (hC : ∀ i, (C i).Nonempty) :
    (∀ i, IsAddDirectSum (A i) (B i) (C i)) ↔
      IsAddDirectSum (Set.univ.pi A) (Set.univ.pi B) (Set.univ.pi C) := by
  classical
  refine ⟨isAddDirectSum_univ_pi_of_forall, fun hprod i ↦ ?_⟩
  choose a₀ ha₀ using hA
  choose b₀ hb₀ using hB
  choose c₀ hc₀ using hC
  rw [isAddDirectSum_iff] at hprod ⊢
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      have hmemA : Function.update a₀ i a ∈ Set.univ.pi A := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa using ha
        · simp [hji, ha₀ j]
      have hmemB : Function.update b₀ i b ∈ Set.univ.pi B := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hb
        · simp [hji, hb₀ j]
      have hmemC : Function.update a₀ i a + Function.update b₀ i b ∈ Set.univ.pi C :=
        hprod.1 ▸ Set.add_mem_add hmemA hmemB
      simpa using hmemC i trivial
    · intro hx
      have hmemC : Function.update c₀ i x ∈ Set.univ.pi C := fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa using hx
        · simp [hji, hc₀ j]
      have hmemAB : Function.update c₀ i x ∈ Set.univ.pi A + Set.univ.pi B := hprod.1.symm ▸ hmemC
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmemAB
      exact Set.mem_add.mpr ⟨a i, ha i trivial, b i, hb i trivial, by simpa using congrFun hab i⟩
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    have hmemA₁ : Function.update a₀ i a₁ ∈ Set.univ.pi A := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha₁
      · simp [hji, ha₀ j]
    have hmemB₁ : Function.update b₀ i b₁ ∈ Set.univ.pi B := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hb₁
      · simp [hji, hb₀ j]
    have hmemA₂ : Function.update a₀ i a₂ ∈ Set.univ.pi A := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha₂
      · simp [hji, ha₀ j]
    have hmemB₂ : Function.update b₀ i b₂ ∈ Set.univ.pi B := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hb₂
      · simp [hji, hb₀ j]
    have hsum : Function.update a₀ i a₁ + Function.update b₀ i b₁ =
        Function.update a₀ i a₂ + Function.update b₀ i b₂ := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [heq]
      · simp [hji]
    obtain ⟨hAeq, hBeq⟩ := hprod.2 _ hmemA₁ _ hmemB₁ _ hmemA₂ _ hmemB₂ hsum
    exact ⟨by simpa using congrFun hAeq i, by simpa using congrFun hBeq i⟩

/-- Exact equivalence for binary Cartesian products of nonempty subsets. -/
theorem isAddDirectSum_prod_iff {Ω₁ Ω₂ : Type*} [Add Ω₁] [Add Ω₂]
    {A₁ B₁ C₁ : Set Ω₁} {A₂ B₂ C₂ : Set Ω₂}
    (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hC₁ : C₁.Nonempty)
    (hA₂ : A₂.Nonempty) (hB₂ : B₂.Nonempty) (hC₂ : C₂.Nonempty) :
    (IsAddDirectSum A₁ B₁ C₁ ∧ IsAddDirectSum A₂ B₂ C₂) ↔
      IsAddDirectSum (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) := by
  rw [isAddDirectSum_iff, isAddDirectSum_iff, isAddDirectSum_iff]
  constructor
  · rintro ⟨⟨hsum₁, huniq₁⟩, ⟨hsum₂, huniq₂⟩⟩
    refine ⟨?_, ?_⟩
    · ext ⟨x₁, x₂⟩
      simp only [Set.mem_add, Set.mem_prod]
      constructor
      · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        exact ⟨hsum₁ ▸ Set.add_mem_add ha₁ hb₁, hsum₂ ▸ Set.add_mem_add ha₂ hb₂⟩
      · rintro ⟨hx₁, hx₂⟩
        obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_add.mp (hsum₁.symm ▸ hx₁)
        obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Set.mem_add.mp (hsum₂.symm ▸ hx₂)
        exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩
    · rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ⟨a₁', a₂'⟩ ⟨ha₁', ha₂'⟩
        ⟨b₁', b₂'⟩ ⟨hb₁', hb₂'⟩ heq
      obtain ⟨heq₁, heq₂⟩ := Prod.ext_iff.mp heq
      obtain ⟨rfl, rfl⟩ := huniq₁ a₁ ha₁ b₁ hb₁ a₁' ha₁' b₁' hb₁' heq₁
      obtain ⟨rfl, rfl⟩ := huniq₂ a₂ ha₂ b₂ hb₂ a₂' ha₂' b₂' hb₂' heq₂
      exact ⟨rfl, rfl⟩
  · rintro ⟨hsum, huniq⟩
    obtain ⟨a₁₀, ha₁₀⟩ := hA₁; obtain ⟨b₁₀, hb₁₀⟩ := hB₁; obtain ⟨c₁₀, hc₁₀⟩ := hC₁
    obtain ⟨a₂₀, ha₂₀⟩ := hA₂; obtain ⟨b₂₀, hb₂₀⟩ := hB₂; obtain ⟨c₂₀, hc₂₀⟩ := hC₂
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
        have hmem : (a, a₂₀) + (b, b₂₀) ∈ C₁ ×ˢ C₂ :=
          hsum ▸ Set.add_mem_add ⟨ha, ha₂₀⟩ ⟨hb, hb₂₀⟩
        exact hmem.1
      · intro hx
        have hmem : (x, c₂₀) ∈ A₁ ×ˢ A₂ + B₁ ×ˢ B₂ := hsum.symm ▸ ⟨hx, hc₂₀⟩
        obtain ⟨⟨a₁, _⟩, ⟨ha₁, _⟩, ⟨b₁, _⟩, ⟨hb₁, _⟩, heq⟩ := Set.mem_add.mp hmem
        exact Set.mem_add.mpr ⟨a₁, ha₁, b₁, hb₁, (Prod.ext_iff.mp heq).1⟩
    · intro a₁ ha₁ b₁ hb₁ a₁' ha₁' b₁' hb₁' heq
      have hpair := huniq (a₁, a₂₀) ⟨ha₁, ha₂₀⟩ (b₁, b₂₀) ⟨hb₁, hb₂₀⟩
        (a₁', a₂₀) ⟨ha₁', ha₂₀⟩ (b₁', b₂₀) ⟨hb₁', hb₂₀⟩ (Prod.ext heq rfl)
      exact ⟨(Prod.ext_iff.mp hpair.1).1, (Prod.ext_iff.mp hpair.2).1⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
        have hmem : (a₁₀, a) + (b₁₀, b) ∈ C₁ ×ˢ C₂ :=
          hsum ▸ Set.add_mem_add ⟨ha₁₀, ha⟩ ⟨hb₁₀, hb⟩
        exact hmem.2
      · intro hx
        have hmem : (c₁₀, x) ∈ A₁ ×ˢ A₂ + B₁ ×ˢ B₂ := hsum.symm ▸ ⟨hc₁₀, hx⟩
        obtain ⟨⟨_, a₂⟩, ⟨_, ha₂⟩, ⟨_, b₂⟩, ⟨_, hb₂⟩, heq⟩ := Set.mem_add.mp hmem
        exact Set.mem_add.mpr ⟨a₂, ha₂, b₂, hb₂, (Prod.ext_iff.mp heq).2⟩
    · intro a₂ ha₂ b₂ hb₂ a₂' ha₂' b₂' hb₂' heq
      have hpair := huniq (a₁₀, a₂) ⟨ha₁₀, ha₂⟩ (b₁₀, b₂) ⟨hb₁₀, hb₂⟩
        (a₁₀, a₂') ⟨ha₁₀, ha₂'⟩ (b₁₀, b₂') ⟨hb₁₀, hb₂'⟩ (Prod.ext rfl heq)
      exact ⟨(Prod.ext_iff.mp hpair.1).2, (Prod.ext_iff.mp hpair.2).2⟩

end Products

/-! ### 5. Non-Degenerate Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Non-degenerate positive witness in `ℤ`: `2ℤ ⊕ {0, 1} = ℤ`. -/
theorem isAddDirectSum_even_zeroOne_int :
    IsAddDirectSum {x : ℤ | ∃ k : ℤ, x = 2 * k} ({0, 1} : Set ℤ) Set.univ := by
  rw [isAddDirectSum_iff]
  refine ⟨?_, ?_⟩
  · ext n
    simp only [Set.mem_add, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    refine ⟨2 * (n / 2), ⟨n / 2, rfl⟩, n % 2, ?_, Int.mul_ediv_add_emod n 2⟩
    have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by decide)
    have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by decide)
    omega
  · rintro _ ⟨k₁, rfl⟩ b₁ hb₁ _ ⟨k₂, rfl⟩ b₂ hb₂ heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> omega

/-- Negative witness in `ℤ`: `{0, 1} + {0, 1} = {0, 1, 2}` is not a direct sum. -/
theorem not_isAddDirectSum_zeroOne_int :
    ¬ IsAddDirectSum ({0, 1} : Set ℤ) ({0, 1} : Set ℤ) ({0, 1, 2} : Set ℤ) := by
  intro h
  have hpair := (isAddDirectSum_iff.mp h).2 0 (by simp) 1 (by simp) 1 (by simp) 0 (by simp)
    (by decide)
  omega

/-- Non-degenerate real witness: `[0, 1) ⊕ ℤ = ℝ`. -/
theorem isAddDirectSum_Ico_int_real :
    IsAddDirectSum (Set.Ico (0 : ℝ) 1) (Set.range (Int.cast : ℤ → ℝ)) Set.univ := by
  rw [isAddDirectSum_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_add, Set.mem_Ico, Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
      ⌊x⌋, ⟨⌊x⌋, rfl⟩, Int.fract_add_floor x⟩
  · rintro a₁ ⟨ha₁₀, ha₁₁⟩ _ ⟨k₁, rfl⟩ a₂ ⟨ha₂₀, ha₂₁⟩ _ ⟨k₂, rfl⟩ heq
    have hk : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    subst hk
    exact ⟨by linarith, rfl⟩

/-- Sharpness of cancellation: in a non-cancellative additive semigroup, `A + B = C` and pairwise
disjointness of `{A + {b} | b ∈ B}` do not imply `A ⊕ B = C`. -/
theorem exists_not_isAddDirectSum_of_pairwiseDisjoint_nonCancel :
    ∃ (Ω : Type) (_ : AddSemigroup Ω) (A B C : Set Ω),
      A + B = C ∧ B.PairwiseDisjoint (fun b ↦ A + {b}) ∧ ¬ IsAddDirectSum A B C := by
  let inst : AddSemigroup Bool :=
    { add := fun _ _ ↦ false
      add_assoc := fun _ _ _ ↦ rfl }
  refine ⟨Bool, inst, Set.univ, ({false} : Set Bool), ({false} : Set Bool), ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_add, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl, h⟩; exact h.symm
    · rintro rfl; exact ⟨false, false, rfl, rfl⟩
  · intro b₁ hb₁ b₂ hb₂ hne
    exact absurd ((Set.mem_singleton_iff.mp hb₁).trans (Set.mem_singleton_iff.mp hb₂).symm) hne
  · intro h
    have hpair := ((@isAddDirectSum_iff Bool inst.toAdd _ _ _).mp h).2
      false trivial false rfl true trivial false rfl rfl
    exact Bool.false_ne_true hpair.1

/-- Sharpness of nonemptiness in `isAddDirectSum_univ_pi_iff`: when one factor is empty, the
product direct sum holds vacuously even though another coordinate fails `IsAddDirectSum`. -/
theorem not_isAddDirectSum_univ_pi_converse_of_empty :
    ∃ (A B C : Fin 2 → Set ℤ),
      IsAddDirectSum (Set.univ.pi A) (Set.univ.pi B) (Set.univ.pi C) ∧
        ¬ ∀ i, IsAddDirectSum (A i) (B i) (C i) := by
  let A : Fin 2 → Set ℤ := fun i ↦ if i = 0 then ∅ else {0, 1}
  let B : Fin 2 → Set ℤ := fun i ↦ if i = 0 then ∅ else {0, 1}
  let C : Fin 2 → Set ℤ := fun i ↦ if i = 0 then ∅ else {0, 1, 2}
  have hAempty : Set.univ.pi A = ∅ := by
    ext f; simp only [Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
    intro hf; exact hf 0
  have hCempty : Set.univ.pi C = ∅ := by
    ext f; simp only [Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
    intro hf; exact hf 0
  refine ⟨A, B, C, ?_, ?_⟩
  · rw [hAempty, hCempty, isAddDirectSum_iff]
    exact ⟨by simp, fun _ ha ↦ False.elim ha⟩
  · intro hall
    exact not_isAddDirectSum_zeroOne_int (hall 1)

end Witnesses

end PaperLib.Set
