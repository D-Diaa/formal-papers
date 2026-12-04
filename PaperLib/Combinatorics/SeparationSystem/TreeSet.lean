module

public import PaperLib.Combinatorics.SeparationSystem.Morphisms
public import Mathlib.Order.Zorn

/-!
# Nestedness, Good Separations, Tree Sets, and Consistent Orientations

Theory of nested and crossing separations, good separations in subsets of a separation order,
tree sets and regular tree sets, downward-closure characterizations of consistent orientations,
Zorn existence of consistent orientations on regular subsystems, and concrete finite and infinite
witnesses on `Set (Fin 3)`, `KleeneThreeChain`, and `Set ℕ`.

## Main declarations

- `Combinatorics.SeparationOrder.IsNestedPair`, `Combinatorics.SeparationOrder.Crosses`,
  `Combinatorics.SeparationOrder.IsNested`, `Combinatorics.SeparationOrder.IsGood`,
  `Combinatorics.SeparationOrder.IsTreeSet`, `Combinatorics.SeparationOrder.IsRegularTreeSet`:
  nestedness, crossing, good separations, and tree sets.
- `Combinatorics.SeparationOrder.Hom.isNestedPair`,
  `Combinatorics.SeparationOrder.IsRegularTreeSet.isTreeSet`,
  `Combinatorics.SeparationOrder.isGood_sUnion_of_isChain`: preservation of nestedness, regular
  tree sets as tree sets, and closure of good powerset separations under chain unions.
- `Combinatorics.IsOrientation.not_isDegenerate`,
  `Combinatorics.IsConsistentOrientation.inter_subset`,
  `Combinatorics.isConsistentOrientation_iff_forall_not_rev_lt`,
  `Combinatorics.isConsistentOrientation_iff_mem_of_le_of_ne_rev`,
  `Combinatorics.IsConsistentOrientation.mem_of_le_of_not_isCoSmall`,
  `Combinatorics.IsConsistentOrientation.mem_of_isTrivial`,
  `Combinatorics.exists_isConsistentOrientation_of_regular`,
  `Combinatorics.SeparationOrder.exists_isConsistentOrientation`: consistency characterizations
  and Zorn existence on regular involution-closed subsystems and regular tree sets.
- `Combinatorics.SeparationOrder.finThreeRegularTreeSet_spec`,
  `Combinatorics.SeparationOrder.kleeneThreeChain_not_isRegular`,
  `Combinatorics.SeparationOrder.natRayRegularTreeSet_spec`: concrete benchmarks.
-/

public section

namespace Combinatorics

namespace SeparationOrder

section NestedAndTreeSets

variable {S : Type*} [SeparationOrder S]

/-- Two separations `s` and `t` are *nested* if they are comparable up to `rev`. -/
def IsNestedPair (s t : S) : Prop :=
  s ≤ t ∨ s ≤ rev t ∨ rev s ≤ t ∨ rev s ≤ rev t

lemma isNestedPair_def (s t : S) :
    IsNestedPair s t ↔ s ≤ t ∨ s ≤ rev t ∨ rev s ≤ t ∨ rev s ≤ rev t := Iff.rfl

@[simp, grind =]
lemma isNestedPair_iff {s t : S} :
    IsNestedPair s t ↔ s ≤ t ∨ s ≤ rev t ∨ rev s ≤ t ∨ rev s ≤ rev t := Iff.rfl

theorem IsNestedPair.refl (s : S) : IsNestedPair s s :=
  isNestedPair_iff.mpr (.inl le_rfl)

theorem IsNestedPair.of_le {s t : S} (h : s ≤ t) : IsNestedPair s t :=
  isNestedPair_iff.mpr (.inl h)

theorem IsNestedPair.symm {s t : S} (h : IsNestedPair s t) : IsNestedPair t s := by
  rcases isNestedPair_iff.mp h with h₁ | h₂ | h₃ | h₄
  · exact isNestedPair_iff.mpr (.inr (.inr (.inr (antitone_rev h₁))))
  · exact isNestedPair_iff.mpr (.inr (.inl (le_rev_comm.mp h₂)))
  · exact isNestedPair_iff.mpr (.inr (.inr (.inl (rev_le_comm.mp h₃))))
  · exact isNestedPair_iff.mpr (.inl ((rev_le_rev_iff _ _).mp h₄))

theorem isNestedPair_comm {s t : S} : IsNestedPair s t ↔ IsNestedPair t s :=
  ⟨IsNestedPair.symm, IsNestedPair.symm⟩

theorem isNestedPair_rev_left {s t : S} : IsNestedPair (rev s) t ↔ IsNestedPair s t := by
  simp only [isNestedPair_iff, rev_rev]
  tauto

theorem isNestedPair_rev_right {s t : S} : IsNestedPair s (rev t) ↔ IsNestedPair s t := by
  simp only [isNestedPair_iff, rev_rev]
  tauto

/-- Separation order homomorphisms preserve nested pairs. -/
theorem Hom.isNestedPair {T : Type*} [SeparationOrder T] (f : Hom S T) {s t : S}
    (h : IsNestedPair s t) : IsNestedPair (f s) (f t) := by
  rcases isNestedPair_iff.mp h with h₁ | h₂ | h₃ | h₄
  · exact isNestedPair_iff.mpr (.inl (f.map_le_map h₁))
  · exact isNestedPair_iff.mpr (.inr (.inl (f.map_rev t ▸ f.map_le_map h₂)))
  · exact isNestedPair_iff.mpr (.inr (.inr (.inl (f.map_rev s ▸ f.map_le_map h₃))))
  · refine isNestedPair_iff.mpr (.inr (.inr (.inr ?_)))
    rw [← f.map_rev, ← f.map_rev]
    exact f.map_le_map h₄

/-- Two separations *cross* if they are not nested. -/
def Crosses (s t : S) : Prop :=
  ¬ IsNestedPair s t

lemma crosses_def (s t : S) : Crosses s t ↔ ¬ IsNestedPair s t := Iff.rfl

@[simp, grind =]
lemma crosses_iff {s t : S} : Crosses s t ↔ ¬ IsNestedPair s t := Iff.rfl

theorem Crosses.symm {s t : S} (h : Crosses s t) : Crosses t s :=
  crosses_iff.mpr fun hts ↦ crosses_iff.mp h hts.symm

theorem crosses_comm {s t : S} : Crosses s t ↔ Crosses t s :=
  ⟨Crosses.symm, Crosses.symm⟩

theorem crosses_rev_left {s t : S} : Crosses (rev s) t ↔ Crosses s t := by
  rw [crosses_iff, crosses_iff, isNestedPair_rev_left]

theorem crosses_rev_right {s t : S} : Crosses s (rev t) ↔ Crosses s t := by
  rw [crosses_iff, crosses_iff, isNestedPair_rev_right]

theorem crosses_iff_not_le {s t : S} :
    Crosses s t ↔ ¬ s ≤ t ∧ ¬ s ≤ rev t ∧ ¬ rev s ≤ t ∧ ¬ rev s ≤ rev t := by
  rw [crosses_iff, isNestedPair_iff]
  tauto

/-- A subset `T` of separations is *nested* if every pair of elements in `T` is nested. -/
def IsNested (T : Set S) : Prop :=
  ∀ ⦃s t : S⦄, s ∈ T → t ∈ T → IsNestedPair s t

lemma isNested_def (T : Set S) :
    IsNested T ↔ ∀ ⦃s t : S⦄, s ∈ T → t ∈ T → IsNestedPair s t := Iff.rfl

@[simp, grind =]
lemma isNested_iff {T : Set S} :
    IsNested T ↔ ∀ ⦃s t : S⦄, s ∈ T → t ∈ T → IsNestedPair s t := Iff.rfl

theorem isNested_empty : IsNested (∅ : Set S) :=
  isNested_iff.mpr fun _ _ h ↦ False.elim h

theorem IsNested.mono {T₁ T₂ : Set S} (hsub : T₁ ⊆ T₂) (hT₂ : IsNested T₂) : IsNested T₁ :=
  isNested_iff.mpr fun _ _ hs ht ↦ isNested_iff.mp hT₂ (hsub hs) (hsub ht)

/-- A separation `s` is *good* in `A` if `s ∈ A` and `s` is nested with every element of `A`. -/
def IsGood (A : Set S) (s : S) : Prop :=
  s ∈ A ∧ ∀ ⦃t : S⦄, t ∈ A → IsNestedPair s t

lemma isGood_def (A : Set S) (s : S) :
    IsGood A s ↔ s ∈ A ∧ ∀ ⦃t : S⦄, t ∈ A → IsNestedPair s t := Iff.rfl

@[simp, grind =]
lemma isGood_iff {A : Set S} {s : S} :
    IsGood A s ↔ s ∈ A ∧ ∀ ⦃t : S⦄, t ∈ A → IsNestedPair s t := Iff.rfl

theorem IsGood.mem {A : Set S} {s : S} (hs : IsGood A s) : s ∈ A :=
  (isGood_iff.mp hs).1

theorem IsGood.isNestedPair {A : Set S} {s t : S} (hs : IsGood A s) (ht : t ∈ A) :
    IsNestedPair s t :=
  (isGood_iff.mp hs).2 ht

/-- In an involution-closed set `A`, `rev` preserves good separations. -/
theorem IsGood.rev {A : Set S} (hA : IsRevClosed A) {s : S} (hs : IsGood A s) :
    IsGood A (rev s) :=
  isGood_iff.mpr ⟨hA.rev_mem hs.mem, fun _ ht ↦ isNestedPair_rev_left.mpr (hs.isNestedPair ht)⟩

section PowersetChain

open scoped Combinatorics.SeparationOrder

/-- In the powerset separation order `Set α`, if `C` is an inclusion chain of separations that are
good in `A` and `⋃₀ C ∈ A`, then `⋃₀ C` is also good in `A`. -/
theorem isGood_sUnion_of_isChain {α : Type*} {A : Set (Set α)} {C : Set (Set α)}
    (hC : ∀ c ∈ C, IsGood A c) (hchain : IsChain (· ⊆ ·) C) (hmem : ⋃₀ C ∈ A) :
    IsGood A (⋃₀ C) := by
  refine isGood_iff.mpr ⟨hmem, fun t ht ↦ ?_⟩
  rw [isNestedPair_iff]
  change ⋃₀ C ⊆ t ∨ ⋃₀ C ⊆ tᶜ ∨ (⋃₀ C)ᶜ ⊆ t ∨ (⋃₀ C)ᶜ ⊆ tᶜ
  by_cases h₁ : ⋃₀ C ⊆ t
  · exact .inl h₁
  · by_cases h₂ : ⋃₀ C ⊆ tᶜ
    · exact .inr (.inl h₂)
    · obtain ⟨x, ⟨c₁, hc₁C, hxc₁⟩, hxt⟩ := Set.not_subset.mp h₁
      obtain ⟨y, ⟨c₂, hc₂C, hyc₂⟩, hytc⟩ := Set.not_subset.mp h₂
      have hnc₁ : ¬ c₁ ⊆ t := fun h ↦ hxt (h hxc₁)
      have hnc₂ : ¬ c₂ ⊆ tᶜ := fun h ↦ hytc (h hyc₂)
      obtain ⟨c, hcC, hnct, hnctc⟩ : ∃ c ∈ C, ¬ c ⊆ t ∧ ¬ c ⊆ tᶜ := by
        rcases hchain.total hc₁C hc₂C with hc₁₂ | hc₂₁
        · exact ⟨c₂, hc₂C, fun h ↦ hnc₁ (hc₁₂.trans h), hnc₂⟩
        · exact ⟨c₁, hc₁C, hnc₁, fun h ↦ hnc₂ (hc₂₁.trans h)⟩
      have hnest := isNestedPair_iff.mp ((hC c hcC).isNestedPair ht)
      change c ⊆ t ∨ c ⊆ tᶜ ∨ cᶜ ⊆ t ∨ cᶜ ⊆ tᶜ at hnest
      have hcompl : (⋃₀ C)ᶜ ⊆ cᶜ := Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hcC)
      rcases hnest with hct | hctc | hcct | hcctc
      · exact False.elim (hnct hct)
      · exact False.elim (hnctc hctc)
      · exact .inr (.inr (.inl (hcompl.trans hcct)))
      · exact .inr (.inr (.inr (hcompl.trans hcctc)))

end PowersetChain

/-- A *tree set* is an involution-closed nested subset containing no degenerate, trivial, or
co-trivial separations. -/
def IsTreeSet (T : Set S) : Prop :=
  IsRevClosed T ∧ IsNested T ∧
    ∀ ⦃s : S⦄, s ∈ T → ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s

lemma isTreeSet_def (T : Set S) :
    IsTreeSet T ↔ IsRevClosed T ∧ IsNested T ∧
      ∀ ⦃s : S⦄, s ∈ T → ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s := Iff.rfl

@[simp, grind =]
lemma isTreeSet_iff {T : Set S} :
    IsTreeSet T ↔ IsRevClosed T ∧ IsNested T ∧
      ∀ ⦃s : S⦄, s ∈ T → ¬ IsDegenerate s ∧ ¬ IsTrivial s ∧ ¬ IsCoTrivial s := Iff.rfl

/-- A *regular tree set* is an involution-closed nested subset containing no small or co-small
separations. -/
def IsRegularTreeSet (T : Set S) : Prop :=
  IsRevClosed T ∧ IsNested T ∧ ∀ ⦃s : S⦄, s ∈ T → ¬ IsSmall s ∧ ¬ IsCoSmall s

lemma isRegularTreeSet_def (T : Set S) :
    IsRegularTreeSet T ↔
      IsRevClosed T ∧ IsNested T ∧ ∀ ⦃s : S⦄, s ∈ T → ¬ IsSmall s ∧ ¬ IsCoSmall s := Iff.rfl

@[simp, grind =]
lemma isRegularTreeSet_iff {T : Set S} :
    IsRegularTreeSet T ↔
      IsRevClosed T ∧ IsNested T ∧ ∀ ⦃s : S⦄, s ∈ T → ¬ IsSmall s ∧ ¬ IsCoSmall s := Iff.rfl

/-- Every regular tree set is a tree set. -/
theorem IsRegularTreeSet.isTreeSet {T : Set S} (hT : IsRegularTreeSet T) : IsTreeSet T := by
  rcases isRegularTreeSet_iff.mp hT with ⟨hinv, hnest, hreg⟩
  refine isTreeSet_iff.mpr ⟨hinv, hnest, fun s hs ↦ ?_⟩
  obtain ⟨hns, hncs⟩ := hreg hs
  exact ⟨fun hd ↦ hns (isDegenerate_iff_isSmall_and_isCoSmall.mp hd).1,
    fun ht ↦ hns ht.isSmall, fun hct ↦ hncs hct.isCoSmall⟩

theorem isTreeSet_empty : IsTreeSet (∅ : Set S) :=
  isTreeSet_iff.mpr ⟨isRevClosed_empty, isNested_empty, fun _ h ↦ False.elim h⟩

theorem isRegularTreeSet_empty : IsRegularTreeSet (∅ : Set S) :=
  isRegularTreeSet_iff.mpr ⟨isRevClosed_empty, isNested_empty, fun _ h ↦ False.elim h⟩

/-- The bundled subsystem associated with a regular tree set is a regular separation order. -/
theorem IsRegularTreeSet.isRegular_subsep {T : Set S} (hT : IsRegularTreeSet T) :
    IsRegular (Subsep.ofIsRevClosed (isRegularTreeSet_iff.mp hT).1) := by
  rw [isRegular_iff]
  rintro ⟨s, hs⟩ hle
  exact ((isRegularTreeSet_iff.mp hT).2.2 hs).1 (isSmall_iff.mpr hle)

end NestedAndTreeSets

end SeparationOrder

section OrientationBridges

variable {S : Type*} [SeparationOrder S]

/-- No element of a subsystem admitting an orientation is degenerate. -/
theorem IsOrientation.not_isDegenerate {A O : Set S} (hO : IsOrientation A O) {s : S}
    (hs : s ∈ A) : ¬ SeparationOrder.IsDegenerate s := by
  rw [SeparationOrder.isDegenerate_iff, eq_comm]
  exact hO.ne_rev_of_mem hs

/-- Intersecting a consistent orientation with any subset remains consistent. -/
theorem IsConsistentOrientation.inter_subset {O A : Set S} (hcon : IsConsistentOrientation O) :
    IsConsistentOrientation (O ∩ A) :=
  fun _ _ hle hne hr hs ↦ hcon hle hne hr.1 hs.1

/-- On a partial orientation `O`, `IsConsistentOrientation O` is equivalent to forbidding distinct
`s, t ∈ O` with `rev s < t`. -/
theorem isConsistentOrientation_iff_forall_not_rev_lt {O : Set S}
    (hpart : IsPartialOrientation O) :
    IsConsistentOrientation O ↔
      ∀ ⦃s t : S⦄, s ∈ O → t ∈ O → s ≠ t → ¬ SeparationOrder.rev s < t := by
  refine ⟨fun hcon s t hs ht hne hlt ↦ ?_, fun hfor r s hle hne hr hs ↦ ?_⟩
  · refine hcon hlt.le (fun heq ↦ ?_) (by simpa only [SeparationOrder.rev_rev] using hs) ht
    rcases (SeparationOrder.unoriented_eq_iff).mp heq with h | h
    · exact hpart hs (h ▸ ht)
    · exact hne (SeparationOrder.rev_injective h)
  · have hne_rs : r ≠ s := fun heq ↦ hne (heq ▸ rfl)
    have hne_rrs : SeparationOrder.rev r ≠ s := fun heq ↦
      hne (SeparationOrder.unoriented_eq_iff.mpr (.inr (SeparationOrder.eq_rev_comm.mp heq.symm)))
    exact hfor hr hs hne_rrs (by
      simpa only [SeparationOrder.rev_rev] using lt_of_le_of_ne hle hne_rs)

/-- Downward-closure characterization of consistent orientations on an involution-closed subset:
an orientation `O` of `A` is consistent iff for all `s ∈ A` and `t ∈ O` with `s ≤ t` and
`s ≠ rev t`, we have `s ∈ O`. -/
theorem isConsistentOrientation_iff_mem_of_le_of_ne_rev {A O : Set S} (hA : IsRevClosed A)
    (hO : IsOrientation A O) :
    IsConsistentOrientation O ↔
      ∀ ⦃s t : S⦄, s ∈ A → t ∈ O → s ≤ t → s ≠ SeparationOrder.rev t → s ∈ O := by
  refine ⟨fun hcon s t hs ht hst hne ↦ ?_, fun hdown r s hle hne hr hs ↦ ?_⟩
  · by_cases heq : s = t
    · exact heq ▸ ht
    · have hun : SeparationOrder.unoriented s ≠ SeparationOrder.unoriented t :=
        fun h ↦ ((SeparationOrder.unoriented_eq_iff).mp h).elim heq hne
      exact hcon.mem_of_le hO hs hst hun ht
  · have hrA : r ∈ A := by
      simpa only [SeparationOrder.rev_rev] using hA.rev_mem (hO.subset hr)
    have hne' : r ≠ SeparationOrder.rev s := fun h ↦
      hne (SeparationOrder.unoriented_eq_iff.mpr (.inr h))
    exact hO.toIsPartialOrientation (hdown hrA hs hle hne') hr

/-- If `s ∈ A` lies below `t ∈ O` in a consistent orientation of an involution-closed set `A` and
`t` is not co-small, then `s ∈ O`. -/
theorem IsConsistentOrientation.mem_of_le_of_not_isCoSmall {A O : Set S} (hA : IsRevClosed A)
    (hO : IsOrientation A O) (hcon : IsConsistentOrientation O) {s t : S} (hs : s ∈ A)
    (ht : t ∈ O) (hst : s ≤ t) (hnt : ¬ SeparationOrder.IsCoSmall t) : s ∈ O :=
  (isConsistentOrientation_iff_mem_of_le_of_ne_rev hA hO).mp hcon hs ht hst fun heq ↦
    hnt (SeparationOrder.isCoSmall_iff.mpr (heq ▸ hst))

/-- Every element of an involution-closed set `A` that is trivial within `A` belongs to every
consistent orientation of `A`. -/
theorem IsConsistentOrientation.mem_of_isTrivial {A O : Set S} (hA : IsRevClosed A)
    (hO : IsOrientation A O) (hcon : IsConsistentOrientation O) {s : S} (hs : s ∈ A)
    (htriv : ∃ t ∈ A, s < t ∧ s < SeparationOrder.rev t) : s ∈ O := by
  obtain ⟨t, htA, hst, hsit⟩ := htriv
  have hdown := (isConsistentOrientation_iff_mem_of_le_of_ne_rev hA hO).mp hcon
  rcases hO.mem_or_rev_mem htA with htO | hitO
  · exact hdown hs htO hst.le hsit.ne
  · exact hdown hs hitO hsit.le (by simpa only [SeparationOrder.rev_rev] using hst.ne)

/-- Every regular involution-closed subset `A` of a separation order admits a downward-closed
consistent orientation. -/
theorem exists_isConsistentOrientation_of_regular {A : Set S} (hA : IsRevClosed A)
    (hreg : ∀ ⦃s : S⦄, s ∈ A → ¬ SeparationOrder.IsSmall s) :
    ∃ O : Set S, IsOrientation A O ∧ IsConsistentOrientation O ∧
      ∀ ⦃s t : S⦄, s ∈ A → t ∈ O → s ≤ t → s ∈ O := by
  let P : Set (Set S) :=
    {B | B ⊆ A ∧ (∀ ⦃x y : S⦄, x ∈ A → y ∈ B → x ≤ y → x ∈ B) ∧
      ∀ ⦃x : S⦄, x ∈ B → SeparationOrder.rev x ∉ B}
  have hchain_ub : ∀ C ⊆ P, IsChain (· ⊆ ·) C → ∃ ub ∈ P, ∀ B ∈ C, B ⊆ ub := by
    intro C hCP hC
    refine ⟨⋃₀ C, ⟨?_, ?_, ?_⟩, fun B hBC ↦ Set.subset_sUnion_of_mem hBC⟩
    · rintro x ⟨B, hBC, hxB⟩
      exact (hCP hBC).1 hxB
    · rintro x y hxA ⟨B, hBC, hyB⟩ hxy
      exact ⟨B, hBC, (hCP hBC).2.1 hxA hyB hxy⟩
    · rintro x ⟨B₁, hB₁C, hx₁⟩ ⟨B₂, hB₂C, hix₂⟩
      rcases hC.total hB₁C hB₂C with h₁₂ | h₂₁
      · exact (hCP hB₂C).2.2 (h₁₂ hx₁) hix₂
      · exact (hCP hB₁C).2.2 hx₁ (h₂₁ hix₂)
  obtain ⟨O, hOP, hOmax⟩ := zorn_subset P hchain_ub
  rcases hOP with ⟨hOsub, hOdown, hOanti⟩
  have hOtot : ∀ ⦃s : S⦄, s ∈ A → s ∈ O ∨ SeparationOrder.rev s ∈ O := by
    intro s hsA
    by_contra! hnone
    rcases hnone with ⟨hnsO, hnisO⟩
    let O' : Set S := O ∪ {x ∈ A | x ≤ s}
    have hO'P : O' ∈ P := by
      refine ⟨Set.union_subset hOsub fun _ hx ↦ hx.1, ?_, ?_⟩
      · rintro x y hxA (hyO | ⟨_, hys⟩) hxy
        · exact .inl (hOdown hxA hyO hxy)
        · exact .inr ⟨hxA, hxy.trans hys⟩
      · rintro x (hxO | ⟨_, hxs⟩) (hixO | ⟨_, hixs⟩)
        · exact hOanti hxO hixO
        · exact hnisO (hOdown (hA.rev_mem hsA) hxO (SeparationOrder.rev_le_comm.mp hixs))
        · exact hnisO (hOdown (hA.rev_mem hsA) hixO (SeparationOrder.antitone_rev hxs))
        · exact hreg (hA.rev_mem hsA) (SeparationOrder.isSmall_rev_iff.mpr
            (SeparationOrder.isCoSmall_iff.mpr ((SeparationOrder.antitone_rev hxs).trans hixs)))
    have hsub : O' ⊆ O := hOmax hO'P Set.subset_union_left
    exact hnsO (hsub (.inr ⟨hsA, le_rfl⟩))
  have hOorient : IsOrientation A O :=
    (isOrientation_def A O).mpr ⟨hOsub, fun s hs ↦ ⟨hOtot hs, fun ⟨hsO, hisO⟩ ↦ hOanti hsO hisO⟩⟩
  refine ⟨O, hOorient, (isConsistentOrientation_iff_mem_of_le_of_ne_rev hA hOorient).mpr
    (fun s t hs ht hst _ ↦ hOdown hs ht hst), hOdown⟩

end OrientationBridges

namespace SeparationOrder

section TreeSetOrientation

variable {S : Type*} [SeparationOrder S]

/-- Every regular tree set admits a consistent orientation. -/
theorem exists_isConsistentOrientation {T : Set S} (hT : IsRegularTreeSet T) :
    ∃ O : Set S, IsOrientation T O ∧ IsConsistentOrientation O := by
  rcases isRegularTreeSet_iff.mp hT with ⟨hinv, _, hreg⟩
  obtain ⟨O, hO, hcon, _⟩ :=
    exists_isConsistentOrientation_of_regular hinv fun s hs ↦ (hreg hs).1
  exact ⟨O, hO, hcon⟩

/-- Dot-notation alias for `SeparationOrder.exists_isConsistentOrientation`. -/
theorem IsRegularTreeSet.exists_isConsistentOrientation {T : Set S} (hT : IsRegularTreeSet T) :
    ∃ O : Set S, IsOrientation T O ∧ IsConsistentOrientation O :=
  SeparationOrder.exists_isConsistentOrientation hT

end TreeSetOrientation

section ConcreteModels

open scoped Combinatorics.SeparationOrder

/-- The family of all nonempty proper subsets of `Fin 3`. -/
def finThreeRegularTreeSet : Set (Set (Fin 3)) :=
  {A | A ≠ ∅ ∧ A ≠ Set.univ}

lemma finThreeRegularTreeSet_def :
    finThreeRegularTreeSet = {A : Set (Fin 3) | A ≠ ∅ ∧ A ≠ Set.univ} := by rfl

@[simp, grind =]
lemma mem_finThreeRegularTreeSet_iff {A : Set (Fin 3)} :
    A ∈ finThreeRegularTreeSet ↔ A ≠ ∅ ∧ A ≠ Set.univ := by rfl

/-- Principal orientation of `finThreeRegularTreeSet` avoiding `0 : Fin 3`. -/
def finThreePrincipalOrientation : Set (Set (Fin 3)) :=
  {A | A ≠ ∅ ∧ (0 : Fin 3) ∉ A}

lemma finThreePrincipalOrientation_def :
    finThreePrincipalOrientation = {A : Set (Fin 3) | A ≠ ∅ ∧ (0 : Fin 3) ∉ A} := by rfl

@[simp, grind =]
lemma mem_finThreePrincipalOrientation_iff {A : Set (Fin 3)} :
    A ∈ finThreePrincipalOrientation ↔ A ≠ ∅ ∧ (0 : Fin 3) ∉ A := by rfl

private lemma isNestedPair_fin_three (A B : Set (Fin 3)) : IsNestedPair A B := by
  by_contra hcr
  obtain ⟨h₁, h₂, h₃, h₄⟩ := crosses_iff_not_le.mp (crosses_iff.mpr hcr)
  change ¬ A ⊆ B at h₁
  change ¬ A ⊆ Bᶜ at h₂
  change ¬ Aᶜ ⊆ B at h₃
  change ¬ Aᶜ ⊆ Bᶜ at h₄
  obtain ⟨x₁, hx₁A, hx₁B⟩ := Set.not_subset.mp h₁
  obtain ⟨x₂, hx₂A, hx₂Bc⟩ := Set.not_subset.mp h₂
  obtain ⟨x₃, hx₃Ac, hx₃B⟩ := Set.not_subset.mp h₃
  obtain ⟨x₄, hx₄Ac, hx₄Bc⟩ := Set.not_subset.mp h₄
  have hx₂B : x₂ ∈ B := Classical.not_not.mp hx₂Bc
  have hx₄B : x₄ ∈ B := Classical.not_not.mp hx₄Bc
  have h12 : x₁.1 ≠ x₂.1 := Fin.val_ne_of_ne fun h ↦ hx₁B (h ▸ hx₂B)
  have h13 : x₁.1 ≠ x₃.1 := Fin.val_ne_of_ne fun h ↦ hx₃Ac (h ▸ hx₁A)
  have h14 : x₁.1 ≠ x₄.1 := Fin.val_ne_of_ne fun h ↦ hx₄Ac (h ▸ hx₁A)
  have h23 : x₂.1 ≠ x₃.1 := Fin.val_ne_of_ne fun h ↦ hx₃Ac (h ▸ hx₂A)
  have h24 : x₂.1 ≠ x₄.1 := Fin.val_ne_of_ne fun h ↦ hx₄Ac (h ▸ hx₂A)
  have h34 : x₃.1 ≠ x₄.1 := Fin.val_ne_of_ne fun h ↦ hx₃B (h ▸ hx₄B)
  have := x₁.isLt; have := x₂.isLt; have := x₃.isLt; have := x₄.isLt
  omega

/-- Concrete finite benchmark: all nonempty proper subsets of `Fin 3` form a nonempty regular tree
set, `finThreePrincipalOrientation` is a consistent orientation of it, and `{(0 : Fin 4), 1}`
crosses `{1, 2}` in `Set (Fin 4)`. -/
theorem finThreeRegularTreeSet_spec :
    IsRegularTreeSet finThreeRegularTreeSet ∧
      ({(1 : Fin 3)} : Set (Fin 3)) ∈ finThreeRegularTreeSet ∧
      IsOrientation finThreeRegularTreeSet finThreePrincipalOrientation ∧
      IsConsistentOrientation finThreePrincipalOrientation ∧
      Crosses ({(0 : Fin 4), 1} : Set (Fin 4)) {1, 2} := by
  have hinv : IsRevClosed finThreeRegularTreeSet := by
    rintro A ⟨hne, hnu⟩
    change Aᶜ ≠ ∅ ∧ Aᶜ ≠ Set.univ
    exact ⟨fun hc ↦ hnu (by simpa using congrArg compl hc),
      fun hc ↦ hne (by simpa using congrArg compl hc)⟩
  refine ⟨isRegularTreeSet_iff.mpr ⟨hinv, isNested_iff.mpr fun A B _ _ ↦ isNestedPair_fin_three A B,
    fun A ⟨hne, hnu⟩ ↦ ⟨fun hs ↦ hne ((isSmall_set_iff A).mp hs),
      fun hcs ↦ hnu ((isCoSmall_set_iff A).mp hcs)⟩⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Set.singleton_nonempty (1 : Fin 3)).ne_empty, fun hu ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := hu.symm ▸ Set.mem_univ 0
    exact absurd (Set.mem_singleton_iff.mp h0) (by decide)
  · refine (isOrientation_def _ _).mpr ⟨fun A ⟨hne, h0⟩ ↦ ⟨hne, fun hu ↦ h0 (hu ▸ Set.mem_univ 0)⟩,
      fun A ⟨hne, hnu⟩ ↦ ⟨?_, fun ⟨⟨_, h0⟩, ⟨_, h0c⟩⟩ ↦ h0c h0⟩⟩
    by_cases h0 : (0 : Fin 3) ∈ A
    · exact .inr ⟨fun hc ↦ hnu (by simpa using congrArg compl hc), fun h0c ↦ h0c h0⟩
    · exact .inl ⟨hne, h0⟩
  · rintro A B (hle : A ⊆ B) _ hr hs
    have h0A : (0 : Fin 3) ∈ A := by
      by_contra h0
      exact hr.2 h0
    exact hs.2 (hle h0A)
  · refine crosses_iff_not_le.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h0 : (0 : Fin 4) ∈ ({(1 : Fin 4), 2} : Set (Fin 4)) := h (.inl rfl)
      rcases h0 with h01 | h02 <;> [exact absurd h01 (by decide); exact absurd h02 (by decide)]
    · intro h
      have h1 : (1 : Fin 4) ∈ ({(1 : Fin 4), 2} : Set (Fin 4))ᶜ := h (.inr rfl)
      exact h1 (.inl rfl)
    · intro h
      have h3 : (3 : Fin 4) ∈ ({(0 : Fin 4), 1} : Set (Fin 4))ᶜ := by
        rintro (h30 | h31) <;> [exact absurd h30 (by decide); exact absurd h31 (by decide)]
      have h3' : (3 : Fin 4) ∈ ({(1 : Fin 4), 2} : Set (Fin 4)) := h h3
      rcases h3' with h31 | h32 <;> [exact absurd h31 (by decide); exact absurd h32 (by decide)]
    · intro h
      have h2 : (2 : Fin 4) ∈ ({(0 : Fin 4), 1} : Set (Fin 4))ᶜ := by
        rintro (h20 | h21) <;> [exact absurd h20 (by decide); exact absurd h21 (by decide)]
      have h2' : (2 : Fin 4) ∈ ({(1 : Fin 4), 2} : Set (Fin 4))ᶜ := h h2
      exact h2' (.inr rfl)

section KleeneModel

/-- Local `SeparationOrder` instance on `KleeneThreeChain` induced by `ofInvolutionLattice`. -/
local instance instKleeneThreeChainSepOrder : SeparationOrder KleeneThreeChain :=
  ofInvolutionLattice KleeneThreeChain

/-- Concrete non-regular separation order witness on `KleeneThreeChain`: `mid` is degenerate,
`bot` is small and non-degenerate, `KleeneThreeChain` is not regular, and `Set.univ` admits no
orientation. -/
theorem kleeneThreeChain_not_isRegular :
    IsDegenerate KleeneThreeChain.mid ∧
      IsSmall KleeneThreeChain.bot ∧
      ¬ IsDegenerate KleeneThreeChain.bot ∧
      ¬ IsRegular KleeneThreeChain ∧
      ¬ ∃ O : Set KleeneThreeChain, IsOrientation Set.univ O := by
  have hmid : IsDegenerate KleeneThreeChain.mid := isDegenerate_iff.mpr rfl
  have hbot : IsSmall KleeneThreeChain.bot := isSmall_iff.mpr (by decide)
  refine ⟨hmid, hbot, ?_, fun hreg ↦ hreg.not_isSmall _ hbot, ?_⟩
  · rw [isDegenerate_iff]
    decide
  · rintro ⟨O, hO⟩
    exact hO.not_isDegenerate (Set.mem_univ KleeneThreeChain.mid) hmid

end KleeneModel

/-- Infinite family of initial-segment and tail-ray separations of `ℕ`. -/
def natRayRegularTreeSet : Set (Set ℕ) :=
  {A | ∃ n ≥ 1, A = {k | k < n} ∨ A = {k | n ≤ k}}

lemma natRayRegularTreeSet_def :
    natRayRegularTreeSet = {A : Set ℕ | ∃ n ≥ 1, A = {k | k < n} ∨ A = {k | n ≤ k}} := by rfl

@[simp, grind =]
lemma mem_natRayRegularTreeSet_iff {A : Set ℕ} :
    A ∈ natRayRegularTreeSet ↔ ∃ n ≥ 1, A = {k | k < n} ∨ A = {k | n ≤ k} := by rfl

private lemma isNestedPair_nat_lt (m n : ℕ) :
    IsNestedPair ({k : ℕ | k < m} : Set ℕ) {k : ℕ | k < n} := by
  rcases le_total m n with hmn | hnm
  · exact IsNestedPair.of_le fun k hk ↦ Nat.lt_of_lt_of_le hk hmn
  · exact (IsNestedPair.of_le fun k hk ↦ Nat.lt_of_lt_of_le hk hnm).symm

/-- Concrete infinite benchmark: `natRayRegularTreeSet` is an infinite regular tree set in
`Set ℕ`. -/
theorem natRayRegularTreeSet_spec :
    IsRegularTreeSet natRayRegularTreeSet ∧ natRayRegularTreeSet.Infinite := by
  have hcompl_lt : ∀ n : ℕ, ({k : ℕ | k < n} : Set ℕ)ᶜ = {k : ℕ | n ≤ k} := fun n ↦ by
    ext k; simp
  have hcompl_le : ∀ n : ℕ, ({k : ℕ | n ≤ k} : Set ℕ)ᶜ = {k : ℕ | k < n} := fun n ↦ by
    ext k; simp
  have hinv : IsRevClosed natRayRegularTreeSet := by
    rintro A ⟨n, hn, rfl | rfl⟩
    · exact ⟨n, hn, .inr (hcompl_lt n)⟩
    · exact ⟨n, hn, .inl (hcompl_le n)⟩
  have hnest : IsNested natRayRegularTreeSet := by
    refine isNested_iff.mpr ?_
    rintro A B ⟨m, _, rfl | rfl⟩ ⟨n, _, rfl | rfl⟩
    · exact isNestedPair_nat_lt m n
    · rw [← hcompl_lt n]
      exact isNestedPair_rev_right.mpr (isNestedPair_nat_lt m n)
    · rw [← hcompl_lt m]
      exact isNestedPair_rev_left.mpr (isNestedPair_nat_lt m n)
    · rw [← hcompl_lt m, ← hcompl_lt n]
      exact isNestedPair_rev_left.mpr (isNestedPair_rev_right.mpr (isNestedPair_nat_lt m n))
  have hreg : ∀ ⦃A : Set ℕ⦄, A ∈ natRayRegularTreeSet → ¬ IsSmall A ∧ ¬ IsCoSmall A := by
    rintro A ⟨n, hn, rfl | rfl⟩
    · rw [isSmall_set_iff, isCoSmall_set_iff]
      refine ⟨(Set.Nonempty.ne_empty ⟨0, hn⟩), fun hu ↦ ?_⟩
      have hmem : n ∈ ({k : ℕ | k < n} : Set ℕ) := hu.symm ▸ Set.mem_univ n
      exact Nat.lt_irrefl n hmem
    · rw [isSmall_set_iff, isCoSmall_set_iff]
      refine ⟨(Set.Nonempty.ne_empty ⟨n, Nat.le_refl n⟩), fun hu ↦ ?_⟩
      have hmem : (0 : ℕ) ∈ ({k : ℕ | n ≤ k} : Set ℕ) := hu.symm ▸ Set.mem_univ 0
      exact Nat.not_lt.mpr hmem hn
  refine ⟨isRegularTreeSet_iff.mpr ⟨hinv, hnest, hreg⟩, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ({k : ℕ | k < n + 1} : Set ℕ))
    (fun m n hmn ↦ ?_) (fun n ↦ ⟨n + 1, Nat.succ_pos n, .inl rfl⟩)
  dsimp only at hmn
  have hm : m < n + 1 := by
    have h : m ∈ ({k : ℕ | k < m + 1} : Set ℕ) := Nat.lt_succ_self m
    rwa [hmn] at h
  have hn : n < m + 1 := by
    have h : n ∈ ({k : ℕ | k < n + 1} : Set ℕ) := Nat.lt_succ_self n
    rwa [← hmn] at h
  omega

end ConcreteModels

end SeparationOrder

end Combinatorics
