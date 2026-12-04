module

public import PaperLib.Topology.Bornology.Base
public import PaperLib.Topology.Bornology.Order

/-!
# Equibounded Families and Exponential Function Spaces

This module develops equibounded indexed families (`Bornology.IsEquibounded`) and equibounded sets
of functions (`Bornology.IsEquiboundedSet`) between bornological spaces, equips the bundled hom-type
`LocallyBoundedMap α β` with its canonical equibounded function-space bornology, establishes the
closure properties and bornology-base characterizations of equiboundedness, constructs all
exponential combinators on `LocallyBoundedMap` (constants, product projections/pairing/splitting,
joint and point evaluation, post- and pre-composition, and mutually inverse currying and
uncurrying), and exhibits concrete bounded and unbounded families on `ℝ`.

## Main declarations

- `Bornology.IsEquibounded`, `Bornology.IsEquiboundedSet`: equiboundedness predicates for indexed
  families `F : ι → α → β` and function sets `H : Set (α → β)`.
- `LocallyBoundedMap.instBornology`, `LocallyBoundedMap.isBounded_iff`: canonical function-space
  bornology on `LocallyBoundedMap α β` whose bounded sets are the equibounded families.
- `Bornology.IsBase.isEquiboundedSet_iff`, `Bornology.IsBase.isBounded_locallyBoundedMap_iff`,
  `Bornology.IsBase.generateFrom_eq`: bornology-base criteria for equiboundedness and recovery of a
  bornology from any of its bases via `Bornology.generateFrom`.
- `LocallyBoundedMap.instBoundedSpace`, `LocallyBoundedMap.instBoundedSpaceOfIsEmpty`,
  `LocallyBoundedMap.boundedSpace_iff`, `LocallyBoundedMap.boundedSpace_iff_isEmpty_or`:
  characterizations of `BoundedSpace (LocallyBoundedMap α β)`.
- `LocallyBoundedMap.const`, `LocallyBoundedMap.constMap`, `LocallyBoundedMap.fst`,
  `LocallyBoundedMap.snd`, `LocallyBoundedMap.prodMk`, `LocallyBoundedMap.prodMap`,
  `LocallyBoundedMap.prodSplit`, `LocallyBoundedMap.prodUnsplit`: constant and cartesian product
  combinators for locally bounded maps.
- `LocallyBoundedMap.evalMap`, `LocallyBoundedMap.evalAt`, `LocallyBoundedMap.postcomp`,
  `LocallyBoundedMap.precomp`, `LocallyBoundedMap.curryFun`, `LocallyBoundedMap.curryObj`,
  `LocallyBoundedMap.curry`, `LocallyBoundedMap.uncurryObj`, `LocallyBoundedMap.uncurry`:
  exponential evaluation, functoriality, and currying/uncurrying combinators.
- `LocallyBoundedMap.sublinearFamilyReal`, `LocallyBoundedMap.isBounded_sublinearFamilyReal`,
  `LocallyBoundedMap.natMulReal`, `LocallyBoundedMap.not_isBounded_range_natMulReal`: nontrivial
  positive and negative equiboundedness witnesses on Euclidean `ℝ`.
-/

@[expose] public section

open Filter Set

namespace Bornology

/-! ### Equibounded indexed families and sets of functions -/

section Defs
variable {ι κ ω α β γ : Type*} [Bornology α] [Bornology β]

/-- An indexed family `F : ι → α → β` of maps between bornological spaces is *equibounded* if for
every bounded subset `s : Set α`, the joint image `⋃ i, F i '' s` is bounded in `β`. -/
def IsEquibounded (F : ι → α → β) : Prop :=
  ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ i : ι, F i '' s)

/-- Definitional equation for `Bornology.IsEquibounded`. -/
theorem isEquibounded_def (F : ι → α → β) :
    IsEquibounded F = ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ i : ι, F i '' s) := rfl

/-- Unfolding equivalence for `Bornology.IsEquibounded`. -/
@[grind =] theorem isEquibounded_iff {F : ι → α → β} :
    IsEquibounded F ↔ ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ i : ι, F i '' s) := Iff.rfl

/-- A set `H : Set (α → β)` of functions between bornological spaces is *equibounded* if for every
bounded subset `s : Set α`, the joint image `⋃ f ∈ H, f '' s` is bounded in `β`. -/
def IsEquiboundedSet (H : Set (α → β)) : Prop :=
  ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ f ∈ H, f '' s)

/-- Definitional equation for `Bornology.IsEquiboundedSet`. -/
theorem isEquiboundedSet_def (H : Set (α → β)) :
    IsEquiboundedSet H = ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ f ∈ H, f '' s) := rfl

/-- Unfolding equivalence for `Bornology.IsEquiboundedSet`. -/
@[grind =] theorem isEquiboundedSet_iff {H : Set (α → β)} :
    IsEquiboundedSet H ↔ ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (⋃ f ∈ H, f '' s) := Iff.rfl

/-- `IsEquiboundedSet H` coincides with `IsEquibounded` of the subtype coercion `H → α → β`. -/
theorem isEquiboundedSet_iff_isEquibounded_coe {H : Set (α → β)} :
    IsEquiboundedSet H ↔ IsEquibounded ((↑) : H → α → β) := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [show (⋃ f ∈ H, f '' s) = ⋃ i : H, (i : α → β) '' s by ext y; simp]

/-- Characterization of `IsEquiboundedSet` via `Set.image2` of function evaluation. -/
theorem isEquiboundedSet_iff_image2 {H : Set (α → β)} : IsEquiboundedSet H ↔
      ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (Set.image2 (fun f x ↦ f x) H s) := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [show (⋃ f ∈ H, f '' s) = Set.image2 (fun f x ↦ f x) H s by ext y; simp [Set.mem_image2]]

/-- Characterization of `IsEquiboundedSet` via explicit joint-image comprehension. -/
theorem isEquiboundedSet_iff_setOf {H : Set (α → β)} : IsEquiboundedSet H ↔
      ∀ ⦃s : Set α⦄, IsBounded s → IsBounded {y : β | ∃ f ∈ H, ∃ x ∈ s, f x = y} := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [show (⋃ f ∈ H, f '' s) = {y : β | ∃ f ∈ H, ∃ x ∈ s, f x = y} by ext y; simp]

/-- Bridge between indexed `IsEquibounded` on a set `S : Set F` of `FunLike` maps and
`IsEquiboundedSet` of its coerced function image. -/
theorem isEquibounded_coe_iff_isEquiboundedSet_image {F : Type*} [FunLike F α β] (S : Set F) :
    IsEquibounded (fun (f : S) (x : α) ↦ (f : F) x) ↔
      IsEquiboundedSet ((fun f : F ↦ (f : α → β)) '' S) := by
  refine forall₂_congr fun s _ ↦ ?_
  have heq : (⋃ f : S, (fun x : α ↦ (f : F) x) '' s) =
      ⋃ g ∈ (fun f : F ↦ (f : α → β)) '' S, g '' s := by
    ext y; simp
  rw [heq]

/-! ### Closure properties of equibounded families -/

/-- Any family indexed by an empty type is equibounded. -/
@[simp]
theorem isEquibounded_empty [IsEmpty ι] (F : ι → α → β) : IsEquibounded F := fun _ _ ↦ by simp

/-- Reindexing an equibounded family along `e : κ → ι` preserves equiboundedness. -/
theorem IsEquibounded.reindex {F : ι → α → β} (hF : IsEquibounded F) (e : κ → ι) :
    IsEquibounded (F ∘ e) := fun s hs ↦ (hF hs).subset fun _ hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨k, hky⟩
    exact Set.mem_iUnion.mpr ⟨e k, hky⟩

/-- Post-composing an equibounded indexed family with a map `g : β → γ` satisfying
`(cobounded γ).comap g ≤ cobounded β` preserves equiboundedness. -/
theorem IsEquibounded.comp_left [Bornology γ] {F : ι → α → β} (hF : IsEquibounded F) {g : β → γ}
    (hg : (cobounded γ).comap g ≤ cobounded β) :
    IsEquibounded (fun i ↦ g ∘ F i) :=
  fun s hs ↦ (comap_cobounded_le_iff.mp hg (hF hs)).subset fun _ hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨i, x, hxs, rfl⟩
    exact ⟨F i x, Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem (F i) hxs⟩, rfl⟩

/-- Post-composing an equibounded indexed family with a `LocallyBoundedMapClass` morphism preserves
equiboundedness. -/
theorem IsEquibounded.comp_left_of_locallyBounded [Bornology γ] {G : Type*} [FunLike G β γ]
    [LocallyBoundedMapClass G β γ] {F : ι → α → β} (hF : IsEquibounded F) (g : G) :
    IsEquibounded (fun i ↦ (g : β → γ) ∘ F i) := hF.comp_left (comap_cobounded_le g)

/-- Pre-composing an equibounded indexed family with a map `u : ω → α` satisfying
`(cobounded α).comap u ≤ cobounded ω` preserves equiboundedness. -/
theorem IsEquibounded.comp_right [Bornology ω] {F : ι → α → β} (hF : IsEquibounded F) {u : ω → α}
    (hu : (cobounded α).comap u ≤ cobounded ω) :
    IsEquibounded (fun i ↦ F i ∘ u) :=
  fun s hs ↦ (hF (comap_cobounded_le_iff.mp hu hs)).subset fun _ hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨i, w, hws, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, u w, Set.mem_image_of_mem u hws, rfl⟩

/-- Pre-composing an equibounded indexed family with a `LocallyBoundedMapClass` morphism preserves
equiboundedness. -/
theorem IsEquibounded.comp_right_of_locallyBounded [Bornology ω] {U : Type*} [FunLike U ω α]
    [LocallyBoundedMapClass U ω α] {F : ι → α → β} (hF : IsEquibounded F) (u : U) :
    IsEquibounded (fun i ↦ F i ∘ (u : ω → α)) := hF.comp_right (comap_cobounded_le u)

/-- The empty set of functions is equibounded. -/
@[simp] theorem isEquiboundedSet_empty : IsEquiboundedSet (∅ : Set (α → β)) := fun _ _ ↦ by simp

/-- Subsets of equibounded sets of functions are equibounded. -/
theorem IsEquiboundedSet.mono {H₁ H₂ : Set (α → β)} (hH₂ : IsEquiboundedSet H₂)
    (hsub : H₁ ⊆ H₂) : IsEquiboundedSet H₁ := fun s hs ↦ (hH₂ hs).subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨f, hf, hfy⟩
    exact Set.mem_iUnion₂.mpr ⟨f, hsub hf, hfy⟩

/-- Binary union of equibounded sets of functions is equibounded. -/
theorem IsEquiboundedSet.union {H₁ H₂ : Set (α → β)} (h₁ : IsEquiboundedSet H₁)
    (h₂ : IsEquiboundedSet H₂) : IsEquiboundedSet (H₁ ∪ H₂) :=
  fun s hs ↦ ((h₁ hs).union (h₂ hs)).subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨f, hf | hf, hfy⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨f, hf, hfy⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨f, hf, hfy⟩)

/-- A binary union `H₁ ∪ H₂` is equibounded if and only if both `H₁` and `H₂` are equibounded. -/
@[simp, grind =] theorem isEquiboundedSet_union {H₁ H₂ : Set (α → β)} :
    IsEquiboundedSet (H₁ ∪ H₂) ↔ IsEquiboundedSet H₁ ∧ IsEquiboundedSet H₂ :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.union h₂⟩

/-- A finite union `⋃₀ T` of function sets is equibounded if and only if each member of `T` is
equibounded. -/
theorem isEquiboundedSet_sUnion {T : Set (Set (α → β))} (hT : T.Finite) :
    IsEquiboundedSet (⋃₀ T) ↔ ∀ H ∈ T, IsEquiboundedSet H := by
  refine ⟨fun h H hH ↦ h.mono (Set.subset_sUnion_of_mem hH), fun h s hs ↦ ?_⟩
  rw [show (⋃ f ∈ ⋃₀ T, f '' s) = ⋃ H ∈ T, ⋃ f ∈ H, f '' s by ext y; simp]
  exact (isBounded_biUnion hT).mpr fun H hH ↦ h H hH hs

/-- A finite bounded indexed union `⋃ i ∈ I, H i` is equibounded if and only if each `H i` (`i ∈ I`)
is equibounded. -/
theorem isEquiboundedSet_biUnion {I : Set ι} {H : ι → Set (α → β)} (hI : I.Finite) :
    IsEquiboundedSet (⋃ i ∈ I, H i) ↔ ∀ i ∈ I, IsEquiboundedSet (H i) := by
  rw [← Set.sUnion_image, isEquiboundedSet_sUnion (hI.image H), Set.forall_mem_image]

/-- Over a finite index type, `⋃ i, H i` is equibounded if and only if every `H i` is
equibounded. -/
@[simp] theorem isEquiboundedSet_iUnion [Finite ι] {H : ι → Set (α → β)} :
    IsEquiboundedSet (⋃ i : ι, H i) ↔ ∀ i : ι, IsEquiboundedSet (H i) := by
  rw [← Set.sUnion_range, isEquiboundedSet_sUnion (Set.finite_range H), Set.forall_mem_range]

/-- Post-composition of an equibounded set `H` by a locally bounded function `g : β → γ` is
equibounded. -/
theorem IsEquiboundedSet.comp_left [Bornology γ] {H : Set (α → β)} (hH : IsEquiboundedSet H)
    {g : β → γ} (hg : (cobounded γ).comap g ≤ cobounded β) :
    IsEquiboundedSet ((fun f ↦ g ∘ f) '' H) :=
  fun s hs ↦ (comap_cobounded_le_iff.mp hg (hH hs)).subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨f, hf, rfl⟩, x, hxs, rfl⟩
    exact ⟨f x, Set.mem_iUnion₂.mpr ⟨f, hf, Set.mem_image_of_mem f hxs⟩, rfl⟩

/-- Post-composition of an equibounded set `H` by a `LocallyBoundedMapClass` morphism is
equibounded. -/
theorem IsEquiboundedSet.comp_left_of_locallyBounded [Bornology γ] {G : Type*} [FunLike G β γ]
    [LocallyBoundedMapClass G β γ] {H : Set (α → β)} (hH : IsEquiboundedSet H) (g : G) :
    IsEquiboundedSet ((fun f ↦ (g : β → γ) ∘ f) '' H) := hH.comp_left (comap_cobounded_le g)

/-- Pre-composition of an equibounded set `H` by a locally bounded function `u : ω → α` is
equibounded. -/
theorem IsEquiboundedSet.comp_right [Bornology ω] {H : Set (α → β)} (hH : IsEquiboundedSet H)
    {u : ω → α} (hu : (cobounded α).comap u ≤ cobounded ω) :
    IsEquiboundedSet ((fun f ↦ f ∘ u) '' H) :=
  fun s hs ↦ (hH (comap_cobounded_le_iff.mp hu hs)).subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨f, hf, rfl⟩, w, hws, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨f, hf, u w, Set.mem_image_of_mem u hws, rfl⟩

/-- Pre-composition of an equibounded set `H` by a `LocallyBoundedMapClass` morphism is
equibounded. -/
theorem IsEquiboundedSet.comp_right_of_locallyBounded [Bornology ω] {U : Type*} [FunLike U ω α]
    [LocallyBoundedMapClass U ω α] {H : Set (α → β)} (hH : IsEquiboundedSet H) (u : U) :
    IsEquiboundedSet ((fun f ↦ f ∘ (u : ω → α)) '' H) := hH.comp_right (comap_cobounded_le u)

/-- A singleton `{f}` is equibounded if and only if `f` maps bounded sets to bounded sets. -/
theorem isEquiboundedSet_singleton_iff_forall_isBounded {f : α → β} :
    IsEquiboundedSet ({f} : Set (α → β)) ↔ ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (f '' s) := by
  exact forall₂_congr fun _ _ ↦ by simp

/-- A singleton `{f}` is equibounded if and only if `(cobounded β).comap f ≤ cobounded α`. -/
@[simp, grind =] theorem isEquiboundedSet_singleton_iff {f : α → β} :
    IsEquiboundedSet ({f} : Set (α → β)) ↔ (cobounded β).comap f ≤ cobounded α :=
  isEquiboundedSet_singleton_iff_forall_isBounded.trans comap_cobounded_le_iff.symm

/-- Bornology-base criterion for `Bornology.IsEquibounded`: it suffices to verify joint-image
boundedness on members of a bornology base `B` of `α`. -/
theorem IsBase.isEquibounded_iff {B : Set (Set α)} (hB : IsBase B) {F : ι → α → β} :
    IsEquibounded F ↔ ∀ b ∈ B, IsBounded (⋃ i : ι, F i '' b) := by
  refine ⟨fun hF b hb ↦ hF (hB.isBounded hb), fun h s hs ↦ ?_⟩
  obtain ⟨b, hb, hsb⟩ := hB.exists_subset hs
  exact (h b hb).subset fun _ hy ↦ by
    rcases Set.mem_iUnion.mp hy with ⟨i, x, hxs, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem (F i) (hsb hxs)⟩

/-- Bornology-base criterion for `Bornology.IsEquiboundedSet`: it suffices to verify joint-image
boundedness on members of a bornology base `B` of `α`. -/
theorem IsBase.isEquiboundedSet_iff {B : Set (Set α)} (hB : IsBase B) {H : Set (α → β)} :
    IsEquiboundedSet H ↔ ∀ b ∈ B, IsBounded (⋃ f ∈ H, f '' b) := by
  refine ⟨fun hH b hb ↦ hH (hB.isBounded hb), fun h s hs ↦ ?_⟩
  obtain ⟨b, hb, hsb⟩ := hB.exists_subset hs
  exact (h b hb).subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨f, hf, x, hxs, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨f, hf, Set.mem_image_of_mem f (hsb hxs)⟩

end Defs

section GenerateFromBase

/-- Generating a bornology from any of its bornology bases `B` recovers the ambient bornology. -/
theorem IsBase.generateFrom_eq {α : Type*} [b : Bornology α] {B : Set (Set α)} (hB : IsBase B) :
    generateFrom B = b := le_antisymm (generateFrom_le_iff.mpr fun _ hb ↦ hB.isBounded hb)
    (le_iff_isBounded.mpr fun _ hs ↦
      let ⟨_, hb₀, hsb₀⟩ := hB.exists_subset hs
      (isBounded_generateFrom_of_mem hb₀).subset hsb₀)

end GenerateFromBase

end Bornology

/-! ### Canonical function-space bornology on `LocallyBoundedMap` -/

namespace LocallyBoundedMap

section InstBornology
variable {α β : Type*} [Bornology α] [Bornology β]

/-- The canonical equibounded function-space bornology on `LocallyBoundedMap α β`: a subset
`H : Set (LocallyBoundedMap α β)` is bounded if and only if for every bounded `s : Set α`, the
joint image `⋃ f ∈ H, ⇑f '' s` is bounded in `β`. -/
instance instBornology : Bornology (LocallyBoundedMap α β) :=
  Bornology.ofBounded
    {H : Set (LocallyBoundedMap α β) |
      ∀ ⦃s : Set α⦄, Bornology.IsBounded s → Bornology.IsBounded (⋃ f ∈ H, ⇑f '' s)}
    (fun _ _ ↦ by simp)
    (fun _ hH₁ _ hsub s hs ↦ (hH₁ hs).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨f, hf, hfy⟩
      exact Set.mem_iUnion₂.mpr ⟨f, hsub hf, hfy⟩)
    (fun _ hH₁ _ hH₂ s hs ↦ ((hH₁ hs).union (hH₂ hs)).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨f, hf | hf, hfy⟩
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨f, hf, hfy⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨f, hf, hfy⟩))
    (fun f _ hs ↦ (hs.image f).subset fun _ hy ↦ by simpa using hy)

/-- Characterization of bounded subsets in `LocallyBoundedMap α β` as equibounded families. -/
@[grind =] theorem isBounded_iff {H : Set (LocallyBoundedMap α β)} : Bornology.IsBounded H ↔
      ∀ ⦃s : Set α⦄, Bornology.IsBounded s → Bornology.IsBounded (⋃ f ∈ H, ⇑f '' s) :=
  Bornology.isBounded_ofBounded_iff _

/-- Characterization of bounded subsets in `LocallyBoundedMap α β` via `Set.image2` evaluation. -/
theorem isBounded_iff_isBounded_image2 {H : Set (LocallyBoundedMap α β)} : Bornology.IsBounded H ↔
      ∀ ⦃s : Set α⦄, Bornology.IsBounded s →
        Bornology.IsBounded (Set.image2 (fun (f : LocallyBoundedMap α β) (x : α) ↦ f x) H s) := by
  rw [isBounded_iff]
  refine forall₂_congr fun s _ ↦ ?_
  have heq : (⋃ f ∈ H, ⇑f '' s) =
      Set.image2 (fun (f : LocallyBoundedMap α β) (x : α) ↦ f x) H s := by
    ext y; simp [Set.mem_image2]
  rw [heq]

/-- Pushing a family `H : Set (LocallyBoundedMap α β)` to `Set (α → β)` via function coercion yields
an equibounded set if and only if `H` is bounded in `LocallyBoundedMap α β`. -/
@[simp, grind =] theorem isEquiboundedSet_image_coe_iff {H : Set (LocallyBoundedMap α β)} :
    Bornology.IsEquiboundedSet ((⇑) '' H) ↔ Bornology.IsBounded H := by
  rw [Bornology.isEquiboundedSet_iff, isBounded_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [show (⋃ g ∈ ((⇑) '' H), g '' s) = ⋃ f ∈ H, ⇑f '' s by ext y; simp]

end InstBornology

end LocallyBoundedMap

namespace Bornology

/-- Bornology-base criterion for bounded subsets of `LocallyBoundedMap α β`. -/
theorem IsBase.isBounded_locallyBoundedMap_iff {α β : Type*} [Bornology α] [Bornology β]
    {B : Set (Set α)} (hB : IsBase B) {H : Set (LocallyBoundedMap α β)} :
    IsBounded H ↔ ∀ b ∈ B, IsBounded (⋃ f ∈ H, ⇑f '' b) := by
  rw [← LocallyBoundedMap.isEquiboundedSet_image_coe_iff, hB.isEquiboundedSet_iff]
  refine forall₂_congr fun b _ ↦ ?_
  rw [show (⋃ g ∈ ((⇑) '' H), g '' b) = ⋃ f ∈ H, ⇑f '' b by ext y; simp]

end Bornology

/-! ### Exponential combinators and `BoundedSpace` characterizations on `LocallyBoundedMap` -/

namespace LocallyBoundedMap

section ConstAndBoundedSpace

/-- Constant map `x ↦ b` bundled as a `LocallyBoundedMap α β`. -/
def const (α : Type*) {β : Type*} [Bornology α] [Bornology β] (b : β) : LocallyBoundedMap α β :=
  ofMapBounded (Function.const α b) fun _ _ ↦
    Bornology.isBounded_singleton.subset fun _ ⟨_, _, h⟩ ↦ Set.mem_singleton_iff.mpr h.symm

/-- Definitional equation for `LocallyBoundedMap.const`. -/
theorem const_def (α : Type*) {β : Type*} [Bornology α] [Bornology β] (b : β) :
    const α b = ofMapBounded (Function.const α b) (fun _ _ ↦
      Bornology.isBounded_singleton.subset fun _ ⟨_, _, h⟩ ↦ Set.mem_singleton_iff.mpr h.symm) :=
  rfl

@[simp, grind =] theorem coe_const (α : Type*) {β : Type*} [Bornology α] [Bornology β] (b : β) :
    ⇑(const α b) = Function.const α b := rfl

@[simp, grind =] theorem const_apply {α β : Type*} [Bornology α] [Bornology β] (b : β) (a : α) :
    const α b a = b := rfl

@[simp] theorem comp_const {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (f : LocallyBoundedMap β γ) (b : β) :
    f.comp (const α b) = const α (f b) := ext fun _ ↦ rfl

@[simp] theorem const_comp {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (c : γ) (f : LocallyBoundedMap α β) :
    (const β c).comp f = const α c := ext fun _ ↦ rfl

/-- Image boundedness of `const α` for constructing `LocallyBoundedMap.constMap`. -/
theorem isBounded_image_const (α : Type*) {β : Type*} [Bornology α] [Bornology β]
    {t : Set β} (ht : Bornology.IsBounded t) :
    Bornology.IsBounded (const α '' t) := isBounded_iff.mpr fun _ _ ↦ ht.subset fun _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨b, hbt, rfl⟩, _, _, rfl⟩
    exact hbt

/-- The constant-inclusion map `b ↦ const α b` bundled as a `LocallyBoundedMap`. -/
def constMap (α β : Type*) [Bornology α] [Bornology β] :
    LocallyBoundedMap β (LocallyBoundedMap α β) :=
  ofMapBounded (const α) fun _ ht ↦ isBounded_image_const α ht

/-- Definitional equation for `LocallyBoundedMap.constMap`. -/
theorem constMap_def (α β : Type*) [Bornology α] [Bornology β] :
    constMap α β = ofMapBounded (const α) (fun _ ht ↦ isBounded_image_const α ht) := rfl

@[simp, grind =] theorem constMap_apply (α β : Type*) [Bornology α] [Bornology β] (b : β) :
    constMap α β b = const α b := rfl

end ConstAndBoundedSpace

section BoundedSpace
variable {α β : Type*} [Bornology α] [Bornology β]

@[grind =] theorem constMap_apply_apply (b : β) (a : α) : constMap α β b a = b := rfl

/-- Whenever `β` is a `BoundedSpace`, `LocallyBoundedMap α β` is a `BoundedSpace`. -/
instance instBoundedSpace [BoundedSpace β] : BoundedSpace (LocallyBoundedMap α β) :=
  ⟨isBounded_iff.mpr fun _ _ ↦ Bornology.IsBounded.all _⟩

/-- Whenever `α` is empty, `LocallyBoundedMap α β` is a `BoundedSpace`. -/
instance instBoundedSpaceOfIsEmpty [IsEmpty α] : BoundedSpace (LocallyBoundedMap α β) :=
  ⟨isBounded_iff.mpr fun s _ ↦ by rw [Set.eq_empty_of_isEmpty s]; simp⟩

/-- Over a nonempty domain `α`, `LocallyBoundedMap α β` is a `BoundedSpace` if and only if `β` is a
`BoundedSpace`. -/
theorem boundedSpace_iff [Nonempty α] : BoundedSpace (LocallyBoundedMap α β) ↔ BoundedSpace β := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have himg : Bornology.IsBounded
      (⋃ f ∈ (Set.univ : Set (LocallyBoundedMap α β)), ⇑f '' ({x₀} : Set α)) :=
    isBounded_iff.mp BoundedSpace.bounded_univ Bornology.isBounded_singleton
  exact Bornology.isBounded_univ.mp <| himg.subset fun y _ ↦
    Set.mem_iUnion₂.mpr ⟨const α y, Set.mem_univ _, x₀, Set.mem_singleton x₀, rfl⟩

/-- Unconditional characterization: `LocallyBoundedMap α β` is a `BoundedSpace` if and only if `α`
is empty or `β` is a `BoundedSpace`. -/
theorem boundedSpace_iff_isEmpty_or :
    BoundedSpace (LocallyBoundedMap α β) ↔ IsEmpty α ∨ BoundedSpace β := by
  cases isEmpty_or_nonempty α with
  | inl hα => exact ⟨fun _ ↦ Or.inl hα, fun _ ↦ inferInstance⟩
  | inr _ => simpa only [not_isEmpty_of_nonempty α, false_or] using boundedSpace_iff

end BoundedSpace

/-! ### Binary product projections, pairing, and product maps -/

section ProdCombinators
variable {α β γ δ : Type*} [Bornology α] [Bornology β] [Bornology γ] [Bornology δ]

/-- First projection `Prod.fst` bundled as a `LocallyBoundedMap (α × β) α`. -/
def fst : LocallyBoundedMap (α × β) α := ofMapBounded Prod.fst fun _ hs ↦ hs.image_fst

/-- Definitional equation for `LocallyBoundedMap.fst`. -/
theorem fst_def :
    (fst : LocallyBoundedMap (α × β) α) = ofMapBounded Prod.fst (fun _ hs ↦ hs.image_fst) := rfl

@[simp, grind =] theorem coe_fst : ⇑(fst : LocallyBoundedMap (α × β) α) = Prod.fst := rfl

@[simp, grind =] theorem fst_apply (p : α × β) : fst p = p.1 := rfl

/-- Second projection `Prod.snd` bundled as a `LocallyBoundedMap (α × β) β`. -/
def snd : LocallyBoundedMap (α × β) β := ofMapBounded Prod.snd fun _ hs ↦ hs.image_snd

/-- Definitional equation for `LocallyBoundedMap.snd`. -/
theorem snd_def :
    (snd : LocallyBoundedMap (α × β) β) = ofMapBounded Prod.snd (fun _ hs ↦ hs.image_snd) := rfl

@[simp, grind =] theorem coe_snd : ⇑(snd : LocallyBoundedMap (α × β) β) = Prod.snd := rfl

@[simp, grind =] theorem snd_apply (p : α × β) : snd p = p.2 := rfl

/-- Image boundedness of pointwise pairing `z ↦ (f z, g z)` for locally bounded `f` and `g`. -/
theorem isBounded_image_prodMk (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) {s : Set γ}
    (hs : Bornology.IsBounded s) :
    Bornology.IsBounded ((fun z ↦ (f z, g z)) '' s) := by
  refine ((hs.image f).prod (hs.image g)).subset ?_
  rintro _ ⟨z, hzs, rfl⟩
  exact ⟨Set.mem_image_of_mem f hzs, Set.mem_image_of_mem g hzs⟩

/-- Cartesian pairing `z ↦ (f z, g z)` of two locally bounded maps. -/
def prodMk (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) : LocallyBoundedMap γ (α × β) :=
  ofMapBounded (fun z ↦ (f z, g z)) fun _ hs ↦ isBounded_image_prodMk f g hs

/-- Definitional equation for `LocallyBoundedMap.prodMk`. -/
theorem prodMk_def (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) :
    f.prodMk g = ofMapBounded (fun z ↦ (f z, g z)) (fun _ hs ↦ isBounded_image_prodMk f g hs) := rfl

@[simp, grind =] theorem coe_prodMk (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) :
    ⇑(f.prodMk g) = fun z ↦ (f z, g z) := rfl

@[simp, grind =]
theorem prodMk_apply (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) (z : γ) :
    f.prodMk g z = (f z, g z) := rfl

@[simp] theorem fst_comp_prodMk (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) :
    fst.comp (f.prodMk g) = f := ext fun _ ↦ rfl

@[simp] theorem snd_comp_prodMk (f : LocallyBoundedMap γ α) (g : LocallyBoundedMap γ β) :
    snd.comp (f.prodMk g) = g := ext fun _ ↦ rfl

@[simp] theorem prodMk_comp
    (f : LocallyBoundedMap β α) (g : LocallyBoundedMap β γ) (h : LocallyBoundedMap δ β) :
    (f.prodMk g).comp h = (f.comp h).prodMk (g.comp h) := ext fun _ ↦ rfl

@[simp] theorem prodMk_fst_snd :
    (fst : LocallyBoundedMap (α × β) α).prodMk snd = LocallyBoundedMap.id (α × β) :=
  ext fun ⟨_, _⟩ ↦ rfl

end ProdCombinators

section ProdMap
variable {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*} [Bornology α₁] [Bornology α₂]
  [Bornology β₁] [Bornology β₂] [Bornology γ₁] [Bornology γ₂]

/-- Cartesian product map `f₁ × f₂ : α₁ × α₂ → β₁ × β₂` of two locally bounded maps. -/
def prodMap (f₁ : LocallyBoundedMap α₁ β₁) (f₂ : LocallyBoundedMap α₂ β₂) :
    LocallyBoundedMap (α₁ × α₂) (β₁ × β₂) := (f₁.comp fst).prodMk (f₂.comp snd)

/-- Definitional equation for `LocallyBoundedMap.prodMap`. -/
theorem prodMap_def (f₁ : LocallyBoundedMap α₁ β₁) (f₂ : LocallyBoundedMap α₂ β₂) :
    f₁.prodMap f₂ = (f₁.comp fst).prodMk (f₂.comp snd) := rfl

@[simp, grind =] theorem coe_prodMap (f₁ : LocallyBoundedMap α₁ β₁) (f₂ : LocallyBoundedMap α₂ β₂) :
    ⇑(f₁.prodMap f₂) = Prod.map ⇑f₁ ⇑f₂ := funext fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] theorem prodMap_apply
    (f₁ : LocallyBoundedMap α₁ β₁) (f₂ : LocallyBoundedMap α₂ β₂) (p : α₁ × α₂) :
    f₁.prodMap f₂ p = (f₁ p.1, f₂ p.2) := rfl

@[simp] theorem prodMap_id {α β : Type*} [Bornology α] [Bornology β] :
    (LocallyBoundedMap.id α).prodMap (LocallyBoundedMap.id β) = LocallyBoundedMap.id (α × β) :=
  ext fun ⟨_, _⟩ ↦ rfl

/-- Functoriality of `LocallyBoundedMap.prodMap` under composition. -/
theorem prodMap_comp (g₁ : LocallyBoundedMap β₁ γ₁) (g₂ : LocallyBoundedMap β₂ γ₂)
    (f₁ : LocallyBoundedMap α₁ β₁) (f₂ : LocallyBoundedMap α₂ β₂) :
    (g₁.comp f₁).prodMap (g₂.comp f₂) = (g₁.prodMap g₂).comp (f₁.prodMap f₂) := ext fun _ ↦ rfl

end ProdMap

/-! ### Joint evaluation, point evaluation, and composition combinators -/

section EvalAndComp

/-- Boundedness of joint evaluation `(x, f) ↦ f x` on bounded subsets of
`α × LocallyBoundedMap α β`. -/
theorem isBounded_image_eval {α β : Type*} [Bornology α] [Bornology β]
    {w : Set (α × LocallyBoundedMap α β)} (hw : Bornology.IsBounded w) :
    Bornology.IsBounded ((fun p : α × LocallyBoundedMap α β ↦ p.2 p.1) '' w) := by
  refine (isBounded_iff.mp hw.image_snd hw.image_fst).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨p.2, Set.mem_image_of_mem Prod.snd hp,
    Set.mem_image_of_mem p.2 (Set.mem_image_of_mem Prod.fst hp)⟩

/-- Joint evaluation `(x, f) ↦ f x` bundled as a `LocallyBoundedMap`. -/
def evalMap (α β : Type*) [Bornology α] [Bornology β] :
    LocallyBoundedMap (α × LocallyBoundedMap α β) β :=
  ofMapBounded (fun p ↦ p.2 p.1) fun _ hw ↦ isBounded_image_eval hw

/-- Definitional equation for `LocallyBoundedMap.evalMap`. -/
theorem evalMap_def (α β : Type*) [Bornology α] [Bornology β] :
    evalMap α β = ofMapBounded (fun p ↦ p.2 p.1) (fun _ hw ↦ isBounded_image_eval hw) := rfl

section EvalAt
variable {α β : Type*} [Bornology α] [Bornology β]

@[simp, grind =]
theorem evalMap_apply (p : α × LocallyBoundedMap α β) : evalMap α β p = p.2 p.1 := rfl

/-- Point evaluation `f ↦ f a` at `a : α` bundled as a `LocallyBoundedMap`. -/
def evalAt (a : α) : LocallyBoundedMap (LocallyBoundedMap α β) β :=
  (evalMap α β).comp ((const (LocallyBoundedMap α β) a).prodMk
    (LocallyBoundedMap.id (LocallyBoundedMap α β)))

/-- Definitional equation for `LocallyBoundedMap.evalAt`. -/
theorem evalAt_def (a : α) : (evalAt a : LocallyBoundedMap (LocallyBoundedMap α β) β) =
    (evalMap α β).comp ((const (LocallyBoundedMap α β) a).prodMk
      (LocallyBoundedMap.id (LocallyBoundedMap α β))) := rfl

@[simp, grind =] theorem evalAt_apply (a : α) (f : LocallyBoundedMap α β) : evalAt a f = f a := rfl

@[simp] theorem evalAt_comp_constMap (a : α) :
    (evalAt a).comp (constMap α β) = LocallyBoundedMap.id β := ext fun _ ↦ rfl

end EvalAt

/-- Image boundedness of post-composition `f ↦ g.comp f` on `LocallyBoundedMap α β`. -/
theorem isBounded_image_comp_left (α : Type*) {β γ : Type*} [Bornology α] [Bornology β]
    [Bornology γ] (g : LocallyBoundedMap β γ) {H : Set (LocallyBoundedMap α β)}
    (hH : Bornology.IsBounded H) :
    Bornology.IsBounded ((fun f : LocallyBoundedMap α β ↦ g.comp f) '' H) :=
  isBounded_iff.mpr fun s hs ↦
    ((isBounded_iff.mp hH hs).image g).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨f, hf, rfl⟩, x, hxs, rfl⟩
      exact ⟨f x, Set.mem_iUnion₂.mpr ⟨f, hf, Set.mem_image_of_mem f hxs⟩, rfl⟩

/-- Post-composition `f ↦ g.comp f` bundled as a `LocallyBoundedMap`. -/
def postcomp (α : Type*) {β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (g : LocallyBoundedMap β γ) :
    LocallyBoundedMap (LocallyBoundedMap α β) (LocallyBoundedMap α γ) :=
  ofMapBounded (fun f ↦ g.comp f) fun _ hH ↦ isBounded_image_comp_left α g hH

/-- Definitional equation for `LocallyBoundedMap.postcomp`. -/
theorem postcomp_def (α : Type*) {β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (g : LocallyBoundedMap β γ) :
    postcomp α g = ofMapBounded (fun f ↦ g.comp f) (fun _ hH ↦ isBounded_image_comp_left α g hH) :=
  rfl

@[simp, grind =] theorem postcomp_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (g : LocallyBoundedMap β γ) (f : LocallyBoundedMap α β) :
    postcomp α g f = g.comp f := rfl

@[grind =] theorem postcomp_apply_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (g : LocallyBoundedMap β γ) (f : LocallyBoundedMap α β) (a : α) :
    postcomp α g f a = g (f a) := rfl

@[simp] theorem postcomp_id (α β : Type*) [Bornology α] [Bornology β] :
    postcomp α (LocallyBoundedMap.id β) = LocallyBoundedMap.id (LocallyBoundedMap α β) := by
  ext f a; rfl

/-- Covariant functoriality of `LocallyBoundedMap.postcomp`. -/
theorem postcomp_comp {α β γ δ : Type*} [Bornology α] [Bornology β] [Bornology γ] [Bornology δ]
    (h : LocallyBoundedMap γ δ) (g : LocallyBoundedMap β γ) :
    postcomp α (h.comp g) = (postcomp α h).comp (postcomp α g) := by ext f a; rfl

/-- Image boundedness of pre-composition `h ↦ h.comp f` on `LocallyBoundedMap β γ`. -/
theorem isBounded_image_comp_right (γ : Type*) {α β : Type*} [Bornology α] [Bornology β]
    [Bornology γ] (f : LocallyBoundedMap α β) {G : Set (LocallyBoundedMap β γ)}
    (hG : Bornology.IsBounded G) :
    Bornology.IsBounded ((fun h : LocallyBoundedMap β γ ↦ h.comp f) '' G) :=
  isBounded_iff.mpr fun s hs ↦
    (isBounded_iff.mp hG (hs.image f)).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨h, hh, rfl⟩, x, hxs, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨h, hh, Set.mem_image_of_mem h (Set.mem_image_of_mem f hxs)⟩

/-- Pre-composition `h ↦ h.comp f` bundled as a `LocallyBoundedMap`. -/
def precomp (γ : Type*) {α β : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (f : LocallyBoundedMap α β) :
    LocallyBoundedMap (LocallyBoundedMap β γ) (LocallyBoundedMap α γ) :=
  ofMapBounded (fun h ↦ h.comp f) fun _ hG ↦ isBounded_image_comp_right γ f hG

/-- Definitional equation for `LocallyBoundedMap.precomp`. -/
theorem precomp_def (γ : Type*) {α β : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (f : LocallyBoundedMap α β) :
    precomp γ f = ofMapBounded (fun h ↦ h.comp f) (fun _ hG ↦ isBounded_image_comp_right γ f hG) :=
  rfl

@[simp, grind =] theorem precomp_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (f : LocallyBoundedMap α β) (h : LocallyBoundedMap β γ) :
    precomp γ f h = h.comp f := rfl

@[grind =] theorem precomp_apply_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (f : LocallyBoundedMap α β) (h : LocallyBoundedMap β γ) (a : α) :
    precomp γ f h a = h (f a) := rfl

@[simp] theorem precomp_id (α γ : Type*) [Bornology α] [Bornology γ] :
    precomp γ (LocallyBoundedMap.id α) = LocallyBoundedMap.id (LocallyBoundedMap α γ) := by
  ext h a; rfl

/-- Contravariant functoriality of `LocallyBoundedMap.precomp`. -/
theorem precomp_comp {α β γ δ : Type*} [Bornology α] [Bornology β] [Bornology γ] [Bornology δ]
    (g : LocallyBoundedMap β γ) (f : LocallyBoundedMap α β) :
    precomp δ (g.comp f) = (precomp δ f).comp (precomp δ g) := by ext h a; rfl

end EvalAndComp

section ProdSplit
variable {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- Splitting `LocallyBoundedMap α (β × γ)` into `LocallyBoundedMap α β × LocallyBoundedMap α γ`
via post-composition with `fst` and `snd`. -/
def prodSplit : LocallyBoundedMap (LocallyBoundedMap α (β × γ))
    (LocallyBoundedMap α β × LocallyBoundedMap α γ) := (postcomp α fst).prodMk (postcomp α snd)

/-- Definitional equation for `LocallyBoundedMap.prodSplit`. -/
theorem prodSplit_def : (prodSplit : LocallyBoundedMap (LocallyBoundedMap α (β × γ))
    (LocallyBoundedMap α β × LocallyBoundedMap α γ)) =
    (postcomp α fst).prodMk (postcomp α snd) := rfl

@[simp, grind =] theorem prodSplit_apply (h : LocallyBoundedMap α (β × γ)) :
    prodSplit h = (fst.comp h, snd.comp h) := rfl

/-- Image boundedness of `(f, g) ↦ f.prodMk g` for `LocallyBoundedMap.prodUnsplit`. -/
theorem isBounded_image_prodUnsplit
    {W : Set (LocallyBoundedMap α β × LocallyBoundedMap α γ)} (hW : Bornology.IsBounded W) :
    Bornology.IsBounded
      ((fun fg : LocallyBoundedMap α β × LocallyBoundedMap α γ ↦ fg.1.prodMk fg.2) '' W) :=
  isBounded_iff.mpr fun s hs ↦
    ((isBounded_iff.mp hW.image_fst hs).prod (isBounded_iff.mp hW.image_snd hs)).subset
      fun _ hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨fg, hfg, rfl⟩, x, hxs, rfl⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨fg.1, Set.mem_image_of_mem Prod.fst hfg,
            Set.mem_image_of_mem fg.1 hxs⟩,
          Set.mem_iUnion₂.mpr ⟨fg.2, Set.mem_image_of_mem Prod.snd hfg,
            Set.mem_image_of_mem fg.2 hxs⟩⟩

/-- Unsplitting `(f, g) ↦ f.prodMk g` bundled as a `LocallyBoundedMap`. -/
def prodUnsplit : LocallyBoundedMap (LocallyBoundedMap α β × LocallyBoundedMap α γ)
      (LocallyBoundedMap α (β × γ)) :=
  ofMapBounded (fun fg ↦ fg.1.prodMk fg.2) fun _ hW ↦ isBounded_image_prodUnsplit hW

/-- Definitional equation for `LocallyBoundedMap.prodUnsplit`. -/
theorem prodUnsplit_def :
    (prodUnsplit : LocallyBoundedMap (LocallyBoundedMap α β × LocallyBoundedMap α γ)
      (LocallyBoundedMap α (β × γ))) =
      ofMapBounded (fun fg : LocallyBoundedMap α β × LocallyBoundedMap α γ ↦ fg.1.prodMk fg.2)
        (fun _ hW ↦ isBounded_image_prodUnsplit hW) := rfl

@[simp, grind =] theorem prodUnsplit_apply (fg : LocallyBoundedMap α β × LocallyBoundedMap α γ) :
    prodUnsplit fg = fg.1.prodMk fg.2 := rfl

/-- `prodUnsplit` is a left inverse to `prodSplit`. -/
@[simp] theorem prodUnsplit_comp_prodSplit :
    (prodUnsplit : LocallyBoundedMap (LocallyBoundedMap α β × LocallyBoundedMap α γ)
      (LocallyBoundedMap α (β × γ))).comp prodSplit = LocallyBoundedMap.id _ := by ext h x <;> rfl

/-- `prodSplit` is a left inverse to `prodUnsplit`. -/
@[simp] theorem prodSplit_comp_prodUnsplit :
    (prodSplit : LocallyBoundedMap (LocallyBoundedMap α (β × γ))
      (LocallyBoundedMap α β × LocallyBoundedMap α γ)).comp prodUnsplit =
      LocallyBoundedMap.id _ := by ext ⟨f, g⟩ x <;> rfl

end ProdSplit

/-! ### Currying and uncurrying on `LocallyBoundedMap` -/

section CurryUncurry
variable {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- Slice `x ↦ h (x, z)` of `h : LocallyBoundedMap (α × γ) β` at `z : γ`. -/
def curryFun (h : LocallyBoundedMap (α × γ) β) (z : γ) : LocallyBoundedMap α β :=
  h.comp ((LocallyBoundedMap.id α).prodMk (const α z))

/-- Definitional equation for `LocallyBoundedMap.curryFun`. -/
theorem curryFun_def (h : LocallyBoundedMap (α × γ) β) (z : γ) :
    curryFun h z = h.comp ((LocallyBoundedMap.id α).prodMk (const α z)) := rfl

@[simp, grind =] theorem coe_curryFun (h : LocallyBoundedMap (α × γ) β) (z : γ) :
    ⇑(curryFun h z) = fun x ↦ h (x, z) := rfl

@[simp, grind =] theorem curryFun_apply (h : LocallyBoundedMap (α × γ) β) (z : γ) (x : α) :
    curryFun h z x = h (x, z) := rfl

/-- Image boundedness of `z ↦ curryFun h z` on bounded subsets of `γ`. -/
theorem isBounded_image_curryFun (h : LocallyBoundedMap (α × γ) β) {c : Set γ}
    (hc : Bornology.IsBounded c) :
    Bornology.IsBounded (curryFun h '' c) := isBounded_iff.mpr fun s hs ↦
    ((hs.prod hc).image h).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨z, hzc, rfl⟩, x, hxs, rfl⟩
      exact ⟨(x, z), ⟨hxs, hzc⟩, rfl⟩

/-- Curried map `z ↦ curryFun h z` bundled as an element of
`LocallyBoundedMap γ (LocallyBoundedMap α β)`. -/
def curryObj (h : LocallyBoundedMap (α × γ) β) : LocallyBoundedMap γ (LocallyBoundedMap α β) :=
  ofMapBounded (curryFun h) fun _ hc ↦ isBounded_image_curryFun h hc

/-- Definitional equation for `LocallyBoundedMap.curryObj`. -/
theorem curryObj_def (h : LocallyBoundedMap (α × γ) β) :
    curryObj h = ofMapBounded (curryFun h) (fun _ hc ↦ isBounded_image_curryFun h hc) := rfl

@[simp, grind =] theorem curryObj_apply (h : LocallyBoundedMap (α × γ) β) (z : γ) :
    curryObj h z = curryFun h z := rfl

@[grind =] theorem curryObj_apply_apply (h : LocallyBoundedMap (α × γ) β) (z : γ) (x : α) :
    curryObj h z x = h (x, z) := rfl

/-- Image boundedness of `curryObj` on equibounded subsets of `LocallyBoundedMap (α × γ) β`. -/
theorem isBounded_image_curryObj {K : Set (LocallyBoundedMap (α × γ) β)}
    (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (curryObj '' K) := isBounded_iff.mpr fun c hc ↦
    isBounded_iff.mpr fun s hs ↦
      (isBounded_iff.mp hK (hs.prod hc)).subset fun _ hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨u, hu, x, hxs, rfl⟩
        rcases Set.mem_iUnion₂.mp hu with ⟨_, ⟨h, hhK, rfl⟩, z, hzc, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨h, hhK, (x, z), ⟨hxs, hzc⟩, rfl⟩

/-- Exponential currying bundled as a `LocallyBoundedMap`. -/
def curry : LocallyBoundedMap (LocallyBoundedMap (α × γ) β)
      (LocallyBoundedMap γ (LocallyBoundedMap α β)) :=
  ofMapBounded curryObj fun _ hK ↦ isBounded_image_curryObj hK

/-- Definitional equation for `LocallyBoundedMap.curry`. -/
theorem curry_def : (curry : LocallyBoundedMap (LocallyBoundedMap (α × γ) β)
      (LocallyBoundedMap γ (LocallyBoundedMap α β))) =
      ofMapBounded curryObj (fun _ hK ↦ isBounded_image_curryObj hK) := rfl

@[simp, grind =] theorem curry_apply (h : LocallyBoundedMap (α × γ) β) : curry h = curryObj h := rfl

@[grind =] theorem curry_apply_apply_apply (h : LocallyBoundedMap (α × γ) β) (z : γ) (x : α) :
    curry h z x = h (x, z) := rfl

/-- Uncurried map `(x, z) ↦ k z x` associated to `k : LocallyBoundedMap γ (LocallyBoundedMap α β)`.
-/
def uncurryObj (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) : LocallyBoundedMap (α × γ) β :=
  (evalMap α β).comp ((LocallyBoundedMap.id α).prodMap k)

/-- Definitional equation for `LocallyBoundedMap.uncurryObj`. -/
theorem uncurryObj_def (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) :
    uncurryObj k = (evalMap α β).comp ((LocallyBoundedMap.id α).prodMap k) := rfl

@[simp, grind =]
theorem uncurryObj_apply (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) (p : α × γ) :
    uncurryObj k p = k p.2 p.1 := rfl

/-- Image boundedness of `uncurryObj` on equibounded subsets of
`LocallyBoundedMap γ (LocallyBoundedMap α β)`. -/
theorem isBounded_image_uncurryObj {L : Set (LocallyBoundedMap γ (LocallyBoundedMap α β))}
    (hL : Bornology.IsBounded L) :
    Bornology.IsBounded (uncurryObj '' L) := isBounded_iff.mpr fun w hw ↦
    (isBounded_iff.mp (isBounded_iff.mp hL hw.image_snd) hw.image_fst).subset fun _ hy ↦ by
      rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨k, hkL, rfl⟩, p, hpw, rfl⟩
      exact Set.mem_iUnion₂.mpr
        ⟨k p.2, Set.mem_iUnion₂.mpr ⟨k, hkL, Set.mem_image_of_mem k (Set.mem_image_of_mem
          Prod.snd hpw)⟩, Set.mem_image_of_mem (k p.2) (Set.mem_image_of_mem Prod.fst hpw)⟩

/-- Exponential uncurrying bundled as a `LocallyBoundedMap`. -/
def uncurry : LocallyBoundedMap (LocallyBoundedMap γ (LocallyBoundedMap α β))
      (LocallyBoundedMap (α × γ) β) :=
  ofMapBounded uncurryObj fun _ hL ↦ isBounded_image_uncurryObj hL

/-- Definitional equation for `LocallyBoundedMap.uncurry`. -/
theorem uncurry_def : (uncurry : LocallyBoundedMap (LocallyBoundedMap γ (LocallyBoundedMap α β))
      (LocallyBoundedMap (α × γ) β)) =
      ofMapBounded uncurryObj (fun _ hL ↦ isBounded_image_uncurryObj hL) := rfl

@[simp, grind =] theorem uncurry_apply (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) :
    uncurry k = uncurryObj k := rfl

@[grind =]
theorem uncurry_apply_apply (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) (p : α × γ) :
    uncurry k p = k p.2 p.1 := rfl

/-- `uncurryObj` is a left inverse to `curryObj`. -/
@[simp] theorem uncurryObj_curryObj (h : LocallyBoundedMap (α × γ) β) :
    uncurryObj (curryObj h) = h := by ext ⟨x, z⟩; rfl

/-- `curryObj` is a left inverse to `uncurryObj`. -/
@[simp] theorem curryObj_uncurryObj (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) :
    curryObj (uncurryObj k) = k := by ext z x; rfl

/-- Composition `uncurry.comp curry` equals the identity on `LocallyBoundedMap (α × γ) β`. -/
@[simp] theorem uncurry_curry :
    (uncurry : LocallyBoundedMap (LocallyBoundedMap γ (LocallyBoundedMap α β))
      (LocallyBoundedMap (α × γ) β)).comp curry = LocallyBoundedMap.id _ := by ext h ⟨x, z⟩; rfl

/-- Composition `curry.comp uncurry` equals the identity on
`LocallyBoundedMap γ (LocallyBoundedMap α β)`. -/
@[simp] theorem curry_uncurry : (curry : LocallyBoundedMap (LocallyBoundedMap (α × γ) β)
      (LocallyBoundedMap γ (LocallyBoundedMap α β))).comp uncurry = LocallyBoundedMap.id _ := by
  ext k z x; rfl

/-- Pointwise left-inverse identity `uncurry (curry h) = h`. -/
theorem uncurry_apply_curry_apply (h : LocallyBoundedMap (α × γ) β) :
    uncurry (curry h) = h := by simp

/-- Pointwise right-inverse identity `curry (uncurry k) = k`. -/
theorem curry_apply_uncurry_apply (k : LocallyBoundedMap γ (LocallyBoundedMap α β)) :
    curry (uncurry k) = k := by simp

end CurryUncurry

/-! ### Concrete bounded and unbounded families on Euclidean `ℝ` -/

section RealWitnesses

/-- The sublinear family `{f ∈ LocallyBoundedMap ℝ ℝ | ∀ x, |f x| ≤ |x|}` on Euclidean `ℝ`. -/
def sublinearFamilyReal : Set (LocallyBoundedMap ℝ ℝ) := {f | ∀ x : ℝ, |f x| ≤ |x|}

/-- Definitional equation for `LocallyBoundedMap.sublinearFamilyReal`. -/
theorem sublinearFamilyReal_def :
    sublinearFamilyReal = {f : LocallyBoundedMap ℝ ℝ | ∀ x : ℝ, |f x| ≤ |x|} := rfl

@[simp, grind =] theorem mem_sublinearFamilyReal {f : LocallyBoundedMap ℝ ℝ} :
    f ∈ sublinearFamilyReal ↔ ∀ x : ℝ, |f x| ≤ |x| := Iff.rfl

/-- `LocallyBoundedMap.id ℝ` belongs to `LocallyBoundedMap.sublinearFamilyReal`. -/
theorem id_mem_sublinearFamilyReal : LocallyBoundedMap.id ℝ ∈ sublinearFamilyReal := fun _ ↦ le_rfl

/-- `LocallyBoundedMap.sublinearFamilyReal` is nonempty, witnessed by `LocallyBoundedMap.id ℝ`. -/
theorem sublinearFamilyReal_nonempty : sublinearFamilyReal.Nonempty :=
  ⟨LocallyBoundedMap.id ℝ, id_mem_sublinearFamilyReal⟩

/-- On Euclidean `ℝ`, the set of functions `{f : ℝ → ℝ | ∀ x, |f x| ≤ |x|}` is equibounded. -/
theorem isEquiboundedSet_sublinearReal :
    Bornology.IsEquiboundedSet {f : ℝ → ℝ | ∀ x : ℝ, |f x| ≤ |x|} := by
  intro s hs
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := r)).subset fun y hy ↦ ?_
  rcases Set.mem_iUnion₂.mp hy with ⟨f, hf, x, hxs, rfl⟩
  have hx : |x| ≤ r := by
    have hmem := Metric.mem_closedBall.mp (hr hxs)
    rwa [Real.dist_eq, sub_zero] at hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (hf x).trans hx

/-- `LocallyBoundedMap.sublinearFamilyReal` is bounded in `LocallyBoundedMap ℝ ℝ`. -/
theorem isBounded_sublinearFamilyReal : Bornology.IsBounded sublinearFamilyReal := by
  rw [← isEquiboundedSet_image_coe_iff]
  refine isEquiboundedSet_sublinearReal.mono ?_
  rintro _ ⟨f, hf, rfl⟩ x
  exact hf x

/-- Image boundedness of linear scaling `x ↦ (n : ℝ) * x` on Euclidean `ℝ`. -/
theorem isBounded_image_natMulReal (n : ℕ) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded ((fun x : ℝ ↦ (n : ℝ) * x) '' s) := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (n : ℝ) * max r 0)).subset ?_
  rintro _ ⟨x, hxs, rfl⟩
  have hx : |x| ≤ max r 0 := by
    have hmem := Metric.mem_closedBall.mp (hr hxs)
    rw [Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left r 0)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)

/-- Natural-number linear scaling `x ↦ (n : ℝ) * x` bundled as a `LocallyBoundedMap ℝ ℝ`. -/
def natMulReal (n : ℕ) : LocallyBoundedMap ℝ ℝ :=
  ofMapBounded (fun x : ℝ ↦ (n : ℝ) * x) fun _ hs ↦ isBounded_image_natMulReal n hs

/-- Definitional equation for `LocallyBoundedMap.natMulReal`. -/
theorem natMulReal_def (n : ℕ) : natMulReal n =
      ofMapBounded (fun x : ℝ ↦ (n : ℝ) * x) (fun _ hs ↦ isBounded_image_natMulReal n hs) := rfl

@[simp, grind =] theorem coe_natMulReal (n : ℕ) : ⇑(natMulReal n) = fun x : ℝ ↦ (n : ℝ) * x := rfl

@[simp, grind =] theorem natMulReal_apply (n : ℕ) (x : ℝ) : natMulReal n x = (n : ℝ) * x := rfl

/-- Although each `LocallyBoundedMap.natMulReal n` is locally bounded, the countable family
`Set.range LocallyBoundedMap.natMulReal` is unbounded in `LocallyBoundedMap ℝ ℝ`. -/
theorem not_isBounded_range_natMulReal : ¬ Bornology.IsBounded (Set.range natMulReal) := by
  intro hbdd
  have h1 : Bornology.IsBounded (⋃ f ∈ Set.range natMulReal, ⇑f '' ({(1 : ℝ)} : Set ℝ)) :=
    isBounded_iff.mp hbdd Bornology.isBounded_singleton
  obtain ⟨r, hr⟩ := h1.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_ge (max r 0 + 1)
  have hn_mem : (n : ℝ) ∈ ⋃ f ∈ Set.range natMulReal, ⇑f '' ({(1 : ℝ)} : Set ℝ) :=
    Set.mem_iUnion₂.mpr ⟨natMulReal n, Set.mem_range_self n, 1, Set.mem_singleton 1, by simp⟩
  have hn_le : (n : ℝ) ≤ r := by
    have hmem := Metric.mem_closedBall.mp (hr hn_mem)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hmem
  linarith [le_max_left r 0]

/-- The unbundled linear scaling family `Set.range fun (n : ℕ) (x : ℝ) ↦ (n : ℝ) * x` is not
equibounded on Euclidean `ℝ`. -/
theorem not_isEquiboundedSet_range_natMulReal :
    ¬ Bornology.IsEquiboundedSet (Set.range fun (n : ℕ) (x : ℝ) ↦ (n : ℝ) * x) := by
  have heq : ((⇑) '' Set.range natMulReal) = Set.range fun (n : ℕ) (x : ℝ) ↦ (n : ℝ) * x := by
    ext f; simp
  rw [← heq, isEquiboundedSet_image_coe_iff]
  exact not_isBounded_range_natMulReal

/-- Indexed linear scaling `fun (n : ℕ) (x : ℝ) ↦ (n : ℝ) * x` is not equibounded on `ℝ`. -/
theorem not_isEquibounded_natMulReal :
    ¬ Bornology.IsEquibounded (fun (n : ℕ) (x : ℝ) ↦ (n : ℝ) * x) := by
  intro h
  apply not_isEquiboundedSet_range_natMulReal
  intro s hs
  refine (h hs).subset fun _ hy ↦ ?_
  rcases Set.mem_iUnion₂.mp hy with ⟨_, ⟨n, rfl⟩, x, hxs, rfl⟩
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_image_of_mem _ hxs⟩

/-- Nontrivial positive witness for `Bornology.IsEquibounded` on `ℝ` (`n ↦ x ↦ x / (n + 1)`-free
sublinear witness `(b : Bool) ↦ if b then id else Neg.neg`). -/
theorem isEquibounded_boolSignReal :
    Bornology.IsEquibounded (fun (b : Bool) (x : ℝ) ↦ if b then x else -x) := by
  intro s hs
  refine (isEquiboundedSet_sublinearReal hs).subset fun _ hy ↦ ?_
  rcases Set.mem_iUnion.mp hy with ⟨b, x, hxs, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨fun t : ℝ ↦ if b then t else -t, fun t ↦ ?_, x, hxs, rfl⟩
  cases b <;> simp

end RealWitnesses

end LocallyBoundedMap
