module

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Defs.Basic

import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# Semitopologies, Continuity, Topens, Separation, and Regularity

This module develops the axiomatic theory of **semitopologies** (`PaperLib.Semitopology`):
collections of open subsets containing `∅` and `Set.univ` and closed under arbitrary unions,
without requiring closure under finite intersections. It covers generated and extremal
semitopologies, the inclusion partial order, continuity and local constancy, bundled continuous
maps, transitive sets, topens, maximal topens, intertwinedness, $T_0$/$T_1$/$T_2$ separation,
interior and communities, the regularity hierarchy and unconflictedness, discreteness of
quasiregular $T_2$ spaces, and finite witnesses under standard Lean axioms.

## Main definitions

- `PaperLib.Semitopology`, `PaperLib.Semitopology.IsOpen`,
  `PaperLib.Semitopology.ofTopologicalSpace`, `PaperLib.Semitopology.opens`,
  `PaperLib.Semitopology.nonemptyOpens`, `PaperLib.Semitopology.discrete`,
  `PaperLib.Semitopology.indiscrete`, `PaperLib.Semitopology.generateFrom`,
  `PaperLib.Semitopology.instPartialOrder`.
- `PaperLib.Semitopology.Continuous`, `PaperLib.Semitopology.ContinuousAt`,
  `PaperLib.Semitopology.ContinuousOn`, `PaperLib.Semitopology.IsLocallyConstantAt`,
  `PaperLib.Semitopology.IsLocallyConstant`, `PaperLib.Semitopology.ContinuousMap`.
- `PaperLib.Semitopology.IsTransitive`, `PaperLib.Semitopology.IsTopen`,
  `PaperLib.Semitopology.IsMaximalTopen`, `PaperLib.Semitopology.Intertwined`,
  `PaperLib.Semitopology.intertwinedSet`, `PaperLib.Semitopology.TopIndistinguishable`,
  `PaperLib.Semitopology.T0Space`, `PaperLib.Semitopology.T1Space`,
  `PaperLib.Semitopology.T2Space`.
- `PaperLib.Semitopology.interior`, `PaperLib.Semitopology.community`,
  `PaperLib.Semitopology.communitySet`, `PaperLib.Semitopology.IsQuasiregularPoint`,
  `PaperLib.Semitopology.IsWeaklyRegularPoint`, `PaperLib.Semitopology.IsRegularPoint`,
  `PaperLib.Semitopology.IsRegularSpace`, `PaperLib.Semitopology.IsWeaklyRegularSpace`,
  `PaperLib.Semitopology.IsQuasiregularSpace`, `PaperLib.Semitopology.IsUnconflictedPoint`,
  `PaperLib.Semitopology.IsConflictedPoint`.

## Main results

- `PaperLib.Semitopology.ext`, `PaperLib.Semitopology.isOpen_iUnion`,
  `PaperLib.Semitopology.isOpen_union`, `PaperLib.Semitopology.generateFrom_le_iff`.
- `PaperLib.Semitopology.continuous_iff_forall_continuousAt`,
  `PaperLib.Semitopology.isLocallyConstant_iff_continuous_discrete`.
- `PaperLib.Semitopology.IsTopen.existsUnique_isMaximalTopen`,
  `PaperLib.Semitopology.t2Space_iff_forall_intertwinedSet_eq_singleton`.
- `PaperLib.Semitopology.isRegularPoint_tfae`,
  `PaperLib.Semitopology.eq_discrete_of_isQuasiregularSpace_t2Space`.

## References

- M. J. Gabbay, *Semitopology: distributed collaborative action via topology, algebra, and logic*,
  preprint, 2024.
- M. J. Gabbay, *Semiframes: the algebra of semitopologies and actionable coalitions*,
  Math. Structures Comput. Sci. (2026), DOI `10.1017/s096012952510042x`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966, MR0205210.
-/

public section

namespace PaperLib

/-- A **semitopology** on `α` is a collection of open subsets containing `∅` and `Set.univ` and
closed under arbitrary unions (`⋃₀`), without requiring finite-intersection closure. -/
class Semitopology (α : Type*) where
  /-- The collection of open subsets of `α`. -/
  carrier : Set (Set α)
  /-- The empty set is open. -/
  empty_mem' : ∅ ∈ carrier
  /-- The whole space `Set.univ` is open. -/
  univ_mem' : Set.univ ∈ carrier
  /-- The union of an arbitrary family of open sets is open. -/
  sUnion_mem' : ∀ S : Set (Set α), (∀ s ∈ S, s ∈ carrier) → ⋃₀ S ∈ carrier

namespace Semitopology

/-- A subset `O` of `α` is **open** if it belongs to `s.carrier`. -/
@[expose] def IsOpen {α : Type*} [s : Semitopology α] (O : Set α) : Prop := O ∈ s.carrier

/-- The empty set is open. -/
@[simp] theorem isOpen_empty {α : Type*} [s : Semitopology α] : IsOpen (∅ : Set α) := s.empty_mem'

/-- The whole space `Set.univ` is open. -/
@[simp] theorem isOpen_univ {α : Type*} [s : Semitopology α] : IsOpen (Set.univ : Set α) :=
  s.univ_mem'

/-- The union of an arbitrary family of open sets is open. -/
theorem isOpen_sUnion {α : Type*} [s : Semitopology α] (S : Set (Set α))
    (hS : ∀ O ∈ S, IsOpen O) : IsOpen (⋃₀ S) := s.sUnion_mem' S hS

/-! ### Axioms, union calculus, extremal structures, and refinement order -/

/-- Two semitopologies on `α` are equal iff they declare the same sets open. -/
@[ext]
theorem ext {α : Type*} {s₁ s₂ : Semitopology α}
    (h : ∀ O : Set α, @IsOpen α s₁ O ↔ @IsOpen α s₂ O) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; ext O; exact h O

/-- The semitopology underlying a `TopologicalSpace` (explicit `def`, not a global instance). -/
@[expose, instance_reducible]
def ofTopologicalSpace (α : Type*) [TopologicalSpace α] : Semitopology α where
  carrier := {s : Set α | _root_.IsOpen s}
  empty_mem' := by exact Set.sUnion_empty ▸ _root_.isOpen_sUnion fun _ h ↦ False.elim h
  univ_mem' := _root_.isOpen_univ
  sUnion_mem' _ hS := _root_.isOpen_sUnion hS

/-- Characterization of open sets in `ofTopologicalSpace α`. -/
@[simp] theorem isOpen_ofTopologicalSpace_iff {α : Type*} [TopologicalSpace α] {s : Set α} :
    @IsOpen α (ofTopologicalSpace α) s ↔ _root_.IsOpen s := Iff.rfl

/-- The collection of all open subsets of `α`. -/
def opens (α : Type*) [Semitopology α] : Set (Set α) := {O | IsOpen O}

theorem opens_def (α : Type*) [Semitopology α] : opens α = {O | IsOpen O} := by rfl

@[simp, grind =] theorem mem_opens_iff {α : Type*} [Semitopology α] {O : Set α} :
    O ∈ opens α ↔ IsOpen O := Iff.rfl

/-- The collection of all nonempty open subsets of `α`. -/
def nonemptyOpens (α : Type*) [Semitopology α] : Set (Set α) := {O | IsOpen O ∧ O.Nonempty}

theorem nonemptyOpens_def (α : Type*) [Semitopology α] :
    nonemptyOpens α = {O | IsOpen O ∧ O.Nonempty} := by rfl

@[simp, grind =] theorem mem_nonemptyOpens_iff {α : Type*} [Semitopology α] {O : Set α} :
    O ∈ nonemptyOpens α ↔ IsOpen O ∧ O.Nonempty := Iff.rfl

/-- Any indexed union of open subsets in a semitopology is open. -/
theorem isOpen_iUnion {α : Type*} [Semitopology α] {ι : Sort*} {f : ι → Set α}
    (hf : ∀ i, IsOpen (f i)) : IsOpen (⋃ i, f i) := by
  rw [← Set.sUnion_range]; exact isOpen_sUnion (Set.range f) (Set.forall_mem_range.mpr hf)

/-- The binary union of two open subsets in a semitopology is open. -/
theorem isOpen_union {α : Type*} [Semitopology α] {s t : Set α}
    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∪ t) := by
  rw [← Set.sUnion_pair]; exact isOpen_sUnion {s, t} (by rintro u (rfl | rfl) <;> assumption)

/-- Any bounded indexed union of open subsets in a semitopology is open. -/
theorem isOpen_biUnion {α : Type*} [Semitopology α] {ι : Type*} {s : Set ι} {f : ι → Set α}
    (hf : ∀ i ∈ s, IsOpen (f i)) : IsOpen (⋃ i ∈ s, f i) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hf i hi

/-- A subset `s` is open iff every point of `s` lies in an open subset contained in `s`. -/
theorem isOpen_iff_forall_mem_exists_isOpen {α : Type*} [Semitopology α] {s : Set α} :
    IsOpen s ↔ ∀ p ∈ s, ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ s := by
  refine ⟨fun hs p hp ↦ ⟨s, hs, hp, Set.Subset.rfl⟩, fun h ↦ ?_⟩
  have hsEq : s = ⋃₀ {O | IsOpen O ∧ O ⊆ s} := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨_, hOs⟩, hxO⟩ ↦ hOs hxO⟩
    obtain ⟨O, hO, hxO, hOs⟩ := h x hx; exact Set.mem_sUnion.mpr ⟨O, ⟨hO, hOs⟩, hxO⟩
  rw [hsEq]; exact isOpen_sUnion {O | IsOpen O ∧ O ⊆ s} fun _ hO ↦ hO.1

/-- The **discrete** semitopology on `α`, in which every subset is open. -/
@[expose, instance_reducible] def discrete (α : Type*) : Semitopology α where
  carrier := Set.univ
  empty_mem' := Set.mem_univ _
  univ_mem' := Set.mem_univ _
  sUnion_mem' _ _ := Set.mem_univ _

@[simp] theorem isOpen_discrete {α : Type*} (s : Set α) : @IsOpen α (discrete α) s :=
  Set.mem_univ _

/-- Canonical semitopology instance on `PUnit`. -/
instance instPUnit : Semitopology PUnit := discrete PUnit

/-- The **indiscrete** semitopology on `α`, whose only open subsets are `∅` and `Set.univ`. -/
@[expose, instance_reducible] def indiscrete (α : Type*) : Semitopology α where
  carrier := {s : Set α | s = ∅ ∨ s = Set.univ}
  empty_mem' := Or.inl rfl
  univ_mem' := Or.inr rfl
  sUnion_mem' S hS := by
    classical
    by_cases huniv : ∃ s ∈ S, s = Set.univ
    · obtain ⟨_, hsS, rfl⟩ := huniv
      exact Or.inr
        (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_sUnion.mpr ⟨_, hsS, Set.mem_univ _⟩)
    · push Not at huniv
      refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨s, hsS, hxs⟩ ↦ ?_)
      rcases hS s hsS with rfl | rfl; exacts [hxs, huniv _ hsS rfl]

@[simp] theorem isOpen_indiscrete_iff {α : Type*} (s : Set α) :
    @IsOpen α (indiscrete α) s ↔ s = ∅ ∨ s = Set.univ := Iff.rfl

/-- The semitopology on `α` generated by `g : Set (Set α)`: `IsOpen s ↔ s = Set.univ ∨ ∃ S ⊆ g,
s = ⋃₀ S`. -/
@[expose, instance_reducible] def generateFrom {α : Type*} (g : Set (Set α)) :
    Semitopology α where
  carrier := {s : Set α | s = Set.univ ∨ ∃ S ⊆ g, s = ⋃₀ S}
  empty_mem' := by exact Or.inr ⟨∅, Set.empty_subset g, Set.sUnion_empty.symm⟩
  univ_mem' := Or.inl rfl
  sUnion_mem' T hT := by
    classical
    by_cases huniv : ∃ t ∈ T, t = Set.univ
    · obtain ⟨_, htT, rfl⟩ := huniv
      exact Or.inl
        (Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_sUnion.mpr ⟨_, htT, Set.mem_univ _⟩)
    · push Not at huniv
      refine Or.inr ⟨{u ∈ g | ∃ t ∈ T, u ⊆ t}, fun _ hu ↦ hu.1, ?_⟩
      ext x; constructor
      · rintro ⟨t, htT, hxt⟩
        rcases hT t htT with rfl | ⟨S, hSg, rfl⟩
        · exact False.elim (huniv _ htT rfl)
        · obtain ⟨u, huS, hxu⟩ := Set.mem_sUnion.mp hxt
          exact Set.mem_sUnion.mpr ⟨u, ⟨hSg huS, _, htT, Set.subset_sUnion_of_mem huS⟩, hxu⟩
      · rintro ⟨u, ⟨_, t, htT, hut⟩, hxu⟩; exact Set.mem_sUnion.mpr ⟨t, htT, hut hxu⟩

/-- Characterization of open sets in `generateFrom g`. -/
theorem isOpen_generateFrom_iff {α : Type*} (g : Set (Set α)) (s : Set α) :
    @IsOpen α (generateFrom g) s ↔ s = Set.univ ∨ ∃ S ⊆ g, s = ⋃₀ S := Iff.rfl

/-- Every generator in `g` is open in `generateFrom g`. -/
@[simp high] theorem isOpen_generateFrom_of_mem {α : Type*} {g : Set (Set α)} {s : Set α}
    (hs : s ∈ g) : @IsOpen α (generateFrom g) s := by
  refine Or.inr ⟨{s}, Set.singleton_subset_iff.mpr hs, ?_⟩; ext x; simp

/-- Inclusion partial order on semitopologies on `α`: `s₁ ≤ s₂` iff every `s₁`-open set is
`s₂`-open. -/
instance instPartialOrder (α : Type*) : PartialOrder (Semitopology α) where
  le s₁ s₂ := ∀ O, @IsOpen α s₁ O → @IsOpen α s₂ O
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ O hO := h₂₃ O (h₁₂ O hO)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun O ↦ ⟨h₁₂ O, h₂₁ O⟩

/-- Inclusion refinement holds iff every open set of the coarser semitopology is open in the
finer semitopology. -/
theorem le_iff {α : Type*} {s₁ s₂ : Semitopology α} :
    s₁ ≤ s₂ ↔ ∀ O, @IsOpen α s₁ O → @IsOpen α s₂ O := Iff.rfl

/-- The indiscrete semitopology is the least semitopology on `α`. -/
theorem indiscrete_le {α : Type*} (s : Semitopology α) : indiscrete α ≤ s := by
  rintro O (rfl | rfl); exacts [@isOpen_empty α s, @isOpen_univ α s]

/-- The discrete semitopology is the greatest semitopology on `α`. -/
theorem le_discrete {α : Type*} (s : Semitopology α) : s ≤ discrete α :=
  fun _ _ ↦ Set.mem_univ _

/-- Universal property of `generateFrom g`. -/
theorem generateFrom_le_iff {α : Type*} {g : Set (Set α)} {s : Semitopology α} :
    generateFrom g ≤ s ↔ ∀ O ∈ g, @IsOpen α s O := by
  refine ⟨fun h O hO ↦ h O (isOpen_generateFrom_of_mem hO), ?_⟩
  rintro h O (rfl | ⟨S, hSg, rfl⟩)
  exacts [@isOpen_univ α s, @isOpen_sUnion α s S fun u hu ↦ h u (hSg hu)]

/-! ### Continuity, local constancy, and bundled continuous maps -/

/-- A map `f : α → β` is **continuous** if preimages of open sets are open. -/
def Continuous {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) : Prop :=
  ∀ s, IsOpen s → IsOpen (f ⁻¹' s)

theorem continuous_def {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) :
    Continuous f = ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := by rfl

theorem continuous_iff {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) :
    Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := Iff.rfl

/-- Preimage of an open set under a continuous map is open. -/
theorem Continuous.isOpen_preimage {α β : Type*} [Semitopology α] [Semitopology β]
    {f : α → β} (hf : Continuous f) {s : Set β} (hs : IsOpen s) : IsOpen (f ⁻¹' s) := hf s hs

/-- A map `f : α → β` is **continuous at `p`** if every open neighborhood of `f p` contains the
image of an open neighborhood of `p`. -/
def ContinuousAt {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) (p : α) : Prop :=
  ∀ s, IsOpen s → f p ∈ s → ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ f ⁻¹' s

theorem continuousAt_def {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) (p : α) :
    ContinuousAt f p = ∀ s, IsOpen s → f p ∈ s → ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ f ⁻¹' s := by rfl

/-- A map `f : α → β` is **continuous on `s`** if it is continuous at every point of `s`.
Note that this requires ambient pointwise continuity (`ContinuousAt f p`) at each `p ∈ s`,
rather than subspace-relative continuity within `s` as in Mathlib's `_root_.ContinuousOn`. -/
def ContinuousOn {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β) (s : Set α) : Prop :=
  ∀ p ∈ s, ContinuousAt f p

theorem continuousOn_def {α β : Type*} [Semitopology α] [Semitopology β] (f : α → β)
    (s : Set α) : ContinuousOn f s = ∀ p ∈ s, ContinuousAt f p := by rfl

/-- Global continuity is equivalent to pointwise continuity everywhere. -/
theorem continuous_iff_forall_continuousAt {α β : Type*} [Semitopology α] [Semitopology β]
    {f : α → β} : Continuous f ↔ ∀ p, ContinuousAt f p :=
  ⟨fun hf _ s hs hfp ↦ ⟨f ⁻¹' s, hf s hs, hfp, Set.Subset.rfl⟩,
    fun hf s hs ↦ isOpen_iff_forall_mem_exists_isOpen.mpr fun p hp ↦ hf p s hs hp⟩

/-- The identity map on any semitopological space is continuous. -/
theorem continuous_id {α : Type*} [Semitopology α] : Continuous (id : α → α) := fun _ hs ↦ hs

/-- The composition of continuous maps is continuous. -/
theorem Continuous.comp {α β γ : Type*} [Semitopology α] [Semitopology β] [Semitopology γ]
    {g : β → γ} {f : α → β} (hg : Continuous g) (hf : Continuous f) :
    Continuous (g ∘ f) := fun s hs ↦ hf _ (hg s hs)

/-- Pointwise continuity is preserved under composition. -/
theorem ContinuousAt.comp {α β γ : Type*} [Semitopology α] [Semitopology β] [Semitopology γ]
    {g : β → γ} {f : α → β} {p : α}
    (hg : ContinuousAt g (f p)) (hf : ContinuousAt f p) : ContinuousAt (g ∘ f) p := by
  intro s hs hfp
  obtain ⟨V, hV, hfV, hVs⟩ := hg s hs hfp
  obtain ⟨O, hO, hpO, hOV⟩ := hf V hV hfV
  exact ⟨O, hO, hpO, hOV.trans (Set.preimage_mono hVs)⟩

/-- Every constant map between semitopological spaces is continuous. -/
theorem continuous_const {α β : Type*} [Semitopology α] [Semitopology β] (b : β) :
    Continuous (fun _ : α ↦ b) := fun s _ ↦
  (Classical.em (b ∈ s)).elim (fun hb ↦ Set.preimage_const_of_mem hb ▸ isOpen_univ)
    (fun hb ↦ Set.preimage_const_of_notMem hb ▸ isOpen_empty)

/-- Topological continuity coincides with semitopological continuity for `ofTopologicalSpace`. -/
theorem continuous_ofTopologicalSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    @Continuous X Y (ofTopologicalSpace X) (ofTopologicalSpace Y) f ↔ _root_.Continuous f :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.isOpen_preimage⟩

/-- A map `f : α → β` is **locally constant at `p`** if `f` is constant on an open neighborhood
of `p`. -/
def IsLocallyConstantAt {α β : Type*} [Semitopology α] (f : α → β) (p : α) : Prop :=
  ∃ O, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O, f q = f p

theorem isLocallyConstantAt_def {α β : Type*} [Semitopology α] (f : α → β) (p : α) :
    IsLocallyConstantAt f p = ∃ O, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O, f q = f p := by rfl

/-- A map `f : α → β` is **locally constant** if it is locally constant at every point. -/
def IsLocallyConstant {α β : Type*} [Semitopology α] (f : α → β) : Prop :=
  ∀ p, IsLocallyConstantAt f p

theorem isLocallyConstant_def {α β : Type*} [Semitopology α] (f : α → β) :
    IsLocallyConstant f = ∀ p, IsLocallyConstantAt f p := by rfl

/-- Local constancy at `p` is equivalent to continuity at `p` into `discrete β`. -/
theorem isLocallyConstantAt_iff_continuousAt_discrete {α β : Type*} [Semitopology α]
    {f : α → β} {p : α} : IsLocallyConstantAt f p ↔ @ContinuousAt α β _ (discrete β) f p := by
  constructor
  · rintro ⟨O, hO, hpO, hconst⟩ s _ hfps
    exact ⟨O, hO, hpO, fun q hq ↦ by rw [Set.mem_preimage, hconst q hq]; exact hfps⟩
  · intro hf
    obtain ⟨O, hO, hpO, hsub⟩ := hf {f p} (isOpen_discrete _) rfl
    exact ⟨O, hO, hpO, fun q hq ↦ hsub hq⟩

/-- Local constancy is equivalent to continuity into `discrete β`. -/
theorem isLocallyConstant_iff_continuous_discrete {α β : Type*} [Semitopology α] {f : α → β} :
    IsLocallyConstant f ↔ @Continuous α β _ (discrete β) f := by
  rw [@continuous_iff_forall_continuousAt α β _ (discrete β)]
  exact forall_congr' fun _ ↦ isLocallyConstantAt_iff_continuousAt_discrete

/-- A bundled continuous map between semitopological spaces. -/
@[ext] structure ContinuousMap (α β : Type*) [Semitopology α] [Semitopology β] where
  /-- The underlying function of a continuous map. -/
  toFun : α → β
  /-- Continuity of the underlying function. -/
  continuous_toFun : Continuous toFun

/-- Coercion of a bundled continuous map to its underlying function. -/
instance ContinuousMap.instFunLike {α β : Type*} [Semitopology α] [Semitopology β] :
    FunLike (ContinuousMap α β) α β where
  coe := ContinuousMap.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem ContinuousMap.toFun_eq_coe {α β : Type*} [Semitopology α]
    [Semitopology β] (f : ContinuousMap α β) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem ContinuousMap.coe_mk {α β : Type*} [Semitopology α] [Semitopology β]
    (f : α → β) (hf : Continuous f) : ⇑(⟨f, hf⟩ : ContinuousMap α β) = f := rfl

/-- The underlying function of a bundled `ContinuousMap` is continuous. -/
theorem ContinuousMap.continuous {α β : Type*} [Semitopology α] [Semitopology β]
    (f : ContinuousMap α β) : Continuous ⇑f := f.continuous_toFun

/-- The identity bundled continuous map on `α`. -/
@[expose] def ContinuousMap.id (α : Type*) [Semitopology α] : ContinuousMap α α :=
  ⟨_root_.id, continuous_id⟩

@[simp, grind =] theorem ContinuousMap.coe_id {α : Type*} [Semitopology α] :
    ⇑(ContinuousMap.id α) = _root_.id := rfl

/-- Pointwise evaluation of `ContinuousMap.id`. -/
theorem ContinuousMap.id_apply {α : Type*} [Semitopology α] (a : α) :
    ContinuousMap.id α a = a := rfl

/-- Composition of bundled continuous maps. -/
@[expose] def ContinuousMap.comp {α β γ : Type*} [Semitopology α] [Semitopology β] [Semitopology γ]
    (g : ContinuousMap β γ) (f : ContinuousMap α β) : ContinuousMap α γ :=
  ⟨g ∘ f, g.continuous.comp f.continuous⟩

@[simp, grind =] theorem ContinuousMap.coe_comp {α β γ : Type*} [Semitopology α] [Semitopology β]
    [Semitopology γ] (g : ContinuousMap β γ) (f : ContinuousMap α β) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

/-- Pointwise evaluation of `ContinuousMap.comp`. -/
theorem ContinuousMap.comp_apply {α β γ : Type*} [Semitopology α] [Semitopology β] [Semitopology γ]
    (g : ContinuousMap β γ) (f : ContinuousMap α β) (a : α) : g.comp f a = g (f a) := rfl

@[simp, grind =] theorem ContinuousMap.id_comp {α β : Type*} [Semitopology α] [Semitopology β]
    (f : ContinuousMap α β) : (ContinuousMap.id β).comp f = f := rfl

@[simp, grind =] theorem ContinuousMap.comp_id {α β : Type*} [Semitopology α] [Semitopology β]
    (f : ContinuousMap α β) : f.comp (ContinuousMap.id α) = f := rfl

/-- Associativity of `ContinuousMap.comp`. -/
theorem ContinuousMap.comp_assoc {α β γ δ : Type*} [Semitopology α] [Semitopology β]
    [Semitopology γ] [Semitopology δ] (h : ContinuousMap γ δ) (g : ContinuousMap β γ)
    (f : ContinuousMap α β) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-! ### Transitive sets, topens, intertwinedness, and separation -/

/-- A subset `t` is **transitive** if any two open sets meeting `t` intersect each other
(written `(O₁ ∩ t).Nonempty → (t ∩ O₂).Nonempty → (O₁ ∩ O₂).Nonempty` to mirror transitivity of
the non-disjointness relation through `t`). -/
def IsTransitive {α : Type*} [Semitopology α] (t : Set α) : Prop :=
  ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ → (O₁ ∩ t).Nonempty → (t ∩ O₂).Nonempty → (O₁ ∩ O₂).Nonempty

theorem isTransitive_def {α : Type*} [Semitopology α] (t : Set α) :
    IsTransitive t = ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ →
      (O₁ ∩ t).Nonempty → (t ∩ O₂).Nonempty → (O₁ ∩ O₂).Nonempty := by rfl

/-- A **topen** is a nonempty open transitive subset. -/
def IsTopen {α : Type*} [Semitopology α] (t : Set α) : Prop :=
  t.Nonempty ∧ IsOpen t ∧ IsTransitive t

theorem isTopen_def {α : Type*} [Semitopology α] (t : Set α) :
    IsTopen t = (t.Nonempty ∧ IsOpen t ∧ IsTransitive t) := by rfl

/-- A **maximal topen** is a topen not properly contained in any larger topen. -/
def IsMaximalTopen {α : Type*} [Semitopology α] (t : Set α) : Prop :=
  IsTopen t ∧ ∀ t', IsTopen t' → t ⊆ t' → t' = t

theorem isMaximalTopen_def {α : Type*} [Semitopology α] (t : Set α) :
    IsMaximalTopen t = (IsTopen t ∧ ∀ t', IsTopen t' → t ⊆ t' → t' = t) := by rfl

/-- Two points `p` and `q` are **intertwined** if every open neighborhood of `p` meets every
open neighborhood of `q`. -/
def Intertwined {α : Type*} [Semitopology α] (p q : α) : Prop :=
  ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ → p ∈ O₁ → q ∈ O₂ → (O₁ ∩ O₂).Nonempty

theorem intertwined_def {α : Type*} [Semitopology α] (p q : α) :
    Intertwined p q =
      ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ → p ∈ O₁ → q ∈ O₂ → (O₁ ∩ O₂).Nonempty := by rfl

/-- The **intertwined set** of `p` is `{q | Intertwined p q}`. -/
def intertwinedSet {α : Type*} [Semitopology α] (p : α) : Set α := {q | Intertwined p q}

theorem intertwinedSet_def {α : Type*} [Semitopology α] (p : α) :
    intertwinedSet p = {q | Intertwined p q} := by rfl

@[simp, grind =] theorem mem_intertwinedSet_iff {α : Type*} [Semitopology α] {p q : α} :
    q ∈ intertwinedSet p ↔ Intertwined p q := Iff.rfl

@[simp] theorem intertwined_refl {α : Type*} [Semitopology α] (p : α) :
    Intertwined p p := fun _ _ _ _ hp₁ hp₂ ↦ ⟨p, hp₁, hp₂⟩

/-- Intertwinedness is symmetric. -/
theorem intertwined_symm {α : Type*} [Semitopology α] {p q : α} (h : Intertwined p q) :
    Intertwined q p :=
  fun O₁ O₂ hO₁ hO₂ hq hp ↦ (h O₂ O₁ hO₂ hO₁ hp hq).imp fun _ hx ↦ ⟨hx.2, hx.1⟩

/-- Symmetry equivalence for `Semitopology.Intertwined`. -/
theorem intertwined_comm {α : Type*} [Semitopology α] {p q : α} :
    Intertwined p q ↔ Intertwined q p :=
  ⟨intertwined_symm, intertwined_symm⟩

/-- A set is transitive iff all pairs of its elements are intertwined. -/
theorem isTransitive_iff_forall_intertwined {α : Type*} [Semitopology α] {t : Set α} :
    IsTransitive t ↔ ∀ p ∈ t, ∀ q ∈ t, Intertwined p q :=
  ⟨fun ht p hp q hq O₁ O₂ hO₁ hO₂ hpO₁ hqO₂ ↦ ht O₁ O₂ hO₁ hO₂ ⟨p, hpO₁, hp⟩ ⟨q, hq, hqO₂⟩,
    fun h O₁ O₂ hO₁ hO₂ ⟨p, hpO₁, hpt⟩ ⟨q, hqt, hqO₂⟩ ↦
      h p hpt q hqt O₁ O₂ hO₁ hO₂ hpO₁ hqO₂⟩

/-- Two points are intertwined iff their unordered pair is transitive. -/
theorem intertwined_iff_isTransitive_pair {α : Type*} [Semitopology α] {p q : α} :
    Intertwined p q ↔ IsTransitive ({p, q} : Set α) := by
  rw [isTransitive_iff_forall_intertwined]
  refine ⟨fun hpq x hx y hy ↦ ?_, fun h ↦ h p (Or.inl rfl) q (Or.inr rfl)⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [intertwined_refl _, hpq, intertwined_symm hpq, intertwined_refl _]

/-- Characterization of topens via nonemptiness, openness, and pairwise intertwinedness. -/
theorem isTopen_iff_nonempty_isOpen_forall_intertwined {α : Type*} [Semitopology α] {t : Set α} :
    IsTopen t ↔ t.Nonempty ∧ IsOpen t ∧ ∀ p ∈ t, ∀ q ∈ t, Intertwined p q :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ isTransitive_iff_forall_intertwined

/-- Every subset of a transitive set is transitive. -/
theorem IsTransitive.mono {α : Type*} [Semitopology α] {s t : Set α} (ht : IsTransitive t)
    (hst : s ⊆ t) : IsTransitive s :=
  fun O₁ O₂ hO₁ hO₂ ⟨x, hx₁, hxs⟩ ⟨y, hys, hy₂⟩ ↦
    ht O₁ O₂ hO₁ hO₂ ⟨x, hx₁, hst hxs⟩ ⟨y, hst hys, hy₂⟩

/-- The empty set is vacuously transitive. -/
theorem isTransitive_empty {α : Type*} [Semitopology α] : IsTransitive (∅ : Set α) :=
  fun _ _ _ _ ⟨_, _, hx⟩ _ ↦ hx.elim

/-- Every singleton set is transitive. -/
theorem isTransitive_singleton {α : Type*} [Semitopology α] (p : α) :
    IsTransitive ({p} : Set α) :=
  isTransitive_iff_forall_intertwined.mpr fun _ hx _ hy ↦
    (Set.mem_singleton_iff.mp hx).symm ▸ (Set.mem_singleton_iff.mp hy).symm ▸ intertwined_refl p

/-- The union of two intersecting transitive sets is transitive when the left set is open. -/
theorem IsTransitive.union_of_isOpen_left {α : Type*} [Semitopology α] {s t : Set α}
    (hs : IsTransitive s) (ht : IsTransitive t) (ho : IsOpen s) (hst : (s ∩ t).Nonempty) :
    IsTransitive (s ∪ t) := by
  obtain ⟨z, hzs, hzt⟩ := hst
  rintro O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, (hxs | hxt)⟩ ⟨y, (hys | hyt), hyO₂⟩
  · exact hs O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, hxs⟩ ⟨y, hys, hyO₂⟩
  · exact hs O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, hxs⟩ (ht s O₂ ho hO₂ ⟨z, hzs, hzt⟩ ⟨y, hyt, hyO₂⟩)
  · exact hs O₁ O₂ hO₁ hO₂ (ht O₁ s hO₁ ho ⟨x, hxO₁, hxt⟩ ⟨z, hzt, hzs⟩) ⟨y, hys, hyO₂⟩
  · exact ht O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, hxt⟩ ⟨y, hyt, hyO₂⟩

/-- The union of two intersecting transitive sets is transitive when the right set is open. -/
theorem IsTransitive.union_of_isOpen_right {α : Type*} [Semitopology α] {s t : Set α}
    (hs : IsTransitive s) (ht : IsTransitive t) (ho : IsOpen t) (hst : (s ∩ t).Nonempty) :
    IsTransitive (s ∪ t) :=
  Set.union_comm s t ▸ ht.union_of_isOpen_left hs ho (Set.inter_comm s t ▸ hst)

/-- The union of two intersecting topens is a topen. -/
theorem IsTopen.union_of_inter_nonempty {α : Type*} [Semitopology α] {s t : Set α}
    (hs : IsTopen s) (ht : IsTopen t) (hst : (s ∩ t).Nonempty) : IsTopen (s ∪ t) :=
  ⟨hs.1.mono Set.subset_union_left, isOpen_union hs.2.1 ht.2.1,
    hs.2.2.union_of_isOpen_left ht.2.2 hs.2.1 hst⟩

/-- The union of a nonempty pairwise-intersecting family of topens is a topen. -/
theorem isTopen_sUnion_of_pairwise_inter {α : Type*} [Semitopology α] {T : Set (Set α)}
    (hTne : T.Nonempty) (hT : ∀ t ∈ T, IsTopen t)
    (hinter : ∀ t₁ ∈ T, ∀ t₂ ∈ T, (t₁ ∩ t₂).Nonempty) : IsTopen (⋃₀ T) := by
  refine ⟨?_, isOpen_sUnion T fun t ht ↦ (hT t ht).2.1, ?_⟩
  · obtain ⟨t, htT⟩ := hTne
    exact (hT t htT).1.mono (Set.subset_sUnion_of_mem htT)
  · rintro O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, t₁, ht₁T, hxt₁⟩ ⟨y, ⟨t₂, ht₂T, hyt₂⟩, hyO₂⟩
    have hunion : IsTopen (t₁ ∪ t₂) :=
      (hT t₁ ht₁T).union_of_inter_nonempty (hT t₂ ht₂T) (hinter t₁ ht₁T t₂ ht₂T)
    exact hunion.2.2 O₁ O₂ hO₁ hO₂ ⟨x, hxO₁, Or.inl hxt₁⟩ ⟨y, Or.inr hyt₂, hyO₂⟩

/-- The union of any nonempty inclusion-chain of topens is a topen. -/
theorem isTopen_sUnion_of_chain {α : Type*} [Semitopology α] {C : Set (Set α)} (hCne : C.Nonempty)
    (hC : ∀ t ∈ C, IsTopen t) (hchain : IsChain (· ⊆ ·) C) : IsTopen (⋃₀ C) := by
  refine isTopen_sUnion_of_pairwise_inter hCne hC fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rcases hchain.total ht₁ ht₂ with h₁₂ | h₂₁
  · exact (hC t₁ ht₁).1.mono (Set.subset_inter Set.Subset.rfl h₁₂)
  · exact (hC t₂ ht₂).1.mono (Set.subset_inter h₂₁ Set.Subset.rfl)

/-- Every topen is contained in a unique maximal topen. -/
theorem IsTopen.existsUnique_isMaximalTopen {α : Type*} [Semitopology α] {t : Set α}
    (ht : IsTopen t) : ∃! m, IsMaximalTopen m ∧ t ⊆ m := by
  obtain ⟨m, htm, hm⟩ := zorn_subset_nonempty {s : Set α | IsTopen s}
    (fun C hCs hchain hCne ↦ ⟨⋃₀ C, isTopen_sUnion_of_chain hCne hCs hchain,
      fun _ hsC ↦ Set.subset_sUnion_of_mem hsC⟩) t ht
  refine ⟨m, ⟨⟨hm.prop, fun t' ht' hmt' ↦ (hm.eq_of_subset ht' hmt').symm⟩, htm⟩, ?_⟩
  rintro m' ⟨hm', htm'⟩
  have hinter : (m ∩ m').Nonempty := ht.1.mono (Set.subset_inter htm htm')
  have hunion : IsTopen (m ∪ m') := hm.prop.union_of_inter_nonempty hm'.1 hinter
  have hm_eq : m ∪ m' = m := (hm.eq_of_subset hunion Set.subset_union_left).symm
  have hm'_eq : m ∪ m' = m' := hm'.2 (m ∪ m') hunion Set.subset_union_right
  exact hm'_eq.symm.trans hm_eq

/-- Two points `p` and `q` are **topologically indistinguishable** if they lie in the same open
sets. -/
def TopIndistinguishable {α : Type*} [Semitopology α] (p q : α) : Prop :=
  ∀ O, IsOpen O → (p ∈ O ↔ q ∈ O)

theorem topIndistinguishable_def {α : Type*} [Semitopology α] (p q : α) :
    TopIndistinguishable p q = ∀ O, IsOpen O → (p ∈ O ↔ q ∈ O) := by rfl

@[simp] theorem topIndistinguishable_refl {α : Type*} [Semitopology α] (p : α) :
    TopIndistinguishable p p := fun _ _ ↦ Iff.rfl

/-- Topological indistinguishability is symmetric. -/
theorem topIndistinguishable_symm {α : Type*} [Semitopology α] {p q : α}
    (h : TopIndistinguishable p q) : TopIndistinguishable q p := fun O hO ↦ (h O hO).symm

/-- Topological indistinguishability is transitive. -/
theorem topIndistinguishable_trans {α : Type*} [Semitopology α] {p q r : α}
    (hpq : TopIndistinguishable p q) (hqr : TopIndistinguishable q r) :
    TopIndistinguishable p r := fun O hO ↦ (hpq O hO).trans (hqr O hO)

/-- A semitopological space is **$T_0$** (Kolmogorov) if indistinguishable points are equal. -/
class T0Space (α : Type*) [Semitopology α] : Prop where
  /-- Indistinguishable points coincide. -/
  t0 : ∀ p q : α, TopIndistinguishable p q → p = q

/-- A semitopological space is **$T_1$** (Fréchet) if distinct points can be separated one-sidedly
by an open set. -/
class T1Space (α : Type*) [Semitopology α] : Prop where
  /-- For `p ≠ q`, some open set contains `p` and omits `q`. -/
  t1 : ∀ p q : α, p ≠ q → ∃ O, IsOpen O ∧ p ∈ O ∧ q ∉ O

/-- A semitopological space is **$T_2$** (Hausdorff) if distinct points admit disjoint open
neighborhoods. -/
class T2Space (α : Type*) [Semitopology α] : Prop where
  /-- Distinct points have disjoint open neighborhoods. -/
  t2 : ∀ p q : α, p ≠ q → ∃ O₁ O₂, IsOpen O₁ ∧ IsOpen O₂ ∧ p ∈ O₁ ∧ q ∈ O₂ ∧ Disjoint O₁ O₂

/-- A semitopological space is $T_2$ iff every intertwined set is a singleton. -/
theorem t2Space_iff_forall_intertwinedSet_eq_singleton {α : Type*} [Semitopology α] :
    T2Space α ↔ ∀ p : α, intertwinedSet p = {p} := by
  constructor
  · intro _ p
    ext q
    simp only [mem_intertwinedSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hpq ↦ ?_, fun hqp ↦ hqp ▸ intertwined_refl p⟩
    by_contra hne
    obtain ⟨O₁, O₂, hO₁, hO₂, hpO₁, hqO₂, hdisj⟩ := T2Space.t2 q p hne
    obtain ⟨x, hxO₂, hxO₁⟩ := hpq O₂ O₁ hO₂ hO₁ hqO₂ hpO₁
    exact hdisj.notMem_of_mem_right hxO₂ hxO₁
  · intro h
    refine ⟨fun p q hne ↦ ?_⟩
    have hnot : ¬ Intertwined p q := fun hpq ↦ by
      have hqp : q ∈ intertwinedSet p := hpq
      rw [h p, Set.mem_singleton_iff] at hqp
      exact hne hqp.symm
    dsimp only [Intertwined] at hnot
    push Not at hnot
    obtain ⟨O₁, O₂, hO₁, hO₂, hpO₁, hqO₂, hinter⟩ := hnot
    exact ⟨O₁, O₂, hO₁, hO₂, hpO₁, hqO₂, Set.disjoint_iff_inter_eq_empty.mpr hinter⟩

/-- Every $T_2$ semitopological space is $T_1$. -/
@[expose] instance (priority := 100) T2Space.t1Space {α : Type*} [Semitopology α] [T2Space α] :
    T1Space α where
  t1 p q hne := by
    obtain ⟨O₁, _, hO₁, _, hpO₁, hqO₂, hdisj⟩ := T2Space.t2 p q hne
    exact ⟨O₁, hO₁, hpO₁, fun hqO₁ ↦ hdisj.notMem_of_mem_left hqO₁ hqO₂⟩

/-- Every $T_1$ semitopological space is $T_0$. -/
@[expose] instance (priority := 100) T1Space.t0Space {α : Type*} [Semitopology α] [T1Space α] :
    T0Space α where
  t0 p q hind := by
    by_contra hne
    obtain ⟨O, hO, hpO, hqO⟩ := T1Space.t1 p q hne
    exact hqO ((hind O hO).mp hpO)

/-- Every subsingleton semitopological space is vacuously Hausdorff ($T_2$). -/
@[expose] instance (priority := 100) instT2SpaceOfSubsingleton {α : Type*} [Semitopology α]
    [Subsingleton α] : T2Space α where
  t2 p q hne := False.elim (hne (Subsingleton.elim p q))

/-- The discrete semitopology on any type is Hausdorff ($T_2$). -/
theorem t2Space_discrete (X : Type*) : @T2Space X (discrete X) :=
  @T2Space.mk X (discrete X) fun p q hne ↦
    ⟨{p}, {q}, isOpen_discrete _, isOpen_discrete _, rfl, rfl, Set.disjoint_singleton.mpr hne⟩

/-! ### Interiors, communities, regularity hierarchy, and unconflictedness -/

/-- The **interior** of `s` is the union of all open subsets contained in `s`. -/
def interior {α : Type*} [Semitopology α] (s : Set α) : Set α := ⋃₀ {O | IsOpen O ∧ O ⊆ s}

theorem interior_def {α : Type*} [Semitopology α] (s : Set α) :
    interior s = ⋃₀ {O | IsOpen O ∧ O ⊆ s} := by rfl

/-- Membership characterization for `Semitopology.interior`. -/
theorem mem_interior_iff {α : Type*} [Semitopology α] {s : Set α} {p : α} :
    p ∈ interior s ↔ ∃ O, IsOpen O ∧ p ∈ O ∧ O ⊆ s := by
  simp only [interior, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨O, ⟨hO, hOs⟩, hpO⟩ ↦ ⟨O, hO, hpO, hOs⟩,
    fun ⟨O, hO, hpO, hOs⟩ ↦ ⟨O, ⟨hO, hOs⟩, hpO⟩⟩

/-- The interior of any set is open. -/
theorem isOpen_interior {α : Type*} [Semitopology α] {s : Set α} : IsOpen (interior s) :=
  isOpen_sUnion _ fun _ h ↦ h.1

/-- The interior of a set is contained in the set. -/
theorem interior_subset {α : Type*} [Semitopology α] {s : Set α} : interior s ⊆ s :=
  Set.sUnion_subset fun _ h ↦ h.2

/-- Universal property of interior: an open set lies in `interior t` iff it lies in `t`. -/
theorem subset_interior_iff {α : Type*} [Semitopology α] {s t : Set α} (hs : IsOpen s) :
    s ⊆ interior t ↔ s ⊆ t :=
  ⟨fun h ↦ h.trans interior_subset, fun h ↦ Set.subset_sUnion_of_mem ⟨hs, h⟩⟩

/-- A set equals its interior iff it is open. -/
theorem interior_eq_iff_isOpen {α : Type*} [Semitopology α] {s : Set α} :
    interior s = s ↔ IsOpen s :=
  ⟨fun h ↦ h ▸ isOpen_interior,
    fun hs ↦ interior_subset.antisymm ((subset_interior_iff hs).mpr Set.Subset.rfl)⟩

/-- Monotonicity of interior with respect to inclusion. -/
theorem interior_mono {α : Type*} [Semitopology α] {s t : Set α} (h : s ⊆ t) :
    interior s ⊆ interior t :=
  (subset_interior_iff isOpen_interior).mpr (interior_subset.trans h)

@[simp] theorem interior_idem {α : Type*} [Semitopology α] (s : Set α) :
    interior (interior s) = interior s :=
  interior_eq_iff_isOpen.mpr isOpen_interior

@[simp] theorem interior_empty {α : Type*} [Semitopology α] : interior (∅ : Set α) = ∅ :=
  interior_eq_iff_isOpen.mpr isOpen_empty

@[simp] theorem interior_univ {α : Type*} [Semitopology α] :
    interior (Set.univ : Set α) = Set.univ :=
  interior_eq_iff_isOpen.mpr isOpen_univ

/-- The **community** of a point `p` is `interior (intertwinedSet p)`. -/
def community {α : Type*} [Semitopology α] (p : α) : Set α := interior (intertwinedSet p)

theorem community_def {α : Type*} [Semitopology α] (p : α) :
    community p = interior (intertwinedSet p) := by rfl

/-- Every community is open. -/
theorem isOpen_community {α : Type*} [Semitopology α] (p : α) : IsOpen (community p) :=
  isOpen_interior

/-- Every community is contained in the corresponding intertwined set. -/
theorem community_subset_intertwinedSet {α : Type*} [Semitopology α] (p : α) :
    community p ⊆ intertwinedSet p :=
  interior_subset

/-- Any point in `community p` is intertwined with `p`. -/
theorem intertwined_of_mem_community {α : Type*} [Semitopology α] {p q : α}
    (hq : q ∈ community p) : Intertwined p q :=
  community_subset_intertwinedSet p hq

/-- Membership characterization for `Semitopology.community`. -/
theorem mem_community_iff {α : Type*} [Semitopology α] {p q : α} :
    q ∈ community p ↔ ∃ O, IsOpen O ∧ q ∈ O ∧ O ⊆ intertwinedSet p := mem_interior_iff

/-- The **community of a set `s`** is `⋃ p ∈ s, community p`. -/
def communitySet {α : Type*} [Semitopology α] (s : Set α) : Set α := ⋃ p ∈ s, community p

theorem communitySet_def {α : Type*} [Semitopology α] (s : Set α) :
    communitySet s = ⋃ p ∈ s, community p := by rfl

/-- Membership characterization for `Semitopology.communitySet`. -/
theorem mem_communitySet_iff {α : Type*} [Semitopology α] {s : Set α} {q : α} :
    q ∈ communitySet s ↔ ∃ p ∈ s, q ∈ community p := by
  simp only [communitySet, Set.mem_iUnion, exists_prop]

/-- The community of any set is open. -/
theorem isOpen_communitySet {α : Type*} [Semitopology α] (s : Set α) :
    IsOpen (communitySet s) :=
  isOpen_biUnion fun p _ ↦ isOpen_community p

/-- A point `p` is **quasiregular** if `community p` is nonempty. -/
def IsQuasiregularPoint {α : Type*} [Semitopology α] (p : α) : Prop := (community p).Nonempty

theorem isQuasiregularPoint_def {α : Type*} [Semitopology α] (p : α) :
    IsQuasiregularPoint p = (community p).Nonempty := by rfl

/-- A point `p` is **weakly regular** if `p ∈ community p`. -/
def IsWeaklyRegularPoint {α : Type*} [Semitopology α] (p : α) : Prop := p ∈ community p

theorem isWeaklyRegularPoint_def {α : Type*} [Semitopology α] (p : α) :
    IsWeaklyRegularPoint p = (p ∈ community p) := by rfl

/-- A point `p` is **regular** if `p ∈ community p` and `community p` is a topen. -/
def IsRegularPoint {α : Type*} [Semitopology α] (p : α) : Prop :=
  p ∈ community p ∧ IsTopen (community p)

theorem isRegularPoint_def {α : Type*} [Semitopology α] (p : α) :
    IsRegularPoint p = (p ∈ community p ∧ IsTopen (community p)) := by rfl

/-- A point `p` is **unconflicted** if `Intertwined q p` and `Intertwined p r` imply
`Intertwined q r`. -/
def IsUnconflictedPoint {α : Type*} [Semitopology α] (p : α) : Prop :=
  ∀ q r : α, Intertwined q p → Intertwined p r → Intertwined q r

theorem isUnconflictedPoint_def {α : Type*} [Semitopology α] (p : α) :
    IsUnconflictedPoint p =
      ∀ q r : α, Intertwined q p → Intertwined p r → Intertwined q r := by rfl

/-- A point `p` is **conflicted** if it is not unconflicted. -/
def IsConflictedPoint {α : Type*} [Semitopology α] (p : α) : Prop := ¬ IsUnconflictedPoint p

theorem isConflictedPoint_def {α : Type*} [Semitopology α] (p : α) :
    IsConflictedPoint p = ¬ IsUnconflictedPoint p := by rfl

/-- A semitopological space is **regular** if every point is regular. -/
@[expose] def IsRegularSpace (α : Type*) [Semitopology α] : Prop := ∀ p : α, IsRegularPoint p

/-- A semitopological space is **weakly regular** if every point is weakly regular. -/
@[expose] def IsWeaklyRegularSpace (α : Type*) [Semitopology α] : Prop :=
  ∀ p : α, IsWeaklyRegularPoint p

/-- A semitopological space is **quasiregular** if every point is quasiregular. -/
@[expose] def IsQuasiregularSpace (α : Type*) [Semitopology α] : Prop :=
  ∀ p : α, IsQuasiregularPoint p

/-- Every regular point is weakly regular. -/
theorem IsRegularPoint.isWeaklyRegular {α : Type*} [Semitopology α] {p : α}
    (hp : IsRegularPoint p) : IsWeaklyRegularPoint p := hp.1

/-- Every weakly regular point is quasiregular. -/
theorem IsWeaklyRegularPoint.isQuasiregular {α : Type*} [Semitopology α] {p : α}
    (hp : IsWeaklyRegularPoint p) : IsQuasiregularPoint p := ⟨p, hp⟩

private theorem IsTopen.subset_community_and_isTransitive_intertwinedSet {α : Type*}
    [Semitopology α] {t : Set α} (ht : IsTopen t) {p : α} (hp : p ∈ t) :
    t ⊆ community p ∧ IsTransitive (intertwinedSet p) := by
  have hsubI : t ⊆ intertwinedSet p := fun q hq ↦
    isTransitive_iff_forall_intertwined.mp ht.2.2 p hp q hq
  refine ⟨(subset_interior_iff ht.2.1).mpr hsubI, fun O₁ O₂ hO₁ hO₂ hx hy ↦ ?_⟩
  obtain ⟨_, hxO₁, hxI⟩ := hx
  obtain ⟨_, hyI, hyO₂⟩ := hy
  obtain ⟨w, hwt, hwO₁⟩ := hxI t O₁ ht.2.1 hO₁ hp hxO₁
  exact ht.2.2 O₁ O₂ hO₁ hO₂ ⟨w, hwO₁, hwt⟩ (hyI t O₂ ht.2.1 hO₂ hp hyO₂)

/-- The community of a regular point is a maximal topen. -/
theorem IsRegularPoint.isMaximalTopen_community {α : Type*} [Semitopology α] {p : α}
    (hp : IsRegularPoint p) : IsMaximalTopen (community p) := by
  refine ⟨hp.2, fun t' ht' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
  have hsubI : t' ⊆ intertwinedSet p := fun q hq ↦
    isTransitive_iff_forall_intertwined.mp ht'.2.2 p (hsub hp.1) q hq
  exact (subset_interior_iff ht'.2.1).mpr hsubI

/-- Every maximal topen coincides with the community of each of its points. -/
theorem IsMaximalTopen.eq_community_of_mem {α : Type*} [Semitopology α] {t : Set α}
    (ht : IsMaximalTopen t) {p : α} (hp : p ∈ t) : t = community p := by
  obtain ⟨hsubK, htransI⟩ := ht.1.subset_community_and_isTransitive_intertwinedSet hp
  have hKtopen : IsTopen (community p) :=
    ⟨⟨p, hsubK hp⟩, isOpen_community p, htransI.mono (community_subset_intertwinedSet p)⟩
  exact (ht.2 (community p) hKtopen hsubK).symm

/-- Five equivalent characterizations of a regular point `p`. -/
theorem isRegularPoint_tfae {α : Type*} [Semitopology α] (p : α) :
    [IsRegularPoint p,
     p ∈ community p ∧ IsMaximalTopen (community p),
     ∃ t, IsMaximalTopen t ∧ p ∈ t,
     ∃ t, IsTopen t ∧ p ∈ t,
     IsWeaklyRegularPoint p ∧ IsUnconflictedPoint p].TFAE := by
  tfae_have 1 → 2 := fun hp ↦ ⟨hp.1, hp.isMaximalTopen_community⟩
  tfae_have 2 → 3 := fun hp ↦ ⟨community p, hp.2, hp.1⟩
  tfae_have 3 → 4 := fun ⟨t, ht, hpt⟩ ↦ ⟨t, ht.1, hpt⟩
  tfae_have 4 → 5 := by
    rintro ⟨t, ht, hpt⟩
    obtain ⟨hsubK, htransI⟩ := ht.subset_community_and_isTransitive_intertwinedSet hpt
    exact ⟨hsubK hpt, fun q r hqp hpr ↦
      isTransitive_iff_forall_intertwined.mp htransI q (intertwined_symm hqp) r hpr⟩
  tfae_have 5 → 1 := by
    rintro ⟨hw, hu⟩
    have htrans : IsTransitive (community p) :=
      isTransitive_iff_forall_intertwined.mpr fun q hq r hr ↦
        hu q r (intertwined_symm (intertwined_of_mem_community hq))
          (intertwined_of_mem_community hr)
    exact ⟨hw, ⟨p, hw⟩, isOpen_community p, htrans⟩
  tfae_finish

/-- A point is regular iff it is weakly regular and unconflicted. -/
theorem isRegularPoint_iff_isWeaklyRegular_and_isUnconflicted {α : Type*} [Semitopology α]
    {p : α} : IsRegularPoint p ↔ IsWeaklyRegularPoint p ∧ IsUnconflictedPoint p :=
  (isRegularPoint_tfae p).out 1 5

/-- Any point whose singleton is open is regular. -/
theorem isRegularPoint_of_isOpen_singleton {α : Type*} [Semitopology α] {p : α}
    (hp : IsOpen ({p} : Set α)) : IsRegularPoint p := by
  have h := (isRegularPoint_tfae p).out 1 4
  exact h.mpr ⟨{p}, ⟨⟨p, rfl⟩, hp, isTransitive_singleton p⟩, rfl⟩

/-- A point `p` is regular iff it is weakly regular and every point in its community shares the
same community. -/
theorem isRegularPoint_iff_weaklyRegular_and_forall_community_eq {α : Type*} [Semitopology α]
    {p : α} :
    IsRegularPoint p ↔ IsWeaklyRegularPoint p ∧ ∀ q ∈ community p, community q = community p := by
  refine ⟨fun hp ↦ ⟨hp.1, fun q hq ↦ (hp.isMaximalTopen_community.eq_community_of_mem hq).symm⟩,
    ?_⟩
  rintro ⟨hw, heq⟩
  refine ⟨hw, ⟨p, hw⟩, isOpen_community p, ?_⟩
  exact isTransitive_iff_forall_intertwined.mpr fun q hq r hr ↦
    intertwined_of_mem_community ((heq q hq).symm ▸ hr)

/-- Regularity propagates to every point in the community of a regular point. -/
theorem IsRegularPoint.of_mem_community {α : Type*} [Semitopology α] {p q : α}
    (hp : IsRegularPoint p) (hq : q ∈ community p) : IsRegularPoint q := by
  have heq : community q = community p :=
    (hp.isMaximalTopen_community.eq_community_of_mem hq).symm
  exact ⟨heq ▸ hq, heq ▸ hp.2⟩

/-- A set is a maximal topen iff it is nonempty and equals `community p` for each `p ∈ t`. -/
theorem isMaximalTopen_iff_nonempty_forall_eq_community {α : Type*} [Semitopology α]
    {t : Set α} : IsMaximalTopen t ↔ t.Nonempty ∧ ∀ p ∈ t, t = community p := by
  refine ⟨fun ht ↦ ⟨ht.1.1, fun p hp ↦ ht.eq_community_of_mem hp⟩, ?_⟩
  rintro ⟨⟨p₀, hp₀⟩, heq⟩
  have hopen : IsOpen t := heq p₀ hp₀ ▸ isOpen_community p₀
  have htrans : IsTransitive t :=
    isTransitive_iff_forall_intertwined.mpr fun p hp q hq ↦
      intertwined_of_mem_community ((heq p hp) ▸ hq)
  refine ⟨⟨⟨p₀, hp₀⟩, hopen, htrans⟩, fun t' ht' htt' ↦ Set.Subset.antisymm ?_ htt'⟩
  have hsubI : t' ⊆ intertwinedSet p₀ := fun q hq ↦
    isTransitive_iff_forall_intertwined.mp ht'.2.2 p₀ (htt' hp₀) q hq
  exact ((subset_interior_iff ht'.2.1).mpr hsubI).trans (heq p₀ hp₀).symm.subset

/-- For a regular point `p`, a topen `t` meets `community p` iff `t ⊆ community p`. -/
theorem IsRegularPoint.inter_community_iff_subset {α : Type*} [Semitopology α] {p : α}
    (hp : IsRegularPoint p) {t : Set α} (ht : IsTopen t) :
    (t ∩ community p).Nonempty ↔ t ⊆ community p := by
  refine ⟨fun hinter ↦ ?_, fun hsub ↦ ht.1.mono (Set.subset_inter Set.Subset.rfl hsub)⟩
  have heq : t ∪ community p = community p :=
    hp.isMaximalTopen_community.2 _ (ht.union_of_inter_nonempty hp.2 hinter) Set.subset_union_right
  exact Set.subset_union_left.trans heq.subset

/-- The communities of two regular points either are equal or are disjoint. -/
theorem IsRegularPoint.community_inter_iff_eq {α : Type*} [Semitopology α] {p q : α}
    (hp : IsRegularPoint p) (hq : IsRegularPoint q) :
    (community p ∩ community q).Nonempty ↔ community p = community q := by
  refine ⟨fun hinter ↦ ?_, fun heq ↦ by rw [heq, Set.inter_self]; exact ⟨q, hq.1⟩⟩
  have hqp : community q ⊆ community p :=
    (hp.inter_community_iff_subset hq.2).mp (Set.inter_comm (community p) (community q) ▸ hinter)
  exact ((hq.inter_community_iff_subset hp.2).mp hinter).antisymm hqp

/-- Every quasiregular Hausdorff ($T_2$) semitopological space is discrete. -/
theorem eq_discrete_of_isQuasiregularSpace_t2Space {α : Type*} [s : Semitopology α]
    (hq : IsQuasiregularSpace α) [T2Space α] : s = discrete α := by
  have ht2 : ∀ p : α, intertwinedSet p = {p} :=
    t2Space_iff_forall_intertwinedSet_eq_singleton.mp ‹T2Space α›
  have hsingle : ∀ p : α, IsOpen ({p} : Set α) := by
    intro p
    obtain ⟨q, hqK⟩ := hq p
    have hqI : q ∈ intertwinedSet p := community_subset_intertwinedSet p hqK
    rw [ht2 p, Set.mem_singleton_iff] at hqI
    subst hqI
    have heq : community q = {q} :=
      Set.Subset.antisymm (by simpa only [ht2 q] using community_subset_intertwinedSet q)
        (Set.singleton_subset_iff.mpr hqK)
    exact heq ▸ isOpen_community q
  refine ext fun u ↦ ⟨fun _ ↦ isOpen_discrete u, fun _ ↦ ?_⟩
  have hu : u = ⋃ p ∈ u, ({p} : Set α) := by ext x; simp
  rw [hu]
  exact isOpen_biUnion fun p _ ↦ hsingle p

/-! ### Concrete separation and non-topological witnesses -/

/-- A non-topological semitopology on `Fin 3` generated by `{0, 1}` and `{1, 2}`. -/
@[expose, instance_reducible] def nonTopologicalSemitopology : Semitopology (Fin 3) :=
  generateFrom {({0, 1} : Set (Fin 3)), {1, 2}}

/-- In `nonTopologicalSemitopology`, `{0, 1}` and `{1, 2}` are open while `{1}` is not, so it
cannot arise from any `TopologicalSpace (Fin 3)`. -/
theorem ne_ofTopologicalSpace_nonTopologicalSemitopology (_t : TopologicalSpace (Fin 3)) :
    nonTopologicalSemitopology ≠ ofTopologicalSpace (Fin 3) := by
  intro heq
  have h01 : _root_.IsOpen ({0, 1} : Set (Fin 3)) := by
    rw [← isOpen_ofTopologicalSpace_iff, ← heq]; exact isOpen_generateFrom_of_mem (Or.inl rfl)
  have h12 : _root_.IsOpen ({1, 2} : Set (Fin 3)) := by
    rw [← isOpen_ofTopologicalSpace_iff, ← heq]; exact isOpen_generateFrom_of_mem (Or.inr rfl)
  have hinter : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨(rfl | rfl), h⟩ <;> simp_all, fun hx ↦ by rw [hx]; simp⟩
  have h1 : @IsOpen _ nonTopologicalSemitopology ({1} : Set (Fin 3)) := by
    rw [heq, isOpen_ofTopologicalSpace_iff, ← hinter]; exact h01.inter h12
  rcases (isOpen_generateFrom_iff _ _).mp h1 with hU | ⟨S, hSg, hSU⟩
  · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hU ▸ Set.mem_univ 0
    simp at h0
  · obtain ⟨u, huS, _⟩ := Set.mem_sUnion.mp (hSU ▸ Set.mem_singleton (1 : Fin 3))
    rcases hSg huS with rfl | rfl
    · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hSU ▸ Set.mem_sUnion.mpr ⟨_, huS, Or.inl rfl⟩
      simp at h0
    · have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hSU ▸ Set.mem_sUnion.mpr ⟨_, huS, Or.inr rfl⟩
      simp at h2

/-- A 3-point semitopology in which `0` is weakly regular yet conflicted (hence not regular). -/
@[expose, instance_reducible] def conflictedFin3 : Semitopology (Fin 3) :=
  generateFrom {({1} : Set (Fin 3)), {2}}

private theorem mem_conflictedFin3_open_zero {O : Set (Fin 3)}
    (hO : @IsOpen _ conflictedFin3 O) (h0 : (0 : Fin 3) ∈ O) : O = Set.univ := by
  rcases (isOpen_generateFrom_iff _ _).mp hO with rfl | ⟨S, hSg, rfl⟩
  · rfl
  · obtain ⟨u, huS, h0u⟩ := Set.mem_sUnion.mp h0
    rcases hSg huS with rfl | rfl <;> simp at h0u

/-- Point `0` is weakly regular in `conflictedFin3`. -/
theorem isWeaklyRegularPoint_zero_conflictedFin3 :
    @IsWeaklyRegularPoint (Fin 3) conflictedFin3 0 := by
  let _ := conflictedFin3
  refine mem_community_iff.mpr
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun q _ O₁ O₂ hO₁ _ h0 hq ↦ ?_⟩
  rw [mem_conflictedFin3_open_zero hO₁ h0, Set.univ_inter]; exact ⟨q, hq⟩

/-- Point `0` is conflicted and non-regular in `conflictedFin3`. -/
theorem isConflictedPoint_zero_conflictedFin3 :
    @IsConflictedPoint (Fin 3) conflictedFin3 0 := by
  let _ := conflictedFin3
  intro hu
  have h10 : Intertwined (1 : Fin 3) 0 := fun _ _ _ hO₂ h1 h0 ↦
    by rw [mem_conflictedFin3_open_zero hO₂ h0, Set.inter_univ]; exact ⟨1, h1⟩
  have h02 : Intertwined (0 : Fin 3) 2 := fun _ _ hO₁ _ h0 h2 ↦
    by rw [mem_conflictedFin3_open_zero hO₁ h0, Set.univ_inter]; exact ⟨2, h2⟩
  obtain ⟨x, hx1, hx2⟩ := hu 1 2 h10 h02 {1} {2}
    (isOpen_generateFrom_of_mem (Or.inl rfl)) (isOpen_generateFrom_of_mem (Or.inr rfl)) rfl rfl
  rw [Set.mem_singleton_iff] at hx1 hx2; exact absurd (hx1.symm.trans hx2) (by decide)

/-- Point `0` is not regular in `conflictedFin3`. -/
theorem not_isRegularPoint_zero_conflictedFin3 :
    ¬ @IsRegularPoint (Fin 3) conflictedFin3 0 := by
  let _ := conflictedFin3
  rw [isRegularPoint_iff_isWeaklyRegular_and_isUnconflicted]
  exact fun ⟨_, hu⟩ ↦ isConflictedPoint_zero_conflictedFin3 hu

/-- A 4-point semitopology in which `0` is quasiregular yet not weakly regular. -/
@[expose, instance_reducible] def quasiregularNotWeaklyFin4 : Semitopology (Fin 4) :=
  generateFrom {({1} : Set (Fin 4)), {2}, {3}, {0, 1, 2}, {0, 1, 3}}

/-- Point `0` is quasiregular in `quasiregularNotWeaklyFin4`. -/
theorem isQuasiregularPoint_zero_quasiregularNotWeaklyFin4 :
    @IsQuasiregularPoint (Fin 4) quasiregularNotWeaklyFin4 0 := by
  let _ := quasiregularNotWeaklyFin4
  refine ⟨1, mem_community_iff.mpr ⟨{1}, isOpen_generateFrom_of_mem (Or.inl rfl), rfl, ?_⟩⟩
  rintro x rfl O₁ O₂ hO₁ _ h0 h1
  rcases (isOpen_generateFrom_iff _ _).mp hO₁ with rfl | ⟨S, hSg, rfl⟩
  · exact ⟨1, Set.mem_univ 1, h1⟩
  · obtain ⟨u, huS, h0u⟩ := Set.mem_sUnion.mp h0
    have h1u : (1 : Fin 4) ∈ u := by
      rcases hSg huS with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inr (Or.inl rfl) | simp at h0u
    exact ⟨1, Set.mem_sUnion.mpr ⟨u, huS, h1u⟩, h1⟩

/-- Point `0` is not weakly regular in `quasiregularNotWeaklyFin4`. -/
theorem not_isWeaklyRegularPoint_zero_quasiregularNotWeaklyFin4 :
    ¬ @IsWeaklyRegularPoint (Fin 4) quasiregularNotWeaklyFin4 0 := by
  let _ := quasiregularNotWeaklyFin4
  rintro hw
  obtain ⟨O, hO, h0O, hOI⟩ := mem_community_iff.mp hw
  have hnot2 : ¬ Intertwined (0 : Fin 4) 2 := fun h02 ↦ by
    obtain ⟨x, hx013, hx2⟩ := h02 {0, 1, 3} {2}
      (isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (isOpen_generateFrom_of_mem (Or.inr (Or.inl rfl))) (Or.inl rfl) rfl
    rw [Set.mem_singleton_iff] at hx2; subst hx2; simp at hx013
  have hnot3 : ¬ Intertwined (0 : Fin 4) 3 := fun h03 ↦ by
    obtain ⟨x, hx012, hx3⟩ := h03 {0, 1, 2} {3}
      (isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl rfl) rfl
    rw [Set.mem_singleton_iff] at hx3; subst hx3; simp at hx012
  rcases (isOpen_generateFrom_iff _ _).mp hO with rfl | ⟨S, hSg, rfl⟩
  · exact hnot2 (hOI (Set.mem_univ 2))
  · obtain ⟨u, huS, h0u⟩ := Set.mem_sUnion.mp h0O
    rcases hSg huS with rfl | rfl | rfl | rfl | rfl
    · simp at h0u
    · simp at h0u
    · simp at h0u
    · exact hnot2 (hOI (Set.mem_sUnion.mpr ⟨{0, 1, 2}, huS, Or.inr (Or.inr rfl)⟩))
    · exact hnot3 (hOI (Set.mem_sUnion.mpr ⟨{0, 1, 3}, huS, Or.inr (Or.inr rfl)⟩))

/-- On `Bool`, the indiscrete semitopology is strictly coarser than the discrete semitopology. -/
theorem indiscrete_lt_discrete_bool : indiscrete Bool < discrete Bool := by
  refine lt_of_le_not_ge (indiscrete_le _) fun hle ↦ ?_
  have htrue : @IsOpen _ (indiscrete Bool) ({true} : Set Bool) := hle {true} (isOpen_discrete _)
  rcases (isOpen_indiscrete_iff _).mp htrue with hbot | htop
  · exact absurd (hbot ▸ rfl : true ∈ (∅ : Set Bool)) id
  · exact absurd (htop ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by decide)

end Semitopology

end PaperLib
