module

public import Mathlib.Order.Hom.CompleteLattice

/-!
# Semiframes, Compatibility Calculus, and Morphisms

This module develops the axiomatic foundation of **semiframes**: complete lattices equipped with a
symmetric compatibility relation that is reflexive on non-bottom elements and distributes over
arbitrary suprema (`PaperLib.Semiframe`). Unlike frames, semiframes do not require binary meets to
distribute over joins; instead, the primitive compatibility relation abstracts overlap of elements
and is reflected by semiframe morphisms.

## Main definitions

- `PaperLib.Semiframe`: typeclass extending `CompleteLattice` with `compatSet : Set (α × α)`,
  defining the binary relation `PaperLib.Semiframe.compat` satisfying symmetry, proper reflexivity,
  and arbitrary supremum distributivity.
- `PaperLib.Semiframe.ofSup`, `PaperLib.Semiframe.ofOrderFrame`, `PaperLib.Semiframe.instPUnit`,
  `PaperLib.Semiframe.powerset`: canonical semiframe constructors and instances.
- `PaperLib.CompleteJoinHom`: arbitrary-supremum- and top-preserving morphisms between complete
  lattices.
- `PaperLib.SemiframeHom`: complete join-semilattice morphisms that reflect compatibility.
- `PaperLib.SemiframeIso`: order isomorphisms between semiframes that preserve and reflect
  compatibility, together with `PaperLib.SemiframeIso.ofBijective`.

## Main results

- Compatibility calculus: `PaperLib.Semiframe.compat_symm`,
  `PaperLib.Semiframe.compat_self_of_ne_bot`, `PaperLib.Semiframe.compat_sSup_iff`,
  `PaperLib.Semiframe.compat_comm`, `PaperLib.Semiframe.not_compat_bot_right`,
  `PaperLib.Semiframe.not_compat_bot_left`, `PaperLib.Semiframe.not_compat_bot_bot`,
  `PaperLib.Semiframe.compat_self_iff`, `PaperLib.Semiframe.compat_top_iff`,
  `PaperLib.Semiframe.top_compat_iff`, `PaperLib.Semiframe.compat_top_top_iff`,
  `PaperLib.Semiframe.ne_bot_of_compat_left`, `PaperLib.Semiframe.ne_bot_of_compat_right`,
  `PaperLib.Semiframe.compat_mono_right`, `PaperLib.Semiframe.compat_mono_left`,
  `PaperLib.Semiframe.compat_mono`, `PaperLib.Semiframe.compat_of_ne_bot_le`,
  `PaperLib.Semiframe.compat_sup_iff`, `PaperLib.Semiframe.sup_compat_iff`,
  `PaperLib.Semiframe.compat_iSup_iff`, `PaperLib.Semiframe.iSup_compat_iff`, and
  `PaperLib.Semiframe.sSup_compat_iff`.
- Constructor characterizations and witnesses: `PaperLib.Semiframe.ofSup_compat`,
  `PaperLib.Semiframe.ofOrderFrame_compat`, `PaperLib.Semiframe.not_compat_punit`,
  `PaperLib.Semiframe.not_compat_top_punit`, `PaperLib.Semiframe.powerset_compat`, and
  `PaperLib.Semiframe.compat_top_powerset`.
- Morphism and isomorphism laws: preservation of `⊥`, binary/indexed suprema, monotonicity,
  categorical unit/associativity laws, `PaperLib.SemiframeIso.toSemiframeHom_injective`, and
  `PaperLib.SemiframeIso.exists_bijective_semiframeHom_not_map_compat`.

## References

- M. J. Gabbay, *Semiframes: the algebra of semitopologies and actionable coalitions*, Mathematical
  Structures in Computer Science **36** (2026), DOI `10.1017/s096012952510042x`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without points*, Frontiers in Mathematics,
  Birkhäuser, 2012, DOI `10.1007/978-3-0348-0154-6`.
- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics **3**, Cambridge
  University Press, 1982, ISBN `0-521-23893-5`.
-/

public section

namespace PaperLib

/-! ### Semiframe typeclass -/

/-- A **semiframe** is a complete lattice equipped with a symmetric compatibility relation
`PaperLib.Semiframe.compat` (stored as `compatSet : Set (α × α)`) that holds on every non-bottom
element and distributes over arbitrary suprema. -/
class Semiframe (α : Type*) where
  /-- The underlying complete lattice structure. -/
  [toCompleteLattice : CompleteLattice α]
  /-- Graph of the binary compatibility relation on `α`. -/
  compatSet : Set (α × α)
  /-- Compatibility is symmetric. -/
  compat_symm' : ∀ {x y : α}, (x, y) ∈ compatSet → (y, x) ∈ compatSet
  /-- Every non-bottom element is compatible with itself. -/
  compat_self_of_ne_bot' : ∀ {x : α}, x ≠ ⊥ → (x, x) ∈ compatSet
  /-- Compatibility distributes over arbitrary suprema. -/
  compat_sSup_iff' :
    ∀ (x : α) (S : Set α), (x, sSup S) ∈ compatSet ↔ ∃ s ∈ S, (x, s) ∈ compatSet

attribute [instance_reducible, scoped instance] Semiframe.toCompleteLattice

namespace Semiframe

/-- Binary compatibility relation on a semiframe `α`. -/
@[expose]
def compat {α : Type*} [s : Semiframe α] (x y : α) : Prop :=
  (x, y) ∈ s.compatSet

/-- Compatibility is symmetric. -/
theorem compat_symm {α : Type*} [s : Semiframe α] {x y : α} (h : compat x y) : compat y x :=
  s.compat_symm' h

/-- Every non-bottom element is compatible with itself. -/
theorem compat_self_of_ne_bot {α : Type*} [s : Semiframe α] {x : α} (hx : x ≠ ⊥) : compat x x :=
  s.compat_self_of_ne_bot' hx

/-- Compatibility distributes over arbitrary suprema. -/
theorem compat_sSup_iff {α : Type*} [s : Semiframe α] (x : α) (S : Set α) :
    compat x (sSup S) ↔ ∃ s ∈ S, compat x s :=
  s.compat_sSup_iff' x S

/-! ### Compatibility calculus -/

section Calculus

variable {α : Type*} [Semiframe α] {x x₁ x₁' x₂ x₂' y z : α}

/-- Compatibility is symmetric as a logical equivalence. -/
theorem compat_comm : compat x y ↔ compat y x :=
  ⟨compat_symm, compat_symm⟩

/-- No element is compatible with `⊥` on the right. -/
@[simp] theorem not_compat_bot_right (x : α) : ¬ compat x ⊥ := by
  rw [← sSup_empty, compat_sSup_iff]
  simp

/-- `⊥` is not compatible with any element on the left. -/
@[simp] theorem not_compat_bot_left (x : α) : ¬ compat ⊥ x :=
  fun h ↦ not_compat_bot_right x (compat_symm h)

/-- `⊥` is not compatible with itself. -/
theorem not_compat_bot_bot : ¬ compat (⊥ : α) ⊥ :=
  not_compat_bot_right ⊥

/-- An element is self-compatible if and only if it is non-bottom. -/
@[simp] theorem compat_self_iff : compat x x ↔ x ≠ ⊥ :=
  ⟨fun h hbot ↦ not_compat_bot_bot (hbot ▸ h), compat_self_of_ne_bot⟩

/-- If `compat x y`, then `x ≠ ⊥`. -/
theorem ne_bot_of_compat_left (h : compat x y) : x ≠ ⊥ := by
  rintro rfl
  exact not_compat_bot_left y h

/-- If `compat x y`, then `y ≠ ⊥`. -/
theorem ne_bot_of_compat_right (h : compat x y) : y ≠ ⊥ := by
  rintro rfl
  exact not_compat_bot_right x h

/-- Right upward monotonicity of compatibility: `compat x y` and `y ≤ z` imply `compat x z`. -/
theorem compat_mono_right (h : compat x y) (hyz : y ≤ z) : compat x z := by
  have hz : sSup {y, z} = z := by rw [sSup_pair, sup_eq_right.mpr hyz]
  rw [← hz, compat_sSup_iff]
  exact ⟨y, Set.mem_insert y {z}, h⟩

/-- Left upward monotonicity of compatibility: `compat x y` and `x ≤ z` imply `compat z y`. -/
theorem compat_mono_left (h : compat x y) (hxz : x ≤ z) : compat z y :=
  compat_symm (compat_mono_right (compat_symm h) hxz)

/-- Bimonotonicity of compatibility: `compat x₁ x₂`, `x₁ ≤ x₁'`, and `x₂ ≤ x₂'` imply
`compat x₁' x₂'`. -/
theorem compat_mono (h : compat x₁ x₂) (h₁ : x₁ ≤ x₁') (h₂ : x₂ ≤ x₂') : compat x₁' x₂' :=
  compat_mono_right (compat_mono_left h h₁) h₂

/-- Compatibility with `⊤` on the right holds if and only if the left argument is non-bottom. -/
@[simp] theorem compat_top_iff : compat x ⊤ ↔ x ≠ ⊥ :=
  ⟨ne_bot_of_compat_left, fun hx ↦ compat_mono_right (compat_self_of_ne_bot hx) le_top⟩

/-- Compatibility with `⊤` on the left holds if and only if the right argument is non-bottom. -/
@[simp] theorem top_compat_iff : compat ⊤ x ↔ x ≠ ⊥ :=
  compat_comm.trans compat_top_iff

/-- Self-compatibility of `⊤` holds if and only if the semiframe is nontrivial. -/
theorem compat_top_top_iff : compat (⊤ : α) ⊤ ↔ Nontrivial α := by
  rw [compat_self_iff]
  refine ⟨fun h ↦ not_subsingleton_iff_nontrivial.mp fun hs ↦ h (Subsingleton.elim ⊤ ⊥),
    fun _ ↦ top_ne_bot⟩

/-- Any two upper bounds of a non-bottom element are compatible. -/
theorem compat_of_ne_bot_le (hx : x ≠ ⊥) (h₁ : x ≤ x₁) (h₂ : x ≤ x₂) : compat x₁ x₂ :=
  compat_mono (compat_self_of_ne_bot hx) h₁ h₂

/-- Binary join distributivity of compatibility on the right. -/
theorem compat_sup_iff : compat x (y ⊔ z) ↔ compat x y ∨ compat x z := by
  rw [← sSup_pair, compat_sSup_iff]
  simp

/-- Binary join distributivity of compatibility on the left. -/
theorem sup_compat_iff : compat (x ⊔ y) z ↔ compat x z ∨ compat y z :=
  compat_comm.trans <| compat_sup_iff.trans <| or_congr compat_comm compat_comm

/-- Indexed supremum distributivity of compatibility on the right. -/
theorem compat_iSup_iff {ι : Sort*} {f : ι → α} :
    compat x (⨆ i, f i) ↔ ∃ i, compat x (f i) := by
  rw [iSup, compat_sSup_iff]
  simp

/-- Indexed supremum distributivity of compatibility on the left. -/
theorem iSup_compat_iff {ι : Sort*} {f : ι → α} :
    compat (⨆ i, f i) y ↔ ∃ i, compat (f i) y := by
  simp_rw [compat_comm (x := ⨆ i, f i), compat_comm (y := y)]
  exact compat_iSup_iff

/-- Arbitrary supremum distributivity of compatibility on the left. -/
theorem sSup_compat_iff {S : Set α} :
    compat (sSup S) y ↔ ∃ s ∈ S, compat s y := by
  simp_rw [compat_comm (x := sSup S), compat_comm (y := y)]
  exact compat_sSup_iff y S

end Calculus

/-! ### Canonical instances and constructors -/

section Constructors

/-- Construct a `PaperLib.Semiframe α` from a partial order and a `SupSet α` operation yielding
least upper bounds, together with a compatibility relation satisfying the three semiframe axioms
(with `⊥ := sSup ∅`). -/
@[expose, instance_reducible]
def ofSup (α : Type*) [PartialOrder α] [SupSet α]
    (isLUB_sSup : ∀ s : Set α, IsLUB s (sSup s))
    (compat : α → α → Prop)
    (compat_symm : ∀ {x y : α}, compat x y → compat y x)
    (compat_self_of_ne_bot : ∀ {x : α}, x ≠ sSup ∅ → compat x x)
    (compat_sSup_iff : ∀ (x : α) (S : Set α), compat x (sSup S) ↔ ∃ s ∈ S, compat x s) :
    Semiframe α :=
  let _ : CompleteLattice α := completeLatticeOfSup α isLUB_sSup
  { toCompleteLattice := ‹CompleteLattice α›
    compatSet := {p | compat p.1 p.2}
    compat_symm' := compat_symm
    compat_self_of_ne_bot' := compat_self_of_ne_bot
    compat_sSup_iff' := compat_sSup_iff }

/-- Compatibility in `PaperLib.Semiframe.ofSup` agrees with the supplied relation. -/
@[simp] theorem ofSup_compat (α : Type*) [PartialOrder α] [SupSet α]
    (isLUB_sSup : ∀ s : Set α, IsLUB s (sSup s))
    (compat : α → α → Prop)
    (compat_symm : ∀ {x y : α}, compat x y → compat y x)
    (compat_self_of_ne_bot : ∀ {x : α}, x ≠ sSup ∅ → compat x x)
    (compat_sSup_iff : ∀ (x : α) (S : Set α), compat x (sSup S) ↔ ∃ s ∈ S, compat x s)
    (x y : α) :
    @Semiframe.compat α
      (ofSup α isLUB_sSup compat compat_symm compat_self_of_ne_bot compat_sSup_iff) x y ↔
      compat x y :=
  Iff.rfl

/-- Every frame `α` carries a canonical semiframe structure with overlap compatibility
`x ⊓ y ≠ ⊥`. -/
@[expose, instance_reducible]
def ofOrderFrame {α : Type*} [Order.Frame α] : Semiframe α where
  compatSet := {p | p.1 ⊓ p.2 ≠ ⊥}
  compat_symm' {x y} h := by
    change y ⊓ x ≠ ⊥
    rwa [inf_comm]
  compat_self_of_ne_bot' {x} hx := by
    change x ⊓ x ≠ ⊥
    rwa [inf_idem]
  compat_sSup_iff' x S := by
    change x ⊓ sSup S ≠ ⊥ ↔ ∃ s ∈ S, x ⊓ s ≠ ⊥
    rw [inf_sSup_eq, ne_eq, iSup₂_eq_bot]
    push Not
    rfl

/-- Compatibility in `PaperLib.Semiframe.ofOrderFrame` is nonzero meet `x ⊓ y ≠ ⊥`. -/
@[simp] theorem ofOrderFrame_compat {α : Type*} [Order.Frame α] (x y : α) :
    @Semiframe.compat α (ofOrderFrame (α := α)) x y ↔ x ⊓ y ≠ ⊥ :=
  Iff.rfl

/-- The singleton (empty) semiframe on `PUnit`, where compatibility is everywhere false. -/
instance instPUnit : Semiframe PUnit where
  compatSet := ∅
  compat_symm' h := h
  compat_self_of_ne_bot' {x} hx := (hx (Subsingleton.elim x ⊥)).elim
  compat_sSup_iff' _ _ := by simp

/-- No elements are compatible in `PaperLib.Semiframe.instPUnit`. -/
theorem not_compat_punit (x y : PUnit) : ¬ compat x y :=
  id

/-- In the singleton/empty semiframe `PUnit`, `⊤` is not compatible with itself. -/
theorem not_compat_top_punit : ¬ compat (⊤ : PUnit) ⊤ := by
  simp

/-- The powerset semiframe on `Set α`, with compatibility defined by nonempty intersection
`(s ∩ t).Nonempty`. -/
@[expose, instance_reducible]
def powerset (α : Type*) : Semiframe (Set α) where
  compatSet := {p | (p.1 ∩ p.2).Nonempty}
  compat_symm' {s t} h := by
    change (t ∩ s).Nonempty
    rwa [Set.inter_comm]
  compat_self_of_ne_bot' {s} hs := by
    change (s ∩ s).Nonempty
    simpa [Set.nonempty_iff_ne_empty] using hs
  compat_sSup_iff' s S := by
    change (s ∩ sSup S).Nonempty ↔ ∃ t ∈ S, (s ∩ t).Nonempty
    simp only [Set.sSup_eq_sUnion, Set.Nonempty, Set.mem_inter_iff, Set.mem_sUnion]
    exact ⟨fun ⟨x, hxs, t, htS, hxt⟩ ↦ ⟨t, htS, x, hxs, hxt⟩,
      fun ⟨t, htS, x, hxs, hxt⟩ ↦ ⟨x, hxs, t, htS, hxt⟩⟩

/-- Compatibility in `PaperLib.Semiframe.powerset α` is nonempty intersection. -/
@[simp] theorem powerset_compat {α : Type*} (s t : Set α) :
    @Semiframe.compat (Set α) (powerset α) s t ↔ (s ∩ t).Nonempty :=
  Iff.rfl

/-- In `PaperLib.Semiframe.powerset α`, `⊤` is compatible with itself whenever `α` is nonempty. -/
theorem compat_top_powerset (α : Type*) [Nonempty α] :
    @Semiframe.compat (Set α) (powerset α) ⊤ ⊤ := by
  simp

end Constructors

end Semiframe

/-! ### Complete join-semilattice morphisms -/

/-- A **complete join-semilattice morphism** between complete lattices is an
arbitrary-supremum-preserving map (`sSupHom`) that also preserves `⊤`. -/
structure CompleteJoinHom (α β : Type*) [CompleteLattice α] [CompleteLattice β] extends
    sSupHom α β where
  /-- The map preserves the top element `⊤`. -/
  map_top' : toFun ⊤ = ⊤

namespace CompleteJoinHom

section CompleteLattice

variable {α β γ δ : Type*} [CompleteLattice α] [CompleteLattice β]
  [CompleteLattice γ] [CompleteLattice δ]

/-- `FunLike` instance for complete join-semilattice morphisms. -/
instance : FunLike (CompleteJoinHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

/-- `sSupHomClass` instance for complete join-semilattice morphisms. -/
@[expose]
instance : sSupHomClass (CompleteJoinHom α β) α β where
  map_sSup f := f.map_sSup'

/-- `TopHomClass` instance for complete join-semilattice morphisms. -/
@[expose]
instance : TopHomClass (CompleteJoinHom α β) α β where
  map_top f := f.map_top'

/-- Unfolding lemma for `PaperLib.CompleteJoinHom.toFun`. -/
lemma toFun_eq_coe (f : CompleteJoinHom α β) : f.toFun = f := rfl

/-- Coercing `f.tosSupHom` agrees with `f`. -/
@[simp] lemma coe_tosSupHom (f : CompleteJoinHom α β) : ⇑f.tosSupHom = f := rfl

/-- Coercing `PaperLib.CompleteJoinHom.mk f hf` agrees with `f`. -/
@[simp] lemma coe_mk (f : sSupHom α β) (hf : f ⊤ = ⊤) : ⇑(mk f hf) = f := rfl

/-- Extensionality for `PaperLib.CompleteJoinHom`: two morphisms are equal iff they agree
pointwise. -/
@[ext] theorem ext {f g : CompleteJoinHom α β} (h : ∀ a : α, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A `PaperLib.CompleteJoinHom` preserves arbitrary suprema. -/
theorem map_sSup (f : CompleteJoinHom α β) (S : Set α) : f (sSup S) = sSup (f '' S) :=
  f.map_sSup' S

/-- A `PaperLib.CompleteJoinHom` preserves `⊤`. -/
theorem map_top (f : CompleteJoinHom α β) : f ⊤ = ⊤ :=
  f.map_top'

/-- A `PaperLib.CompleteJoinHom` preserves `⊥`. -/
theorem map_bot (f : CompleteJoinHom α β) : f ⊥ = ⊥ :=
  BotHomClass.map_bot f

/-- A `PaperLib.CompleteJoinHom` preserves binary joins. -/
theorem map_sup (f : CompleteJoinHom α β) (x y : α) : f (x ⊔ y) = f x ⊔ f y :=
  SupHomClass.map_sup f x y

/-- A `PaperLib.CompleteJoinHom` preserves indexed suprema. -/
theorem map_iSup (f : CompleteJoinHom α β) {ι : Sort*} (g : ι → α) :
    f (⨆ i, g i) = ⨆ i, f (g i) :=
  _root_.map_iSup f g

/-- Every `PaperLib.CompleteJoinHom` is monotone. -/
theorem monotone (f : CompleteJoinHom α β) : Monotone f :=
  OrderHomClass.mono f

variable (α) in
/-- Identity complete join-semilattice morphism on `α`. -/
@[expose]
protected def id : CompleteJoinHom α α :=
  ⟨sSupHom.id α, rfl⟩

instance : Inhabited (CompleteJoinHom α α) := ⟨CompleteJoinHom.id α⟩

/-- Coercion of `PaperLib.CompleteJoinHom.id α` is `id`. -/
@[simp, norm_cast] theorem coe_id : ⇑(CompleteJoinHom.id α) = id := rfl

/-- Applying `PaperLib.CompleteJoinHom.id α` returns its argument unchanged. -/
@[simp] theorem id_apply (a : α) : CompleteJoinHom.id α a = a := rfl

/-- Composition of complete join-semilattice morphisms. -/
@[expose]
def comp (g : CompleteJoinHom β γ) (f : CompleteJoinHom α β) : CompleteJoinHom α γ :=
  { g.tosSupHom.comp f.tosSupHom with map_top' := by simp }

/-- Coercion of `g.comp f` is `g ∘ f`. -/
@[simp] theorem coe_comp (g : CompleteJoinHom β γ) (f : CompleteJoinHom α β) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `g.comp f`. -/
@[simp] theorem comp_apply (g : CompleteJoinHom β γ) (f : CompleteJoinHom α β) (a : α) :
    (g.comp f) a = g (f a) := rfl

/-- Left identity law for `PaperLib.CompleteJoinHom.comp`. -/
@[simp] theorem id_comp (f : CompleteJoinHom α β) : (CompleteJoinHom.id β).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for `PaperLib.CompleteJoinHom.comp`. -/
@[simp] theorem comp_id (f : CompleteJoinHom α β) : f.comp (CompleteJoinHom.id α) = f :=
  ext fun _ ↦ rfl

/-- Associativity of `PaperLib.CompleteJoinHom.comp`. -/
@[simp] theorem comp_assoc (h : CompleteJoinHom γ δ) (g : CompleteJoinHom β γ)
    (f : CompleteJoinHom α β) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end CompleteLattice

end CompleteJoinHom

/-! ### Semiframe homomorphisms -/

/-- A **semiframe homomorphism** between semiframes `α` and `β` is a supremum- and
top-preserving map (`PaperLib.CompleteJoinHom`) that reflects compatibility:
`PaperLib.Semiframe.compat (toFun x) (toFun y) → PaperLib.Semiframe.compat x y`. -/
structure SemiframeHom (α β : Type*) [Semiframe α] [Semiframe β] extends CompleteJoinHom α β where
  /-- Compatibility reflection: compatible images come from compatible elements. -/
  compat_of_map' : ∀ {x y : α}, Semiframe.compat (toFun x) (toFun y) → Semiframe.compat x y

namespace SemiframeHom

section Semiframe

variable {α β γ δ : Type*} [Semiframe α] [Semiframe β] [Semiframe γ] [Semiframe δ]

/-- `FunLike` instance for semiframe homomorphisms. -/
instance : FunLike (SemiframeHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g
    congr

/-- `sSupHomClass` instance for semiframe homomorphisms. -/
@[expose]
instance : sSupHomClass (SemiframeHom α β) α β where
  map_sSup f := f.map_sSup'

/-- `TopHomClass` instance for semiframe homomorphisms. -/
@[expose]
instance : TopHomClass (SemiframeHom α β) α β where
  map_top f := f.map_top'

/-- Unfolding lemma for `PaperLib.SemiframeHom.toFun`. -/
lemma toFun_eq_coe (f : SemiframeHom α β) : f.toFun = f := rfl

/-- Coercing `f.toCompleteJoinHom` agrees with `f`. -/
@[simp] lemma coe_toCompleteJoinHom (f : SemiframeHom α β) : ⇑f.toCompleteJoinHom = f := rfl

/-- Coercing `PaperLib.SemiframeHom.mk f hf` agrees with `f`. -/
@[simp] lemma coe_mk (f : CompleteJoinHom α β)
    (hf : ∀ {x y : α}, Semiframe.compat (f x) (f y) → Semiframe.compat x y) :
    ⇑(mk f hf) = f := rfl

/-- Extensionality for `PaperLib.SemiframeHom`: two morphisms are equal iff they agree
pointwise. -/
@[ext] theorem ext {f g : SemiframeHom α β} (h : ∀ a : α, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A `PaperLib.SemiframeHom` preserves arbitrary suprema. -/
theorem map_sSup (f : SemiframeHom α β) (S : Set α) : f (sSup S) = sSup (f '' S) :=
  f.map_sSup' S

/-- A `PaperLib.SemiframeHom` preserves `⊤`. -/
theorem map_top (f : SemiframeHom α β) : f ⊤ = ⊤ :=
  f.map_top'

/-- A `PaperLib.SemiframeHom` preserves `⊥`. -/
theorem map_bot (f : SemiframeHom α β) : f ⊥ = ⊥ :=
  BotHomClass.map_bot f

/-- A `PaperLib.SemiframeHom` preserves binary joins. -/
theorem map_sup (f : SemiframeHom α β) (x y : α) : f (x ⊔ y) = f x ⊔ f y :=
  SupHomClass.map_sup f x y

/-- A `PaperLib.SemiframeHom` preserves indexed suprema. -/
theorem map_iSup (f : SemiframeHom α β) {ι : Sort*} (g : ι → α) :
    f (⨆ i, g i) = ⨆ i, f (g i) :=
  _root_.map_iSup f g

/-- Every `PaperLib.SemiframeHom` is monotone. -/
theorem monotone (f : SemiframeHom α β) : Monotone f :=
  OrderHomClass.mono f

/-- Compatibility reflection for a `PaperLib.SemiframeHom`. -/
theorem compat_of_map (f : SemiframeHom α β) {x y : α}
    (h : Semiframe.compat (f x) (f y)) : Semiframe.compat x y :=
  f.compat_of_map' h

variable (α) in
/-- Identity semiframe homomorphism on `α`. -/
@[expose]
protected def id : SemiframeHom α α :=
  { toCompleteJoinHom := CompleteJoinHom.id α
    compat_of_map' := id }

instance : Inhabited (SemiframeHom α α) := ⟨SemiframeHom.id α⟩

/-- Coercion of `PaperLib.SemiframeHom.id α` is `id`. -/
@[simp, norm_cast] theorem coe_id : ⇑(SemiframeHom.id α) = id := rfl

/-- Applying `PaperLib.SemiframeHom.id α` returns its argument unchanged. -/
@[simp] theorem id_apply (a : α) : SemiframeHom.id α a = a := rfl

/-- Composition of semiframe homomorphisms. -/
@[expose]
def comp (g : SemiframeHom β γ) (f : SemiframeHom α β) : SemiframeHom α γ :=
  { toCompleteJoinHom := g.toCompleteJoinHom.comp f.toCompleteJoinHom
    compat_of_map' := fun h ↦ f.compat_of_map (g.compat_of_map h) }

/-- Coercion of `g.comp f` is `g ∘ f`. -/
@[simp] theorem coe_comp (g : SemiframeHom β γ) (f : SemiframeHom α β) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `g.comp f`. -/
@[simp] theorem comp_apply (g : SemiframeHom β γ) (f : SemiframeHom α β) (a : α) :
    (g.comp f) a = g (f a) := rfl

/-- Left identity law for `PaperLib.SemiframeHom.comp`. -/
@[simp] theorem id_comp (f : SemiframeHom α β) : (SemiframeHom.id β).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for `PaperLib.SemiframeHom.comp`. -/
@[simp] theorem comp_id (f : SemiframeHom α β) : f.comp (SemiframeHom.id α) = f :=
  ext fun _ ↦ rfl

/-- Associativity of `PaperLib.SemiframeHom.comp`. -/
@[simp] theorem comp_assoc (h : SemiframeHom γ δ) (g : SemiframeHom β γ)
    (f : SemiframeHom α β) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end Semiframe

end SemiframeHom

/-! ### Semiframe isomorphisms -/

/-- A **semiframe isomorphism** between semiframes `α` and `β` is an order isomorphism `α ≃o β`
that both preserves and reflects the compatibility relation. -/
structure SemiframeIso (α β : Type*) [Semiframe α] [Semiframe β] extends α ≃o β where
  /-- Compatibility preservation and reflection. -/
  map_compat_iff' : ∀ {x y : α}, Semiframe.compat (toFun x) (toFun y) ↔ Semiframe.compat x y

namespace SemiframeIso

section Core

variable {α β γ δ : Type*} [Semiframe α] [Semiframe β] [Semiframe γ] [Semiframe δ]

/-- Forgetting `map_compat_iff'` from `PaperLib.SemiframeIso α β` to `α ≃o β` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : SemiframeIso α β → (α ≃o β))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for semiframe isomorphisms. -/
instance instEquivLike : EquivLike (SemiframeIso α β) α β where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `OrderIsoClass` instance for semiframe isomorphisms. -/
@[expose]
instance instOrderIsoClass : OrderIsoClass (SemiframeIso α β) α β where
  map_le_map_iff e := e.toRelIso.map_rel_iff

/-- Underlying order isomorphism `α ≃o β` of a semiframe isomorphism. -/
@[expose]
def toOrderIso (e : SemiframeIso α β) : α ≃o β := e.toRelIso

/-- Coercion of `e.toRelIso` agrees with `⇑e`. -/
@[simp] lemma coe_toRelIso (e : SemiframeIso α β) : ⇑e.toRelIso = e := rfl

/-- Coercion of `e.toOrderIso` agrees with `⇑e`. -/
@[simp] lemma coe_toOrderIso (e : SemiframeIso α β) : ⇑e.toOrderIso = e := rfl

/-- Evaluation of `PaperLib.SemiframeIso.mk e he` agrees with `e`. -/
@[simp] lemma coe_mk (e : α ≃o β)
    (he : ∀ {x y : α}, Semiframe.compat (e x) (e y) ↔ Semiframe.compat x y) :
    ⇑(SemiframeIso.mk e he) = e := rfl

/-- Extensionality for semiframe isomorphisms: equality holds iff pointwise evaluations agree. -/
@[ext] theorem ext {e₁ e₂ : SemiframeIso α β} (h : ∀ x : α, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A semiframe isomorphism preserves and reflects compatibility. -/
@[simp] theorem map_compat_iff (e : SemiframeIso α β) (x y : α) :
    Semiframe.compat (e x) (e y) ↔ Semiframe.compat x y :=
  e.map_compat_iff'

variable (α) in
/-- Identity semiframe isomorphism on `α`. -/
@[expose]
def refl : SemiframeIso α α :=
  ⟨OrderIso.refl α, Iff.rfl⟩

instance : Inhabited (SemiframeIso α α) := ⟨refl α⟩

/-- Applying `PaperLib.SemiframeIso.refl α` returns its argument unchanged. -/
@[simp] theorem refl_apply (x : α) : refl α x = x := rfl

/-- Inverse of a semiframe isomorphism. -/
@[expose]
def symm (e : SemiframeIso α β) : SemiframeIso β α where
  toRelIso := e.toRelIso.symm
  map_compat_iff' {y₁ y₂} := by
    have h₁ : e (e.toRelIso.symm y₁) = y₁ := e.toRelIso.apply_symm_apply y₁
    have h₂ : e (e.toRelIso.symm y₂) = y₂ := e.toRelIso.apply_symm_apply y₂
    calc Semiframe.compat (e.toRelIso.symm y₁) (e.toRelIso.symm y₂)
        ↔ Semiframe.compat (e (e.toRelIso.symm y₁)) (e (e.toRelIso.symm y₂)) :=
          (e.map_compat_iff (e.toRelIso.symm y₁) (e.toRelIso.symm y₂)).symm
      _ ↔ Semiframe.compat y₁ y₂ := by rw [h₁, h₂]

/-- Left inverse law `e.symm (e x) = x`. -/
@[simp] theorem symm_apply_apply (e : SemiframeIso α β) (x : α) : e.symm (e x) = x :=
  e.toRelIso.symm_apply_apply x

/-- Right inverse law `e (e.symm y) = y`. -/
@[simp] theorem apply_symm_apply (e : SemiframeIso α β) (y : β) : e (e.symm y) = y :=
  e.toRelIso.apply_symm_apply y

/-- Involution law `e.symm.symm = e`. -/
@[simp] theorem symm_symm (e : SemiframeIso α β) : e.symm.symm = e := rfl

/-- Compatibility preservation for `e.symm`. -/
theorem symm_map_compat_iff (e : SemiframeIso α β) (y₁ y₂ : β) :
    Semiframe.compat (e.symm y₁) (e.symm y₂) ↔ Semiframe.compat y₁ y₂ :=
  e.symm.map_compat_iff y₁ y₂

/-- Composition of semiframe isomorphisms. -/
@[expose]
def trans (e₁ : SemiframeIso α β) (e₂ : SemiframeIso β γ) : SemiframeIso α γ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_compat_iff' {x y} := by
    change Semiframe.compat (e₂ (e₁ x)) (e₂ (e₁ y)) ↔ Semiframe.compat x y
    rw [e₂.map_compat_iff, e₁.map_compat_iff]

/-- Applying `e₁.trans e₂` equals `e₂ (e₁ x)`. -/
@[simp] theorem trans_apply (e₁ : SemiframeIso α β) (e₂ : SemiframeIso β γ) (x : α) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left identity law for `PaperLib.SemiframeIso.trans`. -/
@[simp] theorem refl_trans (e : SemiframeIso α β) : (refl α).trans e = e :=
  ext fun _ ↦ rfl

/-- Right identity law for `PaperLib.SemiframeIso.trans`. -/
@[simp] theorem trans_refl (e : SemiframeIso α β) : e.trans (refl β) = e :=
  ext fun _ ↦ rfl

/-- Associativity of `PaperLib.SemiframeIso.trans`. -/
theorem trans_assoc (e₁ : SemiframeIso α β) (e₂ : SemiframeIso β γ) (e₃ : SemiframeIso γ δ) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Underlying `PaperLib.SemiframeHom` of a semiframe isomorphism. -/
@[expose]
def toSemiframeHom (e : SemiframeIso α β) : SemiframeHom α β where
  toFun := e
  map_sSup' := sSupHomClass.map_sSup e
  map_top' := TopHomClass.map_top e
  compat_of_map' h := (e.map_compat_iff _ _).mp h

/-- Coercion of `e.toSemiframeHom` agrees with `⇑e`. -/
@[simp] theorem coe_toSemiframeHom (e : SemiframeIso α β) : ⇑e.toSemiframeHom = e := rfl

/-- Converting a `PaperLib.SemiframeIso` to `PaperLib.SemiframeHom` is injective. -/
theorem toSemiframeHom_injective :
    Function.Injective (toSemiframeHom : SemiframeIso α β → SemiframeHom α β) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Every semiframe isomorphism preserves `⊥`. -/
theorem map_bot (e : SemiframeIso α β) : e ⊥ = ⊥ :=
  BotHomClass.map_bot e

/-- Every semiframe isomorphism preserves `⊤`. -/
theorem map_top (e : SemiframeIso α β) : e ⊤ = ⊤ :=
  TopHomClass.map_top e

/-- Every semiframe isomorphism preserves arbitrary suprema `sSup`. -/
theorem map_sSup (e : SemiframeIso α β) (S : Set α) : e (sSup S) = sSup (e '' S) :=
  sSupHomClass.map_sSup e S

/-- Left inverse composition law `e.symm.toSemiframeHom.comp e.toSemiframeHom = id`. -/
@[simp] theorem toSemiframeHom_symm_comp (e : SemiframeIso α β) :
    e.symm.toSemiframeHom.comp e.toSemiframeHom = SemiframeHom.id α := by
  ext x
  simp

/-- Right inverse composition law `e.toSemiframeHom.comp e.symm.toSemiframeHom = id`. -/
@[simp] theorem comp_toSemiframeHom_symm (e : SemiframeIso α β) :
    e.toSemiframeHom.comp e.symm.toSemiframeHom = SemiframeHom.id β := by
  ext y
  simp

/-- A bijective semiframe homomorphism that also preserves compatibility forward lifts to a
`PaperLib.SemiframeIso`. -/
@[expose]
noncomputable def ofBijective (f : SemiframeHom α β) (hf : Function.Bijective f)
    (hcompat : ∀ {x y : α}, Semiframe.compat x y → Semiframe.compat (f x) (f y)) :
    SemiframeIso α β where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {x y} := by
    change f x ≤ f y ↔ x ≤ y
    rw [← sup_eq_right, ← sup_eq_right, ← f.map_sup]
    exact hf.injective.eq_iff
  map_compat_iff' {x y} := ⟨fun h ↦ f.compat_of_map h, fun h ↦ hcompat h⟩

/-- Coercion of `PaperLib.SemiframeIso.ofBijective` agrees with the underlying homomorphism. -/
@[simp] theorem coe_ofBijective (f : SemiframeHom α β) (hf : Function.Bijective f)
    (hcompat : ∀ {x y : α}, Semiframe.compat x y → Semiframe.compat (f x) (f y)) :
    ⇑(ofBijective f hf hcompat) = f := rfl

/-- Underlying `PaperLib.SemiframeHom` of `PaperLib.SemiframeIso.ofBijective f ...` equals `f`. -/
@[simp] theorem toSemiframeHom_ofBijective (f : SemiframeHom α β) (hf : Function.Bijective f)
    (hcompat : ∀ {x y : α}, Semiframe.compat x y → Semiframe.compat (f x) (f y)) :
    (ofBijective f hf hcompat).toSemiframeHom = f := by
  ext x
  rfl

/-- Compatibility preservation cannot be omitted in `PaperLib.SemiframeIso.ofBijective`: there
exists a bijective `PaperLib.SemiframeHom` between finite semiframes on `Set (Fin 2)` that does
not preserve compatibility forward. -/
theorem exists_bijective_semiframeHom_not_map_compat :
    ∃ (S₁ S₂ : Semiframe (Set (Fin 2))) (f : @SemiframeHom (Set (Fin 2)) (Set (Fin 2)) S₁ S₂),
      Function.Bijective f ∧ ∃ x y : Set (Fin 2),
        @Semiframe.compat _ S₁ x y ∧ ¬ @Semiframe.compat _ S₂ (f x) (f y) := by
  let S₁ : Semiframe (Set (Fin 2)) :=
    { toCompleteLattice := (inferInstance : CompleteLattice (Set (Fin 2)))
      compatSet := {p | p.1.Nonempty ∧ p.2.Nonempty}
      compat_symm' h := ⟨h.2, h.1⟩
      compat_self_of_ne_bot' {s} hs := by
        have hne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hs
        exact ⟨hne, hne⟩
      compat_sSup_iff' s S := by
        change (s.Nonempty ∧ (sSup S).Nonempty) ↔ ∃ t ∈ S, s.Nonempty ∧ t.Nonempty
        simp only [Set.sSup_eq_sUnion]
        constructor
        · rintro ⟨hs, ⟨x, t, htS, hxt⟩⟩
          exact ⟨t, htS, hs, ⟨x, hxt⟩⟩
        · rintro ⟨t, htS, hs, ⟨x, hxt⟩⟩
          exact ⟨hs, ⟨x, t, htS, hxt⟩⟩ }
  let S₂ : Semiframe (Set (Fin 2)) := Semiframe.powerset (Fin 2)
  let f : @SemiframeHom (Set (Fin 2)) (Set (Fin 2)) S₁ S₂ :=
    @SemiframeHom.mk (Set (Fin 2)) (Set (Fin 2)) S₁ S₂
      { toFun := id
        map_sSup' S := by simp
        map_top' := rfl }
      (fun {x y} h ↦ by
        obtain ⟨a, ha⟩ := h
        exact ⟨⟨a, ha.1⟩, ⟨a, ha.2⟩⟩)
  refine ⟨S₁, S₂, f, Function.bijective_id, {0}, {1}, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ?_⟩
  change ¬ ({0} ∩ {1} : Set (Fin 2)).Nonempty
  simp

end Core

end SemiframeIso

end PaperLib
