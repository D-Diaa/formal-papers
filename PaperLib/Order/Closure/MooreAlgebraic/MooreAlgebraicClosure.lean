module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Closure
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.DirSupClosed
public import Mathlib.Order.ScottContinuity
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Moore Families, Algebraic Closure Operators, and Exchange Closures

This file develops the order-theoretic foundations of Moore families, algebraic (finitary)
closure operators, the Birkhoff–Frink representation theorem for algebraic lattices, and
Steinitz–MacLane exchange closure operators with finite and transfinite basis equicardinality.

## Main results

- `PaperLib.OrderTheory.ClosureModular.IsMooreFamily`,
  `PaperLib.OrderTheory.ClosureModular.MooreFamily`,
  `PaperLib.OrderTheory.ClosureModular.closureOperator_le_iff`, and
  `PaperLib.OrderTheory.ClosureModular.closureOpEquivMooreFamily`: the dual order isomorphism
  between closure operators on a complete lattice `α` and Moore families in `α`, together with the
  `CompleteLattice` structure on `c.Closeds` via `c.gi`.
- `PaperLib.OrderTheory.ClosureModular.IsAlgebraicClosureOp`,
  `PaperLib.OrderTheory.ClosureModular.isAlgebraicClosureOp_iff_map_sSup`,
  `PaperLib.OrderTheory.ClosureModular.isAlgebraicClosureOp_iff_dirSupClosed_isClosed`, and
  `PaperLib.OrderTheory.ClosureModular.isAlgebraicClosureOp_set_iff_finitary`: Scott-continuity,
  directed-supremum closure, and finitary characterizations of algebraic closure operators.
- `PaperLib.OrderTheory.ClosureModular.isCompactlyGenerated_closeds_of_isAlgebraic`,
  `PaperLib.OrderTheory.ClosureModular.birkhoffFrinkOrderIso`, and
  `PaperLib.OrderTheory.ClosureModular.birkhoffFrink_representation`: the Birkhoff–Frink theorem
  characterizing algebraic (compactly generated) complete lattices as lattices of closed sets
  of algebraic closure operators.
- `PaperLib.OrderTheory.ClosureModular.HasExchangeProperty`,
  `PaperLib.OrderTheory.ClosureModular.IsClosureIndep`,
  `PaperLib.OrderTheory.ClosureModular.IsClosureSpanning`,
  `PaperLib.OrderTheory.ClosureModular.IsClosureBasis`,
  `PaperLib.OrderTheory.ClosureModular.steinitz_card_le`,
  `PaperLib.OrderTheory.ClosureModular.exists_isClosureBasis_superset`, and
  `PaperLib.OrderTheory.ClosureModular.mk_eq_of_isClosureBasis`: the Steinitz exchange lemma,
  existence of bases extending any independent set, and cardinal equicardinality of bases.
- Non-vacuity and sharpness witnesses separating algebraic, non-algebraic, exchange, and
  non-exchange closure operators.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.OrderTheory.ClosureModular

/-! ### Scoped order instances on `ClosureOperator` and `ClosureOperator.Closeds` -/

/-- Pointwise partial order on closure operators, scoped to
`PaperLib.OrderTheory.ClosureModular`. -/
scoped instance instPartialOrderClosureOperator {α : Type*} [PartialOrder α] :
    PartialOrder (ClosureOperator α) :=
  PartialOrder.lift (fun c : ClosureOperator α ↦ (c : α → α)) DFunLike.coe_injective

theorem closureOperator_le_iff {α : Type*} [PartialOrder α] {c₁ c₂ : ClosureOperator α} :
    c₁ ≤ c₂ ↔ ∀ x : α, c₁ x ≤ c₂ x :=
  Iff.rfl

/-- Complete lattice structure on the closed elements `c.Closeds` lifted via `c.gi`,
scoped to `PaperLib.OrderTheory.ClosureModular`. -/
scoped instance instCompleteLatticeCloseds {α : Type*} [CompleteLattice α]
    (c : ClosureOperator α) : CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

@[scoped simp]
theorem coe_toCloseds {α : Type*} [PartialOrder α] (c : ClosureOperator α) (x : α) :
    ((c.toCloseds x : c.Closeds) : α) = c x :=
  rfl

@[scoped simp]
theorem coe_top_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α) :
    ((⊤ : c.Closeds) : α) = ⊤ :=
  rfl

@[scoped simp]
theorem coe_bot_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α) :
    ((⊥ : c.Closeds) : α) = c ⊥ :=
  rfl

@[scoped simp]
theorem coe_inf_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    (a b : c.Closeds) :
    ((a ⊓ b : c.Closeds) : α) = (a : α) ⊓ (b : α) :=
  rfl

@[scoped simp]
theorem coe_sup_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    (a b : c.Closeds) :
    ((a ⊔ b : c.Closeds) : α) = c ((a : α) ⊔ (b : α)) :=
  rfl

@[scoped simp]
theorem coe_sInf_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    (S : Set c.Closeds) :
    ((sInf S : c.Closeds) : α) = sInf ((↑) '' S) :=
  rfl

@[scoped simp]
theorem coe_sSup_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    (S : Set c.Closeds) :
    ((sSup S : c.Closeds) : α) = c (sSup ((↑) '' S)) :=
  rfl

@[scoped simp]
theorem coe_iInf_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    {ι : Sort*} (f : ι → c.Closeds) :
    ((⨅ i, f i : c.Closeds) : α) = ⨅ i, (f i : α) := by
  change sInf ((↑) '' Set.range f) = ⨅ i, (f i : α)
  rw [← Set.range_comp]
  rfl

@[scoped simp]
theorem coe_iSup_closeds {α : Type*} [CompleteLattice α] (c : ClosureOperator α)
    {ι : Sort*} (f : ι → c.Closeds) :
    ((⨆ i, f i : c.Closeds) : α) = c (⨆ i, (f i : α)) := by
  change c (sSup ((↑) '' Set.range f)) = c (⨆ i, (f i : α))
  rw [← Set.range_comp]
  rfl

/-! ### Part 1: Moore Families and Dual Order Isomorphism with Closure Operators -/

/-- A subset `F` of a complete lattice `α` is a *Moore family* if it is closed under arbitrary
infima. -/
def IsMooreFamily {α : Type*} [CompleteLattice α] (F : Set α) : Prop :=
  ∀ S : Set α, S ⊆ F → sInf S ∈ F

theorem isMooreFamily_def {α : Type*} [CompleteLattice α] (F : Set α) :
    IsMooreFamily F = (∀ S : Set α, S ⊆ F → sInf S ∈ F) := by
  rw [IsMooreFamily]

theorem isMooreFamily_iff {α : Type*} [CompleteLattice α] {F : Set α} :
    IsMooreFamily F ↔ ∀ S : Set α, S ⊆ F → sInf S ∈ F :=
  Iff.rfl

theorem IsMooreFamily.sInf_mem {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) {S : Set α} (hS : S ⊆ F) : sInf S ∈ F :=
  hF S hS

theorem IsMooreFamily.top_mem {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) : (⊤ : α) ∈ F := by
  simpa only [sInf_empty] using hF ∅ (Set.empty_subset F)

theorem IsMooreFamily.inf_mem {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) {a b : α} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F := by
  have hsub : ({a, b} : Set α) ⊆ F := Set.pair_subset ha hb
  simpa only [sInf_pair] using hF {a, b} hsub

theorem IsMooreFamily.iInf_mem {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) {ι : Sort*} {f : ι → α} (hf : ∀ i, f i ∈ F) :
    (⨅ i, f i) ∈ F := by
  have hsub : Set.range f ⊆ F := Set.range_subset_iff.mpr hf
  simpa only [sInf_range] using hF (Set.range f) hsub

theorem IsMooreFamily.inter {α : Type*} [CompleteLattice α] {F₁ F₂ : Set α}
    (h₁ : IsMooreFamily F₁) (h₂ : IsMooreFamily F₂) : IsMooreFamily (F₁ ∩ F₂) :=
  fun _ hS ↦ ⟨h₁ _ (hS.trans Set.inter_subset_left), h₂ _ (hS.trans Set.inter_subset_right)⟩

theorem IsMooreFamily.sInter {α : Type*} [CompleteLattice α] {ℱ : Set (Set α)}
    (hℱ : ∀ F ∈ ℱ, IsMooreFamily F) : IsMooreFamily (⋂₀ ℱ) :=
  fun _ hS F hF ↦ hℱ F hF _ (hS.trans (Set.sInter_subset_of_mem hF))

theorem IsMooreFamily.univ {α : Type*} [CompleteLattice α] :
    IsMooreFamily (Set.univ : Set α) :=
  fun _ _ ↦ Set.mem_univ _

/-- The closed elements of any closure operator on a complete lattice form a Moore family. -/
theorem isMooreFamily_isClosed {α : Type*} [CompleteLattice α] (c : ClosureOperator α) :
    IsMooreFamily {x : α | c.IsClosed x} :=
  fun _ hS ↦ c.sInf_isClosed hS

/-- The closure operator generated by a Moore family via `ClosureOperator.ofCompletePred`. -/
def IsMooreFamily.closureOperator {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) : ClosureOperator α :=
  ClosureOperator.ofCompletePred (· ∈ F) (fun S hS ↦ hF S hS)

@[simp]
theorem IsMooreFamily.isClosed_closureOperator_iff {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) {x : α} :
    hF.closureOperator.IsClosed x ↔ x ∈ F :=
  Iff.rfl

theorem IsMooreFamily.closureOperator_apply {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) (x : α) :
    hF.closureOperator x = sInf {y : α | y ∈ F ∧ x ≤ y} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro y ⟨hyF, hxy⟩
    exact hF.closureOperator.closure_min hxy (hF.isClosed_closureOperator_iff.mpr hyF)
  · exact sInf_le
      ⟨hF.isClosed_closureOperator_iff.mp (hF.closureOperator.isClosed_closure x),
        hF.closureOperator.le_closure x⟩

theorem IsMooreFamily.setOf_isClosed_closureOperator {α : Type*} [CompleteLattice α] {F : Set α}
    (hF : IsMooreFamily F) :
    {x : α | hF.closureOperator.IsClosed x} = F := by
  ext x
  exact hF.isClosed_closureOperator_iff

@[simp]
theorem closureOperator_isMooreFamily_isClosed {α : Type*} [CompleteLattice α]
    (c : ClosureOperator α) :
    (isMooreFamily_isClosed c).closureOperator = c :=
  ClosureOperator.ext_isClosed _ _ (fun _ ↦ Iff.rfl)

/-- The type of Moore families in a complete lattice `α`. -/
abbrev MooreFamily (α : Type*) [CompleteLattice α] :=
  { F : Set α // IsMooreFamily F }

theorem mooreFamily_def (α : Type*) [CompleteLattice α] :
    MooreFamily α = { F : Set α // IsMooreFamily F } :=
  rfl

theorem mooreFamily_le_iff {α : Type*} [CompleteLattice α] {F₁ F₂ : MooreFamily α} :
    F₁ ≤ F₂ ↔ (F₁ : Set α) ⊆ (F₂ : Set α) :=
  Iff.rfl

theorem mooreFamily_ext {α : Type*} [CompleteLattice α] {F₁ F₂ : MooreFamily α}
    (h : (F₁ : Set α) = (F₂ : Set α)) : F₁ = F₂ :=
  Subtype.ext h

/-- Pointwise comparison of closure operators is dual to inclusion of their closed-element
Moore families. -/
theorem closureOperator_le_iff_closed_subset {α : Type*} [CompleteLattice α]
    {c₁ c₂ : ClosureOperator α} :
    c₁ ≤ c₂ ↔ {x : α | c₂.IsClosed x} ⊆ {x : α | c₁.IsClosed x} := by
  constructor
  · intro h x hx
    rw [Set.mem_ofPred_eq, ClosureOperator.isClosed_iff_closure_le]
    exact (h x).trans hx.closure_eq.le
  · intro h x
    exact c₁.closure_min (c₂.le_closure x) (h (c₂.isClosed_closure x))

/-- The dual order isomorphism between closure operators on a complete lattice `α` and
Moore families in `α`. -/
def closureOpEquivMooreFamily (α : Type*) [CompleteLattice α] :
    ClosureOperator α ≃o (MooreFamily α)ᵒᵈ where
  toFun c := OrderDual.toDual ⟨{x : α | c.IsClosed x}, isMooreFamily_isClosed c⟩
  invFun F := (OrderDual.ofDual F).2.closureOperator
  left_inv c := closureOperator_isMooreFamily_isClosed c
  right_inv F := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact (OrderDual.ofDual F).2.setOf_isClosed_closureOperator
  map_rel_iff' {c₁ c₂} := by
    change {x : α | c₂.IsClosed x} ⊆ {x : α | c₁.IsClosed x} ↔ c₁ ≤ c₂
    exact closureOperator_le_iff_closed_subset.symm

theorem closureOpEquivMooreFamily_def (α : Type*) [CompleteLattice α] (c : ClosureOperator α) :
    closureOpEquivMooreFamily α c =
      OrderDual.toDual ⟨{x : α | c.IsClosed x}, isMooreFamily_isClosed c⟩ := by
  rw [closureOpEquivMooreFamily]
  rfl

@[simp]
theorem closureOpEquivMooreFamily_apply {α : Type*} [CompleteLattice α] (c : ClosureOperator α) :
    closureOpEquivMooreFamily α c =
      OrderDual.toDual ⟨{x : α | c.IsClosed x}, isMooreFamily_isClosed c⟩ :=
  closureOpEquivMooreFamily_def α c

@[simp]
theorem closureOpEquivMooreFamily_symm_apply {α : Type*} [CompleteLattice α]
    (F : (MooreFamily α)ᵒᵈ) :
    (closureOpEquivMooreFamily α).symm F = (OrderDual.ofDual F).2.closureOperator := by
  rw [closureOpEquivMooreFamily]
  rfl

theorem coe_ofDual_closureOpEquivMooreFamily {α : Type*} [CompleteLattice α]
    (c : ClosureOperator α) :
    ((OrderDual.ofDual (closureOpEquivMooreFamily α c) : MooreFamily α) : Set α) =
      {x : α | c.IsClosed x} := by
  rw [closureOpEquivMooreFamily_apply]
  rfl

/-! ### Part 2: Algebraic Closure Operators and the Birkhoff–Frink Theorem -/

/-- A closure operator on a complete lattice is *algebraic* (or *finitary*) if it is
Scott-continuous, i.e., preserves nonempty directed suprema. -/
def IsAlgebraicClosureOp {α : Type*} [CompleteLattice α] (c : ClosureOperator α) : Prop :=
  ScottContinuous c

theorem isAlgebraicClosureOp_def {α : Type*} [CompleteLattice α] (c : ClosureOperator α) :
    IsAlgebraicClosureOp c = ScottContinuous c := by
  rw [IsAlgebraicClosureOp]

@[simp]
theorem isAlgebraicClosureOp_iff {α : Type*} [CompleteLattice α] {c : ClosureOperator α} :
    IsAlgebraicClosureOp c ↔ ScottContinuous c :=
  Iff.rfl

theorem isAlgebraicClosureOp_id {α : Type*} [CompleteLattice α] :
    IsAlgebraicClosureOp (ClosureOperator.id α) :=
  ScottContinuous.id

/-- A closure operator on a complete lattice is algebraic if and only if it preserves suprema
of all nonempty directed subsets. -/
theorem isAlgebraicClosureOp_iff_map_sSup {α : Type*} [CompleteLattice α]
    {c : ClosureOperator α} :
    IsAlgebraicClosureOp c ↔
      ∀ ⦃D : Set α⦄, D.Nonempty → DirectedOn (· ≤ ·) D → c (sSup D) = sSup (c '' D) := by
  constructor
  · intro hc D hne hdir
    exact (hc hne hdir (isLUB_sSup D)).unique (isLUB_sSup (c '' D))
  · intro h D hne hdir a ha
    have ha' : a = sSup D := ha.unique (isLUB_sSup D)
    rw [ha', h hne hdir]
    exact isLUB_sSup (c '' D)

/-- A closure operator on a complete lattice is algebraic if and only if its Moore family of
closed elements is closed under nonempty directed suprema. -/
theorem isAlgebraicClosureOp_iff_dirSupClosed_isClosed {α : Type*} [CompleteLattice α]
    {c : ClosureOperator α} :
    IsAlgebraicClosureOp c ↔ DirSupClosed {x : α | c.IsClosed x} := by
  rw [isAlgebraicClosureOp_iff_map_sSup, dirSupClosed_iff_forall_sSup]
  constructor
  · intro hc D hsub hne hdir
    rw [Set.mem_ofPred_eq]
    apply c.isClosed_iff.mpr
    change c (sSup D) = sSup D
    rw [hc hne hdir]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [(hsub hx).closure_eq]
      exact hx
    · intro hy
      exact ⟨y, hy, (hsub hy).closure_eq⟩
  · intro hcl D hne hdir
    have hdir' : DirectedOn (· ≤ ·) (c '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨c z, ⟨z, hz, rfl⟩, c.monotone hxz, c.monotone hyz⟩
    have hsub' : c '' D ⊆ {x : α | c.IsClosed x} := by
      rintro _ ⟨x, _, rfl⟩
      exact c.isClosed_closure x
    have hsClosed : c.IsClosed (sSup (c '' D)) := hcl hsub' (hne.image c) hdir'
    apply le_antisymm
    · apply c.closure_min _ hsClosed
      refine sSup_le fun x hx ↦ ?_
      exact (c.le_closure x).trans (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact c.monotone (le_sSup hx)

/-- For an algebraic closure operator, nonempty directed suprema in `c.Closeds` agree with
suprema computed in the ambient complete lattice. -/
theorem IsAlgebraicClosureOp.coe_sSup_closeds_of_directed {α : Type*} [CompleteLattice α]
    {c : ClosureOperator α} (hc : IsAlgebraicClosureOp c)
    {D : Set c.Closeds} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ((sSup D : c.Closeds) : α) = sSup ((↑) '' D) := by
  rw [coe_sSup_closeds]
  have hcl : DirSupClosed {x : α | c.IsClosed x} :=
    isAlgebraicClosureOp_iff_dirSupClosed_isClosed.mp hc
  rw [dirSupClosed_iff_forall_sSup] at hcl
  have hsub : ((↑) '' D : Set α) ⊆ {x : α | c.IsClosed x} := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hdir' : DirectedOn (· ≤ ·) ((↑) '' D : Set α) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨d, hd, had, hbd⟩ := hdir a ha b hb
    exact ⟨d, ⟨d, hd, rfl⟩, had, hbd⟩
  exact (hcl hsub (hne.image _) hdir').closure_eq

/-- Private helper: every finite subset of a nonempty directed union is contained in a single
member of the family. -/
private theorem exists_mem_superset_finset_of_directed {X : Type*}
    {D : Set (Set X)} (hne : D.Nonempty) (hdir : DirectedOn (· ⊆ ·) D)
    (t : Finset X) (ht : (t : Set X) ⊆ ⋃₀ D) :
    ∃ u ∈ D, (t : Set X) ⊆ u := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, by simp⟩
  | @insert a t _ ih =>
    have ha : a ∈ ⋃₀ D := ht (by simp)
    obtain ⟨u₁, hu₁, hau₁⟩ := Set.mem_sUnion.mp ha
    have ht' : (t : Set X) ⊆ ⋃₀ D := by
      intro x hx
      exact ht (by simp [hx])
    obtain ⟨u₂, hu₂, htu₂⟩ := ih ht'
    obtain ⟨u, hu, hu₁u, hu₂u⟩ := hdir u₁ hu₁ u₂ hu₂
    refine ⟨u, hu, ?_⟩
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hxt
    · exact hu₁u hau₁
    · exact hu₂u (htu₂ hxt)

/-- A closure operator on a power set `Set X` is algebraic if and only if it is finitary:
membership in `c s` is always witnessed by a finite subset of `s`. -/
theorem isAlgebraicClosureOp_set_iff_finitary {X : Type*} {c : ClosureOperator (Set X)} :
    IsAlgebraicClosureOp c ↔
      ∀ (s : Set X) (x : X), x ∈ c s → ∃ t : Finset X, (t : Set X) ⊆ s ∧ x ∈ c (t : Set X) := by
  constructor
  · intro hc s x hx
    let D : Set (Set X) := {u : Set X | ∃ t : Finset X, (t : Set X) ⊆ s ∧ u = (t : Set X)}
    have hne : D.Nonempty := ⟨∅, ∅, by simp, by simp⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      classical
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      refine ⟨((t₁ ∪ t₂ : Finset X) : Set X), ⟨t₁ ∪ t₂, ?_, rfl⟩, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset ht₁ ht₂
      · exact Finset.coe_subset.mpr Finset.subset_union_left
      · exact Finset.coe_subset.mpr Finset.subset_union_right
    have hs : sSup D = s := by
      rw [Set.sSup_eq_sUnion]
      ext y
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        exact ht hy
      · intro hy
        refine ⟨({y} : Finset X), ⟨{y}, ?_, rfl⟩, by simp⟩
        simpa using Set.singleton_subset_iff.mpr hy
    have hmap : c s = sSup (c '' D) := by
      rw [← hs]
      exact (isAlgebraicClosureOp_iff_map_sSup.mp hc) hne hdir
    rw [hmap, Set.sSup_eq_sUnion] at hx
    obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hxt⟩ := Set.mem_sUnion.mp hx
    exact ⟨t, ht, hxt⟩
  · intro hfin
    rw [isAlgebraicClosureOp_iff_dirSupClosed_isClosed, dirSupClosed_iff_forall_sSup]
    intro D hsub hne hdir
    rw [Set.mem_ofPred_eq, ClosureOperator.isClosed_iff_closure_le, Set.sSup_eq_sUnion]
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hfin (⋃₀ D) x hx
    obtain ⟨u, hu, htu⟩ := exists_mem_superset_finset_of_directed hne hdir t ht
    have hxu : x ∈ u := by
      rw [← (hsub hu).closure_eq]
      exact c.monotone htu hxt
    exact Set.mem_sUnion.mpr ⟨u, hu, hxu⟩

/-- Union-over-finite-subsets formula for algebraic closure operators on power sets. -/
theorem closure_eq_iUnion_finset {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) (s : Set X) :
    c s = ⋃ (t : Finset X) (_ : (t : Set X) ⊆ s), c (t : Set X) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · exact isAlgebraicClosureOp_set_iff_finitary.mp hc s x
  · rintro ⟨t, ht, hxt⟩
    exact c.monotone ht hxt

/-! ### Birkhoff–Frink Algebraic Lattice Theorem -/

/-- If `c` is an algebraic closure operator on a complete lattice `L`, then the image
`c.toCloseds k` of every compact element `k : L` is compact in `c.Closeds`. -/
theorem isCompactElement_toCloseds_of_isAlgebraic {L : Type*} [CompleteLattice L]
    {c : ClosureOperator L} (hc : IsAlgebraicClosureOp c)
    {k : L} (hk : IsCompactElement k) :
    IsCompactElement (c.toCloseds k) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hk ⊢
  intro D hne hdir hle
  have hle' : k ≤ sSup ((↑) '' D) := by
    have h1 : c k ≤ ((sSup D : c.Closeds) : L) := hle
    rw [hc.coe_sSup_closeds_of_directed hne hdir] at h1
    exact (c.le_closure k).trans h1
  have hdir' : DirectedOn (· ≤ ·) ((↑) '' D : Set L) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨d, hd, had, hbd⟩ := hdir a ha b hb
    exact ⟨d, ⟨d, hd, rfl⟩, had, hbd⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hkd⟩ := hk ((↑) '' D) (hne.image _) hdir' hle'
  exact ⟨d, hd, d.2.closure_le_iff.mpr hkd⟩

/-- Forward Birkhoff–Frink theorem (general form): if `L` is a compactly generated complete lattice
and `c` is an algebraic closure operator on `L`, then `c.Closeds` is compactly generated. -/
theorem isCompactlyGenerated_closeds_of_isAlgebraic {L : Type*} [CompleteLattice L]
    [IsCompactlyGenerated L] {c : ClosureOperator L} (hc : IsAlgebraicClosureOp c) :
    IsCompactlyGenerated c.Closeds := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨S, hScomp, hSsup⟩ := IsCompactlyGenerated.exists_sSup_eq (a : L)
  refine ⟨c.toCloseds '' S, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact isCompactElement_toCloseds_of_isAlgebraic hc (hScomp k hk)
  · have hsup : sSup (c.toCloseds '' S) = a := by
      apply Subtype.ext
      rw [coe_sSup_closeds]
      have himg : ((↑) '' (c.toCloseds '' S) : Set L) = c '' S := by
        ext x
        simp
      rw [himg]
      apply le_antisymm
      · apply c.closure_min _ a.2
        refine sSup_le ?_
        rintro _ ⟨k, hk, rfl⟩
        exact c.closure_min (hSsup ▸ le_sSup hk) a.2
      · rw [← hSsup]
        have hle : sSup S ≤ sSup (c '' S) :=
          sSup_le fun k hk ↦ (c.le_closure k).trans (le_sSup (Set.mem_image_of_mem c hk))
        exact hle.trans (c.le_closure _)
    rw [← hsup]
    exact isLUB_sSup _

/-- Every finite set is a compact element in the power-set lattice `Set X`. -/
theorem isCompactElement_finset_coe {X : Type*} (t : Finset X) :
    IsCompactElement (t : Set X) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro D hne hdir hle
  rw [Set.sSup_eq_sUnion] at hle
  exact exists_mem_superset_finset_of_directed hne hdir t hle

/-- For an algebraic closure operator `c` on `Set X`, the closure of every finite set is compact
in `c.Closeds`. -/
theorem isCompactElement_toCloseds_finset {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) (t : Finset X) :
    IsCompactElement (c.toCloseds (t : Set X)) :=
  isCompactElement_toCloseds_of_isAlgebraic hc (isCompactElement_finset_coe t)

/-- Forward Birkhoff–Frink theorem on power sets: for every algebraic closure operator `c` on
`Set X`, the lattice of closed sets `c.Closeds` is compactly generated. -/
theorem isCompactlyGenerated_closeds_set {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) :
    IsCompactlyGenerated c.Closeds :=
  isCompactlyGenerated_closeds_of_isAlgebraic hc

/-- In the lattice of closed sets of an algebraic closure operator on `Set X`, the compact
elements are precisely the closures of finite subsets. -/
theorem isCompactElement_closeds_set_iff {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) {a : c.Closeds} :
    IsCompactElement a ↔ ∃ t : Finset X, c.toCloseds (t : Set X) = a := by
  constructor
  · intro ha
    let D : Set c.Closeds :=
      {d : c.Closeds | ∃ t : Finset X, (t : Set X) ⊆ (a : Set X) ∧ d = c.toCloseds (t : Set X)}
    have hne : D.Nonempty := ⟨c.toCloseds (∅ : Finset X), ∅, by simp, rfl⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      classical
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      refine ⟨c.toCloseds ((t₁ ∪ t₂ : Finset X) : Set X), ⟨t₁ ∪ t₂, ?_, rfl⟩, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset ht₁ ht₂
      · exact c.monotone (Finset.coe_subset.mpr Finset.subset_union_left)
      · exact c.monotone (Finset.coe_subset.mpr Finset.subset_union_right)
    have hle : a ≤ sSup D := by
      change (a : Set X) ⊆ ((sSup D : c.Closeds) : Set X)
      rw [hc.coe_sSup_closeds_of_directed hne hdir, Set.sSup_eq_sUnion]
      intro x hx
      refine Set.mem_sUnion.mpr ⟨c ({x} : Finset X), ?_, c.le_closure _ (by simp)⟩
      refine ⟨c.toCloseds ({x} : Finset X), ⟨{x}, ?_, rfl⟩, rfl⟩
      simpa using Set.singleton_subset_iff.mpr hx
    rw [isCompactElement_iff_le_of_directed_sSup_le] at ha
    obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := ha D hne hdir hle
    exact ⟨t, le_antisymm (a.2.closure_le_iff.mpr ht) hat⟩
  · rintro ⟨t, rfl⟩
    exact isCompactElement_toCloseds_finset hc t

/-! #### Converse Birkhoff–Frink Representation via Compact Ideals -/

/-- A subset `I` of the compact elements of a complete lattice `L` is a *compact ideal* if it
contains `⊥`, is downward closed, and is closed under binary suprema. -/
def IsCompactIdeal {L : Type*} [CompleteLattice L] (I : Set {k : L // IsCompactElement k}) :
    Prop :=
  (⟨⊥, IsCompactElement.bot⟩ : {k : L // IsCompactElement k}) ∈ I ∧
  (∀ ⦃k₁ k₂ : {k : L // IsCompactElement k}⦄, k₁ ≤ k₂ → k₂ ∈ I → k₁ ∈ I) ∧
  (∀ ⦃k₁ : {k : L // IsCompactElement k}⦄, k₁ ∈ I →
    ∀ ⦃k₂ : {k : L // IsCompactElement k}⦄, k₂ ∈ I →
      (⟨(k₁ : L) ⊔ (k₂ : L), k₁.2.sup k₂.2⟩ : {k : L // IsCompactElement k}) ∈ I)

theorem isCompactIdeal_def {L : Type*} [CompleteLattice L]
    (I : Set {k : L // IsCompactElement k}) :
    IsCompactIdeal I =
      ((⟨⊥, IsCompactElement.bot⟩ : {k : L // IsCompactElement k}) ∈ I ∧
      (∀ ⦃k₁ k₂ : {k : L // IsCompactElement k}⦄, k₁ ≤ k₂ → k₂ ∈ I → k₁ ∈ I) ∧
      (∀ ⦃k₁ : {k : L // IsCompactElement k}⦄, k₁ ∈ I →
        ∀ ⦃k₂ : {k : L // IsCompactElement k}⦄, k₂ ∈ I →
          (⟨(k₁ : L) ⊔ (k₂ : L), k₁.2.sup k₂.2⟩ : {k : L // IsCompactElement k}) ∈ I)) := by
  rw [IsCompactIdeal]

/-- The compact ideals of a complete lattice `L` form a Moore family on the power set of its
compact elements. -/
theorem isMooreFamily_isCompactIdeal (L : Type*) [CompleteLattice L] :
    IsMooreFamily {I : Set {k : L // IsCompactElement k} | IsCompactIdeal I} := by
  intro 𝒮 h𝒮
  rw [Set.mem_ofPred_eq, Set.sInf_eq_sInter]
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    exact (h𝒮 hI).1
  · intro k₁ k₂ hle hk₂ I hI
    exact (h𝒮 hI).2.1 hle (hk₂ I hI)
  · intro k₁ hk₁ k₂ hk₂ I hI
    exact (h𝒮 hI).2.2 (hk₁ I hI) (hk₂ I hI)

/-- The canonical algebraic closure operator generating compact ideals on the compact elements
of a complete lattice `L`. -/
def compactIdealClosure (L : Type*) [CompleteLattice L] :
    ClosureOperator (Set {k : L // IsCompactElement k}) :=
  (isMooreFamily_isCompactIdeal L).closureOperator

@[simp]
theorem isClosed_compactIdealClosure_iff {L : Type*} [CompleteLattice L]
    {I : Set {k : L // IsCompactElement k}} :
    (compactIdealClosure L).IsClosed I ↔ IsCompactIdeal I :=
  Iff.rfl

/-- The compact-ideal closure operator is algebraic (its closed sets are closed under nonempty
directed unions). -/
theorem isAlgebraicClosureOp_compactIdealClosure (L : Type*) [CompleteLattice L] :
    IsAlgebraicClosureOp (compactIdealClosure L) := by
  rw [isAlgebraicClosureOp_iff_dirSupClosed_isClosed, dirSupClosed_iff_forall_sSup]
  intro D hsub hne hdir
  rw [Set.mem_ofPred_eq, isClosed_compactIdealClosure_iff, Set.sSup_eq_sUnion]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨I, hI⟩ := hne
    exact Set.mem_sUnion.mpr ⟨I, hI, (hsub hI).1⟩
  · intro k₁ k₂ hle hk₂
    obtain ⟨I, hI, hk₂I⟩ := Set.mem_sUnion.mp hk₂
    exact Set.mem_sUnion.mpr ⟨I, hI, (hsub hI).2.1 hle hk₂I⟩
  · intro k₁ hk₁ k₂ hk₂
    obtain ⟨I₁, hI₁, hk₁I₁⟩ := Set.mem_sUnion.mp hk₁
    obtain ⟨I₂, hI₂, hk₂I₂⟩ := Set.mem_sUnion.mp hk₂
    obtain ⟨I, hI, hI₁I, hI₂I⟩ := hdir I₁ hI₁ I₂ hI₂
    exact Set.mem_sUnion.mpr ⟨I, hI, (hsub hI).2.2 (hI₁I hk₁I₁) (hI₂I hk₂I₂)⟩

private theorem isCompactIdeal_principal {L : Type*} [CompleteLattice L] (x : L) :
    IsCompactIdeal {k : {k : L // IsCompactElement k} | (k : L) ≤ x} :=
  ⟨bot_le, fun _ _ hle h ↦ le_trans hle h, fun _ h₁ _ h₂ ↦ sup_le h₁ h₂⟩

private theorem principal_sSup_eq_of_isCompactIdeal {L : Type*} [CompleteLattice L]
    {I : Set {k : L // IsCompactElement k}} (hI : IsCompactIdeal I) :
    {k : {k : L // IsCompactElement k} | (k : L) ≤ sSup ((↑) '' I)} = I := by
  ext k
  constructor
  · intro hk
    have hne : ((↑) '' I : Set L).Nonempty := ⟨⊥, ⟨⊥, IsCompactElement.bot⟩, hI.1, rfl⟩
    have hdir : DirectedOn (· ≤ ·) ((↑) '' I : Set L) := by
      rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩
      exact ⟨(k₁ : L) ⊔ (k₂ : L), ⟨⟨(k₁ : L) ⊔ (k₂ : L), k₁.2.sup k₂.2⟩, hI.2.2 hk₁ hk₂, rfl⟩,
        le_sup_left, le_sup_right⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, hkm⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le (k : L)).mp k.2 _ hne hdir hk
    exact hI.2.1 hkm hm
  · intro hk
    exact le_sSup ⟨k, hk, rfl⟩

/-- Converse Birkhoff–Frink representation (explicit order isomorphism): every compactly generated
complete lattice `L` is order-isomorphic to the lattice of closed sets of the algebraic closure
operator `compactIdealClosure L` on its compact elements. -/
def birkhoffFrinkOrderIso (L : Type*) [CompleteLattice L] [IsCompactlyGenerated L] :
    L ≃o (compactIdealClosure L).Closeds where
  toFun x := ⟨{k : {k : L // IsCompactElement k} | (k : L) ≤ x}, isCompactIdeal_principal x⟩
  invFun I := sSup ((↑) '' (I : Set {k : L // IsCompactElement k}))
  left_inv x := by
    change sSup ((↑) '' {k : {k : L // IsCompactElement k} | (k : L) ≤ x}) = x
    have hset : ((↑) '' {k : {k : L // IsCompactElement k} | (k : L) ≤ x} : Set L) =
        {c : L | IsCompactElement c ∧ c ≤ x} := by
      ext c
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨a, ha, hax, rfl⟩
        exact ⟨ha, hax⟩
      · rintro ⟨hc, hcx⟩
        exact ⟨c, hc, hcx, rfl⟩
    rw [hset]
    exact sSup_compact_le_eq x
  right_inv I := by
    apply Subtype.ext
    exact principal_sSup_eq_of_isCompactIdeal I.2
  map_rel_iff' {x y} := by
    change {k : {k : L // IsCompactElement k} | (k : L) ≤ x} ⊆
        {k : {k : L // IsCompactElement k} | (k : L) ≤ y} ↔ x ≤ y
    constructor
    · intro h
      rw [le_iff_forall_isCompactElement]
      intro k hk hkx
      exact h (a := ⟨k, hk⟩) hkx
    · intro hxy k hkx
      exact hkx.trans hxy

@[simp]
theorem coe_birkhoffFrinkOrderIso_apply {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L]
    (x : L) :
    ((birkhoffFrinkOrderIso L x : (compactIdealClosure L).Closeds) :
      Set {k : L // IsCompactElement k}) =
      {k : {k : L // IsCompactElement k} | (k : L) ≤ x} := by
  rw [birkhoffFrinkOrderIso]
  rfl

@[simp]
theorem birkhoffFrinkOrderIso_symm_apply {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L]
    (I : (compactIdealClosure L).Closeds) :
    (birkhoffFrinkOrderIso L).symm I = sSup ((↑) '' (I : Set {k : L // IsCompactElement k})) := by
  rw [birkhoffFrinkOrderIso]
  rfl

/-- Birkhoff–Frink representation theorem: every compactly generated complete lattice is
order-isomorphic to the lattice of closed sets of an algebraic closure operator on a power set. -/
theorem birkhoffFrink_representation (L : Type*) [CompleteLattice L] [IsCompactlyGenerated L] :
    ∃ c : ClosureOperator (Set {k : L // IsCompactElement k}),
      IsAlgebraicClosureOp c ∧ Nonempty (L ≃o c.Closeds) :=
  ⟨compactIdealClosure L, isAlgebraicClosureOp_compactIdealClosure L,
    ⟨birkhoffFrinkOrderIso L⟩⟩

/-! ### Part 3: Steinitz–MacLane Exchange Closure Operators and Equicardinality of Bases -/

/-- A closure operator `c` on `Set X` satisfies the *Steinitz–MacLane exchange property* if
whenever `x ∈ c (insert y s)` and `x ∉ c s`, then `y ∈ c (insert x s)`. -/
def HasExchangeProperty {X : Type*} (c : ClosureOperator (Set X)) : Prop :=
  ∀ (s : Set X) (x y : X), x ∈ c (insert y s) → x ∉ c s → y ∈ c (insert x s)

theorem hasExchangeProperty_def {X : Type*} (c : ClosureOperator (Set X)) :
    HasExchangeProperty c =
      (∀ (s : Set X) (x y : X), x ∈ c (insert y s) → x ∉ c s → y ∈ c (insert x s)) := by
  rw [HasExchangeProperty]

theorem hasExchangeProperty_iff {X : Type*} {c : ClosureOperator (Set X)} :
    HasExchangeProperty c ↔
      ∀ (s : Set X) (x y : X), x ∈ c (insert y s) → x ∉ c s → y ∈ c (insert x s) :=
  Iff.rfl

theorem hasExchangeProperty_id {X : Type*} :
    HasExchangeProperty (ClosureOperator.id (Set X)) := by
  intro s x y hxy hx
  simp only [ClosureOperator.id_apply, Set.mem_insert_iff] at hxy hx ⊢
  rcases hxy with rfl | hxs
  · exact Or.inl rfl
  · exact (hx hxs).elim

/-- A subset `I` is *independent* with respect to a closure operator `c` if no element of `I`
lies in the closure of the remaining elements. -/
def IsClosureIndep {X : Type*} (c : ClosureOperator (Set X)) (I : Set X) : Prop :=
  ∀ x ∈ I, x ∉ c (I \ {x})

theorem isClosureIndep_def {X : Type*} (c : ClosureOperator (Set X)) (I : Set X) :
    IsClosureIndep c I = (∀ x ∈ I, x ∉ c (I \ {x})) := by
  rw [IsClosureIndep]

theorem isClosureIndep_iff {X : Type*} {c : ClosureOperator (Set X)} {I : Set X} :
    IsClosureIndep c I ↔ ∀ x ∈ I, x ∉ c (I \ {x}) :=
  Iff.rfl

/-- A subset `S` is *spanning* (or *generating*) for `c` if its closure is `Set.univ`. -/
def IsClosureSpanning {X : Type*} (c : ClosureOperator (Set X)) (S : Set X) : Prop :=
  c S = Set.univ

theorem isClosureSpanning_def {X : Type*} (c : ClosureOperator (Set X)) (S : Set X) :
    IsClosureSpanning c S = (c S = Set.univ) := by
  rw [IsClosureSpanning]

@[simp]
theorem isClosureSpanning_iff {X : Type*} {c : ClosureOperator (Set X)} {S : Set X} :
    IsClosureSpanning c S ↔ c S = Set.univ :=
  Iff.rfl

/-- A subset `B` is a *basis* for `c` if it is both independent and spanning. -/
def IsClosureBasis {X : Type*} (c : ClosureOperator (Set X)) (B : Set X) : Prop :=
  IsClosureIndep c B ∧ IsClosureSpanning c B

theorem isClosureBasis_def {X : Type*} (c : ClosureOperator (Set X)) (B : Set X) :
    IsClosureBasis c B = (IsClosureIndep c B ∧ IsClosureSpanning c B) := by
  rw [IsClosureBasis]

@[simp]
theorem isClosureBasis_iff {X : Type*} {c : ClosureOperator (Set X)} {B : Set X} :
    IsClosureBasis c B ↔ IsClosureIndep c B ∧ IsClosureSpanning c B :=
  Iff.rfl

theorem isClosureIndep_empty {X : Type*} (c : ClosureOperator (Set X)) :
    IsClosureIndep c ∅ :=
  fun _ h ↦ h.elim

theorem IsClosureIndep.subset {X : Type*} {c : ClosureOperator (Set X)} {I J : Set X}
    (hI : IsClosureIndep c I) (hJI : J ⊆ I) : IsClosureIndep c J :=
  fun x hx hxmem ↦ hI x (hJI hx) (c.monotone (Set.sdiff_subset_sdiff_left hJI) hxmem)

theorem IsClosureSpanning.superset {X : Type*} {c : ClosureOperator (Set X)} {S T : Set X}
    (hS : IsClosureSpanning c S) (hST : S ⊆ T) : IsClosureSpanning c T :=
  Set.eq_univ_of_univ_subset (hS ▸ c.monotone hST)

/-- Under the exchange property, adjoining an element `x ∉ c I` to an independent set `I`
preserves independence. -/
theorem IsClosureIndep.insert_of_notMem_closure {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {I : Set X} {x : X}
    (hI : IsClosureIndep c I) (hx : x ∉ c I) :
    IsClosureIndep c (insert x I) := by
  have hxI : x ∉ I := fun h ↦ hx (c.le_closure I h)
  intro y hy hycl
  rcases Set.mem_insert_iff.mp hy with rfl | hyI
  · rw [Set.insert_sdiff_self_of_notMem hxI] at hycl
    exact hx hycl
  · have hyx : y ≠ x := fun h ↦ hxI (h ▸ hyI)
    have hdiff : insert x I \ {y} = insert x (I \ {y}) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hzI, hzy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzI, hzy⟩
      · rintro (rfl | ⟨hzI, hzy⟩)
        · exact ⟨Or.inl rfl, hyx.symm⟩
        · exact ⟨Or.inr hzI, hzy⟩
    rw [hdiff] at hycl
    have hynot : y ∉ c (I \ {y}) := hI y hyI
    have hxmem : x ∈ c (insert y (I \ {y})) := hex (I \ {y}) y x hycl hynot
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hyI] at hxmem
    exact hx hxmem

/-- Insertion characterization of independence under the exchange property. -/
theorem isClosureIndep_insert_iff {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {I : Set X} {x : X}
    (hI : IsClosureIndep c I) (hxI : x ∉ I) :
    IsClosureIndep c (insert x I) ↔ x ∉ c I := by
  constructor
  · intro hins
    have h := hins x (Set.mem_insert x I)
    rwa [Set.insert_sdiff_self_of_notMem hxI] at h
  · exact hI.insert_of_notMem_closure hex

/-- Under the exchange property, bases are precisely the inclusion-maximal independent sets. -/
theorem isClosureBasis_iff_maximal_indep {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {B : Set X} :
    IsClosureBasis c B ↔ Maximal (IsClosureIndep c) B := by
  constructor
  · rintro ⟨hBind, hBspan⟩
    refine ⟨hBind, fun J hJind hBJ x hxJ ↦ ?_⟩
    by_contra hxB
    have hsub : B ⊆ J \ {x} := fun y hyB ↦ ⟨hBJ hyB, fun hyx ↦ hxB (hyx ▸ hyB)⟩
    have hxcl : x ∈ c (J \ {x}) := by
      have : x ∈ c B := by rw [hBspan]; trivial
      exact c.monotone hsub this
    exact hJind x hxJ hxcl
  · intro hmax
    refine ⟨hmax.prop, ?_⟩
    rw [isClosureSpanning_iff, Set.eq_univ_iff_forall]
    intro x
    by_contra hx
    have hxB : x ∉ B := fun h ↦ hx (c.le_closure B h)
    have hins : IsClosureIndep c (insert x B) := hmax.prop.insert_of_notMem_closure hex hx
    exact hxB (hmax.le_of_ge hins (Set.subset_insert x B) (Set.mem_insert x B))

/-- For an algebraic closure operator, independence has finite character: a set is independent
if and only if all of its finite subsets are independent. -/
theorem isClosureIndep_iff_finset_of_isAlgebraic {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) {I : Set X} :
    IsClosureIndep c I ↔ ∀ t : Finset X, (t : Set X) ⊆ I → IsClosureIndep c (t : Set X) := by
  constructor
  · intro hI t ht
    exact hI.subset ht
  · intro hfin x hxI hxcl
    classical
    obtain ⟨t, ht, hxt⟩ := isAlgebraicClosureOp_set_iff_finitary.mp hc (I \ {x}) x hxcl
    have hxtnot : x ∉ t := fun h ↦ (ht h).2 rfl
    have ht'sub : ((insert x t : Finset X) : Set X) ⊆ I := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hxI (ht.trans Set.sdiff_subset)
    have hind : IsClosureIndep c ((insert x t : Finset X) : Set X) := hfin (insert x t) ht'sub
    have hdiff : ((insert x t : Finset X) : Set X) \ {x} = (t : Set X) := by
      rw [Finset.coe_insert, Set.insert_sdiff_self_of_notMem]
      exact hxtnot
    exact hind x (by simp) (by rwa [hdiff])

/-- For an algebraic closure operator, the union of a chain of independent sets is independent. -/
theorem isClosureIndep_sUnion_of_chain {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) {C : Set (Set X)}
    (hchain : IsChain (· ⊆ ·) C) (hC : ∀ s ∈ C, IsClosureIndep c s) :
    IsClosureIndep c (⋃₀ C) := by
  rw [isClosureIndep_iff_finset_of_isAlgebraic hc]
  intro t ht
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [Set.sUnion_empty, Set.subset_empty_iff] at ht
    rw [ht]
    exact isClosureIndep_empty c
  · obtain ⟨s, hs, hts⟩ :=
      exists_mem_superset_finset_of_directed hne hchain.directedOn t ht
    exact (hC s hs).subset hts

/-! #### Steinitz Exchange Lemma and Equicardinality of Finite Bases -/

/-- Explicit element-replacement step of the Steinitz exchange lemma: if `I` is independent,
`I ⊆ c S`, and `x ∈ I \ S`, then some element `y ∈ S \ I` can be replaced by `x` without
shrinking `c S`. -/
theorem steinitz_replace {X : Type*} [DecidableEq X] {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {I S : Finset X}
    (hI : IsClosureIndep c (I : Set X)) (hIS : (I : Set X) ⊆ c (S : Set X))
    {x : X} (hxI : x ∈ I) (hxS : x ∉ S) :
    ∃ y ∈ S, y ∉ I ∧
      c (S : Set X) ⊆ c (((insert x (S.erase y) : Finset X) : Set X)) := by
  classical
  let A : Finset X := S ∩ I
  let B : Finset X := S \ I
  let P : Finset (Finset X) :=
    B.powerset.filter fun B' ↦ x ∈ c (((A ∪ B' : Finset X) : Set X))
  have hAB : A ∪ B = S := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_inter S I
  have hBP : B ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    rw [hAB]
    exact hIS hxI
  obtain ⟨B', hB'P, hB'min⟩ := Finset.exists_min_image P Finset.card ⟨B, hBP⟩
  have hB'sub : B' ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hB'P).1
  have hxB' : x ∈ c (((A ∪ B' : Finset X) : Set X)) := (Finset.mem_filter.mp hB'P).2
  have hxA : x ∉ c (A : Set X) := by
    have hAsub : (A : Set X) ⊆ (I : Set X) \ {x} := by
      intro z hz
      have hzSI := Finset.mem_inter.mp hz
      exact ⟨hzSI.2, fun hzx ↦ hxS (hzx ▸ hzSI.1)⟩
    exact fun h ↦ hI x hxI (c.monotone hAsub h)
  have hB'ne : B'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp only [Finset.union_empty] at hxB'
    exact hxA hxB'
  obtain ⟨y, hyB'⟩ := hB'ne
  have hyB : y ∈ B := hB'sub hyB'
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hyB).1
  have hyI : y ∉ I := (Finset.mem_sdiff.mp hyB).2
  have hxerase : x ∉ c (((A ∪ B'.erase y : Finset X) : Set X)) := by
    intro hmem
    have heraseP : B'.erase y ∈ P :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset y B').trans hB'sub), hmem⟩
    have hle := hB'min (B'.erase y) heraseP
    have hlt : (B'.erase y).card < B'.card := Finset.card_erase_lt_of_mem hyB'
    omega
  have hins_eq :
      insert y (((A ∪ B'.erase y : Finset X) : Set X)) = ((A ∪ B' : Finset X) : Set X) := by
    ext z
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (rfl | hzA | ⟨_, hzB'⟩)
      · exact Or.inr hyB'
      · exact Or.inl hzA
      · exact Or.inr hzB'
    · rintro (hzA | hzB')
      · exact Or.inr (Or.inl hzA)
      · by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr (Or.inr ⟨hzy, hzB'⟩)
  rw [← hins_eq] at hxB'
  have hycl : y ∈ c (insert x (((A ∪ B'.erase y : Finset X) : Set X))) :=
    hex _ x y hxB' hxerase
  have hsub_erase :
      insert x (((A ∪ B'.erase y : Finset X) : Set X)) ⊆
        ((insert x (S.erase y) : Finset X) : Set X) := by
    intro z hz
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_erase] at hz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase]
    rcases hz with rfl | hzA | ⟨hzy, hzB'⟩
    · exact Or.inl rfl
    · have hzSI := Finset.mem_inter.mp hzA
      exact Or.inr ⟨fun hzy ↦ hyI (hzy ▸ hzSI.2), hzSI.1⟩
    · exact Or.inr ⟨hzy, (Finset.mem_sdiff.mp (hB'sub hzB')).1⟩
  have hyin : y ∈ c (((insert x (S.erase y) : Finset X) : Set X)) :=
    c.monotone hsub_erase hycl
  refine ⟨y, hyS, hyI, ?_⟩
  apply c.closure_min _ (c.isClosed_closure _)
  intro z hzS
  by_cases hzy : z = y
  · exact hzy ▸ hyin
  · exact c.le_closure _ (by simp [hzy, hzS])

/-- Full finite Steinitz exchange lemma: if `I` is independent and `I ⊆ c S`, then there exists
a subset `T ⊆ S` disjoint from `I` with `(I ∪ T).card = S.card` and `c S ⊆ c (I ∪ T)`. -/
theorem steinitz_exchange {X : Type*} [DecidableEq X] {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {I S : Finset X}
    (hI : IsClosureIndep c (I : Set X)) (hIS : (I : Set X) ⊆ c (S : Set X)) :
    ∃ T : Finset X, T ⊆ S ∧ Disjoint I T ∧ (I ∪ T).card = S.card ∧
      c (S : Set X) ⊆ c (((I ∪ T : Finset X) : Set X)) := by
  suffices h : ∀ n (S : Finset X), (I \ S).card = n → (I : Set X) ⊆ c (S : Set X) →
      ∃ T : Finset X, T ⊆ S ∧ Disjoint I T ∧ (I ∪ T).card = S.card ∧
        c (S : Set X) ⊆ c (((I ∪ T : Finset X) : Set X)) from
    h (I \ S).card S rfl hIS
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hIsubS : I ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    refine ⟨S \ I, Finset.sdiff_subset, Finset.disjoint_sdiff, ?_, ?_⟩
    · rw [Finset.union_sdiff_of_subset hIsubS]
    · rw [Finset.union_sdiff_of_subset hIsubS]
  | succ n ih =>
    intro S hcard hIS'
    have hne : (I \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    obtain ⟨y, hyS, hyI, hrepl⟩ := steinitz_replace hex hI hIS' hxI hxS
    let S' : Finset X := insert x (S.erase y)
    have hxerase : x ∉ S.erase y := fun h ↦ hxS (Finset.mem_of_mem_erase h)
    have hS'card : S'.card = S.card := by
      simp only [S', Finset.card_insert_of_notMem hxerase, Finset.card_erase_of_mem hyS]
      exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨y, hyS⟩)
    have hsdiff_eq : I \ S' = (I \ S).erase x := by
      ext z
      simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · rintro ⟨hzI, hzx, hzyS⟩
        refine ⟨hzx, hzI, fun hzS ↦ ?_⟩
        exact hzyS (fun hzy ↦ hyI (hzy ▸ hzI)) hzS
      · rintro ⟨hzx, hzI, hzS⟩
        exact ⟨hzI, hzx, fun _ hzS' ↦ hzS hzS'⟩
    have hcard' : (I \ S').card = n := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hx, hcard]
      rfl
    obtain ⟨T, hTS', hdisj, hTcard, hTcl⟩ := ih S' hcard' (hIS'.trans hrepl)
    have hTS : T ⊆ S := by
      intro z hzT
      have hzS' : z ∈ insert x (S.erase y) := hTS' hzT
      rcases Finset.mem_insert.mp hzS' with rfl | hzErase
      · exact (Finset.disjoint_left.mp hdisj hxI hzT).elim
      · exact Finset.mem_of_mem_erase hzErase
    exact ⟨T, hTS, hdisj, hTcard.trans hS'card, hrepl.trans hTcl⟩

/-- Steinitz Exchange Theorem (finite cardinality bound): if `c` has the exchange property,
`I` is independent, and `I ⊆ c S` for finite sets `I, S`, then `I.card ≤ S.card`. -/
theorem steinitz_card_le {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {I S : Finset X}
    (hI : IsClosureIndep c (I : Set X)) (hIS : (I : Set X) ⊆ c (S : Set X)) :
    I.card ≤ S.card := by
  classical
  obtain ⟨T, _, _, hcard, _⟩ := steinitz_exchange hex hI hIS
  exact (Finset.card_le_card Finset.subset_union_left).trans hcard.le

/-- Equicardinality of finite bases: under the exchange property, any two finite bases have
the same cardinality. -/
theorem card_eq_of_isClosureBasis {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {B₁ B₂ : Finset X}
    (hB₁ : IsClosureBasis c (B₁ : Set X)) (hB₂ : IsClosureBasis c (B₂ : Set X)) :
    B₁.card = B₂.card := by
  apply le_antisymm
  · exact steinitz_card_le hex hB₁.1 (hB₂.2 ▸ Set.subset_univ _)
  · exact steinitz_card_le hex hB₂.1 (hB₁.2 ▸ Set.subset_univ _)

/-! #### Existence and General Cardinal Equicardinality of Bases -/

/-- Basis extension theorem: for an algebraic exchange closure operator, every independent set
extends to a basis. -/
theorem exists_isClosureBasis_superset {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) (hex : HasExchangeProperty c)
    {I : Set X} (hI : IsClosureIndep c I) :
    ∃ B : Set X, I ⊆ B ∧ IsClosureBasis c B := by
  obtain ⟨B, hIB, hmax⟩ := zorn_subset_nonempty {J : Set X | IsClosureIndep c J}
    (fun C hC hchain _ ↦
      ⟨⋃₀ C, isClosureIndep_sUnion_of_chain hc hchain hC, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    I hI
  exact ⟨B, hIB, (isClosureBasis_iff_maximal_indep hex).mpr hmax⟩

/-- Every algebraic exchange closure operator admits a basis. -/
theorem exists_isClosureBasis {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) (hex : HasExchangeProperty c) :
    ∃ B : Set X, IsClosureBasis c B := by
  obtain ⟨B, _, hB⟩ := exists_isClosureBasis_superset hc hex (isClosureIndep_empty c)
  exact ⟨B, hB⟩

/-- Private helper: if one basis is finite, any other basis is also finite. -/
private theorem finite_of_isClosureBasis_of_finite {X : Type*} {c : ClosureOperator (Set X)}
    (hex : HasExchangeProperty c) {B₁ B₂ : Set X}
    (hB₁ : IsClosureBasis c B₁) (hB₂ : IsClosureBasis c B₂) (hfin : B₁.Finite) :
    B₂.Finite := by
  by_contra hinf
  have hB₂inf : B₂.Infinite := hinf
  let F₁ : Finset X := hfin.toFinset
  obtain ⟨F₂, hF₂sub, hF₂card⟩ := hB₂inf.exists_subset_card_eq (F₁.card + 1)
  have hF₁span : c (F₁ : Set X) = Set.univ := by
    have hsp : c B₁ = Set.univ := hB₁.2
    simpa only [F₁, Set.Finite.coe_toFinset] using hsp
  have hle : F₂.card ≤ F₁.card :=
    steinitz_card_le hex (hB₂.1.subset hF₂sub) (hF₁span ▸ Set.subset_univ _)
  omega

/-- Private helper: cardinal comparison between two infinite bases of an algebraic closure
operator. -/
private theorem mk_le_mk_of_infinite_basis {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) {B₁ B₂ : Set X}
    (hB₁ : IsClosureBasis c B₁) (hB₂ : IsClosureBasis c B₂) (hB₂inf : B₂.Infinite) :
    Cardinal.mk B₁ ≤ Cardinal.mk B₂ := by
  have hchoose : ∀ b : B₂, ∃ t : Finset X, (t : Set X) ⊆ B₁ ∧ (b : X) ∈ c (t : Set X) := by
    intro b
    have hb : (b : X) ∈ c B₁ := by rw [hB₁.2]; trivial
    exact isAlgebraicClosureOp_set_iff_finitary.mp hc B₁ b hb
  choose F hFsub hFmem using hchoose
  have hB₁sub : B₁ ⊆ ⋃ b : B₂, (F b : Set X) := by
    let U : Set X := ⋃ b : B₂, (F b : Set X)
    have hB₂U : B₂ ⊆ c U := by
      intro x hx
      exact c.monotone (Set.subset_iUnion (fun b : B₂ ↦ (F b : Set X)) ⟨x, hx⟩) (hFmem ⟨x, hx⟩)
    have hcU : c U = Set.univ := by
      have h1 : c B₂ ⊆ c U := c.closure_min hB₂U (c.isClosed_closure U)
      rw [hB₂.2] at h1
      exact Set.eq_univ_of_univ_subset h1
    intro a haB₁
    by_contra haU
    have hUsub : U ⊆ B₁ \ {a} := by
      intro y hyU
      obtain ⟨b, hyFb⟩ := Set.mem_iUnion.mp hyU
      exact ⟨hFsub b hyFb, fun hya ↦ haU (hya ▸ hyU)⟩
    have haCl : a ∈ c (B₁ \ {a}) := by
      have : a ∈ c U := by rw [hcU]; trivial
      exact c.monotone hUsub this
    exact hB₁.1 a haB₁ haCl
  calc
    Cardinal.mk B₁ ≤ Cardinal.mk (⋃ b : B₂, (F b : Set X) : Set X) :=
      Cardinal.mk_le_mk_of_subset hB₁sub
    _ ≤ Cardinal.mk B₂ * ⨆ b : B₂, Cardinal.mk (F b : Set X) :=
      Cardinal.mk_iUnion_le (fun b : B₂ ↦ (F b : Set X))
    _ ≤ Cardinal.mk B₂ * Cardinal.aleph0 := by
      gcongr
      refine ciSup_le' fun b ↦ ?_
      exact (Cardinal.lt_aleph0_of_finite (F b : Set X)).le
    _ = Cardinal.mk B₂ := by
      have hinf : Cardinal.aleph0 ≤ Cardinal.mk B₂ := by
        rw [Cardinal.aleph0_le_mk_iff]
        exact Set.infinite_coe_iff.mpr hB₂inf
      exact Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero

/-- General cardinal equicardinality of bases: for an algebraic exchange closure operator on
any type `X`, any two bases have the same cardinality. -/
theorem mk_eq_of_isClosureBasis {X : Type*} {c : ClosureOperator (Set X)}
    (hc : IsAlgebraicClosureOp c) (hex : HasExchangeProperty c)
    {B₁ B₂ : Set X} (hB₁ : IsClosureBasis c B₁) (hB₂ : IsClosureBasis c B₂) :
    Cardinal.mk B₁ = Cardinal.mk B₂ := by
  by_cases hfin₁ : B₁.Finite
  · have hfin₂ : B₂.Finite := finite_of_isClosureBasis_of_finite hex hB₁ hB₂ hfin₁
    have hcard : hfin₁.toFinset.card = hfin₂.toFinset.card := by
      apply card_eq_of_isClosureBasis hex
      · simpa only [Set.Finite.coe_toFinset] using hB₁
      · simpa only [Set.Finite.coe_toFinset] using hB₂
    have hm₁ : Cardinal.mk B₁ = (hfin₁.toFinset.card : Cardinal) := by
      have heq : (hfin₁.toFinset : Set X) = B₁ := hfin₁.coe_toFinset
      rw [← Cardinal.mk_coe_finset (s := hfin₁.toFinset)]
      exact congrArg (fun s : Set X ↦ Cardinal.mk s) heq.symm
    have hm₂ : Cardinal.mk B₂ = (hfin₂.toFinset.card : Cardinal) := by
      have heq : (hfin₂.toFinset : Set X) = B₂ := hfin₂.coe_toFinset
      rw [← Cardinal.mk_coe_finset (s := hfin₂.toFinset)]
      exact congrArg (fun s : Set X ↦ Cardinal.mk s) heq.symm
    rw [hm₁, hm₂, hcard]
  · have hinf₂ : B₂.Infinite := by
      intro hfin₂
      exact hfin₁ (finite_of_isClosureBasis_of_finite hex hB₂ hB₁ hfin₂)
    exact le_antisymm
      (mk_le_mk_of_infinite_basis hc hB₁ hB₂ hinf₂)
      (mk_le_mk_of_infinite_basis hc hB₂ hB₁ hfin₁)

/-! ### Part 4: Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness: `ClosureOperator.id (Set (Fin 2))` is an algebraic exchange closure
operator with a basis of cardinality `2`. -/
private theorem witness_id_fin2 :
    IsAlgebraicClosureOp (ClosureOperator.id (Set (Fin 2))) ∧
    HasExchangeProperty (ClosureOperator.id (Set (Fin 2))) ∧
    IsClosureBasis (ClosureOperator.id (Set (Fin 2)))
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∧
    (Finset.univ : Finset (Fin 2)).card = 2 := by
  refine ⟨isAlgebraicClosureOp_id, hasExchangeProperty_id, ⟨?_, ?_⟩, by decide⟩
  · intro x _ hx
    simp at hx
  · simp [isClosureSpanning_iff]

/-- Explicit nontrivial Moore family on `Set (Fin 3)` consisting of subsets where `{0, 1}`
forces `2`. -/
def fin3ImplicationFamily : Set (Set (Fin 3)) :=
  {s : Set (Fin 3) | (0 : Fin 3) ∈ s → (1 : Fin 3) ∈ s → (2 : Fin 3) ∈ s}

theorem fin3ImplicationFamily_def :
    fin3ImplicationFamily =
      {s : Set (Fin 3) | (0 : Fin 3) ∈ s → (1 : Fin 3) ∈ s → (2 : Fin 3) ∈ s} := by
  rw [fin3ImplicationFamily]

theorem isMooreFamily_fin3ImplicationFamily : IsMooreFamily fin3ImplicationFamily := by
  intro 𝒮 h𝒮 h0 h1
  rw [Set.sInf_eq_sInter] at h0 h1 ⊢
  intro s hs
  exact h𝒮 hs (h0 s hs) (h1 s hs)

/-- Sharpness witness: `fin3ImplicationFamily` is a proper nontrivial Moore family on
`Set (Fin 3)` whose induced closure operator is algebraic (`Fin 3` is finite) yet fails
the Steinitz–MacLane exchange property. -/
private theorem witness_fin3_nontrivial_nonExchange :
    let c := isMooreFamily_fin3ImplicationFamily.closureOperator
    fin3ImplicationFamily ≠ Set.univ ∧
    c {(0 : Fin 3), 1} = Set.univ ∧
    c {(0 : Fin 3)} = {(0 : Fin 3)} ∧
    IsAlgebraicClosureOp c ∧
    ¬ HasExchangeProperty c := by
  dsimp only
  set c := isMooreFamily_fin3ImplicationFamily.closureOperator
  have h0_mem : ({(0 : Fin 3)} : Set (Fin 3)) ∈ fin3ImplicationFamily := by
    intro _ h1
    simp at h1
  have h02_mem : ({(0 : Fin 3), 2} : Set (Fin 3)) ∈ fin3ImplicationFamily := by
    intro _ h1
    simp at h1
  have hc0 : c {(0 : Fin 3)} = {(0 : Fin 3)} :=
    (isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff.mpr h0_mem).closure_eq
  have hc02 : c {(0 : Fin 3), 2} = {(0 : Fin 3), 2} :=
    (isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff.mpr h02_mem).closure_eq
  have hc01 : c {(0 : Fin 3), 1} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have h01_cl : c.IsClosed (c {(0 : Fin 3), 1}) := c.isClosed_closure _
    have h01_mem : c {(0 : Fin 3), 1} ∈ fin3ImplicationFamily :=
      isMooreFamily_fin3ImplicationFamily.isClosed_closureOperator_iff.mp h01_cl
    have h0in : (0 : Fin 3) ∈ c {(0 : Fin 3), 1} := c.le_closure _ (by simp)
    have h1in : (1 : Fin 3) ∈ c {(0 : Fin 3), 1} := c.le_closure _ (by simp)
    have h2in : (2 : Fin 3) ∈ c {(0 : Fin 3), 1} := h01_mem h0in h1in
    fin_cases z
    · exact h0in
    · exact h1in
    · exact h2in
  have hne : fin3ImplicationFamily ≠ Set.univ := by
    intro h
    have hmem : ({(0 : Fin 3), 1} : Set (Fin 3)) ∈ fin3ImplicationFamily := by
      rw [h]; trivial
    have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3)) := hmem (by simp) (by simp)
    simp at h2
  have halg : IsAlgebraicClosureOp c := by
    rw [isAlgebraicClosureOp_set_iff_finitary]
    intro s x hx
    exact ⟨(Set.toFinite s).toFinset, by simp, by simpa using hx⟩
  have hnotex : ¬ HasExchangeProperty c := by
    intro hex
    have h2in : (2 : Fin 3) ∈ c (insert (1 : Fin 3) {(0 : Fin 3)}) := by
      have : insert (1 : Fin 3) ({(0 : Fin 3)} : Set (Fin 3)) = {(0 : Fin 3), 1} := by
        ext z; simp [or_comm]
      rw [this, hc01]
      trivial
    have h2not : (2 : Fin 3) ∉ c {(0 : Fin 3)} := by
      rw [hc0]
      simp
    have h1in : (1 : Fin 3) ∈ c (insert (2 : Fin 3) {(0 : Fin 3)}) :=
      hex {(0 : Fin 3)} 2 1 h2in h2not
    have : insert (2 : Fin 3) ({(0 : Fin 3)} : Set (Fin 3)) = {(0 : Fin 3), 2} := by
      ext z; simp [or_comm]
    rw [this, hc02] at h1in
    simp at h1in
  exact ⟨hne, hc01, hc0, halg, hnotex⟩

/-- The family of finite subsets of `ℕ` together with `Set.univ`: a Moore family whose closure
operator is non-algebraic. -/
def finiteOrUnivNatFamily : Set (Set ℕ) :=
  {s : Set ℕ | s.Finite ∨ s = Set.univ}

theorem finiteOrUnivNatFamily_def :
    finiteOrUnivNatFamily = {s : Set ℕ | s.Finite ∨ s = Set.univ} := by
  rw [finiteOrUnivNatFamily]

theorem isMooreFamily_finiteOrUnivNatFamily : IsMooreFamily finiteOrUnivNatFamily := by
  intro 𝒮 h𝒮
  rw [Set.sInf_eq_sInter]
  by_cases hall : ∀ s ∈ 𝒮, s = Set.univ
  · right
    ext n
    simp only [Set.mem_sInter, Set.mem_univ, iff_true]
    intro s hs
    rw [hall s hs]
    trivial
  · push Not at hall
    obtain ⟨s, hs, hsne⟩ := hall
    have hsfin : s.Finite := (h𝒮 hs).resolve_right hsne
    left
    exact hsfin.subset (Set.sInter_subset_of_mem hs)

/-- Sharpness witness: the Moore closure operator `s ↦ if s.Finite then s else Set.univ` on
`Set ℕ` is a genuine closure operator that is NOT algebraic. -/
private theorem witness_nat_nonAlgebraic :
    let c := isMooreFamily_finiteOrUnivNatFamily.closureOperator
    (∀ s : Set ℕ, s.Finite → c s = s) ∧
    (∀ s : Set ℕ, s.Infinite → c s = Set.univ) ∧
    ¬ IsAlgebraicClosureOp c := by
  dsimp only
  set c := isMooreFamily_finiteOrUnivNatFamily.closureOperator
  have hfin : ∀ s : Set ℕ, s.Finite → c s = s := by
    intro s hs
    exact (isMooreFamily_finiteOrUnivNatFamily.isClosed_closureOperator_iff.mpr
      (Or.inl hs)).closure_eq
  have hinf : ∀ s : Set ℕ, s.Infinite → c s = Set.univ := by
    intro s hs
    have hcl : c s ∈ finiteOrUnivNatFamily :=
      isMooreFamily_finiteOrUnivNatFamily.isClosed_closureOperator_iff.mp (c.isClosed_closure s)
    rcases hcl with hcsfin | hcsuniv
    · exact (hs (hcsfin.subset (c.le_closure s))).elim
    · exact hcsuniv
  refine ⟨hfin, hinf, ?_⟩
  intro halg
  let posNat : Set ℕ := {n : ℕ | 0 < n}
  have hpos_inf : posNat.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1) ?_ ?_
    · intro a b hab
      exact Nat.succ.inj hab
    · intro n
      exact Nat.succ_pos n
  have h0in : (0 : ℕ) ∈ c posNat := by
    rw [hinf posNat hpos_inf]
    trivial
  obtain ⟨t, ht, h0t⟩ := isAlgebraicClosureOp_set_iff_finitary.mp halg posNat 0 h0in
  rw [hfin (t : Set ℕ) t.finite_toSet] at h0t
  exact Nat.lt_irrefl 0 (ht h0t)

end PaperLib.OrderTheory.ClosureModular
