module

public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.FixedPoints
public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Topology.Order.ScottLawson

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Bourbaki–Witt, Pataraia, Kleene, and Bekić Fixed-Point Theorems

This module develops order-theoretic fixed-point theory on chain-complete and directed-complete
partial orders (ccpos and dcpos), unifying the Bourbaki–Witt theorem (without Zorn's lemma),
Pataraia's lemma and fixed-point theorem, Kleene `ω`-Scott-continuous iteration, and Bekić's
bisection lemma with concrete witnesses on `Set ℕ` and `Set ℕ × Set ℕ`. All proofs use
standard Lean axioms (and the `CompletePartialOrder` Pataraia constructions use no choice).

## Main definitions

* `PaperLib.Order.FixedPoint.IsInflationary`,
  `PaperLib.Order.FixedPoint.IsDeflationary`: inflationary and deflationary self-maps.
* `PaperLib.Order.FixedPoint.chainCompletePartialOrderOfIsChainComplete`:
  `ChainCompletePartialOrder` structure induced by `Order.IsChainComplete`.
* `PaperLib.Order.FixedPoint.monotoneInflationarySet`,
  `PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO`,
  `PaperLib.Order.FixedPoint.pataraiaGreatestInflationary`: greatest monotone
  inflationary endomap on a `CompletePartialOrder` (choice-free) and on a dcpo.
* `PaperLib.Order.FixedPoint.pataraiaLfp`,
  `PaperLib.Order.FixedPoint.pataraiaGfp`: monotone least and greatest fixed-point
  operators on pointed dcpos and co-pointed co-dcpos.
* `PaperLib.Order.FixedPoint.kleeneIter`,
  `PaperLib.Order.FixedPoint.kleeneChain`,
  `PaperLib.Order.FixedPoint.orderHomDirectedSup`: Kleene iterates `f^[n] ⊥`, ascending
  `ω`-chain, and pointwise directed supremum of order homomorphisms.
* `PaperLib.Order.FixedPoint.bekicParamSnd`,
  `PaperLib.Order.FixedPoint.bekicSndLfp`,
  `PaperLib.Order.FixedPoint.bekicReducedFst` (and symmetric `bekicParamFst`,
  `bekicFstLfp`, `bekicReducedSnd`): parameterized slice, inner least fixed-point, and reduced
  endomaps for Bekić bisection.

## Main results

* `PaperLib.Order.FixedPoint.bourbakiWitt_inflationary_fixedPoint`,
  `PaperLib.Order.FixedPoint.bourbakiWitt_inflationary_fixedPoint_of_isChainComplete`,
  `PaperLib.Order.FixedPoint.bourbakiWitt_deflationary_fixedPoint`: Bourbaki–Witt
  fixed-point theorems above or below a base point.
* `PaperLib.Order.FixedPoint.bourbakiWitt_inflationary_leastFixedPoint_above`,
  `PaperLib.Order.FixedPoint.bourbakiWitt_deflationary_greatestFixedPoint_below`:
  least pre-fixed / fixed point above `a` and dual greatest post-fixed / fixed point below `a`
  for monotone maps (with `Order.IsChainComplete` variants).
* `PaperLib.Order.FixedPoint.isGreatest_pataraiaGreatestInflationaryCPO`,
  `PaperLib.Order.FixedPoint.pataraiaGreatestInflationaryCPO_common_fixedPoint`,
  `PaperLib.Order.FixedPoint.isGreatest_pataraiaGreatestInflationary`,
  `PaperLib.Order.FixedPoint.pataraia_common_fixedPoint`: Pataraia's lemma showing the
  greatest monotone inflationary endomap yields common fixed points.
* `PaperLib.Order.FixedPoint.pataraia_monotone_cpo_leastFixedPoint`,
  `PaperLib.Order.FixedPoint.pataraia_monotone_dcpo_leastFixedPoint`,
  `PaperLib.Order.FixedPoint.pataraia_monotone_dcpo_greatestFixedPoint`: Pataraia's
  least and greatest fixed-point theorems (choice-free on `CompletePartialOrder`), with
  induction (`pataraiaLfp_induction`), rolling (`pataraiaLfp_comp`, `pataraiaGfp_comp`), and
  Knaster–Tarski comparison (`pataraiaLfp_le_pataraiaGfp`).
* `PaperLib.Order.FixedPoint.kleene_leastFixedPoint_eq_dirSup`,
  `PaperLib.Order.FixedPoint.isLeast_kleene_ωSup`,
  `PaperLib.Order.FixedPoint.kleene_leastFixedPoint_eq_ωSup`,
  `PaperLib.Order.FixedPoint.pataraiaLfp_directedSup_scottContinuous`: Kleene's
  `ω`-chain fixed-point theorem and Scott continuity of `pataraiaLfp`.
* `PaperLib.Order.FixedPoint.bekic_simultaneous_leastFixedPoint`,
  `PaperLib.Order.FixedPoint.bekic_simultaneous_leastFixedPoint_symm`,
  `PaperLib.Order.FixedPoint.bekic_scottContinuous_kleene`: Bekić's mutual-recursion
  bisection lemma and its Scott-continuous / Kleene iteration corollary.

## References

* N. Bourbaki, *Sur le théorème de Zorn*, Archiv der Mathematik (1949), doi:10.1007/bf02036949.
* E. Witt, *Beweisstudien zum Satz von M. Zorn. Herrn Erhard. Schmidt zum 75. Geburtstag
  gewidmet*, Mathematische Nachrichten (1950), doi:10.1002/mana.3210040138.
* M. H. Escardó, *Joins in the Frame of Nuclei*, Applied Categorical Structures (2003),
  doi:10.1023/a:1023555514029.
* S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952.
* H. Bekić, *Definable operations in general algebras, and the theory of automata and
  flowcharts*, in *Programming Languages and Their Definition*, Lecture Notes in Computer
  Science, Springer Berlin Heidelberg, 1984, doi:10.1007/BFb0048939, Zbl 0548.68004.
* [G. Markowsky, *Chain-complete posets and directed sets with applications*][markowsky1976],
  Algebra Universalis (1976), doi:10.1007/bf02485815.

## Tags

Bourbaki–Witt theorem, Pataraia theorem, Kleene fixed-point theorem, Bekić lemma, dcpo, ccpo
-/

public section

namespace PaperLib.Order.FixedPoint

open Function Set

/-! ### Inflationary and Deflationary Maps -/

/-- A self-map `f : α → α` on a type with `≤` is *inflationary* (extensive) if `x ≤ f x` for
every `x`. -/
def IsInflationary {α : Type*} [LE α] (f : α → α) : Prop :=
  ∀ x, x ≤ f x

/-- A self-map `f : α → α` on a type with `≤` is *deflationary* (intensive) if `f x ≤ x` for
every `x`. -/
def IsDeflationary {α : Type*} [LE α] (f : α → α) : Prop :=
  ∀ x, f x ≤ x

section InflationaryAPI

variable {α : Type*}

/-- Definitional unfolding of `IsInflationary`. -/
theorem isInflationary_def [LE α] (f : α → α) : IsInflationary f = ∀ x, x ≤ f x := by
  rfl

/-- Equivalence characterization of `IsInflationary`. -/
theorem isInflationary_iff [LE α] {f : α → α} : IsInflationary f ↔ ∀ x, x ≤ f x := by
  rfl

/-- An inflationary map satisfies `x ≤ f x` at every `x`. -/
theorem IsInflationary.le_apply [LE α] {f : α → α} (hf : IsInflationary f) (x : α) : x ≤ f x :=
  hf x

/-- The identity map is inflationary on any preorder. -/
theorem isInflationary_id [Preorder α] : IsInflationary (id : α → α) :=
  fun _ ↦ le_rfl

/-- Composition of two inflationary maps is inflationary. -/
theorem IsInflationary.comp [Preorder α] {f g : α → α}
    (hf : IsInflationary f) (hg : IsInflationary g) : IsInflationary (f ∘ g) :=
  fun x ↦ le_trans (hg x) (hf (g x))

/-- Every finite iterate of an inflationary map is inflationary. -/
theorem IsInflationary.iterate [Preorder α] {f : α → α}
    (hf : IsInflationary f) (n : ℕ) : IsInflationary (f^[n]) := by
  induction n with
  | zero => exact isInflationary_id
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact le_trans (ih x) (hf (f^[n] x))

/-- Definitional unfolding of `IsDeflationary`. -/
theorem isDeflationary_def [LE α] (f : α → α) : IsDeflationary f = ∀ x, f x ≤ x := by
  rfl

/-- Equivalence characterization of `IsDeflationary`. -/
theorem isDeflationary_iff [LE α] {f : α → α} : IsDeflationary f ↔ ∀ x, f x ≤ x := by
  rfl

/-- A deflationary map satisfies `f x ≤ x` at every `x`. -/
theorem IsDeflationary.apply_le [LE α] {f : α → α} (hf : IsDeflationary f) (x : α) : f x ≤ x :=
  hf x

/-- The identity map is deflationary on any preorder. -/
theorem isDeflationary_id [Preorder α] : IsDeflationary (id : α → α) :=
  fun _ ↦ le_rfl

/-- Composition of two deflationary maps is deflationary. -/
theorem IsDeflationary.comp [Preorder α] {f g : α → α}
    (hf : IsDeflationary f) (hg : IsDeflationary g) : IsDeflationary (f ∘ g) :=
  fun x ↦ le_trans (hf (g x)) (hg x)

/-- Every finite iterate of a deflationary map is deflationary. -/
theorem IsDeflationary.iterate [Preorder α] {f : α → α}
    (hf : IsDeflationary f) (n : ℕ) : IsDeflationary (f^[n]) := by
  induction n with
  | zero => exact isDeflationary_id
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact le_trans (hf (f^[n] x)) (ih x)

/-- A dualized map on `αᵒᵈ` is inflationary iff the original map is deflationary. -/
theorem isInflationary_toDual_iff [LE α] {f : α → α} :
    IsInflationary (fun x : αᵒᵈ ↦ OrderDual.toDual (f (OrderDual.ofDual x))) ↔
      IsDeflationary f :=
  ⟨fun h x ↦ h (OrderDual.toDual x), fun h x ↦ h (OrderDual.ofDual x)⟩

/-- A dualized map on `αᵒᵈ` is deflationary iff the original map is inflationary. -/
theorem isDeflationary_toDual_iff [LE α] {f : α → α} :
    IsDeflationary (fun x : αᵒᵈ ↦ OrderDual.toDual (f (OrderDual.ofDual x))) ↔
      IsInflationary f :=
  ⟨fun h x ↦ h (OrderDual.toDual x), fun h x ↦ h (OrderDual.ofDual x)⟩

end InflationaryAPI

/-! ### Section 1: Bourbaki–Witt Fixed-Point Theorem -/

/-- **Bourbaki–Witt Fixed-Point Theorem**: On any chain-complete partial order `α`, every
inflationary self-map `f : α → α` has a fixed point `x ≥ a` above any base element `a : α`.
The fixed point is obtained directly as the supremum of the minimal admissible chain
`ChainCompletePartialOrder.bot a f`, without invoking Zorn's lemma. -/
theorem bourbakiWitt_inflationary_fixedPoint {α : Type*} [ChainCompletePartialOrder α]
    (a : α) {f : α → α} (hf : IsInflationary f) :
    ∃ x : α, a ≤ x ∧ Function.IsFixedPt f x := by
  let c : NonemptyChain α :=
    ⟨ChainCompletePartialOrder.bot a f,
      ⟨a, (ChainCompletePartialOrder.bot_isAdmissible hf).base_isLeast.1⟩,
      ChainCompletePartialOrder.IsExtremePt.bot_isChain hf⟩
  let x : α := ChainCompletePartialOrder.cSup c
  refine ⟨x, ChainCompletePartialOrder.le_cSup c a
    (ChainCompletePartialOrder.bot_isAdmissible hf).base_isLeast.1, ?_⟩
  have hx_mem : x ∈ ChainCompletePartialOrder.bot a f :=
    (ChainCompletePartialOrder.bot_isAdmissible hf).cSup_mem c subset_rfl
  exact le_antisymm
    (ChainCompletePartialOrder.le_cSup c (f x) (ChainCompletePartialOrder.map_mem_bot hf hx_mem))
    (hf x)

/-- When `f` is both inflationary and monotone on a chain-complete partial order, the
Bourbaki–Witt fixed point above `a` is simultaneously the least pre-fixed point and the least
fixed point in `Set.Ici a`. -/
theorem bourbakiWitt_inflationary_leastFixedPoint_above {α : Type*}
    [ChainCompletePartialOrder α] (a : α) {f : α → α}
    (hf_infl : IsInflationary f) (hf_mono : Monotone f) :
    ∃ x : α, a ≤ x ∧ Function.IsFixedPt f x ∧
      IsLeast {y : α | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : α | a ≤ y ∧ Function.IsFixedPt f y} x := by
  let c : NonemptyChain α :=
    ⟨ChainCompletePartialOrder.bot a f,
      ⟨a, (ChainCompletePartialOrder.bot_isAdmissible hf_infl).base_isLeast.1⟩,
      ChainCompletePartialOrder.IsExtremePt.bot_isChain hf_infl⟩
  let x : α := ChainCompletePartialOrder.cSup c
  have ha_le : a ≤ x :=
    ChainCompletePartialOrder.le_cSup c a
      (ChainCompletePartialOrder.bot_isAdmissible hf_infl).base_isLeast.1
  have hx_mem : x ∈ ChainCompletePartialOrder.bot a f :=
    (ChainCompletePartialOrder.bot_isAdmissible hf_infl).cSup_mem c subset_rfl
  have hx_fix : Function.IsFixedPt f x :=
    le_antisymm
      (ChainCompletePartialOrder.le_cSup c (f x)
        (ChainCompletePartialOrder.map_mem_bot hf_infl hx_mem))
      (hf_infl x)
  have hx_le : ∀ y : α, a ≤ y → f y ≤ y → x ≤ y := by
    intro y hay hfy
    have hIcc : ChainCompletePartialOrder.IsAdmissible a f (Set.Icc a y) := by
      refine ⟨⟨⟨le_rfl, hay⟩, fun z hz ↦ hz.1⟩, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨le_trans hz.1 (hf_infl z), le_trans (hf_mono hz.2) hfy⟩
      · intro d hd
        obtain ⟨z, hz⟩ := d.Nonempty'
        exact ⟨le_trans (hd hz).1 (ChainCompletePartialOrder.le_cSup d z hz),
          ChainCompletePartialOrder.cSup_le d y fun w hw ↦ (hd hw).2⟩
    have hsub : ChainCompletePartialOrder.bot a f ⊆ Set.Icc a y := Set.sInter_subset_of_mem hIcc
    exact (hsub hx_mem).2
  exact ⟨x, ha_le, hx_fix, ⟨⟨ha_le, hx_fix.le⟩, fun y hy ↦ hx_le y hy.1 hy.2⟩,
    ⟨⟨ha_le, hx_fix⟩, fun y hy ↦ hx_le y hy.1 hy.2.le⟩⟩

/-- Every `Order.IsChainComplete` partial order carries a `ChainCompletePartialOrder` structure
via `Order.chainSup`. -/
@[instance_reducible]
noncomputable def chainCompletePartialOrderOfIsChainComplete {α : Type*}
    [PartialOrder α] [Order.IsChainComplete α] : ChainCompletePartialOrder α where
  cSup c := Order.chainSup c.carrier c.Nonempty' c.isChain'
  le_cSup c _ hx := (Order.isLUB_chainSup c.Nonempty' c.isChain').1 hx
  cSup_le c _ hx := (Order.isLUB_chainSup c.Nonempty' c.isChain').2 hx

/-- Bourbaki–Witt fixed-point theorem formulated on `Order.IsChainComplete`. -/
theorem bourbakiWitt_inflationary_fixedPoint_of_isChainComplete {α : Type*}
    [PartialOrder α] [Order.IsChainComplete α]
    (a : α) {f : α → α} (hf : IsInflationary f) :
    ∃ x : α, a ≤ x ∧ Function.IsFixedPt f x := by
  let _ : ChainCompletePartialOrder α := chainCompletePartialOrderOfIsChainComplete
  exact bourbakiWitt_inflationary_fixedPoint a hf

/-- Monotone Bourbaki–Witt least fixed point above `a` formulated on `Order.IsChainComplete`. -/
theorem bourbakiWitt_inflationary_leastFixedPoint_above_of_isChainComplete {α : Type*}
    [PartialOrder α] [Order.IsChainComplete α]
    (a : α) {f : α → α} (hf_infl : IsInflationary f) (hf_mono : Monotone f) :
    ∃ x : α, a ≤ x ∧ Function.IsFixedPt f x ∧
      IsLeast {y : α | a ≤ y ∧ f y ≤ y} x ∧
      IsLeast {y : α | a ≤ y ∧ Function.IsFixedPt f y} x := by
  let _ : ChainCompletePartialOrder α := chainCompletePartialOrderOfIsChainComplete
  exact bourbakiWitt_inflationary_leastFixedPoint_above a hf_infl hf_mono

/-- Dual Bourbaki–Witt fixed-point theorem for deflationary maps when
`Order.IsChainComplete αᵒᵈ`. -/
theorem bourbakiWitt_deflationary_fixedPoint {α : Type*}
    [PartialOrder α] [Order.IsChainComplete αᵒᵈ]
    (a : α) {f : α → α} (hf : IsDeflationary f) :
    ∃ x : α, x ≤ a ∧ Function.IsFixedPt f x := by
  obtain ⟨x, hax, hxfix⟩ := bourbakiWitt_inflationary_fixedPoint_of_isChainComplete
    (OrderDual.toDual a) (isInflationary_toDual_iff.mpr hf)
  exact ⟨OrderDual.ofDual x, hax, congrArg OrderDual.ofDual hxfix⟩

/-- Dual monotone Bourbaki–Witt theorem: a monotone deflationary map admits a greatest post-fixed
point and greatest fixed point below `a` when `Order.IsChainComplete αᵒᵈ`. -/
theorem bourbakiWitt_deflationary_greatestFixedPoint_below {α : Type*}
    [PartialOrder α] [Order.IsChainComplete αᵒᵈ]
    (a : α) {f : α → α} (hf_defl : IsDeflationary f) (hf_mono : Monotone f) :
    ∃ x : α, x ≤ a ∧ Function.IsFixedPt f x ∧
      IsGreatest {y : α | y ≤ a ∧ y ≤ f y} x ∧
      IsGreatest {y : α | y ≤ a ∧ Function.IsFixedPt f y} x := by
  let fDual : αᵒᵈ → αᵒᵈ := fun z ↦ OrderDual.toDual (f (OrderDual.ofDual z))
  have hfDual_mono : Monotone fDual := fun _ _ h ↦ hf_mono h
  obtain ⟨x, hax, hxfix, hpre, hfix⟩ :=
    bourbakiWitt_inflationary_leastFixedPoint_above_of_isChainComplete
      (OrderDual.toDual a) (isInflationary_toDual_iff.mpr hf_defl) hfDual_mono
  refine ⟨OrderDual.ofDual x, hax, congrArg OrderDual.ofDual hxfix, ?_, ?_⟩
  · refine ⟨⟨hax, (congrArg OrderDual.ofDual hxfix).ge⟩, fun y hy ↦ ?_⟩
    exact hpre.2 (show OrderDual.toDual a ≤ OrderDual.toDual y ∧
      fDual (OrderDual.toDual y) ≤ OrderDual.toDual y from ⟨hy.1, hy.2⟩)
  · refine ⟨⟨hax, congrArg OrderDual.ofDual hxfix⟩, fun y hy ↦ ?_⟩
    exact hfix.2 (show OrderDual.toDual a ≤ OrderDual.toDual y ∧
      Function.IsFixedPt fDual (OrderDual.toDual y) from ⟨hy.1, congrArg OrderDual.toDual hy.2⟩)

/-! ### Section 2: Pataraia's Fixed-Point Theorem -/

/-- The set of monotone inflationary endomaps on a partially ordered type `P`. -/
def monotoneInflationarySet (P : Type*) [PartialOrder P] : Set (P →o P) :=
  {g : P →o P | IsInflationary g}

/-- Definitional unfolding of `monotoneInflationarySet`. -/
theorem monotoneInflationarySet_def (P : Type*) [PartialOrder P] :
    monotoneInflationarySet P = {g : P →o P | IsInflationary g} := by
  rfl

@[simp]
theorem mem_monotoneInflationarySet_iff {P : Type*} [PartialOrder P] {g : P →o P} :
    g ∈ monotoneInflationarySet P ↔ IsInflationary g := by
  rfl

/-- `monotoneInflationarySet P` is nonempty because it contains `OrderHom.id`. -/
theorem monotoneInflationarySet_nonempty (P : Type*) [PartialOrder P] :
    (monotoneInflationarySet P).Nonempty :=
  ⟨OrderHom.id, isInflationary_id⟩

/-- `monotoneInflationarySet P` is upward-directed under composition. -/
theorem monotoneInflationarySet_directedOn (P : Type*) [PartialOrder P] :
    DirectedOn (· ≤ ·) (monotoneInflationarySet P) := by
  intro g₁ hg₁ g₂ hg₂
  exact ⟨g₁.comp g₂, fun x ↦ le_trans (hg₂ x) (hg₁ (g₂ x)),
    fun x ↦ g₁.monotone (hg₂ x), fun x ↦ hg₁ (g₂ x)⟩

/-- Pointwise evaluation of a directed family of order homomorphisms is directed. -/
theorem directedOn_eval_image {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P →o Q)} (hdir : DirectedOn (· ≤ ·) D) (x : P) :
    DirectedOn (· ≤ ·) ((fun g : P →o Q ↦ g x) '' D) := by
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  obtain ⟨h, hh, hg₁h, hg₂h⟩ := hdir g₁ hg₁ g₂ hg₂
  exact ⟨h x, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩

/-! #### Constructive (Choice-Free) Pataraia Theorem on `CompletePartialOrder` -/

/-- On a `CompletePartialOrder`, the pointwise supremum of all monotone inflationary endomaps
is itself a monotone inflationary endomap (constructed without `Classical.choice`). -/
def pataraiaGreatestInflationaryCPO (P : Type*) [CompletePartialOrder P] : P →o P where
  toFun x := sSup ((fun g : P →o P ↦ g x) '' monotoneInflationarySet P)
  monotone' x y hxy := by
    have hdx := directedOn_eval_image (monotoneInflationarySet_directedOn P) x
    have hdy := directedOn_eval_image (monotoneInflationarySet_directedOn P) y
    refine hdx.sSup_le ?_
    rintro _ ⟨g, hg, rfl⟩
    exact le_trans (g.monotone hxy) (hdy.le_sSup ⟨g, hg, rfl⟩)

/-- `pataraiaGreatestInflationaryCPO P` is inflationary. -/
theorem isInflationary_pataraiaGreatestInflationaryCPO (P : Type*) [CompletePartialOrder P] :
    IsInflationary (pataraiaGreatestInflationaryCPO P) := fun x ↦
  (directedOn_eval_image (monotoneInflationarySet_directedOn P) x).le_sSup
    ⟨OrderHom.id, isInflationary_id, rfl⟩

section PataraiaCPO

variable {P : Type*} [CompletePartialOrder P]

/-- Pointwise evaluation formula for `pataraiaGreatestInflationaryCPO`. -/
theorem pataraiaGreatestInflationaryCPO_apply (x : P) :
    pataraiaGreatestInflationaryCPO P x =
      sSup ((fun g : P →o P ↦ g x) '' monotoneInflationarySet P) := by
  rfl

/-- Every monotone inflationary endomap lies below `pataraiaGreatestInflationaryCPO P`. -/
theorem le_pataraiaGreatestInflationaryCPO {g : P →o P} (hg : IsInflationary g) :
    g ≤ pataraiaGreatestInflationaryCPO P := fun x ↦
  (directedOn_eval_image (monotoneInflationarySet_directedOn P) x).le_sSup ⟨g, hg, rfl⟩

/-- Every value of `pataraiaGreatestInflationaryCPO P` is a common fixed point of all monotone
inflationary endomaps on `P` (proved without `Classical.choice`). -/
theorem pataraiaGreatestInflationaryCPO_common_fixedPoint {g : P →o P} (hg : IsInflationary g)
    (x : P) : Function.IsFixedPt g (pataraiaGreatestInflationaryCPO P x) := by
  have hcomp : IsInflationary (g.comp (pataraiaGreatestInflationaryCPO P)) := fun y ↦
    le_trans (isInflationary_pataraiaGreatestInflationaryCPO P y) (hg _)
  exact le_antisymm (le_pataraiaGreatestInflationaryCPO hcomp x) (hg _)

/-- **Pataraia's Fixed-Point Theorem (choice-free on `CompletePartialOrder`)**: Every monotone
self-map `f : P →o P` on a `CompletePartialOrder` has a least pre-fixed point and least fixed
point, proved constructively without `Classical.choice`. -/
theorem pataraia_monotone_cpo_leastFixedPoint (f : P →o P) :
    ∃ μ : P, Function.IsFixedPt f μ ∧ (∀ x : P, f x ≤ x → μ ≤ x) ∧
      IsLeast (Function.fixedPoints f) μ := by
  let Q₀ : Set P := {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z}
  let I₀ : Set (Q₀ →o Q₀) := monotoneInflationarySet Q₀
  have hI₀_dir : DirectedOn (· ≤ ·) I₀ := monotoneInflationarySet_directedOn Q₀
  have hD_dir : ∀ x : Q₀, DirectedOn (· ≤ ·) ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀) := by
    intro x
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    obtain ⟨h, hh, hg₁h, hg₂h⟩ := hI₀_dir g₁ hg₁ g₂ hg₂
    exact ⟨(h x).1, ⟨h, hh, rfl⟩, hg₁h x, hg₂h x⟩
  have hsup_mem : ∀ x : Q₀, sSup ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀) ∈ Q₀ := by
    intro x
    refine ⟨(hD_dir x).sSup_le ?_, fun z hz ↦ (hD_dir x).sSup_le ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact le_trans (g x).2.1 (f.monotone ((hD_dir x).le_sSup ⟨g, hg, rfl⟩))
    · rintro _ ⟨g, _, rfl⟩
      exact (g x).2.2 z hz
  let hMax : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨sSup ((fun g : Q₀ →o Q₀ ↦ (g x).1) '' I₀), hsup_mem x⟩
      monotone' := fun x y hxy ↦ (hD_dir x).sSup_le <| by
        rintro _ ⟨g, hg, rfl⟩
        exact le_trans (g.monotone hxy) ((hD_dir y).le_sSup ⟨g, hg, rfl⟩) }
  have hMax_infl : IsInflationary hMax := fun x ↦
    (hD_dir x).le_sSup ⟨OrderHom.id, isInflationary_id, rfl⟩
  let fSub : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1, fun z hz ↦ le_trans (f.monotone (x.2.2 z hz)) hz⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let botQ : Q₀ := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
  let μ : Q₀ := hMax botQ
  have hcomp_mem : fSub.comp hMax ∈ I₀ := fun x ↦ le_trans (hMax_infl x) (hMax x).2.1
  have hμ_fix : Function.IsFixedPt f μ.1 :=
    le_antisymm ((hD_dir botQ).le_sSup ⟨fSub.comp hMax, hcomp_mem, rfl⟩) μ.2.1
  exact ⟨μ.1, hμ_fix, μ.2.2, ⟨hμ_fix, fun y hy ↦ μ.2.2 y hy.le⟩⟩

end PataraiaCPO

/-- **Pataraia's Lemma (choice-free on `CompletePartialOrder`)**:
`pataraiaGreatestInflationaryCPO P` is the greatest monotone inflationary endomap on `P`. -/
theorem isGreatest_pataraiaGreatestInflationaryCPO (P : Type*) [CompletePartialOrder P] :
    IsGreatest (monotoneInflationarySet P) (pataraiaGreatestInflationaryCPO P) :=
  ⟨isInflationary_pataraiaGreatestInflationaryCPO P,
    fun _ hg ↦ le_pataraiaGreatestInflationaryCPO hg⟩

/-! #### Pataraia's Lemma and Least Fixed Point Operator on Pointed DCPOs -/

/-- On any directed-complete partial order `P`, `pataraiaGreatestInflationary P` is the pointwise
directed supremum of all monotone inflationary endomaps on `P`. -/
noncomputable def pataraiaGreatestInflationary (P : Type*)
    [PartialOrder P] [Order.IsDirectedComplete P] : P →o P where
  toFun x :=
    Order.directedSup ((fun g : P →o P ↦ g x) '' monotoneInflationarySet P)
      ((monotoneInflationarySet_nonempty P).image _)
      (directedOn_eval_image (monotoneInflationarySet_directedOn P) x)
  monotone' x y hxy := by
    have hx := Order.isLUB_directedSup
      ((monotoneInflationarySet_nonempty P).image (fun g : P →o P ↦ g x))
      (directedOn_eval_image (monotoneInflationarySet_directedOn P) x)
    have hy := Order.isLUB_directedSup
      ((monotoneInflationarySet_nonempty P).image (fun g : P →o P ↦ g y))
      (directedOn_eval_image (monotoneInflationarySet_directedOn P) y)
    refine hx.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    exact le_trans (g.monotone hxy) (hy.1 ⟨g, hg, rfl⟩)

/-- `pataraiaGreatestInflationary P` is inflationary. -/
theorem isInflationary_pataraiaGreatestInflationary (P : Type*)
    [PartialOrder P] [Order.IsDirectedComplete P] :
    IsInflationary (pataraiaGreatestInflationary P) := fun x ↦
  (Order.isLUB_directedSup ((monotoneInflationarySet_nonempty P).image (fun g : P →o P ↦ g x))
    (directedOn_eval_image (monotoneInflationarySet_directedOn P) x)).1
    ⟨OrderHom.id, isInflationary_id, rfl⟩

section PataraiaDCPO

variable {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]

/-- Pointwise evaluation formula for `pataraiaGreatestInflationary`. -/
theorem pataraiaGreatestInflationary_apply (x : P) :
    pataraiaGreatestInflationary P x =
      Order.directedSup ((fun g : P →o P ↦ g x) '' monotoneInflationarySet P)
        ((monotoneInflationarySet_nonempty P).image _)
        (directedOn_eval_image (monotoneInflationarySet_directedOn P) x) := by
  rfl

/-- Every monotone inflationary endomap lies below `pataraiaGreatestInflationary P`. -/
theorem le_pataraiaGreatestInflationary {g : P →o P} (hg : IsInflationary g) :
    g ≤ pataraiaGreatestInflationary P := fun x ↦
  (Order.isLUB_directedSup ((monotoneInflationarySet_nonempty P).image (fun g : P →o P ↦ g x))
    (directedOn_eval_image (monotoneInflationarySet_directedOn P) x)).1 ⟨g, hg, rfl⟩

/-- Every value of `pataraiaGreatestInflationary P` is a common fixed point of all monotone
inflationary endomaps on `P`. -/
theorem pataraia_common_fixedPoint {g : P →o P} (hg : IsInflationary g) (x : P) :
    Function.IsFixedPt g (pataraiaGreatestInflationary P x) := by
  have hcomp : IsInflationary (g.comp (pataraiaGreatestInflationary P)) := fun y ↦
    le_trans (isInflationary_pataraiaGreatestInflationary P y) (hg _)
  exact le_antisymm (le_pataraiaGreatestInflationary hcomp x) (hg _)

/-- Above any base point `a` of a dcpo, `pataraiaGreatestInflationary P a` is `≥ a` and is a
common fixed point of all monotone inflationary endomaps. -/
theorem pataraia_monotone_inflationary_fixedPoint (a : P) :
    a ≤ pataraiaGreatestInflationary P a ∧
      ∀ g : P →o P, IsInflationary g → Function.IsFixedPt g (pataraiaGreatestInflationary P a) :=
  ⟨isInflationary_pataraiaGreatestInflationary P a, fun _ hg ↦ pataraia_common_fixedPoint hg a⟩

end PataraiaDCPO

/-- **Pataraia's Lemma on DCPOs**: `pataraiaGreatestInflationary P` is the greatest monotone
inflationary endomap on `P`. -/
theorem isGreatest_pataraiaGreatestInflationary (P : Type*)
    [PartialOrder P] [Order.IsDirectedComplete P] :
    IsGreatest (monotoneInflationarySet P) (pataraiaGreatestInflationary P) :=
  ⟨isInflationary_pataraiaGreatestInflationary P,
    fun _ hg ↦ le_pataraiaGreatestInflationary hg⟩

section PataraiaLfpSection

variable {P : Type*} [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]

/-- **Pataraia's Fixed-Point Theorem on Pointed DCPOs**: Every monotone self-map `f : P →o P` on
a pointed dcpo admits a least pre-fixed point and least fixed point. -/
theorem pataraia_monotone_dcpo_leastFixedPoint (f : P →o P) :
    ∃ μ : P, Function.IsFixedPt f μ ∧ (∀ x : P, f x ≤ x → μ ≤ x) ∧
      IsLeast (Function.fixedPoints f) μ := by
  let Q₀ : Set P := {x : P | x ≤ f x ∧ ∀ z : P, f z ≤ z → x ≤ z}
  have hQ₀_dcpo : Order.IsDirectedComplete Q₀ := by
    refine ⟨fun D hDne hDdir ↦ ?_⟩
    have hval_dir : DirectedOn (· ≤ ·) (Subtype.val '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    let u : P := Order.directedSup (Subtype.val '' D) (hDne.image _) hval_dir
    have hu_lub : IsLUB (Subtype.val '' D) u := Order.isLUB_directedSup (hDne.image _) hval_dir
    have hu_mem : u ∈ Q₀ := by
      refine ⟨hu_lub.2 ?_, fun z hz ↦ hu_lub.2 ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact le_trans a.2.1 (f.monotone (hu_lub.1 ⟨a, ha, rfl⟩))
      · rintro _ ⟨a, _, rfl⟩
        exact a.2.2 z hz
    exact ⟨⟨u, hu_mem⟩, fun a ha ↦ hu_lub.1 ⟨a, ha, rfl⟩,
      fun b hb ↦ hu_lub.2 (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩
  let fSub : Q₀ →o Q₀ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1, fun z hz ↦ le_trans (f.monotone (x.2.2 z hz)) hz⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let botQ : Q₀ := ⟨⊥, bot_le, fun _ _ ↦ bot_le⟩
  let μ : Q₀ := pataraiaGreatestInflationary Q₀ botQ
  have hμ_fix : Function.IsFixedPt f μ.1 :=
    congrArg Subtype.val (pataraia_common_fixedPoint (g := fSub) (fun x ↦ x.2.1) botQ)
  exact ⟨μ.1, hμ_fix, μ.2.2, ⟨hμ_fix, fun y hy ↦ μ.2.2 y hy.le⟩⟩

/-- The monotone least-fixed-point operator `pataraiaLfp : (P →o P) →o P` on any pointed dcpo. -/
noncomputable def pataraiaLfp : (P →o P) →o P where
  toFun f := (pataraia_monotone_dcpo_leastFixedPoint f).choose
  monotone' f g hfg :=
    (pataraia_monotone_dcpo_leastFixedPoint f).choose_spec.2.1 _
      (le_trans (hfg _) (pataraia_monotone_dcpo_leastFixedPoint g).choose_spec.1.le)

/-- Definitional unfolding of `pataraiaLfp`. -/
theorem pataraiaLfp_def (f : P →o P) :
    pataraiaLfp f = (pataraia_monotone_dcpo_leastFixedPoint f).choose := by
  rfl

/-- `pataraiaLfp f` is a fixed point of `f`. -/
theorem isFixedPt_pataraiaLfp (f : P →o P) : Function.IsFixedPt f (pataraiaLfp f) :=
  (pataraia_monotone_dcpo_leastFixedPoint f).choose_spec.1

/-- Applying `f` to `pataraiaLfp f` returns `pataraiaLfp f`. -/
theorem map_pataraiaLfp (f : P →o P) : f (pataraiaLfp f) = pataraiaLfp f :=
  isFixedPt_pataraiaLfp f

/-- `pataraiaLfp f` lies below every pre-fixed point of `f`. -/
theorem pataraiaLfp_le {f : P →o P} {x : P} (hx : f x ≤ x) : pataraiaLfp f ≤ x :=
  (pataraia_monotone_dcpo_leastFixedPoint f).choose_spec.2.1 x hx

/-- `pataraiaLfp f` lies below every fixed point of `f`. -/
theorem pataraiaLfp_le_fixed {f : P →o P} {x : P} (hx : Function.IsFixedPt f x) :
    pataraiaLfp f ≤ x :=
  pataraiaLfp_le hx.le

/-- Any element below all pre-fixed points of `f` lies below `pataraiaLfp f`. -/
theorem le_pataraiaLfp {f : P →o P} {x : P} (hx : ∀ y : P, f y ≤ y → x ≤ y) :
    x ≤ pataraiaLfp f :=
  hx (pataraiaLfp f) (map_pataraiaLfp f).le

/-- `pataraiaLfp f` is the least element of `Function.fixedPoints f`. -/
theorem isLeast_pataraiaLfp (f : P →o P) : IsLeast (Function.fixedPoints f) (pataraiaLfp f) :=
  (pataraia_monotone_dcpo_leastFixedPoint f).choose_spec.2.2

/-- `pataraiaLfp f` is the least pre-fixed point of `f`. -/
theorem isLeast_pataraiaLfp_preFixed (f : P →o P) :
    IsLeast {x : P | f x ≤ x} (pataraiaLfp f) :=
  ⟨(map_pataraiaLfp f).le, fun _ hx ↦ pataraiaLfp_le hx⟩

/-- Uniqueness of `pataraiaLfp f` as least fixed point of `f`. -/
theorem pataraiaLfp_eq_of_isLeast_fixedPoints {f : P →o P} {x : P}
    (hx : IsLeast (Function.fixedPoints f) x) : pataraiaLfp f = x :=
  (isLeast_pataraiaLfp f).unique hx

/-- Uniqueness of `pataraiaLfp f` as least pre-fixed point of `f`. -/
theorem pataraiaLfp_eq_of_isLeast_preFixed {f : P →o P} {x : P}
    (hx : IsLeast {y : P | f y ≤ y} x) : pataraiaLfp f = x :=
  (isLeast_pataraiaLfp_preFixed f).unique hx

/-- `pataraiaLfp` is monotone in `f`. -/
theorem pataraiaLfp_mono {f g : P →o P} (h : f ≤ g) : pataraiaLfp f ≤ pataraiaLfp g :=
  pataraiaLfp.monotone h

/-- **Scott / Pataraia Fixed-Point Induction**: Any predicate `p : P → Prop` containing `⊥`,
preserved by `f` on post-fixed points, and closed under directed suprema holds at
`pataraiaLfp f`. -/
theorem pataraiaLfp_induction (f : P →o P) {p : P → Prop}
    (hbot : p ⊥)
    (hstep : ∀ x : P, p x → x ≤ f x → p (f x))
    (hsup : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      (∀ x ∈ D, p x) → ∀ ⦃u : P⦄, IsLUB D u → p u) :
    p (pataraiaLfp f) := by
  let Q₁ : Set P := {x : P | x ≤ f x ∧ (∀ z : P, f z ≤ z → x ≤ z) ∧ p x}
  have hQ₁_dcpo : Order.IsDirectedComplete Q₁ := by
    refine ⟨fun D hDne hDdir ↦ ?_⟩
    have hval_dir : DirectedOn (· ≤ ·) (Subtype.val '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    let u : P := Order.directedSup (Subtype.val '' D) (hDne.image _) hval_dir
    have hu_lub : IsLUB (Subtype.val '' D) u := Order.isLUB_directedSup (hDne.image _) hval_dir
    have hu_mem : u ∈ Q₁ := by
      refine ⟨hu_lub.2 ?_, fun z hz ↦ hu_lub.2 ?_,
        hsup (hDne.image _) hval_dir (by rintro _ ⟨a, _, rfl⟩; exact a.2.2.2) hu_lub⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact le_trans a.2.1 (f.monotone (hu_lub.1 ⟨a, ha, rfl⟩))
      · rintro _ ⟨a, _, rfl⟩
        exact a.2.2.1 z hz
    exact ⟨⟨u, hu_mem⟩, fun a ha ↦ hu_lub.1 ⟨a, ha, rfl⟩,
      fun b hb ↦ hu_lub.2 (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩
  let fSub : Q₁ →o Q₁ :=
    { toFun := fun x ↦ ⟨f x.1, f.monotone x.2.1,
        fun z hz ↦ le_trans (f.monotone (x.2.2.1 z hz)) hz, hstep x.1 x.2.2.2 x.2.1⟩
      monotone' := fun _ _ hxy ↦ f.monotone hxy }
  let botQ : Q₁ := ⟨⊥, bot_le, fun _ _ ↦ bot_le, hbot⟩
  let μ : Q₁ := pataraiaGreatestInflationary Q₁ botQ
  have hμ_fix : Function.IsFixedPt f μ.1 :=
    congrArg Subtype.val (pataraia_common_fixedPoint (g := fSub) (fun x ↦ x.2.1) botQ)
  have hμ_eq : μ.1 = pataraiaLfp f :=
    le_antisymm (μ.2.2.1 _ (map_pataraiaLfp f).le) (pataraiaLfp_le_fixed hμ_fix)
  exact hμ_eq ▸ μ.2.2.2

end PataraiaLfpSection

/-- **Rolling rule** for `pataraiaLfp`: `f (pataraiaLfp (g.comp f)) = pataraiaLfp (f.comp g)`
for any monotone maps `f : P →o Q` and `g : Q →o P` between pointed dcpos. -/
theorem pataraiaLfp_comp {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (f : P →o Q) (g : Q →o P) :
    f (pataraiaLfp (g.comp f)) = pataraiaLfp (f.comp g) := by
  apply le_antisymm
  · have hg : (g.comp f) (g (pataraiaLfp (f.comp g))) ≤ g (pataraiaLfp (f.comp g)) :=
      g.monotone (map_pataraiaLfp (f.comp g)).le
    exact le_trans (f.monotone (pataraiaLfp_le hg)) (map_pataraiaLfp (f.comp g)).le
  · exact pataraiaLfp_le (f.monotone (map_pataraiaLfp (g.comp f)).le)

/-- On a `CompleteLattice`, `pataraiaLfp` coincides with Mathlib's `OrderHom.lfp`. -/
theorem pataraiaLfp_eq_orderHom_lfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    pataraiaLfp f = f.lfp :=
  le_antisymm (pataraiaLfp_le f.map_lfp.le) (OrderHom.lfp_le _ (map_pataraiaLfp f).le)

/-! #### Dual Greatest Fixed Point Theorem and Knaster–Tarski Comparison -/

section PataraiaGfpSection

variable {P : Type*} [PartialOrder P] [OrderTop P] [Order.IsDirectedComplete Pᵒᵈ]

/-- **Dual Pataraia Theorem**: On any top-pointed filtered-inf-complete poset
(`Order.IsDirectedComplete Pᵒᵈ`), every monotone endomap `f : P →o P` admits a greatest
post-fixed point and greatest fixed point. -/
theorem pataraia_monotone_dcpo_greatestFixedPoint (f : P →o P) :
    ∃ ν : P, Function.IsFixedPt f ν ∧ (∀ x : P, x ≤ f x → x ≤ ν) ∧
      IsGreatest (Function.fixedPoints f) ν := by
  obtain ⟨ν, hfix, hle, hleast⟩ := pataraia_monotone_dcpo_leastFixedPoint f.dual
  exact ⟨OrderDual.ofDual ν, congrArg OrderDual.ofDual hfix, fun x hx ↦ hle (OrderDual.toDual x) hx,
    ⟨congrArg OrderDual.ofDual hfix, fun _ hy ↦ hleast.2 (congrArg OrderDual.toDual hy)⟩⟩

/-- The monotone greatest-fixed-point operator `pataraiaGfp : (P →o P) →o P` on any top-pointed
poset whose order dual is directed-complete. -/
noncomputable def pataraiaGfp : (P →o P) →o P where
  toFun f := OrderDual.ofDual (pataraiaLfp f.dual)
  monotone' _ _ hfg := pataraiaLfp_mono (P := Pᵒᵈ) (fun x ↦ hfg (OrderDual.ofDual x))

/-- Definitional unfolding of `pataraiaGfp`. -/
theorem pataraiaGfp_def (f : P →o P) :
    pataraiaGfp f = OrderDual.ofDual (pataraiaLfp f.dual) := by
  rfl

/-- `pataraiaGfp f` is a fixed point of `f`. -/
theorem isFixedPt_pataraiaGfp (f : P →o P) : Function.IsFixedPt f (pataraiaGfp f) :=
  congrArg OrderDual.ofDual (isFixedPt_pataraiaLfp f.dual)

/-- Applying `f` to `pataraiaGfp f` returns `pataraiaGfp f`. -/
theorem map_pataraiaGfp (f : P →o P) : f (pataraiaGfp f) = pataraiaGfp f :=
  isFixedPt_pataraiaGfp f

/-- Every post-fixed point of `f` lies below `pataraiaGfp f`. -/
theorem le_pataraiaGfp {f : P →o P} {x : P} (hx : x ≤ f x) : x ≤ pataraiaGfp f :=
  pataraiaLfp_le (f := f.dual) (x := OrderDual.toDual x) hx

/-- `pataraiaGfp f` lies below any element above all post-fixed points of `f`. -/
theorem pataraiaGfp_le {f : P →o P} {x : P} (hx : ∀ y : P, y ≤ f y → y ≤ x) :
    pataraiaGfp f ≤ x :=
  hx (pataraiaGfp f) (map_pataraiaGfp f).ge

/-- `pataraiaGfp f` is the greatest element of `Function.fixedPoints f`. -/
theorem isGreatest_pataraiaGfp (f : P →o P) : IsGreatest (Function.fixedPoints f) (pataraiaGfp f) :=
  ⟨isFixedPt_pataraiaGfp f, fun _ hy ↦ le_pataraiaGfp hy.ge⟩

/-- `pataraiaGfp f` is the greatest post-fixed point of `f`. -/
theorem isGreatest_pataraiaGfp_postFixed (f : P →o P) :
    IsGreatest {x : P | x ≤ f x} (pataraiaGfp f) :=
  ⟨(map_pataraiaGfp f).ge, fun _ hx ↦ le_pataraiaGfp hx⟩

/-- `pataraiaGfp` is monotone in `f`. -/
theorem pataraiaGfp_mono {f g : P →o P} (h : f ≤ g) : pataraiaGfp f ≤ pataraiaGfp g :=
  pataraiaGfp.monotone h

end PataraiaGfpSection

/-- Dual rolling rule for `pataraiaGfp`. -/
theorem pataraiaGfp_comp {P Q : Type*}
    [PartialOrder P] [OrderTop P] [Order.IsDirectedComplete Pᵒᵈ]
    [PartialOrder Q] [OrderTop Q] [Order.IsDirectedComplete Qᵒᵈ]
    (f : P →o Q) (g : Q →o P) :
    f (pataraiaGfp (g.comp f)) = pataraiaGfp (f.comp g) :=
  congrArg OrderDual.ofDual (pataraiaLfp_comp f.dual g.dual)

/-- On a `CompleteLattice`, `pataraiaGfp` coincides with Mathlib's `OrderHom.gfp`. -/
theorem pataraiaGfp_eq_orderHom_gfp {L : Type*} [CompleteLattice L] (f : L →o L) :
    pataraiaGfp f = f.gfp :=
  le_antisymm (OrderHom.le_gfp _ (map_pataraiaGfp f).ge) (le_pataraiaGfp f.map_gfp.ge)

/-- Comparison between the least and greatest Pataraia fixed points when both exist. -/
theorem pataraiaLfp_le_pataraiaGfp {P : Type*}
    [PartialOrder P] [OrderBot P] [OrderTop P]
    [Order.IsDirectedComplete P] [Order.IsDirectedComplete Pᵒᵈ] (f : P →o P) :
    pataraiaLfp f ≤ pataraiaGfp f :=
  pataraiaLfp_le_fixed (isFixedPt_pataraiaGfp f)

/-- Knaster–Tarski comparison on a complete lattice: `pataraiaLfp f ≤ pataraiaGfp f`. -/
theorem pataraiaLfp_le_pataraiaGfp_completeLattice {L : Type*} [CompleteLattice L] (f : L →o L) :
    pataraiaLfp f ≤ pataraiaGfp f :=
  pataraiaLfp_le_pataraiaGfp f

/-! ### Section 3: Kleene `ω`-Scott-Continuous Iteration -/

/-- The `n`-th Kleene approximant `f^[n] ⊥` of a self-map `f : P → P`. -/
def kleeneIter {P : Type*} [Bot P] (f : P → P) (n : ℕ) : P :=
  f^[n] ⊥

/-- Definitional unfolding of `kleeneIter`. -/
theorem kleeneIter_def {P : Type*} [Bot P] (f : P → P) (n : ℕ) :
    kleeneIter f n = f^[n] ⊥ := by
  rfl

@[simp]
theorem kleeneIter_zero {P : Type*} [Bot P] (f : P → P) : kleeneIter f 0 = ⊥ := by
  rfl

@[simp]
theorem kleeneIter_succ {P : Type*} [Bot P] (f : P → P) (n : ℕ) :
    kleeneIter f (n + 1) = f (kleeneIter f n) :=
  Function.iterate_succ_apply' f n ⊥

/-- For monotone `f`, the Kleene iteration sequence `kleeneIter f` is monotone. -/
theorem monotone_kleeneIter {P : Type*} [Preorder P] [OrderBot P]
    {f : P → P} (hf : Monotone f) : Monotone (kleeneIter f) :=
  hf.monotone_iterate_of_le_map bot_le

/-- The range of `kleeneIter f` is upward-directed for monotone `f`. -/
theorem directedOn_range_kleeneIter {P : Type*} [Preorder P] [OrderBot P]
    {f : P → P} (hf : Monotone f) : DirectedOn (· ≤ ·) (Set.range (kleeneIter f)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨kleeneIter f (max m n), ⟨max m n, rfl⟩,
    monotone_kleeneIter hf (le_max_left m n), monotone_kleeneIter hf (le_max_right m n)⟩

/-- Every Kleene approximant `kleeneIter f n` lies below every pre-fixed point of `f`. -/
theorem kleeneIter_le_of_prefixed {P : Type*} [Preorder P] [OrderBot P]
    {f : P → P} (hf : Monotone f) {x : P} (hx : f x ≤ x) (n : ℕ) :
    kleeneIter f n ≤ x := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [kleeneIter_succ]
    exact le_trans (hf ih) hx

/-- The Kleene ascending `ω`-chain `n ↦ f^[n] ⊥` as an `OmegaCompletePartialOrder.Chain P`. -/
def kleeneChain {P : Type*} [Preorder P] [OrderBot P] (f : P →o P) :
    OmegaCompletePartialOrder.Chain P :=
  ⟨kleeneIter f, monotone_kleeneIter f.monotone⟩

@[simp]
theorem kleeneChain_apply {P : Type*} [Preorder P] [OrderBot P] (f : P →o P) (n : ℕ) :
    kleeneChain f n = kleeneIter f n := by
  rfl

/-- **Kleene Fixed-Point Theorem on Pointed DCPOs (chain-continuous form)**: If `f : P →o P`
preserves suprema of `ω`-chains, then `pataraiaLfp f` equals the directed supremum of the
Kleene iteration sequence `kleeneIter f`. -/
theorem kleene_leastFixedPoint_eq_dirSup_of_chainContinuous {P : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P] (f : P →o P)
    (hf : ScottContinuousOn (Set.range fun c : OmegaCompletePartialOrder.Chain P ↦ Set.range c) f) :
    pataraiaLfp f =
      Order.directedSup (Set.range (kleeneIter f))
        (Set.range_nonempty _) (directedOn_range_kleeneIter f.monotone) := by
  let u : P := Order.directedSup (Set.range (kleeneIter f))
    (Set.range_nonempty _) (directedOn_range_kleeneIter f.monotone)
  have hu_lub : IsLUB (Set.range (kleeneIter f)) u :=
    Order.isLUB_directedSup (Set.range_nonempty _) (directedOn_range_kleeneIter f.monotone)
  have hfu_lub : IsLUB (f '' Set.range (kleeneIter f)) (f u) :=
    hf ⟨kleeneChain f, rfl⟩ (Set.range_nonempty _) (directedOn_range_kleeneIter f.monotone) hu_lub
  have hfu_le : f u ≤ u := hfu_lub.2 <| by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [← kleeneIter_succ f n]
    exact hu_lub.1 ⟨n + 1, rfl⟩
  have hu_le : u ≤ pataraiaLfp f := hu_lub.2 <| by
    rintro _ ⟨n, rfl⟩
    exact kleeneIter_le_of_prefixed f.monotone (map_pataraiaLfp f).le n
  exact le_antisymm (pataraiaLfp_le hfu_le) hu_le

/-- **Kleene Fixed-Point Theorem on Pointed DCPOs (Scott-continuous form)**: If `f : P →o P` is
Scott-continuous, then `pataraiaLfp f` equals the directed supremum of `kleeneIter f`. -/
theorem kleene_leastFixedPoint_eq_dirSup {P : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    (f : P →o P) (hf : ScottContinuous f) :
    pataraiaLfp f =
      Order.directedSup (Set.range (kleeneIter f))
        (Set.range_nonempty _) (directedOn_range_kleeneIter f.monotone) :=
  kleene_leastFixedPoint_eq_dirSup_of_chainContinuous f hf.scottContinuousOn

/-- **Kleene Fixed-Point Theorem on `ω`-CPOs**: On any bottom-pointed
`OmegaCompletePartialOrder`, the `ω`-supremum of `kleeneChain f` for an `ω`-Scott-continuous
monotone map `f` is both the least pre-fixed point and the least fixed point of `f`. -/
theorem isLeast_kleene_ωSup {P : Type*}
    [OmegaCompletePartialOrder P] [OrderBot P]
    (f : P →o P) (hf : OmegaCompletePartialOrder.ωScottContinuous f) :
    IsLeast {x : P | f x ≤ x} (OmegaCompletePartialOrder.ωSup (kleeneChain f)) ∧
      IsLeast (Function.fixedPoints f) (OmegaCompletePartialOrder.ωSup (kleeneChain f)) := by
  have hfix : Function.IsFixedPt f (OmegaCompletePartialOrder.ωSup (kleeneChain f)) := by
    change f (OmegaCompletePartialOrder.ωSup (kleeneChain f)) =
      OmegaCompletePartialOrder.ωSup (kleeneChain f)
    rw [hf.map_ωSup_of_orderHom (kleeneChain f)]
    apply le_antisymm
    · refine OmegaCompletePartialOrder.ωSup_le _ _ fun n ↦ ?_
      change f (kleeneIter f n) ≤ OmegaCompletePartialOrder.ωSup (kleeneChain f)
      rw [← kleeneIter_succ f n]
      exact OmegaCompletePartialOrder.le_ωSup (kleeneChain f) (n + 1)
    · refine OmegaCompletePartialOrder.ωSup_le _ _ fun n ↦ ?_
      cases n with
      | zero =>
        rw [kleeneChain_apply, kleeneIter_zero]
        exact bot_le
      | succ n =>
        rw [kleeneChain_apply, kleeneIter_succ]
        exact OmegaCompletePartialOrder.le_ωSup ((kleeneChain f).map f) n
  have hle : ∀ x : P, f x ≤ x → OmegaCompletePartialOrder.ωSup (kleeneChain f) ≤ x :=
    fun _ hx ↦ OmegaCompletePartialOrder.ωSup_le _ _ (kleeneIter_le_of_prefixed f.monotone hx)
  exact ⟨⟨hfix.le, hle⟩, ⟨hfix, fun x hx ↦ hle x hx.le⟩⟩

/-- When a pointed poset carries both `OmegaCompletePartialOrder` and `Order.IsDirectedComplete`,
`pataraiaLfp f` agrees with `OmegaCompletePartialOrder.ωSup (kleeneChain f)` for every
`ω`-Scott-continuous `f : P →o P`. -/
theorem kleene_leastFixedPoint_eq_ωSup {P : Type*}
    [OmegaCompletePartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    (f : P →o P) (hf : OmegaCompletePartialOrder.ωScottContinuous f) :
    pataraiaLfp f = OmegaCompletePartialOrder.ωSup (kleeneChain f) :=
  pataraiaLfp_eq_of_isLeast_preFixed (isLeast_kleene_ωSup f hf).1

/-! #### Directed Suprema of Order Homomorphisms and Scott Continuity of `pataraiaLfp` -/

/-- Pointwise directed supremum of a nonempty directed family of order homomorphisms into a dcpo. -/
noncomputable def orderHomDirectedSup {P Q : Type*}
    [Preorder P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    (D : Set (P →o Q)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) : P →o Q where
  toFun x :=
    Order.directedSup ((fun f : P →o Q ↦ f x) '' D) (hne.image _) (directedOn_eval_image hdir x)
  monotone' x y hxy := by
    have hx := Order.isLUB_directedSup (hne.image (fun f : P →o Q ↦ f x))
      (directedOn_eval_image hdir x)
    have hy := Order.isLUB_directedSup (hne.image (fun f : P →o Q ↦ f y))
      (directedOn_eval_image hdir y)
    refine hx.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact le_trans (f.monotone hxy) (hy.1 ⟨f, hf, rfl⟩)

/-- `orderHomDirectedSup D hne hdir` is the least upper bound of `D` in `P →o Q`. -/
theorem isLUB_orderHomDirectedSup {P Q : Type*}
    [Preorder P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    {D : Set (P →o Q)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    IsLUB D (orderHomDirectedSup D hne hdir) := by
  refine ⟨fun f hf x ↦ (Order.isLUB_directedSup (hne.image (fun g : P →o Q ↦ g x))
      (directedOn_eval_image hdir x)).1 ⟨f, hf, rfl⟩,
    fun g hg x ↦ (Order.isLUB_directedSup (hne.image (fun h : P →o Q ↦ h x))
      (directedOn_eval_image hdir x)).2 ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hg hf x

/-- Directed least upper bounds in `P →o Q` are computed pointwise whenever `Q` is a dcpo. -/
theorem isLUB_orderHom_apply_of_isLUB {P Q : Type*}
    [Preorder P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    {D : Set (P →o Q)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    {F : P →o Q} (hF : IsLUB D F) (x : P) :
    IsLUB ((fun f : P →o Q ↦ f x) '' D) (F x) := by
  rw [hF.unique (isLUB_orderHomDirectedSup hne hdir)]
  exact Order.isLUB_directedSup (hne.image (fun f : P →o Q ↦ f x)) (directedOn_eval_image hdir x)

/-- The directed supremum of a family of Scott-continuous order homomorphisms is
Scott-continuous. -/
theorem scottContinuous_of_isLUB_directedOn {P Q : Type*}
    [Preorder P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    {D : Set (P →o Q)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hcont : ∀ f ∈ D, ScottContinuous f) {F : P →o Q} (hF : IsLUB D F) :
    ScottContinuous F := by
  intro S hSne hSdir u hu
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact F.monotone (hu.1 hx), fun b hb ↦ ?_⟩
  refine (isLUB_orderHom_apply_of_isLUB hne hdir hF u).2 ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (hcont f hf hSne hSdir hu).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (hF.1 hf x) (hb ⟨x, hx, rfl⟩)

/-- **Scott continuity of `pataraiaLfp`**: On any directed family `D` of Scott-continuous
endomaps of a pointed dcpo with least upper bound `F`, `pataraiaLfp F` is the least upper bound
of `{pataraiaLfp f | f ∈ D}`. -/
theorem pataraiaLfp_directedSup_scottContinuous {P : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    {D : Set (P →o P)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hcont : ∀ f ∈ D, ScottContinuous f) {F : P →o P} (hF : IsLUB D F) :
    IsLUB (pataraiaLfp '' D) (pataraiaLfp F) := by
  have himg_ne : (pataraiaLfp '' D).Nonempty := hne.image _
  have himg_dir : DirectedOn (· ≤ ·) (pataraiaLfp '' D) := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
    exact ⟨pataraiaLfp h, ⟨h, hh, rfl⟩, pataraiaLfp_mono hfh, pataraiaLfp_mono hgh⟩
  let u : P := Order.directedSup (pataraiaLfp '' D) himg_ne himg_dir
  have hu_lub : IsLUB (pataraiaLfp '' D) u := Order.isLUB_directedSup himg_ne himg_dir
  have hu_le : u ≤ pataraiaLfp F := hu_lub.2 <| by
    rintro _ ⟨f, hf, rfl⟩
    exact pataraiaLfp_mono (hF.1 hf)
  have hFu_le : F u ≤ u := by
    refine (isLUB_orderHom_apply_of_isLUB hne hdir hF u).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    refine (hcont f hf himg_ne himg_dir hu_lub).2 ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
    have hstep : f (pataraiaLfp g) ≤ h (pataraiaLfp h) :=
      le_trans (hfh (pataraiaLfp g)) (h.monotone (pataraiaLfp_mono hgh))
    rw [map_pataraiaLfp h] at hstep
    exact le_trans hstep (hu_lub.1 ⟨h, hh, rfl⟩)
  rwa [le_antisymm (pataraiaLfp_le hFu_le) hu_le]

/-- Equation form of `pataraiaLfp_directedSup_scottContinuous`. -/
theorem pataraiaLfp_eq_directedSup_scottContinuous {P : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    {D : Set (P →o P)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hcont : ∀ f ∈ D, ScottContinuous f) {F : P →o P} (hF : IsLUB D F) :
    pataraiaLfp F =
      Order.directedSup (pataraiaLfp '' D) (hne.image _)
        (by
          rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
          obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
          exact ⟨pataraiaLfp h, ⟨h, hh, rfl⟩, pataraiaLfp_mono hfh, pataraiaLfp_mono hgh⟩) :=
  (pataraiaLfp_directedSup_scottContinuous hne hdir hcont hF).unique
    (Order.isLUB_directedSup _ _)

/-! ### Section 4: Bekić's Mutual-Recursion Bisection Lemma on Product DCPOs -/

/-- The second-coordinate parameterized endomap `y ↦ (F (x, y)).2` of a monotone map
`F : P × Q →o P × Q`. -/
def bekicParamSnd {P Q : Type*} [Preorder P] [Preorder Q]
    (F : P × Q →o P × Q) (x : P) : Q →o Q where
  toFun y := (F (x, y)).2
  monotone' _ _ hy := (F.monotone (Prod.mk_le_mk_iff_right.mpr hy)).2

@[simp]
theorem bekicParamSnd_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (F : P × Q →o P × Q) (x : P) (y : Q) : bekicParamSnd F x y = (F (x, y)).2 := by
  rfl

/-- The monotone map `x ↦ pataraiaLfp (bekicParamSnd F x)` solving the second coordinate as a
function of the first. -/
noncomputable def bekicSndLfp {P Q : Type*}
    [Preorder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) : P →o Q where
  toFun x := pataraiaLfp (bekicParamSnd F x)
  monotone' _ _ hx := pataraiaLfp_mono fun _ ↦ (F.monotone (Prod.mk_le_mk_iff_left.mpr hx)).2

@[simp]
theorem bekicSndLfp_apply {P Q : Type*}
    [Preorder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) (x : P) : bekicSndLfp F x = pataraiaLfp (bekicParamSnd F x) := by
  rfl

/-- The reduced first-coordinate endomap `x ↦ (F (x, bekicSndLfp F x)).1`. -/
noncomputable def bekicReducedFst {P Q : Type*}
    [Preorder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) : P →o P where
  toFun x := (F (x, bekicSndLfp F x)).1
  monotone' _ _ hx := (F.monotone ⟨hx, (bekicSndLfp F).monotone hx⟩).1

@[simp]
theorem bekicReducedFst_apply {P Q : Type*}
    [Preorder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) (x : P) : bekicReducedFst F x = (F (x, bekicSndLfp F x)).1 := by
  rfl

/-- **Bekić's Mutual-Recursion Bisection Lemma**: On a product of pointed dcpos `P × Q`, the
simultaneous least fixed point (and least pre-fixed point) of any monotone map
`F : P × Q →o P × Q` is computed sequentially by eliminating `Q` first:
`x₀ = pataraiaLfp (bekicReducedFst F)` and `y₀ = bekicSndLfp F x₀`. -/
theorem bekic_simultaneous_leastFixedPoint {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) :
    let x₀ : P := pataraiaLfp (bekicReducedFst F)
    let y₀ : Q := bekicSndLfp F x₀
    pataraiaLfp F = (x₀, y₀) ∧
      IsLeast {p : P × Q | F p ≤ p} (x₀, y₀) ∧
      IsLeast (Function.fixedPoints F) (x₀, y₀) := by
  intro x₀ y₀
  have hfix : Function.IsFixedPt F (x₀, y₀) :=
    Prod.ext (map_pataraiaLfp (bekicReducedFst F)) (map_pataraiaLfp (bekicParamSnd F x₀))
  have hpre_le : ∀ p : P × Q, F p ≤ p → (x₀, y₀) ≤ p := by
    rintro ⟨x, y⟩ hxy
    have hgx_le : bekicSndLfp F x ≤ y := pataraiaLfp_le (f := bekicParamSnd F x) hxy.2
    have h1 : bekicReducedFst F x ≤ x :=
      le_trans (F.monotone (show (x, bekicSndLfp F x) ≤ (x, y) from ⟨le_rfl, hgx_le⟩)).1 hxy.1
    have hx₀_le : x₀ ≤ x := pataraiaLfp_le h1
    exact ⟨hx₀_le, le_trans ((bekicSndLfp F).monotone hx₀_le) hgx_le⟩
  have hleast_pre : IsLeast {p : P × Q | F p ≤ p} (x₀, y₀) := ⟨hfix.le, hpre_le⟩
  exact ⟨pataraiaLfp_eq_of_isLeast_preFixed hleast_pre, hleast_pre,
    ⟨hfix, fun p hp ↦ hpre_le p hp.le⟩⟩

/-- The first-coordinate parameterized endomap `x ↦ (F (x, y)).1` of a monotone map
`F : P × Q →o P × Q`. -/
def bekicParamFst {P Q : Type*} [Preorder P] [Preorder Q]
    (F : P × Q →o P × Q) (y : Q) : P →o P where
  toFun x := (F (x, y)).1
  monotone' _ _ hx := (F.monotone (Prod.mk_le_mk_iff_left.mpr hx)).1

@[simp]
theorem bekicParamFst_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (F : P × Q →o P × Q) (y : Q) (x : P) : bekicParamFst F y x = (F (x, y)).1 := by
  rfl

/-- The monotone map `y ↦ pataraiaLfp (bekicParamFst F y)` solving the first coordinate as a
function of the second. -/
noncomputable def bekicFstLfp {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P] [Preorder Q]
    (F : P × Q →o P × Q) : Q →o P where
  toFun y := pataraiaLfp (bekicParamFst F y)
  monotone' _ _ hy := pataraiaLfp_mono fun _ ↦ (F.monotone (Prod.mk_le_mk_iff_right.mpr hy)).1

@[simp]
theorem bekicFstLfp_apply {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P] [Preorder Q]
    (F : P × Q →o P × Q) (y : Q) : bekicFstLfp F y = pataraiaLfp (bekicParamFst F y) := by
  rfl

/-- The reduced second-coordinate endomap `y ↦ (F (bekicFstLfp F y, y)).2`. -/
noncomputable def bekicReducedSnd {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P] [Preorder Q]
    (F : P × Q →o P × Q) : Q →o Q where
  toFun y := (F (bekicFstLfp F y, y)).2
  monotone' _ _ hy := (F.monotone ⟨(bekicFstLfp F).monotone hy, hy⟩).2

@[simp]
theorem bekicReducedSnd_apply {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P] [Preorder Q]
    (F : P × Q →o P × Q) (y : Q) : bekicReducedSnd F y = (F (bekicFstLfp F y, y)).2 := by
  rfl

/-- **Symmetric Bekić Bisection Lemma**: Eliminating the first coordinate first yields the same
simultaneous least fixed point `(bekicFstLfp F y₀, y₀)`. -/
theorem bekic_simultaneous_leastFixedPoint_symm {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) :
    let y₀ : Q := pataraiaLfp (bekicReducedSnd F)
    let x₀ : P := bekicFstLfp F y₀
    pataraiaLfp F = (x₀, y₀) ∧
      IsLeast {p : P × Q | F p ≤ p} (x₀, y₀) ∧
      IsLeast (Function.fixedPoints F) (x₀, y₀) := by
  intro y₀ x₀
  have hfix : Function.IsFixedPt F (x₀, y₀) :=
    Prod.ext (map_pataraiaLfp (bekicParamFst F y₀)) (map_pataraiaLfp (bekicReducedSnd F))
  have hpre_le : ∀ p : P × Q, F p ≤ p → (x₀, y₀) ≤ p := by
    rintro ⟨x, y⟩ hxy
    have hfy_le : bekicFstLfp F y ≤ x := pataraiaLfp_le (f := bekicParamFst F y) hxy.1
    have h2 : bekicReducedSnd F y ≤ y :=
      le_trans (F.monotone (show (bekicFstLfp F y, y) ≤ (x, y) from ⟨hfy_le, le_rfl⟩)).2 hxy.2
    have hy₀_le : y₀ ≤ y := pataraiaLfp_le h2
    exact ⟨le_trans ((bekicFstLfp F).monotone hy₀_le) hfy_le, hy₀_le⟩
  have hleast_pre : IsLeast {p : P × Q | F p ≤ p} (x₀, y₀) := ⟨hfix.le, hpre_le⟩
  exact ⟨pataraiaLfp_eq_of_isLeast_preFixed hleast_pre, hleast_pre,
    ⟨hfix, fun p hp ↦ hpre_le p hp.le⟩⟩

/-! #### Scott-Continuous and Kleene Mutual-Recursion Corollaries -/

/-- Each slice `bekicParamSnd F x` of a Scott-continuous map `F` is Scott-continuous. -/
theorem scottContinuous_bekicParamSnd {P Q : Type*} [Preorder P] [Preorder Q]
    {F : P × Q →o P × Q} (hF : ScottContinuous F) (x : P) :
    ScottContinuous (bekicParamSnd F x) :=
  ((ScottContinuous.const x).prodMk ScottContinuous.id).comp (hF.comp ScottContinuous.snd)

/-- `bekicSndLfp F` is Scott-continuous whenever `F` is Scott-continuous. -/
theorem scottContinuous_bekicSndLfp {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    {F : P × Q →o P × Q} (hF : ScottContinuous F) :
    ScottContinuous (bekicSndLfp F) := by
  intro D hDne hDdir u hu
  let Dmap : Set (Q →o Q) := bekicParamSnd F '' D
  have hDmap_dir : DirectedOn (· ≤ ·) Dmap := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x₃, hx₃, h1, h2⟩ := hDdir x₁ hx₁ x₂ hx₂
    exact ⟨bekicParamSnd F x₃, ⟨x₃, hx₃, rfl⟩,
      fun _ ↦ (F.monotone (Prod.mk_le_mk_iff_left.mpr h1)).2,
      fun _ ↦ (F.monotone (Prod.mk_le_mk_iff_left.mpr h2)).2⟩
  have hDmap_cont : ∀ g ∈ Dmap, ScottContinuous g := by
    rintro _ ⟨x, _, rfl⟩
    exact scottContinuous_bekicParamSnd hF x
  have hDmap_lub : IsLUB Dmap (bekicParamSnd F u) := by
    refine ⟨by rintro _ ⟨x, hx, rfl⟩ _; exact (F.monotone (Prod.mk_le_mk_iff_left.mpr (hu.1 hx))).2,
      fun g hg y ↦ ?_⟩
    have hpair_cont : ScottContinuous (fun x : P ↦ (F (x, y)).2) :=
      (ScottContinuous.id.prodMk (ScottContinuous.const y)).comp (hF.comp ScottContinuous.snd)
    refine (hpair_cont hDne hDdir hu).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hg ⟨x, hx, rfl⟩ y
  have hpat := pataraiaLfp_directedSup_scottContinuous (hDne.image _) hDmap_dir hDmap_cont hDmap_lub
  have himg : pataraiaLfp '' Dmap = (bekicSndLfp F) '' D := by
    ext q
    simp [Dmap]
  rwa [himg] at hpat

/-- `bekicReducedFst F` is Scott-continuous whenever `F` is Scott-continuous. -/
theorem scottContinuous_bekicReducedFst {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    {F : P × Q →o P × Q} (hF : ScottContinuous F) :
    ScottContinuous (bekicReducedFst F) :=
  (ScottContinuous.id.prodMk (scottContinuous_bekicSndLfp hF)).comp (hF.comp ScottContinuous.fst)

/-- **Kleene–Bekić Mutual-Recursion Theorem**: When `F : P × Q →o P × Q` is Scott-continuous on a
product of pointed dcpos, the simultaneous Kleene directed supremum decomposes into sequential
Kleene directed suprema via Bekić's lemma. -/
theorem bekic_scottContinuous_kleene {P Q : Type*}
    [PartialOrder P] [OrderBot P] [Order.IsDirectedComplete P]
    [PartialOrder Q] [OrderBot Q] [Order.IsDirectedComplete Q]
    (F : P × Q →o P × Q) (hF : ScottContinuous F) :
    let x₀ : P :=
      Order.directedSup (Set.range (kleeneIter (bekicReducedFst F)))
        (Set.range_nonempty _) (directedOn_range_kleeneIter (bekicReducedFst F).monotone)
    let y₀ : Q :=
      Order.directedSup (Set.range (kleeneIter (bekicParamSnd F x₀)))
        (Set.range_nonempty _) (directedOn_range_kleeneIter (bekicParamSnd F x₀).monotone)
    Order.directedSup (Set.range (kleeneIter F))
      (Set.range_nonempty _) (directedOn_range_kleeneIter F.monotone) = (x₀, y₀) ∧
      pataraiaLfp F = (x₀, y₀) := by
  have hx₀ := kleene_leastFixedPoint_eq_dirSup (bekicReducedFst F)
    (scottContinuous_bekicReducedFst hF)
  have hF_dir := kleene_leastFixedPoint_eq_dirSup F hF
  have hbekic := (bekic_simultaneous_leastFixedPoint F).1
  dsimp only at hbekic ⊢
  rw [hx₀] at hbekic
  have hy₀ := kleene_leastFixedPoint_eq_dirSup
    (bekicParamSnd F (Order.directedSup (Set.range (kleeneIter (bekicReducedFst F)))
      (Set.range_nonempty _) (directedOn_range_kleeneIter (bekicReducedFst F).monotone)))
    (scottContinuous_bekicParamSnd hF _)
  rw [bekicSndLfp_apply, hy₀] at hbekic
  exact ⟨hF_dir.symm.trans hbekic, hbekic⟩

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/- Inflationary monotone successor-closure step `S ↦ S ∪ Nat.succ '' S` on `Set ℕ`. -/
private def bwSuccWitness (S : Set ℕ) : Set ℕ :=
  S ∪ Nat.succ '' S

private theorem bwSuccWitness_def (S : Set ℕ) : bwSuccWitness S = S ∪ Nat.succ '' S := by
  rfl

private theorem isInflationary_bwSuccWitness : IsInflationary bwSuccWitness :=
  fun _ ↦ subset_union_left

private theorem monotone_bwSuccWitness : Monotone bwSuccWitness :=
  fun _ _ h ↦ union_subset_union h (image_mono h)

/- Concrete nontrivial Bourbaki–Witt witness on `Set ℕ`: starting from `{3}`, the least
Bourbaki–Witt fixed point above `{3}` is `Set.Ici 3`, which lies strictly between `{3}` and
`Set.univ`. -/
example :
    IsLeast {S : Set ℕ | {3} ⊆ S ∧ Function.IsFixedPt bwSuccWitness S} (Set.Ici 3) ∧
      ({3} : Set ℕ) ⊂ Set.Ici 3 ∧ (Set.Ici 3 : Set ℕ) ⊂ Set.univ := by
  have hfix : Function.IsFixedPt bwSuccWitness (Set.Ici 3) := by
    apply Subset.antisymm
    · refine union_subset Subset.rfl ?_
      rintro _ ⟨n, hn, rfl⟩
      exact le_trans hn (Nat.le_succ n)
    · exact subset_union_left
  refine ⟨⟨⟨by simp, hfix⟩, ?_⟩, ⟨by simp, fun h ↦ ?_⟩, ⟨subset_univ _, fun h ↦ ?_⟩⟩
  · rintro S ⟨h3, hSfix⟩ n hn
    have h3mem : 3 ∈ S := h3 (by simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simpa using h3mem
    | succ k ih =>
      have hsucc : 3 + k + 1 ∈ bwSuccWitness S := Or.inr ⟨3 + k, ih (Nat.le_add_right 3 k), rfl⟩
      rwa [hSfix] at hsucc
  · have h4 : (4 : ℕ) ∈ ({3} : Set ℕ) := h (by decide)
    simp at h4
  · have h0 : (0 : ℕ) ∈ Set.Ici 3 := h trivial
    simp at h0

/- A monotone, non-Scott-continuous endomap on `Set ℕ`:
`S ↦ Set.univ` if `S \ {0}` is infinite, and `insert 1 (Nat.succ '' (S \ {0}))` otherwise. -/
private noncomputable def nonScottMonotoneWitness : Set ℕ →o Set ℕ where
  toFun S :=
    @ite _ (S \ {0}).Infinite (Classical.propDecidable _)
      Set.univ (insert 1 (Nat.succ '' (S \ {0})))
  monotone' S T hST := by
    have hdiff : S \ {0} ⊆ T \ {0} := sdiff_subset_sdiff_left hST
    by_cases hS : (S \ {0}).Infinite
    · have hT : (T \ {0}).Infinite := hS.mono hdiff
      simp only [hS, hT, ↓reduceIte, Subset.rfl]
    · by_cases hT : (T \ {0}).Infinite
      · simp only [hS, hT, ↓reduceIte, subset_univ]
      · simp only [hS, hT, ↓reduceIte]
        exact insert_subset_insert (image_mono hdiff)

private theorem nonScottMonotoneWitness_apply_of_infinite {S : Set ℕ} (h : (S \ {0}).Infinite) :
    nonScottMonotoneWitness S = Set.univ := by
  change @ite _ (S \ {0}).Infinite (Classical.propDecidable _)
    Set.univ (insert 1 (Nat.succ '' (S \ {0}))) = Set.univ
  simp only [h, ↓reduceIte]

private theorem nonScottMonotoneWitness_apply_of_not_infinite {S : Set ℕ}
    (h : ¬ (S \ {0}).Infinite) :
    nonScottMonotoneWitness S = insert 1 (Nat.succ '' (S \ {0})) := by
  change @ite _ (S \ {0}).Infinite (Classical.propDecidable _)
    Set.univ (insert 1 (Nat.succ '' (S \ {0}))) = insert 1 (Nat.succ '' (S \ {0}))
  simp only [h, ↓reduceIte]

private theorem kleeneIter_nonScottMonotoneWitness (n : ℕ) :
    kleeneIter nonScottMonotoneWitness n = Set.Icc 1 n := by
  induction n with
  | zero =>
    ext k
    simp [kleeneIter_zero]
  | succ n ih =>
    rw [kleeneIter_succ, ih]
    have hdiff : (Set.Icc 1 n) \ {0} = Set.Icc 1 n := by
      ext k
      simp only [mem_sdiff, mem_Icc, mem_singleton_iff, and_iff_left_iff_imp]
      intro hk h0
      omega
    have hfin : ¬ ((Set.Icc 1 n) \ {0}).Infinite := by
      rw [hdiff, Set.not_infinite]
      exact Set.finite_Icc 1 n
    rw [nonScottMonotoneWitness_apply_of_not_infinite hfin, hdiff]
    ext k
    simp only [mem_insert_iff, mem_image, mem_Icc]
    constructor
    · rintro (rfl | ⟨m, ⟨hm1, hmn⟩, rfl⟩) <;> omega
    · intro ⟨hk1, hkn⟩
      by_cases hk : k = 1
      · exact Or.inl hk
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩

/- **Strict separation of Pataraia and Kleene**: `nonScottMonotoneWitness` is monotone on the
pointed dcpo `Set ℕ`, is neither Scott-continuous nor `ω`-Scott-continuous, its Kleene supremum
`Set.Ici 1` is not a fixed point and lies strictly below `pataraiaLfp nonScottMonotoneWitness =
Set.univ`. -/
example :
    ¬ ScottContinuous nonScottMonotoneWitness ∧
      ¬ OmegaCompletePartialOrder.ωScottContinuous nonScottMonotoneWitness ∧
      Order.directedSup (Set.range (kleeneIter nonScottMonotoneWitness))
        (Set.range_nonempty _) (directedOn_range_kleeneIter nonScottMonotoneWitness.monotone) =
        Set.Ici 1 ∧
      ¬ Function.IsFixedPt nonScottMonotoneWitness (Set.Ici 1) ∧
      pataraiaLfp nonScottMonotoneWitness = Set.univ ∧
      (Set.Ici 1 : Set ℕ) < pataraiaLfp nonScottMonotoneWitness := by
  have hIci_inf : ((Set.Ici (1 : ℕ)) \ {0}).Infinite := by
    have hEq : (Set.Ici (1 : ℕ)) \ {0} = Set.Ici 1 := by
      ext k
      simp only [mem_sdiff, mem_Ici, mem_singleton_iff, and_iff_left_iff_imp]
      intro hk h0
      omega
    rw [hEq]
    exact Set.Ici_infinite 1
  have hmap_Ici : nonScottMonotoneWitness (Set.Ici 1) = Set.univ :=
    nonScottMonotoneWitness_apply_of_infinite hIci_inf
  have hdirSup : Order.directedSup (Set.range (kleeneIter nonScottMonotoneWitness))
      (Set.range_nonempty _) (directedOn_range_kleeneIter nonScottMonotoneWitness.monotone) =
      Set.Ici 1 := by
    have hlub_Ici : IsLUB (Set.range (kleeneIter nonScottMonotoneWitness)) (Set.Ici 1) := by
      refine ⟨by rintro _ ⟨n, rfl⟩; rw [kleeneIter_nonScottMonotoneWitness]; exact fun k hk ↦ hk.1,
        fun S hS k hk ↦ hS ⟨k, kleeneIter_nonScottMonotoneWitness k⟩ ⟨hk, le_rfl⟩⟩
    exact (Order.isLUB_directedSup _ _).unique hlub_Ici
  have hnot_fix : ¬ Function.IsFixedPt nonScottMonotoneWitness (Set.Ici 1) := by
    intro hfix
    have h0 : (0 : ℕ) ∈ Set.Ici 1 := (hmap_Ici.symm.trans hfix) ▸ trivial
    simp at h0
  have hlfp : pataraiaLfp nonScottMonotoneWitness = Set.univ := by
    apply le_antisymm (subset_univ _)
    have hIci_le : Set.Ici 1 ≤ pataraiaLfp nonScottMonotoneWitness := by
      rw [← hdirSup]
      refine (Order.isLUB_directedSup _ _).2 ?_
      rintro _ ⟨n, rfl⟩
      exact kleeneIter_le_of_prefixed nonScottMonotoneWitness.monotone
        (map_pataraiaLfp nonScottMonotoneWitness).le n
    rw [← hmap_Ici]
    exact le_trans (nonScottMonotoneWitness.monotone hIci_le)
      (map_pataraiaLfp nonScottMonotoneWitness).le
  have hnot_ω : ¬ OmegaCompletePartialOrder.ωScottContinuous nonScottMonotoneWitness := by
    intro hω
    have hEq := kleene_leastFixedPoint_eq_dirSup_of_chainContinuous nonScottMonotoneWitness hω
    rw [hlfp, hdirSup] at hEq
    have h0 : (0 : ℕ) ∈ Set.Ici 1 := hEq ▸ trivial
    simp at h0
  have hlt : (Set.Ici 1 : Set ℕ) < pataraiaLfp nonScottMonotoneWitness := by
    rw [hlfp]
    refine ⟨subset_univ _, fun h ↦ ?_⟩
    have h0 : (0 : ℕ) ∈ Set.Ici 1 := h trivial
    simp at h0
  exact ⟨fun hsc ↦ hnot_ω hsc.ωScottContinuous, hnot_ω, hdirSup, hnot_fix, hlfp, hlt⟩

/- Scott-continuous generator `S ↦ insert 0 ((· + 2) '' S)` for the set of even natural
numbers. -/
private def evenStepWitness : Set ℕ →o Set ℕ where
  toFun S := insert 0 ((· + 2) '' S)
  monotone' _ _ h := insert_subset_insert (image_mono h)

private theorem evenStepWitness_apply (S : Set ℕ) :
    evenStepWitness S = insert 0 ((· + 2) '' S) := by
  rfl

/- `evenStepWitness` is Scott-continuous on `Set ℕ`. -/
private theorem scottContinuous_evenStepWitness : ScottContinuous evenStepWitness := by
  intro D hDne _ u hu
  have hu_eq : u = ⋃₀ D := by
    rw [← sSup_eq_sUnion]
    exact hu.unique (isLUB_sSup D)
  refine ⟨by rintro _ ⟨S, hS, rfl⟩; exact evenStepWitness.monotone (hu.1 hS), fun B hB k hk ↦ ?_⟩
  rw [evenStepWitness_apply, hu_eq] at hk
  rcases hk with rfl | ⟨m, ⟨S, hS, hmS⟩, rfl⟩
  · obtain ⟨S₀, hS₀⟩ := hDne
    exact hB ⟨S₀, hS₀, rfl⟩ (Or.inl rfl)
  · exact hB ⟨S, hS, rfl⟩ (Or.inr ⟨m, hmS, rfl⟩)

/- Concrete Scott-continuous Kleene iteration witness on `Set ℕ`: `pataraiaLfp evenStepWitness`
equals `{n : ℕ | Even n}` and agrees with the directed supremum of its Kleene chain. -/
example :
    ScottContinuous evenStepWitness ∧
      pataraiaLfp evenStepWitness = {n : ℕ | Even n} ∧
      Order.directedSup (Set.range (kleeneIter evenStepWitness))
        (Set.range_nonempty _) (directedOn_range_kleeneIter evenStepWitness.monotone) =
        {n : ℕ | Even n} := by
  have hlfp : pataraiaLfp evenStepWitness = {n : ℕ | Even n} := by
    apply le_antisymm
    · refine pataraiaLfp_le ?_
      intro k hk
      rw [evenStepWitness_apply] at hk
      rcases hk with rfl | ⟨m, hm, rfl⟩
      · exact Even.zero
      · exact hm.add (by decide : Even 2)
    · intro n hn
      obtain ⟨k, rfl⟩ := hn
      induction k with
      | zero =>
        rw [← map_pataraiaLfp evenStepWitness, evenStepWitness_apply]
        exact Or.inl rfl
      | succ k ih =>
        rw [← map_pataraiaLfp evenStepWitness, evenStepWitness_apply]
        refine Or.inr ⟨k + k, ih, ?_⟩
        dsimp only
        omega
  exact ⟨scottContinuous_evenStepWitness, hlfp,
    (kleene_leastFixedPoint_eq_dirSup evenStepWitness
      scottContinuous_evenStepWitness).symm.trans hlfp⟩

/- Concrete 2-variable mutual-recursion operator on `Set ℕ × Set ℕ` generating the pair
`({n | Even n}, {n | Odd n})`. -/
private def evenOddMutualWitness : Set ℕ × Set ℕ →o Set ℕ × Set ℕ where
  toFun p := (insert 0 (Nat.succ '' p.2), Nat.succ '' p.1 ∪ (· + 2) '' p.2)
  monotone' _ _ h :=
    ⟨insert_subset_insert (image_mono h.2), union_subset_union (image_mono h.1) (image_mono h.2)⟩

private theorem evenOddMutualWitness_apply (p : Set ℕ × Set ℕ) :
    evenOddMutualWitness p =
      (insert 0 (Nat.succ '' p.2), Nat.succ '' p.1 ∪ (· + 2) '' p.2) := by
  rfl

/- `evenOddMutualWitness` is Scott-continuous on `Set ℕ × Set ℕ`. -/
private theorem scottContinuous_evenOddMutualWitness :
    ScottContinuous evenOddMutualWitness := by
  intro D hDne _ u hu
  have h1 : u.1 = ⋃₀ (Prod.fst '' D) := by
    rw [← sSup_eq_sUnion]
    have hlub1 : IsLUB (Prod.fst '' D) u.1 :=
      ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hu.1 hp).1,
        fun B hB ↦ (hu.2 (show (B, u.2) ∈ upperBounds D from
          fun p hp ↦ ⟨hB ⟨p, hp, rfl⟩, (hu.1 hp).2⟩)).1⟩
    exact hlub1.unique (isLUB_sSup _)
  have h2 : u.2 = ⋃₀ (Prod.snd '' D) := by
    rw [← sSup_eq_sUnion]
    have hlub2 : IsLUB (Prod.snd '' D) u.2 :=
      ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hu.1 hp).2,
        fun B hB ↦ (hu.2 (show (u.1, B) ∈ upperBounds D from
          fun p hp ↦ ⟨(hu.1 hp).1, hB ⟨p, hp, rfl⟩⟩)).2⟩
    exact hlub2.unique (isLUB_sSup _)
  refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact evenOddMutualWitness.monotone (hu.1 hp),
    fun ⟨B₁, B₂⟩ hB ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · rw [evenOddMutualWitness_apply] at hk
    rcases hk with rfl | ⟨m, hm, rfl⟩
    · obtain ⟨p₀, hp₀⟩ := hDne
      exact (hB ⟨p₀, hp₀, rfl⟩).1 (Or.inl rfl)
    · rw [h2] at hm
      obtain ⟨_, ⟨p, hp, rfl⟩, hmp⟩ := hm
      exact (hB ⟨p, hp, rfl⟩).1 (Or.inr ⟨m, hmp, rfl⟩)
  · rw [evenOddMutualWitness_apply] at hk
    rcases hk with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [h1] at hm
      obtain ⟨_, ⟨p, hp, rfl⟩, hmp⟩ := hm
      exact (hB ⟨p, hp, rfl⟩).2 (Or.inl ⟨m, hmp, rfl⟩)
    · rw [h2] at hm
      obtain ⟨_, ⟨p, hp, rfl⟩, hmp⟩ := hm
      exact (hB ⟨p, hp, rfl⟩).2 (Or.inr ⟨m, hmp, rfl⟩)

/- Concrete Bekić mutual-recursion witness on `Set ℕ × Set ℕ`: the simultaneous least fixed
point and sequential Bekić components of `evenOddMutualWitness` compute the even and odd natural
numbers. -/
example :
    pataraiaLfp evenOddMutualWitness = ({n : ℕ | Even n}, {n : ℕ | Odd n}) ∧
      pataraiaLfp (bekicReducedFst evenOddMutualWitness) = {n : ℕ | Even n} ∧
      bekicSndLfp evenOddMutualWitness {n : ℕ | Even n} = {n : ℕ | Odd n} := by
  have hlfp : pataraiaLfp evenOddMutualWitness = ({n : ℕ | Even n}, {n : ℕ | Odd n}) := by
    apply le_antisymm
    · refine pataraiaLfp_le ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [evenOddMutualWitness_apply] at hk
        rcases hk with rfl | ⟨m, ⟨r, rfl⟩, rfl⟩
        · exact Even.zero
        · exact ⟨r + 1, by omega⟩
      · rw [evenOddMutualWitness_apply] at hk
        rcases hk with ⟨m, ⟨r, rfl⟩, rfl⟩ | ⟨m, ⟨r, rfl⟩, rfl⟩
        · exact ⟨r, by omega⟩
        · exact ⟨r + 1, by dsimp only; omega⟩
    · have hfix := map_pataraiaLfp evenOddMutualWitness
      rw [evenOddMutualWitness_apply] at hfix
      set E := (pataraiaLfp evenOddMutualWitness).1
      set O := (pataraiaLfp evenOddMutualWitness).2
      have hE : insert 0 (Nat.succ '' O) = E := congrArg Prod.fst hfix
      have hO : Nat.succ '' E ∪ (· + 2) '' O = O := congrArg Prod.snd hfix
      have hboth : ∀ n : ℕ, (Even n → n ∈ E) ∧ (Odd n → n ∈ O) := by
        intro n
        induction n with
        | zero =>
          refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          rw [← hE]
          exact Or.inl rfl
        | succ n ih =>
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [← hE]
            exact Or.inr ⟨n, ih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)), rfl⟩
          · rw [← hO]
            exact Or.inl ⟨n, ih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)), rfl⟩
      exact ⟨fun n hn ↦ (hboth n).1 hn, fun n hn ↦ (hboth n).2 hn⟩
  have hbekic := (bekic_simultaneous_leastFixedPoint evenOddMutualWitness).1
  have hpair : (pataraiaLfp (bekicReducedFst evenOddMutualWitness),
      bekicSndLfp evenOddMutualWitness (pataraiaLfp (bekicReducedFst evenOddMutualWitness))) =
      ({n : ℕ | Even n}, {n : ℕ | Odd n}) :=
    hbekic.symm.trans hlfp
  have hfst : pataraiaLfp (bekicReducedFst evenOddMutualWitness) = {n : ℕ | Even n} :=
    congrArg Prod.fst hpair
  have hsnd : bekicSndLfp evenOddMutualWitness {n : ℕ | Even n} = {n : ℕ | Odd n} := by
    have := congrArg Prod.snd hpair
    rwa [hfst] at this
  exact ⟨hlfp, hfst, hsnd⟩

end PaperLib.Order.FixedPoint
