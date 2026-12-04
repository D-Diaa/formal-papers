/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
public import PaperLib.SetTheory.InnerModel.MostowskiCollapse

import PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure
import PaperLib.SetTheory.InnerModel.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Defs
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.RelIso.Set
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Mostowski Collapse Invariance, Lévy Transfer, Transitive-Class Rigidity, and Ordinal Collapses

This module develops structural properties of `ZFSet.mostowskiCollapse`, `ZFSet.mostowskiImage`,
and `ZFSet.mostowskiCollapseSet` across downward-closed subrelations, inner-model transitive
classes, first-order $\mathcal{L}_{\in}$ formulas, and strict well-orders under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Downward-closed subrelations, transitivity, and end-extensions**: invariance of
   `ZFSet.mostowskiCollapse` on downward-closed `Subrel r p`, characterization of
   `ZFSet.mostowskiImage (Subrel r p)` and `ZFSet.mostowskiCollapseSet (Subrel r p)`,
   end-extension (`ZFClass.IsEndExtension`) inclusions, transitive-closure inclusions, and
   `mostowskiImage_downwardClosed_transitive_simp` on transitive classes.
2. **Extensionality, isomorphism criteria, and Lévy absoluteness transfer**:
   `mostowskiCollapse_isExtensional_iff_nonempty_relIso`,
   `mostowskiCollapse_subset_extensional_iff`,
   `mostowskiCollapse_subset_of_rel_of_isTrans`, `mostowskiCollapse_downwardClosed_injective`,
   `mostowskiCollapseSet_eq_iff_relIso`, `mostowskiImage_eq_iff_relIso`, and $\Delta_0$,
   $\Sigma_1$, and $\Pi_1$ realization transfer along `ZFSet.mostowskiCollapse r`.
3. **Isomorphism compatibility and transitive-class rigidity**: compatibility of `RelIso` with
   `ZFSet.mostowskiRelIso` and `ZFSet.mostowskiLanguageEquiv`, and full rigidity of transitive
   classes (`transitiveClass_eq_and_relIso_apply_eq`, `transitiveClass_relIso_self_eq_refl`,
   `transitiveClass_subsingleton_relIso`).
4. **Collapse of strict well-orders onto von Neumann ordinals**:
   `mostowskiImage_wellOrder_eq_vonNeumannOrd`, `mostowskiImage_wellOrder_iff_rank_lt`,
   `mostowskiImage_wellOrder_shrink_eq_vonNeumannOrd`, `mostowskiImage_ordinal_lt_eq_isOrdinal`,
   initial-segment collapses (`mostowskiCollapse_Iio_apply`, `mostowskiCollapseSet_Iio_eq_toZFSet`,
   `mostowskiImage_Iio_eq_vonNeumannOrd`, `mostowskiCollapse_of_relIso_Iio`), and finite ordinal
   collapses (`mostowskiImage_fin_eq_vonNeumannOrd`).
5. **Sharpness counterexample**: `exists_nonExtensional_nonInjective_mostowskiCollapse`.

## Main results

* `PaperLib.SetTheory.InnerModel.mostowskiCollapse_subrel_downwardClosed`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_subrel_downwardClosed`,
  `PaperLib.SetTheory.InnerModel.mem_mostowskiImage_subrel_iff`,
  `PaperLib.SetTheory.InnerModel.isTransitiveClass_mostowskiImage_subrel`,
  `PaperLib.SetTheory.InnerModel.isEndExtension_mostowskiImage_subrel`,
  `PaperLib.SetTheory.InnerModel.isEndExtension_mostowskiImage_univ`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_downwardClosed_transitive_simp`,
  `PaperLib.SetTheory.InnerModel.mem_mostowskiCollapseSet_subrel_iff`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapseSet_subrel_subset`,
  `PaperLib.SetTheory.InnerModel.isEndExtension_mostowskiCollapseSet_subrel`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_subset_mostowskiImage`,
  `PaperLib.SetTheory.InnerModel.transitiveClosure_mostowskiCollapse_subset_mostowskiImage`.
* `PaperLib.SetTheory.InnerModel.mostowskiCollapse_isExtensional_iff_nonempty_relIso`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_subset_extensional_iff`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_subset_of_rel_of_isTrans`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_downwardClosed_injective`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapseSet_eq_iff_relIso`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_eq_iff_relIso`,
  `PaperLib.SetTheory.InnerModel.realize_delta0_mostowskiCollapse_subtype_iff`,
  `PaperLib.SetTheory.InnerModel.realize_delta0_mostowskiCollapse_iff`,
  `PaperLib.SetTheory.InnerModel.realize_sigma1_mostowskiCollapse_upward`,
  `PaperLib.SetTheory.InnerModel.realize_pi1_mostowskiCollapse_downward`.
* `PaperLib.SetTheory.InnerModel.relIso_mostowskiRelIso_comm`,
  `PaperLib.SetTheory.InnerModel.relIso_mostowskiLanguageEquiv_comm`,
  `PaperLib.SetTheory.InnerModel.transitiveClass_eq_and_relIso_apply_eq`,
  `PaperLib.SetTheory.InnerModel.transitiveClass_relIso_self_eq_refl`,
  `PaperLib.SetTheory.InnerModel.transitiveClass_subsingleton_relIso`.
* `PaperLib.SetTheory.InnerModel.mostowskiImage_wellOrder_eq_vonNeumannOrd`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_wellOrder_iff_rank_lt`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_wellOrder_shrink_eq_vonNeumannOrd`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_ordinal_lt_eq_isOrdinal`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_Iio_apply`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapseSet_Iio_eq_toZFSet`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_Iio_eq_vonNeumannOrd`,
  `PaperLib.SetTheory.InnerModel.mostowskiCollapse_of_relIso_Iio`,
  `PaperLib.SetTheory.InnerModel.mostowskiImage_fin_eq_vonNeumannOrd`,
  `PaperLib.SetTheory.InnerModel.exists_nonExtensional_nonInjective_mostowskiCollapse`.

## References

* A. Mostowski, *An undecidable arithmetical statement*, Fund. Math. **36** (1949), 143–164.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam, 1980,
  Chapter III, ISBN 978-0-444-85401-8.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapters 6 and 12,
  ISBN 978-3-540-44085-7.

## Tags

Mostowski collapse, transitive class, rigidity, end-extension, Levy absoluteness, ordinal
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.SetTheory.InnerModel

/-! ### Section 1: Downward-Closed Subrelations, Transitivity, and End-Extensions -/

section DownwardClosedSubrelations

variable {α : Type v}

/-- Restricting a set-like well-founded relation `r` to a downward `r`-closed predicate `p`
preserves `ZFSet.mostowskiCollapse` pointwise:
`ZFSet.mostowskiCollapse (Subrel r p) a = ZFSet.mostowskiCollapse r a.1`. -/
theorem mostowskiCollapse_subrel_downwardClosed {r : α → α → Prop} [hwf : WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) (a : Subtype p) :
    ZFSet.mostowskiCollapse.{u} (Subrel r p) a = ZFSet.mostowskiCollapse.{u} r a.1 := by
  rcases a with ⟨a, ha⟩
  induction a using hwf.induction with
  | h a ih =>
    ext z
    simp only [ZFSet.mem_mostowskiCollapse_iff]
    constructor
    · rintro ⟨⟨b, hb⟩, hba, rfl⟩
      exact ⟨b, hba, (ih b hba hb).symm⟩
    · rintro ⟨b, hba, rfl⟩
      have hb : p b := hp ha hba
      exact ⟨⟨b, hb⟩, hba, ih b hba hb⟩

/-- On a downward `r`-closed predicate `p`, the Mostowski image class of `Subrel r p` equals the
image of `{x | p x}` under `ZFSet.mostowskiCollapse r`. -/
theorem mostowskiImage_subrel_downwardClosed {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    ZFSet.mostowskiImage.{u} (Subrel r p) =
      ZFSet.mostowskiCollapse.{u} r '' {x : α | p x} := by
  ext z
  simp only [ZFSet.mem_mostowskiImage_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, (mostowskiCollapse_subrel_downwardClosed hp ⟨a, ha⟩).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, mostowskiCollapse_subrel_downwardClosed hp ⟨a, ha⟩⟩

/-- Membership characterization for `ZFSet.mostowskiImage (Subrel r p)` when `p` is downward
`r`-closed. -/
theorem mem_mostowskiImage_subrel_iff {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) {z : ZFSet.{u}} :
    z ∈ ZFSet.mostowskiImage.{u} (Subrel r p) ↔
      ∃ a : α, p a ∧ ZFSet.mostowskiCollapse.{u} r a = z := by
  rw [mostowskiImage_subrel_downwardClosed hp, Set.mem_image]
  rfl

/-- For any downward `r`-closed predicate `p`, `ZFSet.mostowskiImage (Subrel r p)` is a transitive
class and a subclass of `ZFSet.mostowskiImage r`. -/
theorem isTransitiveClass_mostowskiImage_subrel {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    ZFClass.IsTransitiveClass (ZFSet.mostowskiImage.{u} (Subrel r p)) ∧
      ZFSet.mostowskiImage.{u} (Subrel r p) ⊆ ZFSet.mostowskiImage.{u} r := by
  refine ⟨ZFSet.isTransitiveClass_mostowskiImage (Subrel r p), fun z hz ↦ ?_⟩
  obtain ⟨a, _, rfl⟩ := (mem_mostowskiImage_subrel_iff hp).mp hz
  exact ZFSet.mostowskiCollapse_mem_mostowskiImage r a

/-- When `p` is downward `r`-closed, `ZFSet.mostowskiImage r` is an end-extension of
`ZFSet.mostowskiImage (Subrel r p)`. -/
theorem isEndExtension_mostowskiImage_subrel {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    ZFClass.IsEndExtension (ZFSet.mostowskiImage.{u} (Subrel r p)) (ZFSet.mostowskiImage.{u} r) :=
  let ⟨htrans, hsub⟩ := isTransitiveClass_mostowskiImage_subrel (r := r) hp
  htrans.isEndExtension hsub

/-- `Set.univ` is always an end-extension of `ZFSet.mostowskiImage r`. -/
theorem isEndExtension_mostowskiImage_univ (r : α → α → Prop) [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] :
    ZFClass.IsEndExtension (ZFSet.mostowskiImage.{u} r) Set.univ :=
  (ZFSet.isTransitiveClass_mostowskiImage r).isEndExtension_univ

/-- Every transitive class `M : ZFClass.{u}` (downward `∈`-closed) is fixed by
`ZFSet.mostowskiImage (Subrel (· ∈ ·) (· ∈ M))`. -/
@[simp]
theorem mostowskiImage_downwardClosed_transitive_simp {M : ZFClass.{u}}
    (hM : ZFClass.IsTransitiveClass M) :
    ZFSet.mostowskiImage.{u} (Subrel (· ∈ ·) (· ∈ M)) = M :=
  ZFSet.mostowskiImage_subrel_zfClass fun _ hx _ hy ↦ hM hx hy

/-- Membership in `ZFSet.mostowskiCollapseSet (Subrel r p)` for a `u`-small carrier and a
downward `r`-closed predicate `p`. -/
theorem mem_mostowskiCollapseSet_subrel_iff {r : α → α → Prop} [WellFounded r] [Small.{u} α]
    {p : α → Prop} (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) {z : ZFSet.{u}} :
    z ∈ ZFSet.mostowskiCollapseSet.{u} (Subrel r p) ↔
      ∃ a : α, p a ∧ ZFSet.mostowskiCollapse.{u} r a = z := by
  have : Small.{u} (Subtype p) := small_subset (s := Set.univ) (fun _ _ ↦ trivial)
  rw [← SetLike.mem_coe, ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage,
    mem_mostowskiImage_subrel_iff hp]

/-- For a `u`-small carrier and downward `r`-closed predicate `p`, the collapsed set of
`Subrel r p` is a transitive subset of `ZFSet.mostowskiCollapseSet r`. -/
theorem mostowskiCollapseSet_subrel_subset {r : α → α → Prop} [WellFounded r] [Small.{u} α]
    {p : α → Prop} (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    ZFSet.mostowskiCollapseSet.{u} (Subrel r p) ⊆ ZFSet.mostowskiCollapseSet.{u} r := by
  have : Small.{u} (Subtype p) := small_subset (s := Set.univ) (fun _ _ ↦ trivial)
  intro z hz
  obtain ⟨a, _, rfl⟩ := (mem_mostowskiCollapseSet_subrel_iff hp).mp hz
  exact ZFSet.mostowskiCollapse_mem_mostowskiCollapseSet a

/-- For a `u`-small carrier and downward `r`-closed `p`, `(ZFSet.mostowskiCollapseSet r : ZFClass)`
is an end-extension of `(ZFSet.mostowskiCollapseSet (Subrel r p) : ZFClass)`. -/
theorem isEndExtension_mostowskiCollapseSet_subrel {r : α → α → Prop} [WellFounded r]
    [Small.{u} α] {p : α → Prop} (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    ZFClass.IsEndExtension (ZFSet.mostowskiCollapseSet.{u} (Subrel r p) : ZFClass.{u})
      (ZFSet.mostowskiCollapseSet.{u} r : ZFClass.{u}) := by
  have : Small.{u} (Subtype p) := small_subset (s := Set.univ) (fun _ _ ↦ trivial)
  rw [ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage,
    ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage]
  exact isEndExtension_mostowskiImage_subrel hp

/-- Each collapsed set `ZFSet.mostowskiCollapse r a` is a subclass of `ZFSet.mostowskiImage r`. -/
theorem mostowskiCollapse_subset_mostowskiImage (r : α → α → Prop) [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] (a : α) :
    (ZFSet.mostowskiCollapse.{u} r a : ZFClass.{u}) ⊆ ZFSet.mostowskiImage.{u} r :=
  fun _ hz ↦ ZFSet.mem_mostowskiImage_of_mem (ZFSet.mostowskiCollapse_mem_mostowskiImage r a) hz

/-- Transitivity of `ZFSet.mostowskiImage r` extends to the full transitive closure of every
collapsed element `ZFSet.mostowskiCollapse r a`. -/
theorem transitiveClosure_mostowskiCollapse_subset_mostowskiImage (r : α → α → Prop) [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] (a : α) :
    ((ZFSet.mostowskiCollapse.{u} r a).transitiveClosure : ZFClass.{u}) ⊆
      ZFSet.mostowskiImage.{u} r :=
  (ZFClass.isTransitiveClass_iff_forall_transitiveClosure_subset.mp
    (ZFSet.isTransitiveClass_mostowskiImage r)) _ (ZFSet.mostowskiCollapse_mem_mostowskiImage r a)

end DownwardClosedSubrelations

/-! ### Section 2: Extensionality, Submodel Stability, and Lévy Transfer -/

section ExtensionalityAndSubmodels

variable {α : Type v}

/-- A set-like well-founded relation `r` is extensional if and only if `(α, r)` is
relation-isomorphic to `(ZFSet.mostowskiImage r, ∈)`. -/
theorem mostowskiCollapse_isExtensional_iff_nonempty_relIso (r : α → α → Prop) [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] :
    Relation.IsExtensional r ↔
      Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ ZFSet.mostowskiImage.{u} r)) := by
  constructor
  · intro _
    exact ⟨ZFSet.mostowskiRelIso.{u} r⟩
  · rintro ⟨e⟩
    have htrans : Relation.IsExtensional (Subrel (· ∈ ·) (· ∈ ZFSet.mostowskiImage.{u} r)) :=
      ZFSet.isExtensional_subrel_of_transitive
        (fun _ hx _ hy ↦ ZFSet.mem_mostowskiImage_of_mem hx hy)
    exact (e.isExtensional_iff).mpr htrans

/-- For an extensional set-like well-founded relation `r`,
`mostowskiCollapse r a ⊆ mostowskiCollapse r b` holds if and only if every `r`-predecessor of `a`
is an `r`-predecessor of `b`. -/
theorem mostowskiCollapse_subset_extensional_iff {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] {a b : α} :
    ZFSet.mostowskiCollapse.{u} r a ⊆ ZFSet.mostowskiCollapse.{u} r b ↔
      ∀ c : α, r c a → r c b := by
  rw [ZFSet.mostowskiCollapse_subset_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ZFSet.mostowskiCollapse_mem_of_rel (h c hc)⟩
  exact ZFSet.mostowskiCollapse_mem_mostowskiCollapse_iff.mp (h c hc)

/-- Under a transitive well-founded locally `Small.{u}` relation `r`, `r a b` implies
`ZFSet.mostowskiCollapse r a ⊆ ZFSet.mostowskiCollapse r b` (without requiring extensionality). -/
theorem mostowskiCollapse_subset_of_rel_of_isTrans {r : α → α → Prop} [WellFounded r]
    [IsTrans α r] [∀ a : α, Small.{u} {b : α // r b a}] {a b : α} (hab : r a b) :
    ZFSet.mostowskiCollapse.{u} r a ⊆ ZFSet.mostowskiCollapse.{u} r b :=
  ZFSet.mostowskiCollapse_subset_iff.mpr fun _ hca ↦
    ZFSet.mostowskiCollapse_mem_of_rel (_root_.trans hca hab)

/-- For an extensional set-like well-founded relation `r` and downward `r`-closed predicate `p`,
the restricted Mostowski collapse `ZFSet.mostowskiCollapse (Subrel r p)` is injective. -/
theorem mostowskiCollapse_downwardClosed_injective {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r] {p : α → Prop}
    (hp : ∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) :
    Function.Injective (ZFSet.mostowskiCollapse.{u} (Subrel r p)) := by
  have : Relation.IsExtensional (Subrel r p) := Subrel.isExtensional_of_downwardClosed hp
  exact ZFSet.mostowskiCollapse_injective

/-- For a transitive ZFC set `T` and `u`-small well-founded relation `r`, `(α, r)` is isomorphic
to `(T, ∈)` if and only if `r` is extensional and `T = ZFSet.mostowskiCollapseSet r`. -/
theorem mostowskiCollapseSet_eq_iff_relIso {r : α → α → Prop} [WellFounded r] [Small.{u} α]
    {T : ZFSet.{u}} (hT : T.IsTransitive) :
    Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ T)) ↔
      Relation.IsExtensional r ∧ T = ZFSet.mostowskiCollapseSet.{u, v} r := by
  constructor
  · rintro ⟨e⟩
    have : Relation.IsExtensional (Subrel (· ∈ ·) (· ∈ T)) := hT.isExtensional_subrel
    exact ⟨e.isExtensional, (ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso hT e).1⟩
  · rintro ⟨hext, rfl⟩
    exact ⟨ZFSet.mostowskiCollapseRelIso.{u, v} r⟩

/-- For a transitive class `M : ZFClass.{u}` and locally `Small.{u}` well-founded relation `r`,
`(α, r)` is isomorphic to `(M, ∈)` if and only if `r` is extensional and
`M = ZFSet.mostowskiImage r`. -/
theorem mostowskiImage_eq_iff_relIso {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] {M : ZFClass.{u}}
    (hM : ZFClass.IsTransitiveClass M) :
    Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M)) ↔
      Relation.IsExtensional r ∧ M = ZFSet.mostowskiImage.{u} r := by
  constructor
  · rintro ⟨e⟩
    have : Relation.IsExtensional (Subrel (· ∈ ·) (· ∈ M)) :=
      ZFSet.isExtensional_subrel_of_transitive fun _ hx _ hy ↦ hM hx hy
    exact ⟨e.isExtensional,
      (ZFSet.eq_and_class_eq_range_mostowskiCollapse_of_relIso
        (fun _ hx _ hy ↦ hM hx hy) e).1⟩
  · rintro ⟨hext, rfl⟩
    exact ⟨ZFSet.mostowskiRelIso.{u} r⟩

/-- First-order $\Delta_0$-absoluteness transfer from `(α, setStructureOfRel r)` directly into the
ambient ZFC universe `ZFSet.{u}` along `ZFSet.mostowskiCollapse r`. -/
theorem realize_delta0_mostowskiCollapse_subtype_iff {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} {n : ℕ} {φ : Language.set.BoundedFormula β n} (hφ : φ.IsDelta0)
    (v : β → α) (xs : Fin n → α) :
    φ.Realize (ZFSet.mostowskiCollapse.{u} r ∘ v) (ZFSet.mostowskiCollapse.{u} r ∘ xs) ↔
      @Language.BoundedFormula.Realize Language.set α
        (Language.setStructureOfRel r) β n φ v xs := by
  have h1 :
      φ.Realize (ZFSet.mostowskiCollapse.{u} r ∘ v) (ZFSet.mostowskiCollapse.{u} r ∘ xs) ↔
        φ.Realize (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs) :=
    hφ.realize_subtype_iff (ZFSet.isTransitiveClass_mostowskiImage r)
      (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs)
  exact h1.trans (ZFSet.realize_boundedFormula_mostowskiCollapse_iff r φ v xs)

/-- First-order $\Delta_0$-absoluteness transfer between `(ZFSet.mostowskiImage r, ∈)` and
ambient `ZFSet.{u}` for collapsed parameters and tuples. -/
theorem realize_delta0_mostowskiCollapse_iff {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} {n : ℕ} {φ : Language.set.BoundedFormula β n} (hφ : φ.IsDelta0)
    (v : β → α) (xs : Fin n → α) :
    φ.Realize (ZFSet.mostowskiCollapse.{u} r ∘ v) (ZFSet.mostowskiCollapse.{u} r ∘ xs) ↔
      φ.Realize (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs) :=
  hφ.realize_subtype_iff (ZFSet.isTransitiveClass_mostowskiImage r)
    (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs)

/-- First-order $\Sigma_1$ upward absoluteness from `(α, setStructureOfRel r)` into ambient
`ZFSet.{u}` along `ZFSet.mostowskiCollapse r`. -/
theorem realize_sigma1_mostowskiCollapse_upward {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} {n : ℕ} {φ : Language.set.BoundedFormula β n} (hφ : φ.IsSigma1)
    (v : β → α) (xs : Fin n → α)
    (h : @Language.BoundedFormula.Realize Language.set α
      (Language.setStructureOfRel r) β n φ v xs) :
    φ.Realize (ZFSet.mostowskiCollapse.{u} r ∘ v) (ZFSet.mostowskiCollapse.{u} r ∘ xs) := by
  have him : φ.Realize (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs) :=
    (ZFSet.realize_boundedFormula_mostowskiCollapse_iff r φ v xs).mpr h
  have huniv :=
    hφ.isUpwardAbsolute_of_isEndExtension (isEndExtension_mostowskiImage_univ r)
      (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs) him
  exact (ZFClass.realize_boundedFormula_univ_iff φ
    (Set.inclusion (isEndExtension_mostowskiImage_univ r).subset ∘
      (ZFSet.mostowskiRelIso.{u} r ∘ v))
    (Set.inclusion (isEndExtension_mostowskiImage_univ r).subset ∘
      (ZFSet.mostowskiRelIso.{u} r ∘ xs))).mpr huniv

/-- First-order $\Pi_1$ downward absoluteness from ambient `ZFSet.{u}` into
`(α, setStructureOfRel r)` along `ZFSet.mostowskiCollapse r`. -/
theorem realize_pi1_mostowskiCollapse_downward {r : α → α → Prop} [WellFounded r]
    [∀ a : α, Small.{u} {b : α // r b a}] [Relation.IsExtensional r]
    {β : Type w} {n : ℕ} {φ : Language.set.BoundedFormula β n} (hφ : φ.IsPi1)
    (v : β → α) (xs : Fin n → α)
    (h : φ.Realize (ZFSet.mostowskiCollapse.{u} r ∘ v)
      (ZFSet.mostowskiCollapse.{u} r ∘ xs)) :
    @Language.BoundedFormula.Realize Language.set α
      (Language.setStructureOfRel r) β n φ v xs := by
  have him : φ.Realize (ZFSet.mostowskiRelIso.{u} r ∘ v) (ZFSet.mostowskiRelIso.{u} r ∘ xs) :=
    hφ.realize_of_realize_subtype (ZFSet.isTransitiveClass_mostowskiImage r) h
  exact (ZFSet.realize_boundedFormula_mostowskiCollapse_iff r φ v xs).mp him

end ExtensionalityAndSubmodels

/-! ### Section 3: Isomorphism Compatibility and Transitive-Class Rigidity -/

section IsomorphismAndRigidity

/-- Compatibility of `ZFSet.mostowskiRelIso` with any relation isomorphism `e : r ≃r s`. -/
theorem relIso_mostowskiRelIso_comm {α : Type v} {β : Type w}
    {r : α → α → Prop} {s : β → β → Prop} [WellFounded r] [WellFounded s]
    [∀ a, Small.{u} {a' : α // r a' a}] [∀ b, Small.{u} {b' : β // s b' b}]
    [Relation.IsExtensional r] (e : r ≃r s) (a : α) :
    have : Relation.IsExtensional s := (e.isExtensional_iff).mp inferInstance
    (ZFSet.mostowskiRelIso.{u} s (e a)).1 = (ZFSet.mostowskiRelIso.{u} r a).1 := by
  have : Relation.IsExtensional s := (e.isExtensional_iff).mp inferInstance
  exact e.mostowskiCollapse_apply a

/-- Compatibility of `ZFSet.mostowskiLanguageEquiv` with any relation isomorphism `e : r ≃r s`. -/
theorem relIso_mostowskiLanguageEquiv_comm {α : Type v} {β : Type w}
    {r : α → α → Prop} {s : β → β → Prop} [WellFounded r] [WellFounded s]
    [∀ a, Small.{u} {a' : α // r a' a}] [∀ b, Small.{u} {b' : β // s b' b}]
    [Relation.IsExtensional r] (e : r ≃r s) (a : α) :
    have : Relation.IsExtensional s := (e.isExtensional_iff).mp inferInstance
    (let _ : Language.set.Structure α := Language.setStructureOfRel r
     let _ : Language.set.Structure β := Language.setStructureOfRel s
     ((ZFSet.mostowskiLanguageEquiv.{u} s (e a) : ZFSet.mostowskiImage.{u} s) : ZFSet.{u}) =
       ((ZFSet.mostowskiLanguageEquiv.{u} r a : ZFSet.mostowskiImage.{u} r) : ZFSet.{u})) := by
  have : Relation.IsExtensional s := (e.isExtensional_iff).mp inferInstance
  exact e.mostowskiCollapse_apply a

/-- Rigidity of transitive classes (`ZFClass.IsTransitiveClass`): any `∈`-isomorphism between
transitive classes `M₁` and `M₂` forces `M₁ = M₂` and acts as the identity on `M₁`. -/
theorem transitiveClass_eq_and_relIso_apply_eq {M₁ M₂ : ZFClass.{u}}
    (h₁ : ZFClass.IsTransitiveClass M₁) (h₂ : ZFClass.IsTransitiveClass M₂)
    (e : Subrel (· ∈ ·) (· ∈ M₁) ≃r Subrel (· ∈ ·) (· ∈ M₂)) :
    M₁ = M₂ ∧ ∀ x : M₁, (e x : ZFSet.{u}) = x.1 := by
  obtain ⟨hM₂, he⟩ := ZFSet.eq_and_class_eq_range_mostowskiCollapse_of_relIso
    (fun _ hx _ hy ↦ h₂ hx hy) e
  have hM₁ : ZFSet.mostowskiImage.{u} (Subrel (· ∈ ·) (· ∈ M₁)) = M₁ :=
    mostowskiImage_downwardClosed_transitive_simp h₁
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [← hM₁, ZFSet.mostowskiImage_def, ← hM₂]
  · exact (he x).trans (ZFSet.mostowskiCollapse_subrel_zfClass (fun _ hx _ hy ↦ h₁ hx hy) x)

/-- Every `∈`-automorphism of a transitive class `M : ZFClass.{u}` is the identity isomorphism. -/
theorem transitiveClass_relIso_self_eq_refl {M : ZFClass.{u}}
    (hM : ZFClass.IsTransitiveClass M)
    (e : Subrel (· ∈ ·) (· ∈ M) ≃r Subrel (· ∈ ·) (· ∈ M)) :
    e = RelIso.refl _ :=
  RelIso.ext fun x ↦ Subtype.ext ((transitiveClass_eq_and_relIso_apply_eq hM hM e).2 x)

/-- At most one `∈`-isomorphism can exist between any two transitive classes. -/
theorem transitiveClass_subsingleton_relIso {M₁ M₂ : ZFClass.{u}}
    (h₁ : ZFClass.IsTransitiveClass M₁) (h₂ : ZFClass.IsTransitiveClass M₂) :
    Subsingleton (Subrel (· ∈ ·) (· ∈ M₁) ≃r Subrel (· ∈ ·) (· ∈ M₂)) :=
  ⟨fun e₁ e₂ ↦ RelIso.ext fun x ↦ Subtype.ext <|
    ((transitiveClass_eq_and_relIso_apply_eq h₁ h₂ e₁).2 x).trans
      ((transitiveClass_eq_and_relIso_apply_eq h₁ h₂ e₂).2 x).symm⟩

end IsomorphismAndRigidity

/-! ### Section 4: Collapse of Strict Well-Orders onto Von Neumann Ordinals -/

section WellOrderOrdinalCollapse

/-- For any strict well-order `r` on `α : Type u`, its Mostowski image class equals the von
Neumann ordinal `(Ordinal.type r).toZFSet` viewed as a class. -/
theorem mostowskiImage_wellOrder_eq_vonNeumannOrd {α : Type u} (r : α → α → Prop)
    [IsWellOrder α r] :
    ZFSet.mostowskiImage.{u} r = ((Ordinal.type r).toZFSet : ZFClass.{u}) := by
  rw [← ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage,
    ZFSet.mostowskiCollapseSet_eq_toZFSet_type]

/-- Universe-polymorphic membership characterization of `ZFSet.mostowskiImage r` for any
locally `Small.{u}` strict well-order `r` on `α : Type v`. -/
theorem mostowskiImage_wellOrder_iff_rank_lt {α : Type v} (r : α → α → Prop)
    [IsWellOrder α r] [∀ a : α, Small.{u} {b : α // r b a}] {z : ZFSet.{u}} :
    z ∈ ZFSet.mostowskiImage.{u} r ↔
      z.IsOrdinal ∧ Ordinal.lift.{v} z.rank < Ordinal.lift.{u} (Ordinal.type r) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨ZFSet.isOrdinal_mostowskiCollapse r a, ?_⟩
    rw [ZFSet.lift_rank_mostowskiCollapse_of_isWellOrder]
    exact Ordinal.lift_lt.mpr (Ordinal.typein_lt_type r a)
  · rintro ⟨hz, hlt⟩
    obtain ⟨o, ho, hlift⟩ := Ordinal.lt_lift_iff.mp hlt
    obtain ⟨a, ha⟩ := Ordinal.typein_surj r ho
    refine ⟨a, ?_⟩
    have hrank : (ZFSet.mostowskiCollapse.{u} r a).rank = z.rank := by
      apply Ordinal.lift_inj.{v}.mp
      rw [ZFSet.lift_rank_mostowskiCollapse_of_isWellOrder, ha, hlift]
    have hord_col : (ZFSet.mostowskiCollapse.{u} r a).IsOrdinal :=
      ZFSet.isOrdinal_mostowskiCollapse r a
    rw [← hord_col.toZFSet_rank_eq, hrank, hz.toZFSet_rank_eq]

/-- For a `u`-small strict well-order `r` on `α : Type v`, `ZFSet.mostowskiImage r` equals the
rank von Neumann ordinal of `ZFSet.mostowskiCollapseSet r`. -/
theorem mostowskiImage_wellOrder_shrink_eq_vonNeumannOrd {α : Type v} (r : α → α → Prop)
    [IsWellOrder α r] [Small.{u} α] :
    ZFSet.mostowskiImage.{u} r =
      ((ZFSet.mostowskiCollapseSet.{u, v} r).rank.toZFSet : ZFClass.{u}) ∧
      Ordinal.lift.{v} (ZFSet.mostowskiCollapseSet.{u, v} r).rank =
        Ordinal.lift.{u} (Ordinal.type r) := by
  have hord : (ZFSet.mostowskiCollapseSet.{u, v} r).IsOrdinal :=
    ZFSet.isOrdinal_mostowskiCollapseSet r
  refine ⟨?_, ZFSet.lift_rank_mostowskiCollapseSet_of_isWellOrder r⟩
  rw [← ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage, hord.toZFSet_rank_eq]

/-- The Mostowski image class of `(Ordinal.{u}, <)` is the proper class of all von Neumann
ordinals. -/
@[simp]
theorem mostowskiImage_ordinal_lt_eq_isOrdinal :
    ZFSet.mostowskiImage.{u} ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) =
      {z : ZFSet.{u} | z.IsOrdinal} := by
  ext z
  simp only [ZFSet.mem_mostowskiImage_iff, ZFSet.mostowskiCollapse_ordinal_lt,
    Set.mem_ofPred_eq, ZFSet.isOrdinal_iff_mem_range_toZFSet, Set.mem_range]

/-- Restricting `(Ordinal.{u}, <)` to `Set.Iio δ` preserves `ZFSet.mostowskiCollapse x =
x.1.toZFSet`. -/
@[simp]
theorem mostowskiCollapse_Iio_apply (δ : Ordinal.{u}) (x : Set.Iio δ) :
    ZFSet.mostowskiCollapse.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio δ)) x =
      x.1.toZFSet := by
  rw [mostowskiCollapse_subrel_downwardClosed (fun _ hx _ hy ↦ hy.trans hx),
    ZFSet.mostowskiCollapse_ordinal_lt]

/-- Collapsing `(Set.Iio δ, <)` recovers the exact von Neumann ordinal `δ.toZFSet`. -/
@[simp]
theorem mostowskiCollapseSet_Iio_eq_toZFSet (δ : Ordinal.{u}) :
    ZFSet.mostowskiCollapseSet.{u, u + 1}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio δ)) =
      δ.toZFSet := by
  ext z
  rw [ZFSet.mem_mostowskiCollapseSet_iff, Ordinal.mem_toZFSet_iff]
  simp only [mostowskiCollapse_Iio_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩⟩

/-- The Mostowski image class of `(Set.Iio δ, <)` is the von Neumann ordinal class
`(δ.toZFSet : ZFClass)`. -/
@[simp]
theorem mostowskiImage_Iio_eq_vonNeumannOrd (δ : Ordinal.{u}) :
    ZFSet.mostowskiImage.{u}
        (Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio δ)) =
      (δ.toZFSet : ZFClass.{u}) := by
  rw [← ZFSet.coe_mostowskiCollapseSet_eq_mostowskiImage, mostowskiCollapseSet_Iio_eq_toZFSet]

/-- Any `u`-small well-founded relation `s` isomorphic to `(Set.Iio δ, <)` collapses to
`δ.toZFSet` and sends each `b` to `(e b).1.toZFSet`. -/
theorem mostowskiCollapse_of_relIso_Iio {β : Type w} {s : β → β → Prop} [WellFounded s]
    [Small.{u} β] {δ : Ordinal.{u}}
    (e : s ≃r Subrel ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) (· ∈ Set.Iio δ)) :
    ZFSet.mostowskiCollapseSet.{u, w} s = δ.toZFSet ∧
      ZFSet.mostowskiImage.{u} s = (δ.toZFSet : ZFClass.{u}) ∧
      ∀ b : β, ZFSet.mostowskiCollapse.{u, w} s b = (e b).1.toZFSet := by
  refine ⟨?_, ?_, fun b ↦ ?_⟩
  · rw [e.mostowskiCollapseSet_eq, mostowskiCollapseSet_Iio_eq_toZFSet]
  · rw [e.mostowskiImage_eq, mostowskiImage_Iio_eq_vonNeumannOrd]
  · rw [← e.mostowskiCollapse_apply b, mostowskiCollapse_Iio_apply]

/-- For any `n : ℕ`, collapsing `(Fin n, <)` into `ZFSet.{u}` yields the finite von Neumann
ordinal `((n : Ordinal.{u}).toZFSet : ZFClass.{u})`. -/
@[simp]
theorem mostowskiImage_fin_eq_vonNeumannOrd (n : ℕ) :
    ZFSet.mostowskiImage.{u} ((· < ·) : Fin n → Fin n → Prop) =
      ((n : Ordinal.{u}).toZFSet : ZFClass.{u}) := by
  obtain ⟨him, hrank⟩ :=
    mostowskiImage_wellOrder_shrink_eq_vonNeumannOrd.{u, 0} ((· < ·) : Fin n → Fin n → Prop)
  have hrank' : (ZFSet.mostowskiCollapseSet.{u, 0} ((· < ·) : Fin n → Fin n → Prop)).rank = n := by
    apply Ordinal.lift_inj.{0, u}.mp
    rw [hrank, Ordinal.type_fin, Ordinal.lift_natCast, Ordinal.lift_natCast]
  rw [him, hrank']

end WellOrderOrdinalCollapse

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness uniting `Relation.IsExtensional`, downward-closed subrelations,
`ZFSet.mostowskiImage` transitivity, and von Neumann ordinal collapse on `Fin 3`. -/
private theorem exists_mostowskiImage_rigidity_witness :
    ∃ (α : Type) (_ : Nontrivial α) (r : α → α → Prop) (_ : IsWellOrder α r)
      (p : α → Prop),
      (∀ ⦃x⦄, p x → ∀ ⦃y⦄, r y x → p y) ∧
        Relation.IsExtensional (Subrel r p) ∧
        Function.Injective (ZFSet.mostowskiCollapse.{u} r) ∧
        ZFClass.IsTransitiveClass (ZFSet.mostowskiImage.{u} (Subrel r p)) ∧
        ZFSet.mostowskiImage.{u} r = ((3 : Ordinal.{u}).toZFSet : ZFClass.{u}) := by
  refine ⟨Fin 3, inferInstance, (· < ·), inferInstance, (· < 2),
    (fun _ hx _ hy ↦ hy.trans hx),
    Subrel.isExtensional_of_downwardClosed (fun _ hx _ hy ↦ hy.trans hx),
    ZFSet.mostowskiCollapse_injective, ZFSet.isTransitiveClass_mostowskiImage _, ?_⟩
  simp

/-- Sharpness counterexample: the empty relation on `Fin 2` admits a membership-matching
injective map `0 ↦ ∅`, `1 ↦ {{∅}}` without transitive range, yet fails extensionality and
fails injectivity of `ZFSet.mostowskiCollapse`. -/
theorem exists_nonExtensional_nonInjective_mostowskiCollapse :
    ∃ (r : Fin 2 → Fin 2 → Prop) (_ : WellFounded r) (f : Fin 2 → ZFSet.{u}),
      Function.Injective f ∧ (∀ a b, r a b ↔ f a ∈ f b) ∧
        ¬ Relation.IsExtensional r ∧
        ¬ Function.Injective (ZFSet.mostowskiCollapse.{u, 0} r) ∧
        (∀ a b, ZFSet.mostowskiCollapse.{u, 0} r b ∈
          ZFSet.mostowskiCollapse.{u, 0} r a ↔ r b a) := by
  refine ⟨fun _ _ ↦ False, inferInstance, fun i ↦ if i.1 = 0 then ∅ else {{∅}}, ?_, ?_,
    Relation.not_isExtensional_fin_two_false, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · have h0 : (∅ : ZFSet.{u}) = {{∅}} := by simpa [ha, hb] using hab
      exact False.elim (ZFSet.not_nonempty_empty (h0 ▸ ZFSet.singleton_nonempty {∅}))
    · have h0 : ({{∅}} : ZFSet.{u}) = ∅ := by simpa [ha, hb] using hab
      exact False.elim (ZFSet.not_nonempty_empty (h0.symm ▸ ZFSet.singleton_nonempty {∅}))
    · exact Fin.ext (by omega)
  · intro a b
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, ZFSet.mem_singleton, false_iff]
      exact fun h ↦ ZFSet.not_nonempty_empty (h ▸ ZFSet.singleton_nonempty ∅)
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, false_iff]
      exact ZFSet.mem_irrefl _
  · rw [ZFSet.mostowskiCollapse_injective_iff_isExtensional]
    exact Relation.not_isExtensional_fin_two_false
  · intro a b
    simp [ZFSet.mostowskiCollapse_false, ZFSet.notMem_empty]

end Witnesses

end PaperLib.SetTheory.InnerModel

end
