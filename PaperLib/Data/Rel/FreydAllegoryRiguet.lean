/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Rel

import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.CongrM
import Mathlib.Tactic.Set

/-!
# Freyd Tabular Division Allegories, Schröder–Dedekind Calculus, and Riguet's Theorem

This module develops the calculus of heterogeneous binary relations `Rel α β := α → β → Prop`
together with its abstract categorical axiomatization via Freyd–Scedrov tabular division
allegories and Riguet's 1948 structure theorem for difunctional relations. All proofs use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.relEquivSetRel`: order-preserving equivalence between
  curried relations `Rel α β` and pair-set relations `SetRel α β`.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.relId`, `PaperLib.Data.Rel.FreydAllegoryRiguet.relComp`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.relConv`, `PaperLib.Data.Rel.FreydAllegoryRiguet.relGraph`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.relDom`, `PaperLib.Data.Rel.FreydAllegoryRiguet.relCod`:
  identity, diagrammatic composition, converse, function graph, domain, and codomain for `Rel`.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.relLeftRes`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.relRightRes`: left and right relational residuals.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.IsUnivalentRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.IsTotalRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.IsInjectiveRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.IsSurjectiveRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.IsMapRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.IsBijectiveMapRel`:
  functional relation predicates on `Rel`.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.FreydAllegory`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.DivisionAllegory`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.TabularDivisionAllegory`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.relTabularDivisionAllegory`: Freyd–Scedrov allegories,
  division allegories, tabulations, and the canonical concrete model on `Type u` and `Rel`.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.IsDifunctionalRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.leftKernelRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.rightKernelRel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.leftKernelSetoid`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.rightKernelSetoid`: difunctional relations and their
  domain and codomain kernel equivalences.

## Main results

* `PaperLib.Data.Rel.FreydAllegoryRiguet.schroder_cyclic_equiv`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.dedekindModularLaw_rel`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.dedekindModularLaw_rel_eq`: Schröder's cyclic equivalence
  and Dedekind's modular law for heterogeneous relations.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.galoisConnection_relComp_relLeftRes`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.galoisConnection_relComp_relRightRes`: Galois connections
  for left and right relational residuals together with Schröder complement identities.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.isMapRel_iff_exists_graph`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.isBijectiveMapRel_iff_exists_equiv`: characterizations of
  maps and bijective maps as graphs of functions and equivalences.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.FreydAllegory.tabulation_unique_iso`: uniqueness of
  tabulations in any Freyd allegory up to unique allegory isomorphism.
* `PaperLib.Data.Rel.FreydAllegoryRiguet.riguet_difunctional_partialBijection_factor`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.isDifunctionalRel_iff_exists_univalent_factor`,
  `PaperLib.Data.Rel.FreydAllegoryRiguet.isDifunctionalRel_iff_exists_disjoint_rectangles`: Riguet's
  structure theorem for difunctional relations via partial quotient bijections, cospans of
  univalent relations, and disjoint rectangular block decompositions.

## References

* P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library **39**,
  North-Holland, Amsterdam, 1990, `doi:10.1016/s0924-6509(08)x7003-5`.
* J. Riguet, "Relations binaires, fermetures, correspondances de Galois", *Bull. Soc. Math.
  France* **76** (1948), 114–155, `doi:10.24033/bsmf.1401`.
* A. Tarski, "On the calculus of relations", *J. Symbolic Logic* **6** (1941), no. 3, 73–89,
  `doi:10.2307/2268577`.
* S. Givant, *Introduction to Relation Algebras*, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-65235-1`.

## Tags

binary relations, allegory, division allegory, tabulation, difunctional relation, Riguet's theorem
-/

public section

namespace PaperLib.Data.Rel.FreydAllegoryRiguet

universe u v w u₁

/-! ### Part I: Heterogeneous Relation Calculus and `SetRel` Interoperability -/

section RelationBasics

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type u₁}

private theorem rel_ext {R S : Rel α β} (h : ∀ a b, R a b ↔ S a b) : R = S := by
  funext a b; exact propext (h a b)

/-- Convert a curried relation `Rel α β` into a set-of-pairs relation `SetRel α β`. -/
def relToSetRel (R : Rel α β) : SetRel α β := { p | R p.1 p.2 }

/-- Definitional unfolding of `relToSetRel`. -/
theorem relToSetRel_def (R : Rel α β) : relToSetRel R = { p | R p.1 p.2 } := by rfl

/-- Membership characterization for `relToSetRel`. -/
@[simp] theorem mem_relToSetRel (R : Rel α β) (p : α × β) :
    p ∈ relToSetRel R ↔ R p.1 p.2 := Iff.rfl

/-- Convert a set-of-pairs relation `SetRel α β` into a curried relation `Rel α β`. -/
def setRelToRel (R : SetRel α β) : Rel α β := fun a b ↦ (a, b) ∈ R

/-- Definitional unfolding of `setRelToRel`. -/
theorem setRelToRel_def (R : SetRel α β) : setRelToRel R = fun a b ↦ (a, b) ∈ R := by rfl

/-- Pointwise evaluation of `setRelToRel`. -/
@[simp] theorem setRelToRel_apply (R : SetRel α β) (a : α) (b : β) :
    setRelToRel R a b ↔ (a, b) ∈ R := Iff.rfl

/-- Round-trip cancellation `setRelToRel (relToSetRel R) = R`. -/
@[simp] theorem setRelToRel_relToSetRel (R : Rel α β) : setRelToRel (relToSetRel R) = R := by rfl

/-- Round-trip cancellation `relToSetRel (setRelToRel R) = R`. -/
@[simp] theorem relToSetRel_setRelToRel (R : SetRel α β) :
    relToSetRel (setRelToRel R) = R := by rfl

/-- Equivalence between curried relations `Rel α β` and set-of-pairs relations `SetRel α β`. -/
def relEquivSetRel : Rel α β ≃ SetRel α β where
  toFun := relToSetRel
  invFun := setRelToRel
  left_inv := setRelToRel_relToSetRel
  right_inv := relToSetRel_setRelToRel

/-- Forward evaluation of `relEquivSetRel`. -/
@[simp] theorem relEquivSetRel_apply (R : Rel α β) : relEquivSetRel R = relToSetRel R := by rfl

/-- Inverse evaluation of `relEquivSetRel`. -/
@[simp] theorem relEquivSetRel_symm_apply (R : SetRel α β) :
    relEquivSetRel.symm R = setRelToRel R := by rfl

/-- `relToSetRel` is an order embedding between `Rel α β` and `SetRel α β`. -/
theorem relToSetRel_le_iff {R S : Rel α β} : relToSetRel R ≤ relToSetRel S ↔ R ≤ S :=
  ⟨fun h a b hab ↦ (mem_relToSetRel S (a, b)).mp (h ((mem_relToSetRel R (a, b)).mpr hab)),
    fun h p hp ↦ h p.1 p.2 hp⟩

/-- The identity relation on `α`. -/
def relId (α : Type u) : Rel α α := Eq

/-- Definitional unfolding of `relId`. -/
theorem relId_def (α : Type u) : relId α = Eq := by rfl

/-- Pointwise evaluation of `relId`. -/
@[simp] theorem relId_apply (a b : α) : relId α a b ↔ a = b := Iff.rfl

/-- Relational composition in diagrammatic order: `(relComp R S) a c ↔ ∃ b, R a b ∧ S b c`. -/
def relComp (R : Rel α β) (S : Rel β γ) : Rel α γ := fun a c ↦ ∃ b, R a b ∧ S b c

/-- Definitional unfolding of `relComp`. -/
theorem relComp_def (R : Rel α β) (S : Rel β γ) :
    relComp R S = fun a c ↦ ∃ b, R a b ∧ S b c := by rfl

/-- Pointwise evaluation of `relComp`. -/
@[simp] theorem relComp_apply (R : Rel α β) (S : Rel β γ) (a : α) (c : γ) :
    relComp R S a c ↔ ∃ b, R a b ∧ S b c := Iff.rfl

/-- The converse (transpose) of a heterogeneous relation. -/
def relConv (R : Rel α β) : Rel β α := fun b a ↦ R a b

/-- Definitional unfolding of `relConv`. -/
theorem relConv_def (R : Rel α β) : relConv R = fun b a ↦ R a b := by rfl

/-- Pointwise evaluation of `relConv`. -/
@[simp] theorem relConv_apply (R : Rel α β) (b : β) (a : α) :
    relConv R b a ↔ R a b := Iff.rfl

/-- The graph of a function `f : α → β` viewed as a heterogeneous relation. -/
def relGraph (f : α → β) : Rel α β := fun a b ↦ f a = b

/-- Definitional unfolding of `relGraph`. -/
theorem relGraph_def (f : α → β) : relGraph f = fun a b ↦ f a = b := by rfl

/-- Pointwise evaluation of `relGraph`. -/
@[simp] theorem relGraph_apply (f : α → β) (a : α) (b : β) :
    relGraph f a b ↔ f a = b := Iff.rfl

/-- The domain of a relation `R : Rel α β`. -/
def relDom (R : Rel α β) : Set α := { a | ∃ b, R a b }

/-- Definitional unfolding of `relDom`. -/
theorem relDom_def (R : Rel α β) : relDom R = { a | ∃ b, R a b } := by rfl

/-- Membership characterization for `relDom`. -/
@[simp] theorem mem_relDom (R : Rel α β) (a : α) : a ∈ relDom R ↔ ∃ b, R a b := Iff.rfl

/-- The codomain (range) of a relation `R : Rel α β`. -/
def relCod (R : Rel α β) : Set β := { b | ∃ a, R a b }

/-- Definitional unfolding of `relCod`. -/
theorem relCod_def (R : Rel α β) : relCod R = { b | ∃ a, R a b } := by rfl

/-- Membership characterization for `relCod`. -/
@[simp] theorem mem_relCod (R : Rel α β) (b : β) : b ∈ relCod R ↔ ∃ a, R a b := Iff.rfl

/-- `relToSetRel` sends `relId` to `SetRel.id`. -/
@[simp] theorem relToSetRel_relId : relToSetRel (relId α) = SetRel.id := by
  ext ⟨a, b⟩; simp [SetRel.id]

/-- `relToSetRel` intertwines `relConv` with `SetRel.inv`. -/
@[simp] theorem relToSetRel_relConv (R : Rel α β) :
    relToSetRel (relConv R) = (relToSetRel R).inv := by ext ⟨b, a⟩; simp [SetRel.inv]

/-- `relToSetRel` intertwines `relComp` with `SetRel.comp`. -/
@[simp] theorem relToSetRel_relComp (R : Rel α β) (S : Rel β γ) :
    relToSetRel (relComp R S) = SetRel.comp (relToSetRel R) (relToSetRel S) := by
  ext ⟨a, c⟩; simp [SetRel.comp]

/-- `relToSetRel` sends `relGraph` to `Function.graph`. -/
@[simp] theorem relToSetRel_relGraph (f : α → β) :
    relToSetRel (relGraph f) = Function.graph f := by ext ⟨a, b⟩; simp [Function.graph]

/-- The `SetRel.dom` of `relToSetRel R` equals `relDom R`. -/
@[simp] theorem dom_relToSetRel (R : Rel α β) : (relToSetRel R).dom = relDom R := by rfl

/-- The `SetRel.cod` of `relToSetRel R` equals `relCod R`. -/
@[simp] theorem cod_relToSetRel (R : Rel α β) : (relToSetRel R).cod = relCod R := by rfl

/-- Relational composition is associative. -/
theorem relComp_assoc (R : Rel α β) (S : Rel β γ) (T : Rel γ δ) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  apply rel_ext; intro a d; simp only [relComp_apply]
  exact ⟨fun ⟨c, ⟨b, h1, h2⟩, h3⟩ ↦ ⟨b, h1, c, h2, h3⟩,
    fun ⟨b, h1, c, h2, h3⟩ ↦ ⟨c, ⟨b, h1, h2⟩, h3⟩⟩

/-- Left identity law for `relComp`. -/
@[simp] theorem relId_relComp (R : Rel α β) : relComp (relId α) R = R := by
  apply rel_ext; intro a b; simp

/-- Right identity law for `relComp`. -/
@[simp] theorem relComp_relId (R : Rel α β) : relComp R (relId β) = R := by
  apply rel_ext; intro a b; simp

/-- Left annihilation of `⊥` under `relComp`. -/
@[simp] theorem relBot_relComp (S : Rel β γ) : relComp (⊥ : Rel α β) S = ⊥ := by
  apply rel_ext; intro a c; simp

/-- Right annihilation of `⊥` under `relComp`. -/
@[simp] theorem relComp_relBot (R : Rel α β) : relComp R (⊥ : Rel β γ) = ⊥ := by
  apply rel_ext; intro a c; simp

/-- Converse is involutive. -/
@[simp] theorem relConv_relConv (R : Rel α β) : relConv (relConv R) = R := by rfl

/-- Converse fixes the identity relation. -/
@[simp] theorem relConv_relId : relConv (relId α) = relId α := by
  apply rel_ext; intro a b; simp [eq_comm]

/-- Converse is contravariant with respect to `relComp`. -/
@[simp] theorem relConv_relComp (R : Rel α β) (S : Rel β γ) :
    relConv (relComp R S) = relComp (relConv S) (relConv R) := by
  apply rel_ext; intro c a; simp only [relConv_apply, relComp_apply]
  exact ⟨fun ⟨b, h1, h2⟩ ↦ ⟨b, h2, h1⟩, fun ⟨b, h1, h2⟩ ↦ ⟨b, h2, h1⟩⟩

/-- Converse preserves binary meets. -/
@[simp] theorem relConv_inf (R S : Rel α β) : relConv (R ⊓ S) = relConv R ⊓ relConv S := by rfl

/-- Converse preserves binary joins. -/
@[simp] theorem relConv_sup (R S : Rel α β) : relConv (R ⊔ S) = relConv R ⊔ relConv S := by rfl

/-- Converse commutes with Boolean complementation. -/
@[simp] theorem relConv_compl (R : Rel α β) : relConv Rᶜ = (relConv R)ᶜ := by rfl

/-- Converse preserves the bottom relation `⊥`. -/
@[simp] theorem relConv_bot : relConv (⊥ : Rel α β) = ⊥ := by rfl

/-- Converse preserves the top relation `⊤`. -/
@[simp] theorem relConv_top : relConv (⊤ : Rel α β) = ⊤ := by rfl

/-- Converse is monotone with respect to relation inclusion. -/
theorem relConv_mono {R S : Rel α β} (h : R ≤ S) : relConv R ≤ relConv S :=
  fun _ _ hba ↦ h _ _ hba

/-- Converse reflects and preserves relation inclusion. -/
@[simp] theorem relConv_le_relConv_iff {R S : Rel α β} : relConv R ≤ relConv S ↔ R ≤ S :=
  ⟨fun h a b hab ↦ h b a hab, relConv_mono⟩

/-- The domain of the converse equals the codomain. -/
@[simp] theorem relDom_relConv (R : Rel α β) : relDom (relConv R) = relCod R := by rfl

/-- The codomain of the converse equals the domain. -/
@[simp] theorem relCod_relConv (R : Rel α β) : relCod (relConv R) = relDom R := by rfl

/-- Relational composition is monotone in both arguments. -/
theorem relComp_mono {R₁ R₂ : Rel α β} {S₁ S₂ : Rel β γ} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) :
    relComp R₁ S₁ ≤ relComp R₂ S₂ := by
  rintro a c ⟨b, hab, hbc⟩; exact ⟨b, hR a b hab, hS b c hbc⟩

/-- Left monotonicity of relational composition. -/
theorem relComp_mono_left {R₁ R₂ : Rel α β} (hR : R₁ ≤ R₂) (S : Rel β γ) :
    relComp R₁ S ≤ relComp R₂ S := relComp_mono hR le_rfl

/-- Right monotonicity of relational composition. -/
theorem relComp_mono_right (R : Rel α β) {S₁ S₂ : Rel β γ} (hS : S₁ ≤ S₂) :
    relComp R S₁ ≤ relComp R S₂ := relComp_mono le_rfl hS

/-- Relational composition distributes over binary joins on the left. -/
theorem relComp_sup_left (R₁ R₂ : Rel α β) (S : Rel β γ) :
    relComp (R₁ ⊔ R₂) S = relComp R₁ S ⊔ relComp R₂ S := by
  apply rel_ext; intro a c; simp only [relComp_apply, Pi.sup_apply, sup_Prop_eq]
  exact ⟨fun ⟨b, h, hbc⟩ ↦ h.imp (fun h1 ↦ ⟨b, h1, hbc⟩) (fun h2 ↦ ⟨b, h2, hbc⟩),
    fun h ↦ h.elim (fun ⟨b, h1, hbc⟩ ↦ ⟨b, Or.inl h1, hbc⟩)
      (fun ⟨b, h2, hbc⟩ ↦ ⟨b, Or.inr h2, hbc⟩)⟩

/-- Relational composition distributes over binary joins on the right. -/
theorem relComp_sup_right (R : Rel α β) (S₁ S₂ : Rel β γ) :
    relComp R (S₁ ⊔ S₂) = relComp R S₁ ⊔ relComp R S₂ := by
  apply rel_ext; intro a c; simp only [relComp_apply, Pi.sup_apply, sup_Prop_eq]
  exact ⟨fun ⟨b, hab, h⟩ ↦ h.imp (fun h1 ↦ ⟨b, hab, h1⟩) (fun h2 ↦ ⟨b, hab, h2⟩),
    fun h ↦ h.elim (fun ⟨b, hab, h1⟩ ↦ ⟨b, hab, Or.inl h1⟩)
      (fun ⟨b, hab, h2⟩ ↦ ⟨b, hab, Or.inr h2⟩)⟩

/-- Relational composition is subdistributive over binary meets on the left. -/
theorem relComp_inf_left_le (R₁ R₂ : Rel α β) (S : Rel β γ) :
    relComp (R₁ ⊓ R₂) S ≤ relComp R₁ S ⊓ relComp R₂ S :=
  le_inf (relComp_mono_left inf_le_left S) (relComp_mono_left inf_le_right S)

/-- Relational composition is subdistributive over binary meets on the right. -/
theorem relComp_inf_right_le (R : Rel α β) (S₁ S₂ : Rel β γ) :
    relComp R (S₁ ⊓ S₂) ≤ relComp R S₁ ⊓ relComp R S₂ :=
  le_inf (relComp_mono_right R inf_le_left) (relComp_mono_right R inf_le_right)

/-- The graph of the identity function is `relId`. -/
@[simp] theorem relGraph_id : relGraph (id : α → α) = relId α := by rfl

/-- Graph functoriality: the graph of a composite function is the relational composite of graphs. -/
theorem relGraph_comp (f : α → β) (g : β → γ) :
    relGraph (g ∘ f) = relComp (relGraph f) (relGraph g) := by
  apply rel_ext; intro a c; simp only [relGraph_apply, Function.comp_apply, relComp_apply]
  exact ⟨fun h ↦ ⟨f a, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩

/-- Pointwise evaluation of precomposing a relation by a function graph. -/
theorem relGraph_relComp_apply (f : α → β) (S : Rel β γ) (a : α) (c : γ) :
    relComp (relGraph f) S a c ↔ S (f a) c := by
  simp only [relComp_apply, relGraph_apply]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2, fun h ↦ ⟨f a, rfl, h⟩⟩

/-- Pointwise evaluation of postcomposing a relation by the converse of a function graph. -/
theorem relComp_relGraph_conv_apply (R : Rel α γ) (g : β → γ) (a : α) (b : β) :
    relComp R (relConv (relGraph g)) a b ↔ R a (g b) := by
  simp only [relComp_apply, relConv_apply, relGraph_apply]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1, fun h ↦ ⟨g b, h, rfl⟩⟩

/-! ### Schröder's Cyclic Equivalence and Dedekind's Modular Law -/

/-- Left Schröder equivalence: `R ; S ≤ Tᶜ ↔ Rᵀ ; T ≤ Sᶜ`. -/
theorem schroder_left_iff (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ≤ Tᶜ ↔ relComp (relConv R) T ≤ Sᶜ :=
  ⟨fun h _ _ ⟨a, hab, hac⟩ hbc ↦ h a _ ⟨_, hab, hbc⟩ hac,
    fun h a _ ⟨b, hab, hbc⟩ hac ↦ h b _ ⟨a, hab, hac⟩ hbc⟩

/-- Right Schröder equivalence: `R ; S ≤ Tᶜ ↔ T ; Sᵀ ≤ Rᶜ`. -/
theorem schroder_right_iff (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ≤ Tᶜ ↔ relComp T (relConv S) ≤ Rᶜ :=
  ⟨fun h a b ⟨c, hac, hbc⟩ hab ↦ h a c ⟨b, hab, hbc⟩ hac,
    fun h a c ⟨b, hab, hbc⟩ hac ↦ h a b ⟨c, hac, hbc⟩ hab⟩

/-- Schröder's cyclic equivalence for heterogeneous relations. -/
theorem schroder_cyclic_equiv (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    (relComp R S ≤ Tᶜ ↔ relComp (relConv R) T ≤ Sᶜ) ∧
      (relComp (relConv R) T ≤ Sᶜ ↔ relComp T (relConv S) ≤ Rᶜ) :=
  ⟨schroder_left_iff R S T, (schroder_left_iff R S T).symm.trans (schroder_right_iff R S T)⟩

/-- Dedekind's symmetric modular law for heterogeneous relations. -/
theorem dedekindModularLaw_rel (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ⊓ T ≤
      relComp (R ⊓ relComp T (relConv S)) (S ⊓ relComp (relConv R) T) := by
  rintro a c ⟨⟨b, hab, hbc⟩, hac⟩
  exact ⟨b, ⟨hab, ⟨c, hac, hbc⟩⟩, ⟨hbc, ⟨a, hab, hac⟩⟩⟩

/-- Left one-sided Dedekind modular law for heterogeneous relations. -/
theorem dedekindModularLaw_rel_left (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ⊓ T ≤ relComp (R ⊓ relComp T (relConv S)) S :=
  (dedekindModularLaw_rel R S T).trans (relComp_mono_right _ inf_le_left)

/-- Right one-sided Dedekind modular law for heterogeneous relations. -/
theorem dedekindModularLaw_rel_right (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ⊓ T ≤ relComp R (S ⊓ relComp (relConv R) T) :=
  (dedekindModularLaw_rel R S T).trans (relComp_mono_left inf_le_left _)

/-- Equality form of Dedekind's modular law for heterogeneous relations. -/
theorem dedekindModularLaw_rel_eq (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ⊓ T =
      relComp (R ⊓ relComp T (relConv S)) (S ⊓ relComp (relConv R) T) ⊓ T :=
  le_antisymm (le_inf (dedekindModularLaw_rel R S T) inf_le_right)
    (inf_le_inf_right T (relComp_mono inf_le_left inf_le_left))

/-- Pointwise biconditional form of Dedekind's modular law for heterogeneous relations. -/
theorem dedekindModularLaw_rel_iff (R : Rel α β) (S : Rel β γ) (T : Rel α γ) (a : α) (c : γ) :
    (relComp R S ⊓ T) a c ↔
      (relComp (R ⊓ relComp T (relConv S)) (S ⊓ relComp (relConv R) T) ⊓ T) a c := by
  rw [← dedekindModularLaw_rel_eq R S T]

/-! ### Left and Right Relational Residuals and Galois Connections -/

/-- Left relational residual `R \ T`: `(relLeftRes R T) b c ↔ ∀ a, R a b → T a c`. -/
def relLeftRes (R : Rel α β) (T : Rel α γ) : Rel β γ := fun b c ↦ ∀ a, R a b → T a c

/-- Definitional unfolding of `relLeftRes`. -/
theorem relLeftRes_def (R : Rel α β) (T : Rel α γ) :
    relLeftRes R T = fun b c ↦ ∀ a, R a b → T a c := by rfl

/-- Pointwise evaluation of `relLeftRes`. -/
@[simp] theorem relLeftRes_apply (R : Rel α β) (T : Rel α γ) (b : β) (c : γ) :
    relLeftRes R T b c ↔ ∀ a, R a b → T a c := Iff.rfl

/-- Right relational residual `T / S`: `(relRightRes T S) a b ↔ ∀ c, S b c → T a c`. -/
def relRightRes (T : Rel α γ) (S : Rel β γ) : Rel α β := fun a b ↦ ∀ c, S b c → T a c

/-- Definitional unfolding of `relRightRes`. -/
theorem relRightRes_def (T : Rel α γ) (S : Rel β γ) :
    relRightRes T S = fun a b ↦ ∀ c, S b c → T a c := by rfl

/-- Pointwise evaluation of `relRightRes`. -/
@[simp] theorem relRightRes_apply (T : Rel α γ) (S : Rel β γ) (a : α) (b : β) :
    relRightRes T S a b ↔ ∀ c, S b c → T a c := Iff.rfl

/-- Adjunction defining the left relational residual: `R ; S ≤ T ↔ S ≤ R \ T`. -/
theorem relComp_le_iff_le_relLeftRes (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ≤ T ↔ S ≤ relLeftRes R T :=
  ⟨fun h b c hbc a hab ↦ h a c ⟨b, hab, hbc⟩, fun h a c ⟨b, hab, hbc⟩ ↦ h b c hbc a hab⟩

/-- Adjunction defining the right relational residual: `R ; S ≤ T ↔ R ≤ T / S`. -/
theorem relComp_le_iff_le_relRightRes (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    relComp R S ≤ T ↔ R ≤ relRightRes T S :=
  ⟨fun h a b hab c hbc ↦ h a c ⟨b, hab, hbc⟩, fun h a c ⟨b, hab, hbc⟩ ↦ h a b hab c hbc⟩

/-- `relComp R` and `relLeftRes R` form a Galois connection. -/
theorem galoisConnection_relComp_relLeftRes (R : Rel α β) :
    GaloisConnection (relComp R) (relLeftRes R : Rel α γ → Rel β γ) :=
  fun S T ↦ relComp_le_iff_le_relLeftRes R S T

/-- `(· ; S)` and `(· / S)` form a Galois connection. -/
theorem galoisConnection_relComp_relRightRes (S : Rel β γ) :
    GaloisConnection (fun R : Rel α β ↦ relComp R S) (fun T : Rel α γ ↦ relRightRes T S) :=
  fun R T ↦ relComp_le_iff_le_relRightRes R S T

/-- Exact Schröder-complement formula for the left relational residual. -/
theorem relLeftRes_eq_compl_relComp (R : Rel α β) (T : Rel α γ) :
    relLeftRes R T = (relComp (relConv R) Tᶜ)ᶜ := by
  apply rel_ext; intro b c
  simp only [relLeftRes_apply, Pi.compl_apply, compl_iff_not, relComp_apply, relConv_apply,
    not_exists, not_and]
  exact ⟨fun h a hab hnt ↦ hnt (h a hab), fun h a hab ↦ not_not.mp fun hnt ↦ h a hab hnt⟩

/-- Exact Schröder-complement formula for the right relational residual. -/
theorem relRightRes_eq_compl_relComp (T : Rel α γ) (S : Rel β γ) :
    relRightRes T S = (relComp Tᶜ (relConv S))ᶜ := by
  apply rel_ext; intro a b
  simp only [relRightRes_apply, Pi.compl_apply, compl_iff_not, relComp_apply, relConv_apply,
    not_exists, not_and]
  exact ⟨fun h c hnt hbc ↦ hnt (h c hbc), fun h c hbc ↦ not_not.mp fun hnt ↦ h c hnt hbc⟩

/-- Left residual is monotone in its right argument. -/
theorem relLeftRes_mono_right (R : Rel α β) {T₁ T₂ : Rel α γ} (hT : T₁ ≤ T₂) :
    relLeftRes R T₁ ≤ relLeftRes R T₂ :=
  (galoisConnection_relComp_relLeftRes R).monotone_u hT

/-- Left residual is antitone in its left argument. -/
theorem relLeftRes_anti_left {R₁ R₂ : Rel α β} (hR : R₁ ≤ R₂) (T : Rel α γ) :
    relLeftRes R₂ T ≤ relLeftRes R₁ T := fun _ _ h a hab ↦ h a (hR a _ hab)

/-- Right residual is monotone in its left argument. -/
theorem relRightRes_mono_left {T₁ T₂ : Rel α γ} (hT : T₁ ≤ T₂) (S : Rel β γ) :
    relRightRes T₁ S ≤ relRightRes T₂ S :=
  (galoisConnection_relComp_relRightRes S).monotone_u hT

/-- Right residual is antitone in its right argument. -/
theorem relRightRes_anti_right (T : Rel α γ) {S₁ S₂ : Rel β γ} (hS : S₁ ≤ S₂) :
    relRightRes T S₂ ≤ relRightRes T S₁ := fun _ _ h c hbc ↦ h c (hS _ c hbc)

/-- Left residual counit (cancellation): `R ; (R \ T) ≤ T`. -/
theorem relComp_relLeftRes_le (R : Rel α β) (T : Rel α γ) : relComp R (relLeftRes R T) ≤ T :=
  (galoisConnection_relComp_relLeftRes R).l_u_le T

/-- Right residual counit (cancellation): `(T / S) ; S ≤ T`. -/
theorem relRightRes_relComp_le (T : Rel α γ) (S : Rel β γ) : relComp (relRightRes T S) S ≤ T :=
  (galoisConnection_relComp_relRightRes S).l_u_le T

/-- Left residual unit: `S ≤ R \ (R ; S)`. -/
theorem le_relLeftRes_relComp (R : Rel α β) (S : Rel β γ) : S ≤ relLeftRes R (relComp R S) :=
  (galoisConnection_relComp_relLeftRes R).le_u_l S

/-- Right residual unit: `R ≤ (R ; S) / S`. -/
theorem le_relRightRes_relComp (R : Rel α β) (S : Rel β γ) : R ≤ relRightRes (relComp R S) S :=
  (galoisConnection_relComp_relRightRes S).le_u_l R

/-- Left residual preserves binary meets in its right argument. -/
theorem relLeftRes_inf (R : Rel α β) (T₁ T₂ : Rel α γ) :
    relLeftRes R (T₁ ⊓ T₂) = relLeftRes R T₁ ⊓ relLeftRes R T₂ :=
  (galoisConnection_relComp_relLeftRes R).u_inf

/-- Right residual preserves binary meets in its left argument. -/
theorem relRightRes_inf (T₁ T₂ : Rel α γ) (S : Rel β γ) :
    relRightRes (T₁ ⊓ T₂) S = relRightRes T₁ S ⊓ relRightRes T₂ S :=
  (galoisConnection_relComp_relRightRes S).u_inf

/-- Converse exchanges left and right relational residuals. -/
theorem relConv_relLeftRes (R : Rel α β) (T : Rel α γ) :
    relConv (relLeftRes R T) = relRightRes (relConv T) (relConv R) := by
  apply rel_ext; intro c b; simp

/-- Converse exchanges right and left relational residuals. -/
theorem relConv_relRightRes (T : Rel α γ) (S : Rel β γ) :
    relConv (relRightRes T S) = relLeftRes (relConv S) (relConv T) := by
  apply rel_ext; intro b a; simp

end RelationBasics

/-! ### Part II: Functional Relations and Freyd–Scedrov Tabular Division Allegories -/

section FunctionalRelations

variable {α : Type u} {β : Type v} {γ : Type w}

/-- A relation `R : Rel α β` is univalent (single-valued / partial functional) if `Rᵀ ; R ≤ id`. -/
def IsUnivalentRel (R : Rel α β) : Prop := relComp (relConv R) R ≤ relId β

/-- Definitional unfolding of `IsUnivalentRel`. -/
theorem isUnivalentRel_def (R : Rel α β) :
    IsUnivalentRel R ↔ relComp (relConv R) R ≤ relId β := Iff.rfl

/-- Pointwise characterization of univalent relations. -/
theorem isUnivalentRel_iff (R : Rel α β) :
    IsUnivalentRel R ↔ ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂ :=
  ⟨fun h a b₁ b₂ h₁ h₂ ↦ h b₁ b₂ ⟨a, h₁, h₂⟩, fun h b₁ b₂ ⟨a, h₁, h₂⟩ ↦ h a b₁ b₂ h₁ h₂⟩

/-- A relation `R : Rel α β` is total (entire) if `id ≤ R ; Rᵀ`. -/
def IsTotalRel (R : Rel α β) : Prop := relId α ≤ relComp R (relConv R)

/-- Definitional unfolding of `IsTotalRel`. -/
theorem isTotalRel_def (R : Rel α β) :
    IsTotalRel R ↔ relId α ≤ relComp R (relConv R) := Iff.rfl

/-- Pointwise characterization of total relations. -/
theorem isTotalRel_iff (R : Rel α β) : IsTotalRel R ↔ ∀ a, ∃ b, R a b :=
  ⟨fun h a ↦ let ⟨b, hab, _⟩ := h a a rfl; ⟨b, hab⟩,
    fun h a _ hEq ↦ hEq ▸ let ⟨b, hab⟩ := h a; ⟨b, hab, hab⟩⟩

/-- A relation `R : Rel α β` is injective if `R ; Rᵀ ≤ id`. -/
def IsInjectiveRel (R : Rel α β) : Prop := relComp R (relConv R) ≤ relId α

/-- Definitional unfolding of `IsInjectiveRel`. -/
theorem isInjectiveRel_def (R : Rel α β) :
    IsInjectiveRel R ↔ relComp R (relConv R) ≤ relId α := Iff.rfl

/-- Pointwise characterization of injective relations. -/
theorem isInjectiveRel_iff (R : Rel α β) :
    IsInjectiveRel R ↔ ∀ a₁ a₂ b, R a₁ b → R a₂ b → a₁ = a₂ :=
  ⟨fun h a₁ a₂ b h₁ h₂ ↦ h a₁ a₂ ⟨b, h₁, h₂⟩, fun h a₁ a₂ ⟨b, h₁, h₂⟩ ↦ h a₁ a₂ b h₁ h₂⟩

/-- A relation `R : Rel α β` is surjective if `id ≤ Rᵀ ; R`. -/
def IsSurjectiveRel (R : Rel α β) : Prop := relId β ≤ relComp (relConv R) R

/-- Definitional unfolding of `IsSurjectiveRel`. -/
theorem isSurjectiveRel_def (R : Rel α β) :
    IsSurjectiveRel R ↔ relId β ≤ relComp (relConv R) R := Iff.rfl

/-- Pointwise characterization of surjective relations. -/
theorem isSurjectiveRel_iff (R : Rel α β) : IsSurjectiveRel R ↔ ∀ b, ∃ a, R a b :=
  ⟨fun h b ↦ let ⟨a, hab, _⟩ := h b b rfl; ⟨a, hab⟩,
    fun h b _ hEq ↦ hEq ▸ let ⟨a, hab⟩ := h b; ⟨a, hab, hab⟩⟩

/-- A relation `R : Rel α β` is a map (total function) if it is univalent and total. -/
def IsMapRel (R : Rel α β) : Prop := IsUnivalentRel R ∧ IsTotalRel R

/-- Definitional unfolding of `IsMapRel`. -/
theorem isMapRel_def (R : Rel α β) : IsMapRel R ↔ IsUnivalentRel R ∧ IsTotalRel R := Iff.rfl

/-- Pointwise characterization of map relations via unique existence. -/
theorem isMapRel_iff (R : Rel α β) : IsMapRel R ↔ ∀ a, ∃! b, R a b := by
  rw [isMapRel_def, isUnivalentRel_iff, isTotalRel_iff]
  constructor
  · rintro ⟨hu, ht⟩ a; rcases ht a with ⟨b, hab⟩
    exact ⟨b, hab, fun b' hab' ↦ hu a b' b hab' hab⟩
  · intro h
    refine ⟨fun a b₁ b₂ h₁ h₂ ↦ ?_, fun a ↦ ?_⟩
    · rcases h a with ⟨b, _, huniq⟩; exact (huniq b₁ h₁).trans (huniq b₂ h₂).symm
    · rcases h a with ⟨b, hab, _⟩; exact ⟨b, hab⟩

/-- A relation `R : Rel α β` is a bijective map if it is a map, injective, and surjective. -/
def IsBijectiveMapRel (R : Rel α β) : Prop :=
  IsMapRel R ∧ IsInjectiveRel R ∧ IsSurjectiveRel R

/-- Definitional unfolding of `IsBijectiveMapRel`. -/
theorem isBijectiveMapRel_def (R : Rel α β) :
    IsBijectiveMapRel R ↔ IsMapRel R ∧ IsInjectiveRel R ∧ IsSurjectiveRel R := Iff.rfl

/-- Univalence of the converse equals injectivity of the original relation. -/
@[simp] theorem isUnivalentRel_relConv_iff (R : Rel α β) :
    IsUnivalentRel (relConv R) ↔ IsInjectiveRel R := Iff.rfl

/-- Injectivity of the converse equals univalence of the original relation. -/
@[simp] theorem isInjectiveRel_relConv_iff (R : Rel α β) :
    IsInjectiveRel (relConv R) ↔ IsUnivalentRel R := Iff.rfl

/-- Totality of the converse equals surjectivity of the original relation. -/
@[simp] theorem isTotalRel_relConv_iff (R : Rel α β) :
    IsTotalRel (relConv R) ↔ IsSurjectiveRel R := Iff.rfl

/-- Surjectivity of the converse equals totality of the original relation. -/
@[simp] theorem isSurjectiveRel_relConv_iff (R : Rel α β) :
    IsSurjectiveRel (relConv R) ↔ IsTotalRel R := Iff.rfl

/-- The identity relation is univalent. -/
theorem isUnivalentRel_relId : IsUnivalentRel (relId α) := by
  rw [isUnivalentRel_iff]; rintro _ _ _ rfl rfl; rfl

/-- The identity relation is total. -/
theorem isTotalRel_relId : IsTotalRel (relId α) := by
  rw [isTotalRel_iff]; exact fun a ↦ ⟨a, rfl⟩

/-- The identity relation is injective. -/
theorem isInjectiveRel_relId : IsInjectiveRel (relId α) := by
  rw [isInjectiveRel_iff]; rintro _ _ _ rfl rfl; rfl

/-- The identity relation is surjective. -/
theorem isSurjectiveRel_relId : IsSurjectiveRel (relId α) := by
  rw [isSurjectiveRel_iff]; exact fun a ↦ ⟨a, rfl⟩

/-- The identity relation is a map. -/
theorem isMapRel_relId : IsMapRel (relId α) := ⟨isUnivalentRel_relId, isTotalRel_relId⟩

/-- Univalent relations are closed under composition. -/
theorem IsUnivalentRel.comp {R : Rel α β} {S : Rel β γ}
    (hR : IsUnivalentRel R) (hS : IsUnivalentRel S) : IsUnivalentRel (relComp R S) := by
  rw [isUnivalentRel_iff] at hR hS ⊢
  rintro a c₁ c₂ ⟨b₁, hab₁, hbc₁⟩ ⟨b₂, hab₂, hbc₂⟩
  obtain rfl := hR a b₁ b₂ hab₁ hab₂; exact hS b₁ c₁ c₂ hbc₁ hbc₂

/-- Total relations are closed under composition. -/
theorem IsTotalRel.comp {R : Rel α β} {S : Rel β γ}
    (hR : IsTotalRel R) (hS : IsTotalRel S) : IsTotalRel (relComp R S) := by
  rw [isTotalRel_iff] at hR hS ⊢
  intro a; rcases hR a with ⟨b, hab⟩; rcases hS b with ⟨c, hbc⟩; exact ⟨c, b, hab, hbc⟩

/-- Injective relations are closed under composition. -/
theorem IsInjectiveRel.comp {R : Rel α β} {S : Rel β γ}
    (hR : IsInjectiveRel R) (hS : IsInjectiveRel S) : IsInjectiveRel (relComp R S) := by
  rw [isInjectiveRel_iff] at hR hS ⊢
  rintro a₁ a₂ c ⟨b₁, hab₁, hbc₁⟩ ⟨b₂, hab₂, hbc₂⟩
  obtain rfl := hS b₁ b₂ c hbc₁ hbc₂; exact hR a₁ a₂ b₁ hab₁ hab₂

/-- Surjective relations are closed under composition. -/
theorem IsSurjectiveRel.comp {R : Rel α β} {S : Rel β γ}
    (hR : IsSurjectiveRel R) (hS : IsSurjectiveRel S) : IsSurjectiveRel (relComp R S) := by
  rw [isSurjectiveRel_iff] at hR hS ⊢
  intro c; rcases hS c with ⟨b, hbc⟩; rcases hR b with ⟨a, hab⟩; exact ⟨a, b, hab, hbc⟩

/-- Map relations are closed under composition. -/
theorem IsMapRel.comp {R : Rel α β} {S : Rel β γ}
    (hR : IsMapRel R) (hS : IsMapRel S) : IsMapRel (relComp R S) :=
  ⟨hR.1.comp hS.1, hR.2.comp hS.2⟩

/-- The graph of any function is univalent. -/
theorem isUnivalentRel_relGraph (f : α → β) : IsUnivalentRel (relGraph f) := by
  rw [isUnivalentRel_iff]; rintro _ _ _ rfl rfl; rfl

/-- The graph of any function is total. -/
theorem isTotalRel_relGraph (f : α → β) : IsTotalRel (relGraph f) := by
  rw [isTotalRel_iff]; exact fun a ↦ ⟨f a, rfl⟩

/-- The graph of any function is a map. -/
theorem isMapRel_relGraph (f : α → β) : IsMapRel (relGraph f) :=
  ⟨isUnivalentRel_relGraph f, isTotalRel_relGraph f⟩

/-- A relation is a map if and only if it is the graph of a function. -/
theorem isMapRel_iff_exists_graph (R : Rel α β) :
    IsMapRel R ↔ ∃ f : α → β, R = relGraph f := by
  constructor
  · intro hR
    rw [isMapRel_def, isUnivalentRel_iff, isTotalRel_iff] at hR
    rcases hR with ⟨hu, ht⟩; choose f hf using ht
    refine ⟨f, rel_ext fun a b ↦ ?_⟩
    simp only [relGraph_apply]
    exact ⟨fun hab ↦ hu a (f a) b (hf a) hab, fun h ↦ h ▸ hf a⟩
  · rintro ⟨f, rfl⟩; exact isMapRel_relGraph f

/-- A relation is a bijective map if and only if it is the graph of an equivalence. -/
theorem isBijectiveMapRel_iff_exists_equiv (R : Rel α β) :
    IsBijectiveMapRel R ↔ ∃ e : α ≃ β, R = relGraph e := by
  constructor
  · rintro ⟨hmap, hinj, hsurj⟩
    rcases (isMapRel_iff_exists_graph R).mp hmap with ⟨f, rfl⟩
    have hf_inj : Function.Injective f := fun a₁ a₂ hfa ↦
      (isInjectiveRel_iff _).mp hinj a₁ a₂ (f a₂) hfa rfl
    have hf_surj : Function.Surjective f := fun b ↦
      let ⟨a, hab⟩ := (isSurjectiveRel_iff _).mp hsurj b; ⟨a, hab⟩
    exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    refine ⟨isMapRel_relGraph e, ?_, ?_⟩
    · rw [isInjectiveRel_iff]; exact fun _ _ _ h₁ h₂ ↦ e.injective (h₁.trans h₂.symm)
    · rw [isSurjectiveRel_iff]; exact fun b ↦ ⟨e.symm b, e.apply_symm_apply b⟩

/-- Left composition by a univalent relation distributes over binary meets. -/
theorem relComp_inf_right_of_isUnivalent {R : Rel α β} (hR : IsUnivalentRel R)
    (S₁ S₂ : Rel β γ) : relComp R (S₁ ⊓ S₂) = relComp R S₁ ⊓ relComp R S₂ := by
  apply le_antisymm (relComp_inf_right_le R S₁ S₂)
  rw [isUnivalentRel_iff] at hR
  rintro a c ⟨⟨b₁, hab₁, hs₁⟩, ⟨b₂, hab₂, hs₂⟩⟩
  obtain rfl := hR a b₁ b₂ hab₁ hab₂; exact ⟨b₁, hab₁, hs₁, hs₂⟩

/-- Right composition by an injective relation distributes over binary meets. -/
theorem relComp_inf_left_of_isInjective {S : Rel β γ} (hS : IsInjectiveRel S)
    (R₁ R₂ : Rel α β) : relComp (R₁ ⊓ R₂) S = relComp R₁ S ⊓ relComp R₂ S := by
  apply le_antisymm (relComp_inf_left_le R₁ R₂ S)
  rw [isInjectiveRel_iff] at hS
  rintro a c ⟨⟨b₁, hr₁, hbc₁⟩, ⟨b₂, hr₂, hbc₂⟩⟩
  obtain rfl := hS b₁ b₂ c hbc₁ hbc₂; exact ⟨b₁, ⟨hr₁, hr₂⟩, hbc₁⟩

/-- Map-pushing (Frobenius) identity for a univalent relation `f`:
`(R ⊓ T ; fᵀ) ; f = R ; f ⊓ T`. -/
theorem relComp_inf_push_of_isUnivalent {f : Rel β γ} (hf : IsUnivalentRel f)
    (R : Rel α β) (T : Rel α γ) :
    relComp (R ⊓ relComp T (relConv f)) f = relComp R f ⊓ T := by
  apply le_antisymm
  · refine le_inf (relComp_mono_left inf_le_left f) ?_
    calc
      relComp (R ⊓ relComp T (relConv f)) f
          ≤ relComp (relComp T (relConv f)) f := relComp_mono_left inf_le_right f
      _ = relComp T (relComp (relConv f) f) := relComp_assoc T (relConv f) f
      _ ≤ relComp T (relId γ) := relComp_mono_right T hf
      _ = T := relComp_relId T
  · exact dedekindModularLaw_rel_left R f T

/-- Left-converse map-pushing identity for a univalent relation `f`:
`fᵀ ; (R ⊓ f ; T) = fᵀ ; R ⊓ T`. -/
theorem relComp_conv_inf_push_of_isUnivalent {f : Rel α β} (hf : IsUnivalentRel f)
    (R : Rel α γ) (T : Rel β γ) :
    relComp (relConv f) (R ⊓ relComp f T) = relComp (relConv f) R ⊓ T := by
  apply le_antisymm
  · refine le_inf (relComp_mono_right (relConv f) inf_le_left) ?_
    calc
      relComp (relConv f) (R ⊓ relComp f T)
          ≤ relComp (relConv f) (relComp f T) := relComp_mono_right (relConv f) inf_le_right
      _ = relComp (relComp (relConv f) f) T := (relComp_assoc (relConv f) f T).symm
      _ ≤ relComp (relId β) T := relComp_mono_left hf T
      _ = T := relId_relComp T
  · simpa only [relConv_relConv] using dedekindModularLaw_rel_right (relConv f) R T

end FunctionalRelations

/-! ### Abstract Freyd–Scedrov Allegories, Division Allegories, and Tabulations -/

section Allegories

/-- A Freyd–Scedrov allegory: a locally meet-semilattice-ordered category equipped with an
involutive contravariant converse satisfying Dedekind's modular law. -/
structure FreydAllegory where
  /-- Objects of the allegory. -/
  Obj : Type u
  /-- Morphisms (abstract relations) between objects. -/
  Hom : Obj → Obj → Type v
  /-- Meet-semilattice partial order on each hom-set. -/
  [homSemilatticeInf : ∀ A B, SemilatticeInf (Hom A B)]
  /-- Identity morphism on an object. -/
  id : ∀ A, Hom A A
  /-- Diagrammatic composition of morphisms. -/
  comp : ∀ {A B C}, Hom A B → Hom B C → Hom A C
  /-- Converse (involution) on morphisms. -/
  conv : ∀ {A B}, Hom A B → Hom B A
  /-- Associativity of composition. -/
  comp_assoc : ∀ {A B C D} (R : Hom A B) (S : Hom B C) (T : Hom C D),
    comp (comp R S) T = comp R (comp S T)
  /-- Left identity law. -/
  id_comp : ∀ {A B} (R : Hom A B), comp (id A) R = R
  /-- Right identity law. -/
  comp_id : ∀ {A B} (R : Hom A B), comp R (id B) = R
  /-- Involution law for converse. -/
  conv_conv : ∀ {A B} (R : Hom A B), conv (conv R) = R
  /-- Contravariance of converse with respect to composition. -/
  conv_comp : ∀ {A B C} (R : Hom A B) (S : Hom B C), conv (comp R S) = comp (conv S) (conv R)
  /-- Converse preserves binary meets. -/
  conv_inf : ∀ {A B} (R S : Hom A B), conv (R ⊓ S) = conv R ⊓ conv S
  /-- Monotonicity of composition in both arguments. -/
  comp_mono : ∀ {A B C} {R₁ R₂ : Hom A B} {S₁ S₂ : Hom B C},
    R₁ ≤ R₂ → S₁ ≤ S₂ → comp R₁ S₁ ≤ comp R₂ S₂
  /-- Dedekind's modular law: `R ; S ⊓ T ≤ (R ⊓ T ; Sᵀ) ; S`. -/
  modular_law : ∀ {A B C} (R : Hom A B) (S : Hom B C) (T : Hom A C),
    comp R S ⊓ T ≤ comp (R ⊓ comp T (conv S)) S

/-- Meet-semilattice instance on hom-sets of a Freyd allegory. -/
scoped instance instSemilatticeInfFreydAllegoryHom
    (𝒜 : FreydAllegory.{u, v}) (A B : 𝒜.Obj) : SemilatticeInf (𝒜.Hom A B) :=
  𝒜.homSemilatticeInf A B

open scoped PaperLib.Data.Rel.FreydAllegoryRiguet

namespace FreydAllegory

variable (𝒜 : FreydAllegory.{u, v})

/-- Converse in a Freyd allegory is monotone. -/
theorem conv_mono {A B : 𝒜.Obj} {R S : 𝒜.Hom A B} (h : R ≤ S) :
    𝒜.conv R ≤ 𝒜.conv S := by
  let f : InfHom (𝒜.Hom A B) (𝒜.Hom B A) := ⟨𝒜.conv, 𝒜.conv_inf⟩
  exact OrderHomClass.mono f h

/-- Converse preserves identities in a Freyd allegory. -/
theorem conv_id (A : 𝒜.Obj) : 𝒜.conv (𝒜.id A) = 𝒜.id A := by
  calc
    𝒜.conv (𝒜.id A) = 𝒜.comp (𝒜.conv (𝒜.id A)) (𝒜.id A) := (𝒜.comp_id _).symm
    _ = 𝒜.comp (𝒜.conv (𝒜.id A)) (𝒜.conv (𝒜.conv (𝒜.id A))) := by rw [𝒜.conv_conv]
    _ = 𝒜.conv (𝒜.comp (𝒜.conv (𝒜.id A)) (𝒜.id A)) := (𝒜.conv_comp _ _).symm
    _ = 𝒜.conv (𝒜.conv (𝒜.id A)) := by rw [𝒜.comp_id]
    _ = 𝒜.id A := 𝒜.conv_conv _

/-- Right-sided Dedekind modular law derived from `modular_law` and `conv`. -/
theorem modular_law_right {A B C : 𝒜.Obj} (R : 𝒜.Hom A B) (S : 𝒜.Hom B C) (T : 𝒜.Hom A C) :
    𝒜.comp R S ⊓ T ≤ 𝒜.comp R (S ⊓ 𝒜.comp (𝒜.conv R) T) := by
  have h1 := 𝒜.modular_law (𝒜.conv S) (𝒜.conv R) (𝒜.conv T)
  simpa only [𝒜.conv_inf, 𝒜.conv_comp, 𝒜.conv_conv] using 𝒜.conv_mono h1

/-- Symmetric Dedekind modular law derived from the one-sided modular law in any Freyd allegory. -/
theorem modular_law_symm {A B C : 𝒜.Obj} (R : 𝒜.Hom A B) (S : 𝒜.Hom B C) (T : 𝒜.Hom A C) :
    𝒜.comp R S ⊓ T ≤
      𝒜.comp (R ⊓ 𝒜.comp T (𝒜.conv S)) (S ⊓ 𝒜.comp (𝒜.conv R) T) := by
  have h1 : 𝒜.comp R S ⊓ T ≤ 𝒜.comp (R ⊓ 𝒜.comp T (𝒜.conv S)) S ⊓ T :=
    le_inf (𝒜.modular_law R S T) inf_le_right
  have h2 := 𝒜.modular_law_right (R ⊓ 𝒜.comp T (𝒜.conv S)) S T
  have h3 : 𝒜.conv (R ⊓ 𝒜.comp T (𝒜.conv S)) ≤ 𝒜.conv R := 𝒜.conv_mono inf_le_left
  exact h1.trans (h2.trans (𝒜.comp_mono le_rfl (inf_le_inf_left S (𝒜.comp_mono h3 le_rfl))))

/-- A morphism in a Freyd allegory is a map if it is univalent (`fᵀ ; f ≤ id`) and total
(`id ≤ f ; fᵀ`). -/
def IsMap {A B : 𝒜.Obj} (f : 𝒜.Hom A B) : Prop :=
  𝒜.comp (𝒜.conv f) f ≤ 𝒜.id B ∧ 𝒜.id A ≤ 𝒜.comp f (𝒜.conv f)

/-- Definitional unfolding of `FreydAllegory.IsMap`. -/
theorem isMap_def {A B : 𝒜.Obj} (f : 𝒜.Hom A B) :
    𝒜.IsMap f ↔ 𝒜.comp (𝒜.conv f) f ≤ 𝒜.id B ∧ 𝒜.id A ≤ 𝒜.comp f (𝒜.conv f) := Iff.rfl

/-- Identity morphisms are maps in any Freyd allegory. -/
theorem isMap_id (A : 𝒜.Obj) : 𝒜.IsMap (𝒜.id A) := by
  rw [isMap_def, 𝒜.conv_id, 𝒜.id_comp]; exact ⟨le_rfl, le_rfl⟩

/-- Maps in a Freyd allegory are closed under composition. -/
theorem IsMap.comp {A B C : 𝒜.Obj} {f : 𝒜.Hom A B} {g : 𝒜.Hom B C}
    (hf : 𝒜.IsMap f) (hg : 𝒜.IsMap g) : 𝒜.IsMap (𝒜.comp f g) := by
  rw [isMap_def] at hf hg ⊢
  constructor
  · calc
      𝒜.comp (𝒜.conv (𝒜.comp f g)) (𝒜.comp f g)
          = 𝒜.comp (𝒜.conv g) (𝒜.comp (𝒜.comp (𝒜.conv f) f) g) := by
            simp only [𝒜.conv_comp, 𝒜.comp_assoc]
      _ ≤ 𝒜.comp (𝒜.conv g) (𝒜.comp (𝒜.id B) g) :=
            𝒜.comp_mono le_rfl (𝒜.comp_mono hf.1 le_rfl)
      _ = 𝒜.comp (𝒜.conv g) g := by rw [𝒜.id_comp]
      _ ≤ 𝒜.id C := hg.1
  · calc
      𝒜.id A ≤ 𝒜.comp f (𝒜.conv f) := hf.2
      _ = 𝒜.comp f (𝒜.comp (𝒜.id B) (𝒜.conv f)) := by rw [𝒜.id_comp]
      _ ≤ 𝒜.comp f (𝒜.comp (𝒜.comp g (𝒜.conv g)) (𝒜.conv f)) :=
            𝒜.comp_mono le_rfl (𝒜.comp_mono hg.2 le_rfl)
      _ = 𝒜.comp (𝒜.comp f g) (𝒜.conv (𝒜.comp f g)) := by
            simp only [𝒜.conv_comp, 𝒜.comp_assoc]

/-- An allegory isomorphism is a morphism whose converse is a two-sided inverse. -/
def IsIso {A B : 𝒜.Obj} (h : 𝒜.Hom A B) : Prop :=
  𝒜.comp h (𝒜.conv h) = 𝒜.id A ∧ 𝒜.comp (𝒜.conv h) h = 𝒜.id B

/-- Definitional unfolding of `FreydAllegory.IsIso`. -/
theorem isIso_def {A B : 𝒜.Obj} (h : 𝒜.Hom A B) :
    𝒜.IsIso h ↔ 𝒜.comp h (𝒜.conv h) = 𝒜.id A ∧ 𝒜.comp (𝒜.conv h) h = 𝒜.id B := Iff.rfl

/-- Every allegory isomorphism is a map. -/
theorem IsIso.isMap {A B : 𝒜.Obj} {h : 𝒜.Hom A B} (hh : 𝒜.IsIso h) : 𝒜.IsMap h :=
  ⟨le_of_eq hh.2, le_of_eq hh.1.symm⟩

/-- The converse of an allegory isomorphism is an allegory isomorphism. -/
theorem IsIso.conv {A B : 𝒜.Obj} {h : 𝒜.Hom A B} (hh : 𝒜.IsIso h) : 𝒜.IsIso (𝒜.conv h) := by
  rw [isIso_def, 𝒜.conv_conv]; exact ⟨hh.2, hh.1⟩

/-- A tabulation of `R : Hom A B` consists of maps `f : Hom C A` and `g : Hom C B` with
`fᵀ ; g = R` and `f ; fᵀ ⊓ g ; gᵀ = id C`. -/
def IsTabulation {A B C : 𝒜.Obj} (R : 𝒜.Hom A B) (f : 𝒜.Hom C A) (g : 𝒜.Hom C B) : Prop :=
  𝒜.IsMap f ∧ 𝒜.IsMap g ∧ 𝒜.comp (𝒜.conv f) g = R ∧
    𝒜.comp f (𝒜.conv f) ⊓ 𝒜.comp g (𝒜.conv g) = 𝒜.id C

/-- Definitional unfolding of `FreydAllegory.IsTabulation`. -/
theorem isTabulation_def {A B C : 𝒜.Obj} (R : 𝒜.Hom A B) (f : 𝒜.Hom C A) (g : 𝒜.Hom C B) :
    𝒜.IsTabulation R f g ↔
      𝒜.IsMap f ∧ 𝒜.IsMap g ∧ 𝒜.comp (𝒜.conv f) g = R ∧
        𝒜.comp f (𝒜.conv f) ⊓ 𝒜.comp g (𝒜.conv g) = 𝒜.id C := Iff.rfl

private theorem tabulation_mediating_comp_right {A B C₁ C₂ : 𝒜.Obj} {R : 𝒜.Hom A B}
    {f₁ : 𝒜.Hom C₁ A} {g₁ : 𝒜.Hom C₁ B} {f₂ : 𝒜.Hom C₂ A} {g₂ : 𝒜.Hom C₂ B}
    (ht₁ : 𝒜.IsTabulation R f₁ g₁) (ht₂ : 𝒜.IsTabulation R f₂ g₂) :
    𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂)) g₂ = g₁ := by
  rcases ht₁ with ⟨hf₁, _, hfg₁, _⟩; rcases ht₂ with ⟨_, hg₂, hfg₂, _⟩
  apply le_antisymm
  · calc
      𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂)) g₂
          ≤ 𝒜.comp (𝒜.comp g₁ (𝒜.conv g₂)) g₂ := 𝒜.comp_mono inf_le_right le_rfl
      _ = 𝒜.comp g₁ (𝒜.comp (𝒜.conv g₂) g₂) := 𝒜.comp_assoc _ _ _
      _ ≤ 𝒜.comp g₁ (𝒜.id B) := 𝒜.comp_mono le_rfl hg₂.1
      _ = g₁ := 𝒜.comp_id g₁
  · have hg1_le : g₁ ≤ 𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂)) g₂ := by
      calc
        g₁ = 𝒜.comp (𝒜.id C₁) g₁ := (𝒜.id_comp g₁).symm
        _ ≤ 𝒜.comp (𝒜.comp f₁ (𝒜.conv f₁)) g₁ := 𝒜.comp_mono hf₁.2 le_rfl
        _ = 𝒜.comp f₁ (𝒜.comp (𝒜.conv f₁) g₁) := 𝒜.comp_assoc _ _ _
        _ = 𝒜.comp f₁ (𝒜.comp (𝒜.conv f₂) g₂) := by rw [hfg₁, hfg₂]
        _ = 𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂)) g₂ := (𝒜.comp_assoc _ _ _).symm
    have hmod := 𝒜.modular_law (𝒜.comp f₁ (𝒜.conv f₂)) g₂ g₁
    rwa [inf_eq_right.mpr hg1_le] at hmod

private theorem tabulation_mediating_comp_left {A B C₁ C₂ : 𝒜.Obj} {R : 𝒜.Hom A B}
    {f₁ : 𝒜.Hom C₁ A} {g₁ : 𝒜.Hom C₁ B} {f₂ : 𝒜.Hom C₂ A} {g₂ : 𝒜.Hom C₂ B}
    (ht₁ : 𝒜.IsTabulation R f₁ g₁) (ht₂ : 𝒜.IsTabulation R f₂ g₂) :
    𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂)) f₂ = f₁ := by
  have ht₁' : 𝒜.IsTabulation (𝒜.conv R) g₁ f₁ := by
    rcases ht₁ with ⟨hf₁, hg₁, hfg₁, hmon₁⟩
    exact ⟨hg₁, hf₁, by rw [← hfg₁, 𝒜.conv_comp, 𝒜.conv_conv], by rw [inf_comm]; exact hmon₁⟩
  have ht₂' : 𝒜.IsTabulation (𝒜.conv R) g₂ f₂ := by
    rcases ht₂ with ⟨hf₂, hg₂, hfg₂, hmon₂⟩
    exact ⟨hg₂, hf₂, by rw [← hfg₂, 𝒜.conv_comp, 𝒜.conv_conv], by rw [inf_comm]; exact hmon₂⟩
  have h := 𝒜.tabulation_mediating_comp_right ht₁' ht₂'
  rwa [inf_comm] at h

private theorem tabulation_mediating_self_conv {A B C₁ C₂ : 𝒜.Obj} {R : 𝒜.Hom A B}
    {f₁ : 𝒜.Hom C₁ A} {g₁ : 𝒜.Hom C₁ B} {f₂ : 𝒜.Hom C₂ A} {g₂ : 𝒜.Hom C₂ B}
    (ht₁ : 𝒜.IsTabulation R f₁ g₁) (ht₂ : 𝒜.IsTabulation R f₂ g₂) :
    𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂))
      (𝒜.conv (𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂))) = 𝒜.id C₁ := by
  set h := 𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂)
  have hconv : 𝒜.conv h = 𝒜.comp f₂ (𝒜.conv f₁) ⊓ 𝒜.comp g₂ (𝒜.conv g₁) := by
    simp only [h, 𝒜.conv_inf, 𝒜.conv_comp, 𝒜.conv_conv]
  have hgf : 𝒜.comp h g₂ = g₁ := 𝒜.tabulation_mediating_comp_right ht₁ ht₂
  rcases ht₁ with ⟨_, hg₁, _, hmon₁⟩; rcases ht₂ with ⟨hf₂, hg₂, _, _⟩
  apply le_antisymm
  · -- Step 1: Bound `h ; hᵀ ≤ f₁ ; f₁ᵀ ⊓ g₁ ; g₁ᵀ = id C₁` via univalence of `f₂` and `g₂`.
    rw [← hmon₁]
    refine le_inf ?_ ?_
    · calc
        𝒜.comp h (𝒜.conv h)
            ≤ 𝒜.comp (𝒜.comp f₁ (𝒜.conv f₂)) (𝒜.comp f₂ (𝒜.conv f₁)) := by
              rw [hconv]; exact 𝒜.comp_mono inf_le_left inf_le_left
        _ = 𝒜.comp f₁ (𝒜.comp (𝒜.comp (𝒜.conv f₂) f₂) (𝒜.conv f₁)) := by
              simp only [𝒜.comp_assoc]
        _ ≤ 𝒜.comp f₁ (𝒜.comp (𝒜.id A) (𝒜.conv f₁)) :=
              𝒜.comp_mono le_rfl (𝒜.comp_mono hf₂.1 le_rfl)
        _ = 𝒜.comp f₁ (𝒜.conv f₁) := by rw [𝒜.id_comp]
    · calc
        𝒜.comp h (𝒜.conv h)
            ≤ 𝒜.comp (𝒜.comp g₁ (𝒜.conv g₂)) (𝒜.comp g₂ (𝒜.conv g₁)) := by
              rw [hconv]; exact 𝒜.comp_mono inf_le_right inf_le_right
        _ = 𝒜.comp g₁ (𝒜.comp (𝒜.comp (𝒜.conv g₂) g₂) (𝒜.conv g₁)) := by
              simp only [𝒜.comp_assoc]
        _ ≤ 𝒜.comp g₁ (𝒜.comp (𝒜.id B) (𝒜.conv g₁)) :=
              𝒜.comp_mono le_rfl (𝒜.comp_mono hg₂.1 le_rfl)
        _ = 𝒜.comp g₁ (𝒜.conv g₁) := by rw [𝒜.id_comp]
  · -- Step 2: Deduce `id C₁ ≤ h ; hᵀ` from `id C₁ ≤ h ; g₂ ; g₁ᵀ` and `modular_law_right`.
    have hid_le : 𝒜.id C₁ ≤ 𝒜.comp h (𝒜.comp g₂ (𝒜.conv g₁)) := by
      calc
        𝒜.id C₁ ≤ 𝒜.comp g₁ (𝒜.conv g₁) := hg₁.2
        _ = 𝒜.comp (𝒜.comp h g₂) (𝒜.conv g₁) := by rw [hgf]
        _ = 𝒜.comp h (𝒜.comp g₂ (𝒜.conv g₁)) := 𝒜.comp_assoc _ _ _
    have hmod := 𝒜.modular_law_right h (𝒜.comp g₂ (𝒜.conv g₁)) (𝒜.id C₁)
    rw [inf_eq_right.mpr hid_le, 𝒜.comp_id] at hmod
    have hle : 𝒜.conv h ≤ 𝒜.comp g₂ (𝒜.conv g₁) := by rw [hconv]; exact inf_le_right
    rwa [inf_eq_right.mpr hle] at hmod

/-- Tabulations in any Freyd allegory are unique up to a unique allegory isomorphism commuting
with the tabulation projections. -/
theorem tabulation_unique_iso {A B C₁ C₂ : 𝒜.Obj} {R : 𝒜.Hom A B}
    {f₁ : 𝒜.Hom C₁ A} {g₁ : 𝒜.Hom C₁ B} {f₂ : 𝒜.Hom C₂ A} {g₂ : 𝒜.Hom C₂ B}
    (ht₁ : 𝒜.IsTabulation R f₁ g₁) (ht₂ : 𝒜.IsTabulation R f₂ g₂) :
    ∃! h : 𝒜.Hom C₁ C₂, 𝒜.IsMap h ∧ 𝒜.comp h f₂ = f₁ ∧ 𝒜.comp h g₂ = g₁ ∧ 𝒜.IsIso h := by
  -- Step 1: Construct the canonical candidate isomorphism `h = f₁ ; f₂ᵀ ⊓ g₁ ; g₂ᵀ`.
  let h : 𝒜.Hom C₁ C₂ := 𝒜.comp f₁ (𝒜.conv f₂) ⊓ 𝒜.comp g₁ (𝒜.conv g₂)
  have hconv : 𝒜.conv h = 𝒜.comp f₂ (𝒜.conv f₁) ⊓ 𝒜.comp g₂ (𝒜.conv g₁) := by
    simp only [h, 𝒜.conv_inf, 𝒜.conv_comp, 𝒜.conv_conv]
  have hh1 : 𝒜.comp h (𝒜.conv h) = 𝒜.id C₁ := 𝒜.tabulation_mediating_self_conv ht₁ ht₂
  have hh2 : 𝒜.comp (𝒜.conv h) h = 𝒜.id C₂ := by
    have hsym := 𝒜.tabulation_mediating_self_conv ht₂ ht₁
    rwa [← hconv, 𝒜.conv_conv] at hsym
  have hiso : 𝒜.IsIso h := ⟨hh1, hh2⟩
  refine ⟨h, ⟨hiso.isMap, 𝒜.tabulation_mediating_comp_left ht₁ ht₂,
    𝒜.tabulation_mediating_comp_right ht₁ ht₂, hiso⟩, ?_⟩
  -- Step 2: Prove uniqueness by mutual inclusion for any commuting map `k`.
  rintro k ⟨hkmap, hkf, hkg, _⟩; rcases ht₂ with ⟨hf₂, hg₂, _, _⟩
  have hk_le : k ≤ h := by
    refine le_inf ?_ ?_
    · calc
        k = 𝒜.comp k (𝒜.id C₂) := (𝒜.comp_id k).symm
        _ ≤ 𝒜.comp k (𝒜.comp f₂ (𝒜.conv f₂)) := 𝒜.comp_mono le_rfl hf₂.2
        _ = 𝒜.comp (𝒜.comp k f₂) (𝒜.conv f₂) := (𝒜.comp_assoc _ _ _).symm
        _ = 𝒜.comp f₁ (𝒜.conv f₂) := by rw [hkf]
    · calc
        k = 𝒜.comp k (𝒜.id C₂) := (𝒜.comp_id k).symm
        _ ≤ 𝒜.comp k (𝒜.comp g₂ (𝒜.conv g₂)) := 𝒜.comp_mono le_rfl hg₂.2
        _ = 𝒜.comp (𝒜.comp k g₂) (𝒜.conv g₂) := (𝒜.comp_assoc _ _ _).symm
        _ = 𝒜.comp g₁ (𝒜.conv g₂) := by rw [hkg]
  have hh_le : h ≤ k := by
    calc
      h = 𝒜.comp (𝒜.id C₁) h := (𝒜.id_comp h).symm
      _ ≤ 𝒜.comp (𝒜.comp k (𝒜.conv k)) h := 𝒜.comp_mono hkmap.2 le_rfl
      _ = 𝒜.comp k (𝒜.comp (𝒜.conv k) h) := 𝒜.comp_assoc _ _ _
      _ ≤ 𝒜.comp k (𝒜.comp (𝒜.conv h) h) :=
            𝒜.comp_mono le_rfl (𝒜.comp_mono (𝒜.conv_mono hk_le) le_rfl)
      _ = 𝒜.comp k (𝒜.id C₂) := by rw [hh2]
      _ = k := 𝒜.comp_id k
  exact le_antisymm hk_le hh_le

end FreydAllegory

/-- A division allegory: a Freyd allegory equipped with left and right residuals adjoint to
composition. -/
structure DivisionAllegory extends FreydAllegory.{u, v} where
  /-- Left residual `R \ T`. -/
  leftRes : ∀ {A B C}, Hom A B → Hom A C → Hom B C
  /-- Right residual `T / S`. -/
  rightRes : ∀ {A B C}, Hom A C → Hom B C → Hom A B
  /-- Galois adjunction for the left residual. -/
  comp_le_iff_le_leftRes : ∀ {A B C} (R : Hom A B) (S : Hom B C) (T : Hom A C),
    comp R S ≤ T ↔ S ≤ leftRes R T
  /-- Galois adjunction for the right residual. -/
  comp_le_iff_le_rightRes : ∀ {A B C} (R : Hom A B) (S : Hom B C) (T : Hom A C),
    comp R S ≤ T ↔ R ≤ rightRes T S

/-- Left composition and left residual form a Galois connection in any division allegory. -/
theorem DivisionAllegory.galoisConnection_leftRes (𝒟 : DivisionAllegory.{u, v})
    {A B C : 𝒟.Obj} (R : 𝒟.Hom A B) :
    GaloisConnection (fun S : 𝒟.Hom B C ↦ 𝒟.comp R S) (fun T : 𝒟.Hom A C ↦ 𝒟.leftRes R T) :=
  fun S T ↦ 𝒟.comp_le_iff_le_leftRes R S T

/-- Right composition and right residual form a Galois connection in any division allegory. -/
theorem DivisionAllegory.galoisConnection_rightRes (𝒟 : DivisionAllegory.{u, v})
    {A B C : 𝒟.Obj} (S : 𝒟.Hom B C) :
    GaloisConnection (fun R : 𝒟.Hom A B ↦ 𝒟.comp R S) (fun T : 𝒟.Hom A C ↦ 𝒟.rightRes T S) :=
  fun R T ↦ 𝒟.comp_le_iff_le_rightRes R S T

/-- A tabular division allegory: a division allegory in which every morphism admits a tabulation. -/
structure TabularDivisionAllegory extends DivisionAllegory.{u, v} where
  /-- Every morphism admits a tabulation. -/
  has_tabulation : ∀ {A B} (R : Hom A B),
    ∃ (C : Obj) (f : Hom C A) (g : Hom C B), toFreydAllegory.IsTabulation R f g

/-- The canonical tabular division allegory of sets (types in `Type u`) and heterogeneous
relations `Rel α β`. -/
@[expose]
def relTabularDivisionAllegory : TabularDivisionAllegory.{u + 1, u} where
  Obj := Type u
  Hom α β := Rel α β
  homSemilatticeInf _ _ := inferInstance
  id := relId
  comp := relComp
  conv := relConv
  comp_assoc := relComp_assoc
  id_comp := relId_relComp
  comp_id := relComp_relId
  conv_conv := relConv_relConv
  conv_comp := relConv_relComp
  conv_inf := relConv_inf
  comp_mono hR hS := relComp_mono hR hS
  modular_law := dedekindModularLaw_rel_left
  leftRes := relLeftRes
  rightRes := relRightRes
  comp_le_iff_le_leftRes := relComp_le_iff_le_relLeftRes
  comp_le_iff_le_rightRes := relComp_le_iff_le_relRightRes
  has_tabulation := by
    intro α β R
    refine ⟨{ p : α × β // R p.1 p.2 },
      relGraph (fun x : { p : α × β // R p.1 p.2 } ↦ x.1.1),
      relGraph (fun x : { p : α × β // R p.1 p.2 } ↦ x.1.2), ?_⟩
    refine ⟨isMapRel_relGraph _, isMapRel_relGraph _, ?_, ?_⟩
    · apply rel_ext; intro a b; simp only [relComp_apply, relConv_apply, relGraph_apply]
      exact ⟨fun ⟨⟨⟨_, _⟩, h⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ h, fun h ↦ ⟨⟨(a, b), h⟩, rfl, rfl⟩⟩
    · apply rel_ext; intro x y
      change (relComp (relGraph fun z : { p : α × β // R p.1 p.2 } ↦ z.1.1)
          (relConv (relGraph fun z : { p : α × β // R p.1 p.2 } ↦ z.1.1)) x y ∧
        relComp (relGraph fun z : { p : α × β // R p.1 p.2 } ↦ z.1.2)
          (relConv (relGraph fun z : { p : α × β // R p.1 p.2 } ↦ z.1.2)) x y) ↔
        relId { p : α × β // R p.1 p.2 } x y
      simp only [relComp_apply, relConv_apply, relGraph_apply, relId_apply]
      constructor
      · rintro ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩⟩
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) (h3.trans h4.symm))
      · rintro rfl; exact ⟨⟨x.1.1, rfl, rfl⟩, ⟨x.1.2, rfl, rfl⟩⟩

/-- Objects of `relTabularDivisionAllegory.{u}` are types in `Type u`. -/
@[simp] theorem relTabularDivisionAllegory_obj :
    relTabularDivisionAllegory.{u}.Obj = Type u := rfl

/-- Morphisms in `relTabularDivisionAllegory.{u}` are relations `Rel α β`. -/
@[simp] theorem relTabularDivisionAllegory_hom (α β : Type u) :
    relTabularDivisionAllegory.{u}.Hom α β = Rel α β := rfl

/-- Composition in `relTabularDivisionAllegory.{u}` reduces to `relComp`. -/
@[simp] theorem relTabularDivisionAllegory_comp {α β γ : Type u} (R : Rel α β) (S : Rel β γ) :
    relTabularDivisionAllegory.{u}.comp R S = relComp R S := rfl

/-- Converse in `relTabularDivisionAllegory.{u}` reduces to `relConv`. -/
@[simp] theorem relTabularDivisionAllegory_conv {α β : Type u} (R : Rel α β) :
    relTabularDivisionAllegory.{u}.conv R = relConv R := rfl

/-- Left residual in `relTabularDivisionAllegory.{u}` reduces to `relLeftRes`. -/
@[simp] theorem relTabularDivisionAllegory_leftRes {α β γ : Type u} (R : Rel α β) (T : Rel α γ) :
    relTabularDivisionAllegory.{u}.leftRes R T = relLeftRes R T := rfl

/-- Right residual in `relTabularDivisionAllegory.{u}` reduces to `relRightRes`. -/
@[simp] theorem relTabularDivisionAllegory_rightRes {α β γ : Type u} (T : Rel α γ) (S : Rel β γ) :
    relTabularDivisionAllegory.{u}.rightRes T S = relRightRes T S := rfl

/-- Maps in `relTabularDivisionAllegory.{u}` coincide with `IsMapRel`. -/
@[simp] theorem relTabularDivisionAllegory_isMap_iff {α β : Type u} (R : Rel α β) :
    relTabularDivisionAllegory.{u}.toFreydAllegory.IsMap R ↔ IsMapRel R := Iff.rfl

end Allegories

/-! ### Part III: Difunctional Relations and Riguet's Theorem (1948) -/

section DifunctionalRelations

variable {α : Type u} {β : Type v}

/-- A relation `R : Rel α β` is difunctional if `R ; Rᵀ ; R ≤ R`. -/
def IsDifunctionalRel (R : Rel α β) : Prop := relComp (relComp R (relConv R)) R ≤ R

/-- Definitional unfolding of `IsDifunctionalRel`. -/
theorem isDifunctionalRel_def (R : Rel α β) :
    IsDifunctionalRel R ↔ relComp (relComp R (relConv R)) R ≤ R := Iff.rfl

/-- Pointwise zigzag characterization of difunctional relations. -/
theorem isDifunctionalRel_iff (R : Rel α β) :
    IsDifunctionalRel R ↔ ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₂ b₂ → R a₁ b₂ :=
  ⟨fun h a₁ a₂ b₁ b₂ h₁ h₂ h₃ ↦ h a₁ b₂ ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩,
    fun h a₁ b₂ ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩ ↦ h a₁ a₂ b₁ b₂ h₁ h₂ h₃⟩

/-- Every relation satisfies `R ≤ R ; Rᵀ ; R`. -/
theorem rel_le_relComp_relConv_rel (R : Rel α β) :
    R ≤ relComp (relComp R (relConv R)) R := fun a b hab ↦ ⟨a, ⟨b, hab, hab⟩, hab⟩

/-- A relation is difunctional if and only if `R ; Rᵀ ; R = R`. -/
theorem isDifunctionalRel_iff_eq (R : Rel α β) :
    IsDifunctionalRel R ↔ relComp (relComp R (relConv R)) R = R :=
  ⟨fun h ↦ le_antisymm h (rel_le_relComp_relConv_rel R), fun h ↦ le_of_eq h⟩

/-- The converse of a relation is difunctional if and only if the relation is difunctional. -/
@[simp] theorem isDifunctionalRel_relConv_iff (R : Rel α β) :
    IsDifunctionalRel (relConv R) ↔ IsDifunctionalRel R := by
  rw [isDifunctionalRel_iff, isDifunctionalRel_iff]
  exact ⟨fun h a₁ a₂ b₁ b₂ h₁ h₂ h₃ ↦ h b₂ b₁ a₂ a₁ h₃ h₂ h₁,
    fun h b₁ b₂ a₁ a₂ h₁ h₂ h₃ ↦ h a₂ a₁ b₂ b₁ h₃ h₂ h₁⟩

/-- Every univalent relation is difunctional. -/
theorem IsUnivalentRel.isDifunctional {R : Rel α β} (hR : IsUnivalentRel R) :
    IsDifunctionalRel R := by
  rw [isDifunctionalRel_def, relComp_assoc]
  calc
    relComp R (relComp (relConv R) R) ≤ relComp R (relId β) := relComp_mono_right R hR
    _ = R := relComp_relId R

/-- Every injective relation is difunctional. -/
theorem IsInjectiveRel.isDifunctional {R : Rel α β} (hR : IsInjectiveRel R) :
    IsDifunctionalRel R := by
  rw [isDifunctionalRel_def]
  calc
    relComp (relComp R (relConv R)) R ≤ relComp (relId α) R := relComp_mono_left hR R
    _ = R := relId_relComp R

/-- Every map relation is difunctional. -/
theorem IsMapRel.isDifunctional {R : Rel α β} (hR : IsMapRel R) : IsDifunctionalRel R :=
  hR.1.isDifunctional

/-- Every symmetric and transitive relation (partial equivalence relation) is difunctional. -/
theorem isDifunctionalRel_of_symm_trans {R : Rel α α}
    (hs : ∀ x y, R x y → R y x) (ht : ∀ x y z, R x y → R y z → R x z) :
    IsDifunctionalRel R := by
  rw [isDifunctionalRel_iff]
  exact fun _ _ _ _ h₁ h₂ h₃ ↦ ht _ _ _ (ht _ _ _ h₁ (hs _ _ h₂)) h₃

/-- Every equivalence relation is difunctional. -/
theorem isDifunctionalRel_of_equivalence {R : Rel α α} (hR : Equivalence R) :
    IsDifunctionalRel R :=
  isDifunctionalRel_of_symm_trans (fun _ _ h ↦ hR.symm h) (fun _ _ _ h₁ h₂ ↦ hR.trans h₁ h₂)

/-- The empty relation is difunctional. -/
theorem isDifunctionalRel_bot : IsDifunctionalRel (⊥ : Rel α β) := by
  rw [isDifunctionalRel_iff]; exact fun _ _ _ _ h ↦ False.elim h

/-- The universal relation is difunctional. -/
theorem isDifunctionalRel_top : IsDifunctionalRel (⊤ : Rel α β) := by
  rw [isDifunctionalRel_iff]; exact fun _ _ _ _ _ _ _ ↦ trivial

/-- The identity relation is difunctional. -/
theorem isDifunctionalRel_relId : IsDifunctionalRel (relId α) :=
  isUnivalentRel_relId.isDifunctional

/-- The graph of any function is difunctional. -/
theorem isDifunctionalRel_relGraph (f : α → β) : IsDifunctionalRel (relGraph f) :=
  (isUnivalentRel_relGraph f).isDifunctional

/-- The left kernel relation of `R` on its domain `relDom R`: `(R ; Rᵀ)` restricted to
`relDom R`. -/
def leftKernelRel (R : Rel α β) : Rel (relDom R) (relDom R) :=
  fun x y ↦ relComp R (relConv R) x.1 y.1

/-- Definitional unfolding of `leftKernelRel`. -/
theorem leftKernelRel_def (R : Rel α β) :
    leftKernelRel R = fun x y ↦ relComp R (relConv R) x.1 y.1 := by rfl

/-- Membership characterization of `leftKernelRel`. -/
@[simp] theorem leftKernelRel_apply (R : Rel α β) (x y : relDom R) :
    leftKernelRel R x y ↔ ∃ b, R x.1 b ∧ R y.1 b := Iff.rfl

/-- The right kernel relation of `R` on its codomain `relCod R`: `(Rᵀ ; R)` restricted to
`relCod R`. -/
def rightKernelRel (R : Rel α β) : Rel (relCod R) (relCod R) :=
  fun x y ↦ relComp (relConv R) R x.1 y.1

/-- Definitional unfolding of `rightKernelRel`. -/
theorem rightKernelRel_def (R : Rel α β) :
    rightKernelRel R = fun x y ↦ relComp (relConv R) R x.1 y.1 := by rfl

/-- Membership characterization of `rightKernelRel`. -/
@[simp] theorem rightKernelRel_apply (R : Rel α β) (x y : relCod R) :
    rightKernelRel R x y ↔ ∃ a, R a x.1 ∧ R a y.1 := Iff.rfl

/-- For a difunctional relation `R`, `leftKernelRel R` is an equivalence relation on `relDom R`. -/
theorem leftKernelRel_equivalence {R : Rel α β} (hR : IsDifunctionalRel R) :
    Equivalence (leftKernelRel R) where
  refl x := let ⟨b, hb⟩ := x.2; ⟨b, hb, hb⟩
  symm := fun ⟨b, hx, hy⟩ ↦ ⟨b, hy, hx⟩
  trans := fun ⟨b₁, hx₁, hy₁⟩ ⟨b₂, hy₂, hz₂⟩ ↦
    ⟨b₂, (isDifunctionalRel_iff R).mp hR _ _ b₁ b₂ hx₁ hy₁ hy₂, hz₂⟩

/-- For a difunctional relation `R`, `rightKernelRel R` is an equivalence relation on
`relCod R`. -/
theorem rightKernelRel_equivalence {R : Rel α β} (hR : IsDifunctionalRel R) :
    Equivalence (rightKernelRel R) where
  refl x := let ⟨a, ha⟩ := x.2; ⟨a, ha, ha⟩
  symm := fun ⟨a, hx, hy⟩ ↦ ⟨a, hy, hx⟩
  trans := fun ⟨a₁, hx₁, hy₁⟩ ⟨a₂, hy₂, hz₂⟩ ↦
    ⟨a₂, (isDifunctionalRel_iff R).mp hR a₂ a₁ _ _ hy₂ hy₁ hx₁, hz₂⟩

/-- The setoid on `relDom R` induced by `leftKernelRel R` when `R` is difunctional. -/
def leftKernelSetoid {R : Rel α β} (hR : IsDifunctionalRel R) : Setoid (relDom R) where
  r := leftKernelRel R
  iseqv := leftKernelRel_equivalence hR

/-- Underlying relation of `leftKernelSetoid`. -/
theorem leftKernelSetoid_r {R : Rel α β} (hR : IsDifunctionalRel R) (x y : relDom R) :
    (leftKernelSetoid hR).r x y ↔ leftKernelRel R x y := Iff.rfl

/-- The setoid on `relCod R` induced by `rightKernelRel R` when `R` is difunctional. -/
def rightKernelSetoid {R : Rel α β} (hR : IsDifunctionalRel R) : Setoid (relCod R) where
  r := rightKernelRel R
  iseqv := rightKernelRel_equivalence hR

/-- Underlying relation of `rightKernelSetoid`. -/
theorem rightKernelSetoid_r {R : Rel α β} (hR : IsDifunctionalRel R) (x y : relCod R) :
    (rightKernelSetoid hR).r x y ↔ rightKernelRel R x y := Iff.rfl

/-- **Riguet's Theorem (1948)**: a heterogeneous relation `R : Rel α β` is difunctional if and
only if it arises from a bijection between quotient sets of a subset `D ⊆ α` and a subset
`C ⊆ β`. -/
theorem riguet_difunctional_partialBijection_factor (R : Rel α β) :
    IsDifunctionalRel R ↔
      ∃ (D : Set α) (C : Set β) (sD : Setoid D) (sC : Setoid C)
        (e : Quotient sD ≃ Quotient sC),
        ∀ a b, R a b ↔
          ∃ (ha : a ∈ D) (hb : b ∈ C),
            e (Quotient.mk sD ⟨a, ha⟩) = Quotient.mk sC ⟨b, hb⟩ := by
  constructor
  · intro hR
    -- Step 1: Equip `relDom R` and `relCod R` with their kernel setoids and define quotient maps.
    let sD : Setoid (relDom R) := leftKernelSetoid hR
    let sC : Setoid (relCod R) := rightKernelSetoid hR
    let toFun : Quotient sD → Quotient sC :=
      Quotient.lift
        (fun x : relDom R ↦
          Quotient.mk sC ⟨Classical.choose x.2, x.1, Classical.choose_spec x.2⟩)
        (by
          rintro x₁ x₂ ⟨b₀, hx₁₀, hx₂₀⟩
          apply Quotient.sound
          have hb₁ := Classical.choose_spec x₁.2
          have hb₂ := Classical.choose_spec x₂.2
          exact ⟨x₂.1, (isDifunctionalRel_iff R).mp hR _ _ b₀ _ hx₂₀ hx₁₀ hb₁, hb₂⟩)
    let invFun : Quotient sC → Quotient sD :=
      Quotient.lift
        (fun y : relCod R ↦
          Quotient.mk sD ⟨Classical.choose y.2, y.1, Classical.choose_spec y.2⟩)
        (by
          rintro y₁ y₂ ⟨a₀, hy₁₀, hy₂₀⟩
          apply Quotient.sound
          have ha₁ := Classical.choose_spec y₁.2
          have ha₂ := Classical.choose_spec y₂.2
          exact ⟨y₂.1, (isDifunctionalRel_iff R).mp hR _ a₀ _ _ ha₁ hy₁₀ hy₂₀, ha₂⟩)
    -- Step 2: Verify `invFun` and `toFun` are two-sided inverses and recover `R` from equality.
    have hleft : Function.LeftInverse invFun toFun := fun q ↦
      Quotient.inductionOn q fun x ↦ Quotient.sound <|
        let b := Classical.choose x.2
        have hb : R x.1 b := Classical.choose_spec x.2
        ⟨b, Classical.choose_spec (⟨x.1, hb⟩ : b ∈ relCod R), hb⟩
    have hright : Function.RightInverse invFun toFun := fun q ↦
      Quotient.inductionOn q fun y ↦ Quotient.sound <|
        let a := Classical.choose y.2
        have ha : R a y.1 := Classical.choose_spec y.2
        ⟨a, Classical.choose_spec (⟨y.1, ha⟩ : a ∈ relDom R), ha⟩
    refine ⟨relDom R, relCod R, sD, sC, ⟨toFun, invFun, hleft, hright⟩, fun a b ↦ ?_⟩
    constructor
    · intro hab
      refine ⟨⟨b, hab⟩, ⟨a, hab⟩, Quotient.sound ?_⟩
      exact ⟨a, Classical.choose_spec (⟨b, hab⟩ : a ∈ relDom R), hab⟩
    · rintro ⟨ha, hb, heq⟩
      rcases (Quotient.exact heq :
        rightKernelRel R ⟨Classical.choose ha, a, Classical.choose_spec ha⟩ ⟨b, hb⟩) with
        ⟨a', ha'₁, ha'₂⟩
      exact (isDifunctionalRel_iff R).mp hR a a' _ b (Classical.choose_spec ha) ha'₁ ha'₂
  · -- Step 3: Deduce the zigzag condition directly from any partial quotient bijection.
    rintro ⟨D, C, sD, sC, e, hfac⟩
    rw [isDifunctionalRel_iff]
    intro a₁ a₂ b₁ b₂ h₁ h₂ h₃
    rcases (hfac a₁ b₁).mp h₁ with ⟨ha₁, hb₁, he₁⟩
    rcases (hfac a₂ b₁).mp h₂ with ⟨ha₂, _, he₂⟩
    rcases (hfac a₂ b₂).mp h₃ with ⟨_, hb₂, he₃⟩
    exact (hfac a₁ b₂).mpr ⟨ha₁, hb₂, (he₁.trans he₂.symm).trans he₃⟩

/-- Riguet's cospan factorization: a relation `R : Rel α β` is difunctional if and only if it
factors as `f ; gᵀ` for two univalent (partial functional) relations `f : Rel α γ` and
`g : Rel β γ`. -/
theorem isDifunctionalRel_iff_exists_univalent_factor (R : Rel α β) :
    IsDifunctionalRel R ↔
      ∃ (γ : Type max u v) (f : Rel α γ) (g : Rel β γ),
        IsUnivalentRel f ∧ IsUnivalentRel g ∧ R = relComp f (relConv g) := by
  constructor
  · -- Step 1: Lift the quotient bijection of Riguet's theorem to univalent partial maps into `γ`.
    intro hR
    rcases (riguet_difunctional_partialBijection_factor R).mp hR with
      ⟨D, C, sD, sC, e, hfac⟩
    let γ : Type max u v := ULift.{u} (Quotient sC)
    let f : Rel α γ := fun a z ↦ ∃ ha : a ∈ D, ULift.up (e (Quotient.mk sD ⟨a, ha⟩)) = z
    let g : Rel β γ := fun b z ↦ ∃ hb : b ∈ C, ULift.up (Quotient.mk sC ⟨b, hb⟩) = z
    refine ⟨γ, f, g, ?_, ?_, ?_⟩
    · rw [isUnivalentRel_iff]; rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
    · rw [isUnivalentRel_iff]; rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
    · apply rel_ext; intro a b; rw [hfac a b, relComp_apply]
      constructor
      · rintro ⟨ha, hb, heq⟩
        refine ⟨ULift.up (Quotient.mk sC ⟨b, hb⟩), ⟨ha, ?_⟩, ⟨hb, rfl⟩⟩
        congr!
      · rintro ⟨z, ⟨ha, hz₁⟩, ⟨hb, hz₂⟩⟩
        have hEq := hz₁.trans hz₂.symm
        apply_fun ULift.down at hEq
        exact ⟨ha, hb, hEq⟩
  · -- Step 2: Check `f ; gᵀ` is difunctional by univalence of `f` and `g`.
    rintro ⟨γ, f, g, hf, hg, rfl⟩
    rw [isDifunctionalRel_def]
    calc
      relComp (relComp (relComp f (relConv g)) (relConv (relComp f (relConv g))))
          (relComp f (relConv g))
          = relComp (relComp f (relComp (relConv g) g))
              (relComp (relComp (relConv f) f) (relConv g)) := by
            simp only [relConv_relComp, relConv_relConv, relComp_assoc]
      _ ≤ relComp (relComp f (relId γ)) (relComp (relId γ) (relConv g)) :=
            relComp_mono (relComp_mono_right f hg) (relComp_mono_left hf (relConv g))
      _ = relComp f (relConv g) := by simp only [relComp_relId, relId_relComp]

/-- Block-diagonal characterization of difunctional relations: `R` is difunctional if and only if
it is a union of rectangles `A i × B i` with pairwise disjoint left blocks `A i` and pairwise
disjoint right blocks `B i`. -/
theorem isDifunctionalRel_iff_exists_disjoint_rectangles (R : Rel α β) :
    IsDifunctionalRel R ↔
      ∃ (ι : Type max u v) (A : ι → Set α) (B : ι → Set β),
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        ∀ a b, R a b ↔ ∃ i, a ∈ A i ∧ b ∈ B i := by
  constructor
  · -- Step 1: Extract fiber blocks from the cospan of univalent relations `f ; gᵀ`.
    intro hR
    rcases (isDifunctionalRel_iff_exists_univalent_factor R).mp hR with
      ⟨γ, f, g, hf, hg, rfl⟩
    refine ⟨γ, fun i ↦ { a | f a i }, fun i ↦ { b | g b i }, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
    · intro i j hij; rw [Set.disjoint_left]
      exact fun a hai haj ↦ hij ((isUnivalentRel_iff f).mp hf a i j hai haj)
    · intro i j hij; rw [Set.disjoint_left]
      exact fun b hbi hbj ↦ hij ((isUnivalentRel_iff g).mp hg b i j hbi hbj)
  · -- Step 2: Prove the zigzag property using pairwise disjointness of left and right blocks.
    rintro ⟨ι, A, B, hA, hB, hrect⟩
    rw [isDifunctionalRel_iff]
    intro a₁ a₂ b₁ b₂ h₁ h₂ h₃
    rcases (hrect a₁ b₁).mp h₁ with ⟨i₁, ha₁, hb₁⟩
    rcases (hrect a₂ b₁).mp h₂ with ⟨i₂, ha₂, hb₁'⟩
    rcases (hrect a₂ b₂).mp h₃ with ⟨i₃, ha₂', hb₂⟩
    have hi₁₂ : i₁ = i₂ := by by_contra hne; exact Set.disjoint_left.mp (hB hne) hb₁ hb₁'
    have hi₂₃ : i₂ = i₃ := by by_contra hne; exact Set.disjoint_left.mp (hA hne) ha₂ ha₂'
    subst hi₁₂; subst hi₂₃
    exact (hrect a₁ b₂).mpr ⟨i₁, ha₁, hb₂⟩

end DifunctionalRelations

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- A two-block difunctional relation on `Fin 4`: `{0, 1} × {0, 1} ∪ {2, 3} × {2, 3}`. -/
def twoBlockFin4Rel : Rel (Fin 4) (Fin 4) :=
  fun a b ↦ (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val)

/-- Definitional unfolding of `twoBlockFin4Rel`. -/
theorem twoBlockFin4Rel_def :
    twoBlockFin4Rel = fun a b ↦ (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val) := by rfl

/-- Pointwise evaluation of `twoBlockFin4Rel`. -/
@[simp] theorem twoBlockFin4Rel_apply (a b : Fin 4) :
    twoBlockFin4Rel a b ↔ (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val) := Iff.rfl

/-- Explicit two-block disjoint rectangle decomposition of `twoBlockFin4Rel`. -/
theorem twoBlockFin4Rel_disjoint_blocks :
    let B : Bool → Set (Fin 4) :=
      fun i ↦ cond i { a : Fin 4 | a.val < 2 } { a : Fin 4 | 2 ≤ a.val }
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ a b, twoBlockFin4Rel a b ↔ ∃ i : Bool, a ∈ B i ∧ b ∈ B i := by
  dsimp only
  refine ⟨?_, fun a b ↦ ?_⟩
  · have hdisj : Disjoint { a : Fin 4 | a.val < 2 } { a : Fin 4 | 2 ≤ a.val } := by
      rw [Set.disjoint_left]; intro a ha1 ha2; exact absurd ha1 (Nat.not_lt.mpr ha2)
    exact pairwise_disjoint_on_bool.mpr hdisj
  · simp only [twoBlockFin4Rel_apply, Bool.exists_bool, Bool.cond_false, Bool.cond_true,
      Set.mem_ofPred_eq, or_comm]

/-- `twoBlockFin4Rel` is difunctional. -/
theorem isDifunctionalRel_twoBlockFin4Rel : IsDifunctionalRel twoBlockFin4Rel := by
  rw [isDifunctionalRel_iff]
  intro a₁ a₂ b₁ b₂ h₁ h₂ h₃
  simp only [twoBlockFin4Rel_apply] at h₁ h₂ h₃ ⊢
  omega

/-- `twoBlockFin4Rel` is not univalent (`0` is related to both `0` and `1`). -/
theorem not_isUnivalentRel_twoBlockFin4Rel : ¬ IsUnivalentRel twoBlockFin4Rel := by
  rw [isUnivalentRel_iff]; intro h
  have h00 : twoBlockFin4Rel 0 0 := (twoBlockFin4Rel_apply 0 0).mpr (Or.inl ⟨by decide, by decide⟩)
  have h01 : twoBlockFin4Rel 0 1 := (twoBlockFin4Rel_apply 0 1).mpr (Or.inl ⟨by decide, by decide⟩)
  exact absurd (h 0 0 1 h00 h01) (by decide)

/-- `twoBlockFin4Rel` is not injective (both `0` and `1` are related to `0`). -/
theorem not_isInjectiveRel_twoBlockFin4Rel : ¬ IsInjectiveRel twoBlockFin4Rel := by
  rw [isInjectiveRel_iff]; intro h
  have h00 : twoBlockFin4Rel 0 0 := (twoBlockFin4Rel_apply 0 0).mpr (Or.inl ⟨by decide, by decide⟩)
  have h10 : twoBlockFin4Rel 1 0 := (twoBlockFin4Rel_apply 1 0).mpr (Or.inl ⟨by decide, by decide⟩)
  exact absurd (h 0 1 0 h00 h10) (by decide)

/-- Non-vacuity and sharpness witness: there exists a difunctional relation on `Fin 4` that is
neither univalent nor injective. -/
theorem exists_difunctional_not_univalent_not_injective :
    ∃ R : Rel (Fin 4) (Fin 4),
      IsDifunctionalRel R ∧ ¬ IsUnivalentRel R ∧ ¬ IsInjectiveRel R :=
  ⟨twoBlockFin4Rel, isDifunctionalRel_twoBlockFin4Rel,
    not_isUnivalentRel_twoBlockFin4Rel, not_isInjectiveRel_twoBlockFin4Rel⟩

/-- Sharpness witness: the standard order `(· ≤ ·)` on `Fin 2` is not difunctional. -/
theorem not_isDifunctionalRel_le_fin2 :
    ¬ IsDifunctionalRel (fun a b : Fin 2 ↦ a ≤ b) := by
  rw [isDifunctionalRel_iff]; intro h
  exact absurd (h 1 0 1 0 (by decide) (by decide) (by decide)) (by decide)

/-- Non-vacuity witness for `relTabularDivisionAllegory`: `twoBlockFin4Rel` admits a tabulation
in the canonical tabular division allegory on `Type 0`. -/
private theorem relTabularDivisionAllegory_nonvacuous :
    ∃ (C : relTabularDivisionAllegory.{0}.Obj)
      (f : relTabularDivisionAllegory.{0}.Hom C (Fin 4))
      (g : relTabularDivisionAllegory.{0}.Hom C (Fin 4)),
      relTabularDivisionAllegory.{0}.toFreydAllegory.IsTabulation twoBlockFin4Rel f g :=
  relTabularDivisionAllegory.{0}.has_tabulation twoBlockFin4Rel

end Witnesses

end PaperLib.Data.Rel.FreydAllegoryRiguet

