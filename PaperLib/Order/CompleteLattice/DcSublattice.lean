/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.CompleteSublattice

/-!
# Down-Complete Sublattices, Down-Interpretations, and Up-Interpretations

This module develops down-complete sublattices (`Order.IsDcSublattice`, `DcSublattice`) of a
partially ordered set or complete lattice `L`—subsets `S : Set L` that form a complete lattice
under the restricted order without necessarily inheriting the ambient lattice meets or joins—along
with the lower and upper approximation operators `DcSublattice.downInterp` and
`DcSublattice.upInterp`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.IsDcSublattice`: predicate asserting that every subset of `S : Set L` admits both a least
  upper bound and a greatest lower bound in `S` under the restricted order.
- `DcSublattice`: `SetLike`-bundled down-complete sublattice (`DcSublattice.ofSet`,
  `DcSublattice.ofOrderEmbedding`, `DcSublattice.ofCompleteSublattice`, `DcSublattice.instTop`)
  equipping `S` with an intrinsic `CompleteLattice S` instance
  (`DcSublattice.instCompleteLatticeCoe`) via the restricted order.
- `DcSublattice.downInterp`, `DcSublattice.upInterp`: lower approximation
  `sSup {y : S | (y : L) ≤ x}` and upper approximation `sInf {y : S | x ≤ (y : L)}` in `S`.
- `Order.diamondFourFinThreeSet`, `Order.mThreeFinThreeSet`: explicit finite subsets of
  `Set (Fin 3)` providing strict generalization and non-distributive sharpness examples.

## Main results

- `Order.IsDcSublattice.nonempty`, `Order.isDcSublattice_iff_forall_exists_isLUB`,
  `Order.isDcSublattice_iff_forall_exists_isGLB`, `Order.isDcSublattice_of_orderEmbedding`,
  `Order.isDcSublattice_of_finite`, `Order.isDcSublattice_univ`,
  `CompleteSublattice.isDcSublattice`: equivalences, nonemptiness, and closure/inheritance
  criteria for down-complete sublattices.
- `DcSublattice.downInterp_coe`, `DcSublattice.upInterp_coe`, `DcSublattice.downInterp_mono`,
  `DcSublattice.upInterp_mono`, `DcSublattice.downInterp_le_upInterp`,
  `DcSublattice.downInterp_bot`, `DcSublattice.downInterp_top`, `DcSublattice.upInterp_bot`,
  `DcSublattice.upInterp_top`: fixed-point, monotonicity, ordering, and extremum laws.
- `DcSublattice.sSup_eq_downInterp_sSup`, `DcSublattice.sInf_eq_downInterp_sInf`,
  `DcSublattice.sSup_eq_upInterp_sSup`, `DcSublattice.sInf_eq_upInterp_sInf`,
  `DcSublattice.coe_inf_le_inf`, `DcSublattice.sup_le_coe_sup`,
  `DcSublattice.sSup_downInterp_image_le`, `DcSublattice.downInterp_sInf_le`,
  `DcSublattice.sSup_upInterp_image_le`, `DcSublattice.upInterp_sInf_le`: intrinsic extremum
  identities and lax bounds on ambient meets and joins.
- `DcSublattice.downInterp_inf`, `DcSublattice.downInterp_finset_inf`,
  `DcSublattice.downInterp_sInf_of_finite`, `DcSublattice.upInterp_sup`,
  `DcSublattice.upInterp_finset_sup`, `DcSublattice.upInterp_sSup_of_finite`,
  `DcSublattice.inf_sSup_eq_of_finite_distrib`, `DcSublattice.sup_sInf_eq_of_finite_distrib`:
  finite meet/join commutation under infinite distributivity and automatic verification in finite
  distributive dc-sublattices.
- `DcSublattice.upInterp_eq_inv_downInterp_inv`, `DcSublattice.downInterp_eq_inv_upInterp_inv`:
  duality under `S`-invariant antitone involutions.
- `Order.isDcSublattice_diamondFourFinThreeSet`, `Order.not_isDcSublattice_finThreeWithoutBot`,
  `Order.isDcSublattice_mThreeFinThreeSet`, `DcSublattice.diamondFourFinThree_not_supClosed`,
  `DcSublattice.not_downInterp_coe_le_diamondFourFinThree`,
  `DcSublattice.downInterp_inf_ne_of_mThreeFinThree`: separating witnesses in `Set (Fin 3)`
  establishing strict generalization over sublattices, failure of `(S.downInterp x : L) ≤ x`,
  and sharpness of the distributivity hypothesis for meet commutation.

## References

* [G. Gierz et al., *A Compendium of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag,
  Berlin–New York, Ch. 0, §§1–3, ISBN 3-540-10111-X, MR614752.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1–2 and Ch. 4, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I, §§2–4,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

complete lattice, down-complete sublattice, Galois approximation, distributivity
-/

public section

open Set

namespace Order

section IsDcSublattice

variable {L : Type*} [PartialOrder L]

/-- A subset `S : Set L` of a poset `L` is a down-complete sublattice (dc-sublattice) if every
subset `A : Set S` admits a least upper bound and a greatest lower bound in `S` under the
restricted order. -/
@[expose] def IsDcSublattice (S : Set L) : Prop :=
  (∀ A : Set S, ∃ u : S, IsLUB A u) ∧ (∀ A : Set S, ∃ l : S, IsGLB A l)

/-- Unfolding equation for `Order.IsDcSublattice`. -/
theorem isDcSublattice_def (S : Set L) :
    IsDcSublattice S =
      ((∀ A : Set S, ∃ u : S, IsLUB A u) ∧ (∀ A : Set S, ∃ l : S, IsGLB A l)) :=
  rfl

/-- Characterization of `Order.IsDcSublattice`. -/
lemma isDcSublattice_iff {S : Set L} :
    IsDcSublattice S ↔
      (∀ A : Set S, ∃ u : S, IsLUB A u) ∧ (∀ A : Set S, ∃ l : S, IsGLB A l) :=
  Iff.rfl

/-- Every dc-sublattice is inhabited since `∅ : Set S` admits an upper bound in `S`. -/
theorem IsDcSublattice.nonempty {S : Set L} (hS : IsDcSublattice S) : S.Nonempty := by
  obtain ⟨u, _⟩ := hS.1 ∅
  exact ⟨u.1, u.2⟩

/-- Existence of all least upper bounds in `S` implies existence of all greatest lower bounds in
`S`, recovering `Order.IsDcSublattice S`. -/
theorem isDcSublattice_iff_forall_exists_isLUB {S : Set L} :
    IsDcSublattice S ↔ ∀ A : Set S, ∃ u : S, IsLUB A u := by
  refine ⟨fun h ↦ h.1, fun hsup ↦ ⟨hsup, fun A ↦ ?_⟩⟩
  obtain ⟨l, hl⟩ := hsup (lowerBounds A)
  refine ⟨l, fun z hz ↦ hl.2 fun _ hx ↦ hx hz, fun z hz ↦ hl.1 hz⟩

/-- Dually, existence of all greatest lower bounds in `S` implies existence of all least upper
bounds in `S`, recovering `Order.IsDcSublattice S`. -/
theorem isDcSublattice_iff_forall_exists_isGLB {S : Set L} :
    IsDcSublattice S ↔ ∀ A : Set S, ∃ l : S, IsGLB A l := by
  refine ⟨fun h ↦ h.2, fun hinf ↦ ⟨fun A ↦ ?_, hinf⟩⟩
  obtain ⟨u, hu⟩ := hinf (upperBounds A)
  refine ⟨u, fun z hz ↦ hu.2 fun _ hy ↦ hy hz, fun z hz ↦ hu.1 hz⟩

/-- The image of a `CompleteLattice α` under an order embedding `e : α ↪o L` is a
dc-sublattice of `L`. -/
theorem isDcSublattice_of_orderEmbedding {α : Type*} [CompleteLattice α] (e : α ↪o L) :
    IsDcSublattice (Set.range e) := by
  let iso : α ≃o Set.range e := e.orderIso
  refine isDcSublattice_iff_forall_exists_isLUB.mpr fun A ↦ ?_
  refine ⟨iso (sSup (iso.symm '' A)), fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem : iso.symm x ≤ sSup (iso.symm '' A) := le_sSup (Set.mem_image_of_mem _ hx)
    have hmon := iso.monotone hmem
    simpa [iso.apply_symm_apply x] using hmon
  · have hle : sSup (iso.symm '' A) ≤ iso.symm u := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact iso.symm.monotone (hu hx)
    have hmon := iso.monotone hle
    simpa [iso.apply_symm_apply u] using hmon

/-- A finite subset `S : Set L` having a bottom element and all pairwise least upper bounds in `S`
is a dc-sublattice of `L`. -/
theorem isDcSublattice_of_finite {S : Set L} (hfin : S.Finite)
    (hbot : ∃ b : S, ∀ y : S, b ≤ y)
    (hsup : ∀ x y : S, ∃ u : S, IsLUB ({x, y} : Set S) u) : IsDcSublattice S := by
  classical
  have : Finite S := hfin
  refine isDcSublattice_iff_forall_exists_isLUB.mpr fun A ↦ ?_
  have hfinA : A.Finite := Set.toFinite A
  rw [← hfinA.coe_toFinset]
  generalize hfinA.toFinset = t
  induction t using Finset.induction with
  | empty =>
    obtain ⟨b, hb⟩ := hbot
    exact ⟨b, fun _ hx ↦ absurd hx (Finset.notMem_empty _), fun u _ ↦ hb u⟩
  | insert a s _ ih =>
    obtain ⟨uA, huA⟩ := ih
    obtain ⟨u, hu⟩ := hsup a uA
    rw [Finset.coe_insert]
    refine ⟨u, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hx with hxa | hxA
      · rw [hxa]; exact hu.1 (Set.mem_insert a _)
      · exact (huA.1 hxA).trans (hu.1 (Set.mem_insert_of_mem _ rfl))
    · apply hu.2
      intro y hy
      rcases Set.mem_insert_iff.mp hy with hya | hyA
      · rw [hya]; exact hz (Set.mem_insert a (s : Set S))
      · rw [Set.mem_singleton_iff.mp hyA]
        exact huA.2 fun w hw ↦ hz (Set.mem_insert_of_mem a hw)

/-- In a complete lattice `L`, `Set.univ` is a dc-sublattice of `L`. -/
theorem isDcSublattice_univ {L : Type*} [CompleteLattice L] :
    IsDcSublattice (Set.univ : Set L) := by
  have h := isDcSublattice_of_orderEmbedding (RelEmbedding.refl (· ≤ · : L → L → Prop))
  rwa [show ⇑(RelEmbedding.refl (· ≤ · : L → L → Prop)) = id from rfl, Set.range_id] at h

end IsDcSublattice

end Order

/-- Every `CompleteSublattice` of a complete lattice `L` satisfies `Order.IsDcSublattice`. -/
theorem CompleteSublattice.isDcSublattice {L : Type*} [CompleteLattice L]
    (C : CompleteSublattice L) : Order.IsDcSublattice (C : Set L) :=
  ⟨fun A ↦ ⟨⟨sSup ((↑) '' A), C.sSupClosed Set.image_val_subset⟩,
      fun _ hx ↦ Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem _ hx)),
      fun _ hu ↦ Subtype.coe_le_coe.mp (sSup_le <| by
        rintro _ ⟨y, hy, rfl⟩; exact Subtype.coe_le_coe.mpr (hu hy))⟩,
   fun A ↦ ⟨⟨sInf ((↑) '' A), C.sInfClosed Set.image_val_subset⟩,
      fun _ hx ↦ Subtype.coe_le_coe.mp (sInf_le (Set.mem_image_of_mem _ hx)),
      fun _ hl ↦ Subtype.coe_le_coe.mp (le_sInf <| by
        rintro _ ⟨y, hy, rfl⟩; exact Subtype.coe_le_coe.mpr (hl hy))⟩⟩

/-- A bundled down-complete sublattice (dc-sublattice) of a poset `L`, given by a subset
`S : Set L` whose restricted partial order admits all arbitrary suprema and infima inside `S`. -/
structure DcSublattice (L : Type*) [PartialOrder L] where
  /-- Underlying subset bundled with its `Order.IsDcSublattice` proof. -/
  toSubtype : {s : Set L // Order.IsDcSublattice s}

namespace DcSublattice

section PartialOrder

variable {L : Type*} [PartialOrder L]

/-- Construct a `DcSublattice L` from a carrier set and an `Order.IsDcSublattice` proof. -/
@[expose] def ofSet (s : Set L) (hs : Order.IsDcSublattice s) : DcSublattice L := ⟨⟨s, hs⟩⟩

/-- Unfolding equation for `DcSublattice.ofSet`. -/
theorem ofSet_def (s : Set L) (hs : Order.IsDcSublattice s) : ofSet s hs = ⟨⟨s, hs⟩⟩ := rfl

/-- `SetLike` instance on `DcSublattice L`. -/
instance instSetLike : SetLike (DcSublattice L) L where
  coe S := S.toSubtype.1
  coe_injective S T h := by cases S; cases T; congr; exact Subtype.ext h

/-- Partial order on `DcSublattice L` by set inclusion. -/
instance instPartialOrder : PartialOrder (DcSublattice L) := .ofSetLike (DcSublattice L)

/-- Extensionality for `DcSublattice L`: two dc-sublattices coincide iff their carriers do. -/
@[ext]
lemma ext {S T : DcSublattice L} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

/-- Coercion to `Set L` is injective on `DcSublattice L`. -/
lemma coe_inj {S T : DcSublattice L} : (S : Set L) = T ↔ S = T := SetLike.coe_set_eq

/-- Coercion of `DcSublattice.ofSet s hs` to `Set L` equals `s`. -/
@[simp, norm_cast]
lemma coe_ofSet (s : Set L) (hs : Order.IsDcSublattice s) : (ofSet s hs : Set L) = s := rfl

/-- Membership in `DcSublattice.ofSet s hs` coincides with membership in `s`. -/
@[simp, grind =]
lemma mem_ofSet {s : Set L} (hs : Order.IsDcSublattice s) {a : L} :
    a ∈ ofSet s hs ↔ a ∈ s := Iff.rfl

/-- Every bundled `DcSublattice L` satisfies `Order.IsDcSublattice`. -/
lemma isDcSublattice (S : DcSublattice L) : Order.IsDcSublattice (S : Set L) := S.toSubtype.2

/-- Every dc-sublattice has a nonempty carrier subtype. -/
theorem nonempty_coe (S : DcSublattice L) : Nonempty S :=
  let ⟨x, hx⟩ := S.isDcSublattice.nonempty
  ⟨⟨x, hx⟩⟩

/-- Every `DcSublattice L` subtype is nonempty. -/
instance instNonemptyCoe (S : DcSublattice L) : Nonempty S := S.nonempty_coe

/-- Construct a `DcSublattice L` from an order embedding `e : α ↪o L` of a complete lattice `α`. -/
@[expose] def ofOrderEmbedding {α : Type*} [CompleteLattice α] (e : α ↪o L) : DcSublattice L :=
  ofSet (Set.range e) (Order.isDcSublattice_of_orderEmbedding e)

/-- Coercion of `DcSublattice.ofOrderEmbedding e` to `Set L` equals `Set.range e`. -/
@[simp, norm_cast]
lemma coe_ofOrderEmbedding {α : Type*} [CompleteLattice α] (e : α ↪o L) :
    (ofOrderEmbedding e : Set L) = Set.range e := rfl

/-- Membership in `DcSublattice.ofOrderEmbedding e` coincides with membership in `Set.range e`. -/
@[simp, grind =]
lemma mem_ofOrderEmbedding {α : Type*} [CompleteLattice α] (e : α ↪o L) {x : L} :
    x ∈ ofOrderEmbedding e ↔ x ∈ Set.range e := Iff.rfl

/-- Intrinsic `SupSet` on a dc-sublattice `S` choosing the least upper bound in `S`. -/
noncomputable instance instSupSetCoe (S : DcSublattice L) : SupSet S where
  sSup A := (S.isDcSublattice.1 A).choose

/-- Intrinsic `CompleteLattice` structure on a dc-sublattice `S` under the restricted order. -/
noncomputable instance instCompleteLatticeCoe (S : DcSublattice L) : CompleteLattice S :=
  completeLatticeOfSup S fun A ↦ (S.isDcSublattice.1 A).choose_spec

/-- The down-interpretation `x^{S} = sSup_S {y : S | (y : L) ≤ x}` of an ambient element `x : L`
inside a dc-sublattice `S`. -/
@[expose] noncomputable def downInterp (S : DcSublattice L) (x : L) : S :=
  sSup {y : S | (y : L) ≤ x}

/-- Unfolding equation for `DcSublattice.downInterp`. -/
theorem downInterp_def (S : DcSublattice L) (x : L) :
    S.downInterp x = sSup {y : S | (y : L) ≤ x} := rfl

/-- The up-interpretation `x^{S}_{up} = sInf_S {y : S | x ≤ (y : L)}` of an ambient element
`x : L` inside a dc-sublattice `S`. -/
@[expose] noncomputable def upInterp (S : DcSublattice L) (x : L) : S :=
  sInf {y : S | x ≤ (y : L)}

/-- Unfolding equation for `DcSublattice.upInterp`. -/
theorem upInterp_def (S : DcSublattice L) (x : L) :
    S.upInterp x = sInf {y : S | x ≤ (y : L)} := rfl

/-- Every element `y : S` with `(y : L) ≤ x` lies below `S.downInterp x` in `S`. -/
theorem le_downInterp_of_le {S : DcSublattice L} {y : S} {x : L} (hy : (y : L) ≤ x) :
    y ≤ S.downInterp x :=
  le_sSup hy

/-- Every element `y : S` with `x ≤ (y : L)` lies above `S.upInterp x` in `S`. -/
theorem upInterp_le_of_le {S : DcSublattice L} {y : S} {x : L} (hy : x ≤ (y : L)) :
    S.upInterp x ≤ y :=
  sInf_le hy

/-- Down-interpretation fixes every element already in `S`. -/
@[simp, grind =]
theorem downInterp_coe (S : DcSublattice L) (y : S) : S.downInterp (y : L) = y :=
  le_antisymm (sSup_le fun _ hz ↦ Subtype.coe_le_coe.mp hz) (le_downInterp_of_le le_rfl)

/-- Up-interpretation fixes every element already in `S`. -/
@[simp, grind =]
theorem upInterp_coe (S : DcSublattice L) (y : S) : S.upInterp (y : L) = y :=
  le_antisymm (upInterp_le_of_le le_rfl) (le_sInf fun _ hz ↦ Subtype.coe_le_coe.mp hz)

/-- Down-interpretation fixes `x : L` whenever `x ∈ S`. -/
theorem downInterp_eq_self {S : DcSublattice L} {x : L} (hx : x ∈ S) :
    S.downInterp x = ⟨x, hx⟩ :=
  S.downInterp_coe ⟨x, hx⟩

/-- Underlying value of `S.downInterp x` equals `x` whenever `x ∈ S`. -/
theorem coe_downInterp_eq_self {S : DcSublattice L} {x : L} (hx : x ∈ S) :
    (S.downInterp x : L) = x :=
  congrArg Subtype.val (S.downInterp_eq_self hx)

/-- Up-interpretation fixes `x : L` whenever `x ∈ S`. -/
theorem upInterp_eq_self {S : DcSublattice L} {x : L} (hx : x ∈ S) :
    S.upInterp x = ⟨x, hx⟩ :=
  S.upInterp_coe ⟨x, hx⟩

/-- Underlying value of `S.upInterp x` equals `x` whenever `x ∈ S`. -/
theorem coe_upInterp_eq_self {S : DcSublattice L} {x : L} (hx : x ∈ S) :
    (S.upInterp x : L) = x :=
  congrArg Subtype.val (S.upInterp_eq_self hx)

/-- Down-interpretation is monotone in the ambient element. -/
theorem downInterp_mono (S : DcSublattice L) : Monotone S.downInterp :=
  fun _ _ hxy ↦ sSup_le fun _ hy ↦ le_downInterp_of_le (hy.trans hxy)

/-- Up-interpretation is monotone in the ambient element. -/
theorem upInterp_mono (S : DcSublattice L) : Monotone S.upInterp :=
  fun _ _ hxy ↦ le_sInf fun _ hy ↦ upInterp_le_of_le (hxy.trans hy)

/-- The down-interpretation always lies below the up-interpretation in `S`. -/
theorem downInterp_le_upInterp (S : DcSublattice L) (x : L) :
    S.downInterp x ≤ S.upInterp x :=
  sSup_le fun _ hy ↦ le_sInf fun _ hz ↦ Subtype.coe_le_coe.mp (hy.trans hz)

/-- Down-interpretation of an ambient bottom `⊥` equals `⊥ : S`. -/
@[simp]
theorem downInterp_bot [OrderBot L] (S : DcSublattice L) : S.downInterp (⊥ : L) = ⊥ :=
  le_antisymm (sSup_le fun _ hy ↦ Subtype.coe_le_coe.mp (hy.trans bot_le)) bot_le

/-- Down-interpretation of an ambient top `⊤` equals `⊤ : S`. -/
@[simp]
theorem downInterp_top [OrderTop L] (S : DcSublattice L) : S.downInterp (⊤ : L) = ⊤ :=
  le_antisymm le_top (le_downInterp_of_le le_top)

/-- Up-interpretation of an ambient bottom `⊥` equals `⊥ : S`. -/
@[simp]
theorem upInterp_bot [OrderBot L] (S : DcSublattice L) : S.upInterp (⊥ : L) = ⊥ :=
  le_antisymm (upInterp_le_of_le bot_le) bot_le

/-- Up-interpretation of an ambient top `⊤` equals `⊤ : S`. -/
@[simp]
theorem upInterp_top [OrderTop L] (S : DcSublattice L) : S.upInterp (⊤ : L) = ⊤ :=
  le_antisymm le_top
    (le_sInf fun _ hy ↦ Subtype.coe_le_coe.mp (le_top.trans (top_le_iff.mp hy).ge))

end PartialOrder

section Involution

variable {L : Type*} [PartialOrder L]

/-- When an antitone involution `ι : L → L` leaves `S : DcSublattice L` invariant, the
up-interpretation `S.upInterp x` equals the `ι`-image of `S.downInterp (ι x)`. -/
theorem upInterp_eq_inv_downInterp_inv (S : DcSublattice L) (ι : L → L)
    (hι_inv : Function.Involutive ι) (hι_anti : ∀ ⦃a b : L⦄, a ≤ b → ι b ≤ ι a)
    (hS : ∀ a ∈ S, ι a ∈ S) (x : L) :
    S.upInterp x = ⟨ι (S.downInterp (ι x) : L), hS _ (S.downInterp (ι x)).2⟩ := by
  let invS : S → S := fun y ↦ ⟨ι y.1, hS y.1 y.2⟩
  have hinv_le : ∀ {a b : S}, a ≤ b → invS b ≤ invS a :=
    fun hab ↦ Subtype.coe_le_coe.mp (hι_anti (Subtype.coe_le_coe.mp hab))
  have hinv_inv : ∀ a : S, invS (invS a) = a := fun a ↦ Subtype.ext (hι_inv a.1)
  refine le_antisymm ?_ ?_
  · have hle : S.downInterp (ι x) ≤ invS (S.upInterp x) := by
      refine sSup_le fun y hy ↦ ?_
      have hx_le : x ≤ (invS y : L) := (hι_inv x).symm ▸ hι_anti hy
      have hup_le : S.upInterp x ≤ invS y := upInterp_le_of_le hx_le
      simpa [hinv_inv y] using hinv_le hup_le
    simpa [invS, hinv_inv] using hinv_le hle
  · refine le_sInf fun y hy ↦ ?_
    have hy' : (invS y : L) ≤ ι x := hι_anti hy
    have hdown_le : invS y ≤ S.downInterp (ι x) := le_downInterp_of_le hy'
    simpa [invS, hinv_inv y] using hinv_le hdown_le

/-- Dual form of `DcSublattice.upInterp_eq_inv_downInterp_inv`: `S.downInterp x` equals the
`ι`-image of `S.upInterp (ι x)`. -/
theorem downInterp_eq_inv_upInterp_inv (S : DcSublattice L) (ι : L → L)
    (hι_inv : Function.Involutive ι) (hι_anti : ∀ ⦃a b : L⦄, a ≤ b → ι b ≤ ι a)
    (hS : ∀ a ∈ S, ι a ∈ S) (x : L) :
    S.downInterp x = ⟨ι (S.upInterp (ι x) : L), hS _ (S.upInterp (ι x)).2⟩ := by
  have h := upInterp_eq_inv_downInterp_inv S ι hι_inv hι_anti hS (ι x)
  have hval : ι (S.upInterp (ι x) : L) = (S.downInterp x : L) := by
    have h1 := congrArg (fun z : S ↦ ι z.1) h
    dsimp only at h1
    rw [hι_inv, hι_inv] at h1
    exact h1
  exact Subtype.ext hval.symm

end Involution

section Semilattice

variable {L : Type*}

/-- Intrinsic meet in a dc-sublattice `S` of a meet-semilattice `L` is bounded above by the
ambient meet in `L`. -/
theorem coe_inf_le_inf [SemilatticeInf L] {S : DcSublattice L} (x y : S) :
    ((x ⊓ y : S) : L) ≤ (x : L) ⊓ (y : L) :=
  le_inf (Subtype.coe_le_coe.mpr inf_le_left) (Subtype.coe_le_coe.mpr inf_le_right)

/-- Intrinsic join in a dc-sublattice `S` of a join-semilattice `L` bounds the ambient join in
`L` from above. -/
theorem sup_le_coe_sup [SemilatticeSup L] {S : DcSublattice L} (x y : S) :
    (x : L) ⊔ (y : L) ≤ ((x ⊔ y : S) : L) :=
  sup_le (Subtype.coe_le_coe.mpr le_sup_left) (Subtype.coe_le_coe.mpr le_sup_right)

end Semilattice

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- Bundle a `CompleteSublattice L` as a `DcSublattice L`. -/
@[expose] def ofCompleteSublattice (C : CompleteSublattice L) : DcSublattice L :=
  ofSet (C : Set L) C.isDcSublattice

/-- Coercion of `DcSublattice.ofCompleteSublattice C` to `Set L` equals `(C : Set L)`. -/
@[simp]
lemma coe_ofCompleteSublattice (C : CompleteSublattice L) :
    (ofCompleteSublattice C : Set L) = C := rfl

/-- Membership in `DcSublattice.ofCompleteSublattice C` coincides with membership in `C`. -/
@[simp, grind =]
lemma mem_ofCompleteSublattice (C : CompleteSublattice L) {x : L} :
    x ∈ ofCompleteSublattice C ↔ x ∈ C := Iff.rfl

/-- Top `DcSublattice L` given by `Set.univ`. -/
instance instTop : Top (DcSublattice L) where
  top := ofSet Set.univ Order.isDcSublattice_univ

/-- Coercion of `(⊤ : DcSublattice L)` to `Set L` is `Set.univ`. -/
@[simp, norm_cast]
lemma coe_top : ((⊤ : DcSublattice L) : Set L) = Set.univ := rfl

/-- Every element of `L` belongs to `(⊤ : DcSublattice L)`. -/
@[simp]
lemma mem_top (a : L) : a ∈ (⊤ : DcSublattice L) := trivial

/-- Intrinsic supremum of `X : Set S` equals the down-interpretation of its ambient supremum. -/
theorem sSup_eq_downInterp_sSup {S : DcSublattice L} (X : Set S) :
    sSup X = S.downInterp (sSup ((↑) '' X)) := by
  refine le_antisymm ?_ ?_
  · exact sSup_le fun _ hx ↦ le_downInterp_of_le (le_sSup (Set.mem_image_of_mem _ hx))
  · have hs : sSup ((↑) '' X) ≤ ((sSup X : S) : L) := sSup_le <| by
      rintro _ ⟨x, hx, rfl⟩
      exact Subtype.coe_le_coe.mpr (le_sSup hx)
    simpa [downInterp_coe] using S.downInterp_mono hs

/-- Intrinsic infimum of `X : Set S` equals the down-interpretation of its ambient infimum. -/
theorem sInf_eq_downInterp_sInf {S : DcSublattice L} (X : Set S) :
    sInf X = S.downInterp (sInf ((↑) '' X)) := by
  refine le_antisymm ?_ ?_
  · refine le_downInterp_of_le (le_sInf ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact Subtype.coe_le_coe.mpr (sInf_le hx)
  · refine le_sInf fun x hx ↦ ?_
    have hle : sInf ((↑) '' X) ≤ (x : L) := sInf_le (Set.mem_image_of_mem _ hx)
    simpa [downInterp_coe] using S.downInterp_mono hle

/-- Intrinsic supremum of `X : Set S` equals the up-interpretation of its ambient supremum. -/
theorem sSup_eq_upInterp_sSup {S : DcSublattice L} (X : Set S) :
    sSup X = S.upInterp (sSup ((↑) '' X)) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le fun x hx ↦ ?_
    have hle : (x : L) ≤ sSup ((↑) '' X) := le_sSup (Set.mem_image_of_mem _ hx)
    simpa [upInterp_coe] using S.upInterp_mono hle
  · refine upInterp_le_of_le (sSup_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact Subtype.coe_le_coe.mpr (le_sSup hx)

/-- Intrinsic infimum of `X : Set S` equals the up-interpretation of its ambient infimum. -/
theorem sInf_eq_upInterp_sInf {S : DcSublattice L} (X : Set S) :
    sInf X = S.upInterp (sInf ((↑) '' X)) := by
  refine le_antisymm ?_ ?_
  · have hs : ((sInf X : S) : L) ≤ sInf ((↑) '' X) := le_sInf <| by
      rintro _ ⟨x, hx, rfl⟩
      exact Subtype.coe_le_coe.mpr (sInf_le hx)
    simpa [upInterp_coe] using S.upInterp_mono hs
  · exact le_sInf fun _ hx ↦ upInterp_le_of_le (sInf_le (Set.mem_image_of_mem _ hx))

/-- Down-interpretation subcommutes with ambient suprema: `sSup (S.downInterp '' X) ≤
S.downInterp (sSup X)`. -/
theorem sSup_downInterp_image_le (S : DcSublattice L) (X : Set L) :
    sSup (S.downInterp '' X) ≤ S.downInterp (sSup X) := by
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact S.downInterp_mono (le_sSup hx)

/-- Down-interpretation supercommutes with ambient infima: `S.downInterp (sInf X) ≤
sInf (S.downInterp '' X)`. -/
theorem downInterp_sInf_le (S : DcSublattice L) (X : Set L) :
    S.downInterp (sInf X) ≤ sInf (S.downInterp '' X) := by
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact S.downInterp_mono (sInf_le hx)

/-- Up-interpretation subcommutes with ambient suprema: `sSup (S.upInterp '' X) ≤
S.upInterp (sSup X)`. -/
theorem sSup_upInterp_image_le (S : DcSublattice L) (X : Set L) :
    sSup (S.upInterp '' X) ≤ S.upInterp (sSup X) := by
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact S.upInterp_mono (le_sSup hx)

/-- Up-interpretation subcommutes with ambient infima: `S.upInterp (sInf X) ≤
sInf (S.upInterp '' X)`. -/
theorem upInterp_sInf_le (S : DcSublattice L) (X : Set L) :
    S.upInterp (sInf X) ≤ sInf (S.upInterp '' X) := by
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact S.upInterp_mono (sInf_le hx)

/-- If a dc-sublattice `S` satisfies finite-meet-over-arbitrary-join distributivity
(`a ⊓ sSup U = sSup ((a ⊓ ·) '' U)`), then `S.downInterp` preserves binary meets. -/
theorem downInterp_inf (S : DcSublattice L)
    (hdist : ∀ (a : S) (U : Set S), a ⊓ sSup U = sSup ((a ⊓ ·) '' U)) (x y : L) :
    S.downInterp (x ⊓ y) = S.downInterp x ⊓ S.downInterp y := by
  refine le_antisymm
    (le_inf (S.downInterp_mono inf_le_left) (S.downInterp_mono inf_le_right)) ?_
  have h1 : S.downInterp x ⊓ S.downInterp y =
      sSup ((fun a : S ↦ a ⊓ S.downInterp y) '' {a : S | (a : L) ≤ x}) := by
    rw [downInterp_def S x, inf_comm, hdist]
    congr 1
    ext z
    simp [inf_comm]
  rw [h1]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  have h2 : a ⊓ S.downInterp y = sSup ((a ⊓ ·) '' {b : S | (b : L) ≤ y}) := by
    rw [downInterp_def S y, hdist]
  dsimp only
  rw [h2]
  refine sSup_le ?_
  rintro _ ⟨b, hb, rfl⟩
  refine le_downInterp_of_le ?_
  exact (coe_inf_le_inf a b).trans (inf_le_inf ha hb)

/-- Under finite-meet-over-arbitrary-join distributivity in `S`, `S.downInterp` commutes with
finite meets `Finset.inf`. -/
theorem downInterp_finset_inf {ι : Type*} (S : DcSublattice L)
    (hdist : ∀ (a : S) (U : Set S), a ⊓ sSup U = sSup ((a ⊓ ·) '' U))
    (t : Finset ι) (f : ι → L) :
    S.downInterp (t.inf f) = t.inf fun i ↦ S.downInterp (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert, downInterp_inf S hdist, ih]

/-- Under finite-meet-over-arbitrary-join distributivity in `S`, `S.downInterp` preserves infima
of finite subsets `X : Set L`. -/
theorem downInterp_sInf_of_finite (S : DcSublattice L)
    (hdist : ∀ (a : S) (U : Set S), a ⊓ sSup U = sSup ((a ⊓ ·) '' U))
    {X : Set L} (hX : X.Finite) :
    S.downInterp (sInf X) = sInf (S.downInterp '' X) := by
  induction X, hX using Set.Finite.induction_on with
  | empty => simp
  | @insert a X _ _ ih =>
    rw [sInf_insert, Set.image_insert_eq, sInf_insert, downInterp_inf S hdist, ih]

/-- Dually, if `S` satisfies finite-join-over-arbitrary-meet codistributivity
(`a ⊔ sInf U = sInf ((a ⊔ ·) '' U)`), then `S.upInterp` preserves binary joins. -/
theorem upInterp_sup (S : DcSublattice L)
    (hcdist : ∀ (a : S) (U : Set S), a ⊔ sInf U = sInf ((a ⊔ ·) '' U)) (x y : L) :
    S.upInterp (x ⊔ y) = S.upInterp x ⊔ S.upInterp y := by
  refine le_antisymm ?_
    (sup_le (S.upInterp_mono le_sup_left) (S.upInterp_mono le_sup_right))
  have h1 : S.upInterp x ⊔ S.upInterp y =
      sInf ((fun a : S ↦ a ⊔ S.upInterp y) '' {a : S | x ≤ (a : L)}) := by
    rw [upInterp_def S x, sup_comm, hcdist]
    congr 1
    ext z
    simp [sup_comm]
  rw [h1]
  refine le_sInf ?_
  rintro _ ⟨a, ha, rfl⟩
  have h2 : a ⊔ S.upInterp y = sInf ((a ⊔ ·) '' {b : S | y ≤ (b : L)}) := by
    rw [upInterp_def S y, hcdist]
  dsimp only
  rw [h2]
  refine le_sInf ?_
  rintro _ ⟨b, hb, rfl⟩
  refine upInterp_le_of_le ?_
  exact (sup_le_sup ha hb).trans (sup_le_coe_sup a b)

/-- Under finite-join-over-arbitrary-meet codistributivity in `S`, `S.upInterp` commutes with
finite joins `Finset.sup`. -/
theorem upInterp_finset_sup {ι : Type*} (S : DcSublattice L)
    (hcdist : ∀ (a : S) (U : Set S), a ⊔ sInf U = sInf ((a ⊔ ·) '' U))
    (t : Finset ι) (f : ι → L) :
    S.upInterp (t.sup f) = t.sup fun i ↦ S.upInterp (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, upInterp_sup S hcdist, ih]

/-- Under finite-join-over-arbitrary-meet codistributivity in `S`, `S.upInterp` preserves suprema
of finite subsets `X : Set L`. -/
theorem upInterp_sSup_of_finite (S : DcSublattice L)
    (hcdist : ∀ (a : S) (U : Set S), a ⊔ sInf U = sInf ((a ⊔ ·) '' U))
    {X : Set L} (hX : X.Finite) :
    S.upInterp (sSup X) = sSup (S.upInterp '' X) := by
  induction X, hX using Set.Finite.induction_on with
  | empty => simp
  | @insert a X _ _ ih =>
    rw [sSup_insert, Set.image_insert_eq, sSup_insert, upInterp_sup S hcdist, ih]

/-- Every finite distributive dc-sublattice `S` satisfies `a ⊓ sSup U = sSup ((a ⊓ ·) '' U)`. -/
theorem inf_sSup_eq_of_finite_distrib (S : DcSublattice L) [Finite S]
    (hdistrib : ∀ x y z : S, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)) (a : S) (U : Set S) :
    a ⊓ sSup U = sSup ((a ⊓ ·) '' U) := by
  classical
  have hfinU : U.Finite := Set.toFinite U
  rw [← hfinU.coe_toFinset]
  generalize hfinU.toFinset = t
  induction t using Finset.induction with
  | empty => simp
  | insert b s _ ih =>
    rw [Finset.coe_insert, sSup_insert, Set.image_insert_eq, sSup_insert]
    refine le_antisymm
      ((hdistrib a b (sSup (s : Set S))).trans (sup_le le_sup_left (ih.le.trans le_sup_right))) ?_
    refine sup_le (inf_le_inf_left a le_sup_left) ?_
    exact ih.ge.trans (inf_le_inf_left a le_sup_right)

/-- Dually, every finite distributive dc-sublattice `S` satisfies `a ⊔ sInf U =
sInf ((a ⊔ ·) '' U)`. -/
theorem sup_sInf_eq_of_finite_distrib (S : DcSublattice L) [Finite S]
    (hcodist : ∀ x y z : S, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (a : S) (U : Set S) :
    a ⊔ sInf U = sInf ((a ⊔ ·) '' U) := by
  classical
  have hfinU : U.Finite := Set.toFinite U
  rw [← hfinU.coe_toFinset]
  generalize hfinU.toFinset = t
  induction t using Finset.induction with
  | empty => simp
  | insert b s _ ih =>
    rw [Finset.coe_insert, sInf_insert, Set.image_insert_eq, sInf_insert]
    refine le_antisymm ?_
      ((le_inf inf_le_left (inf_le_right.trans ih.ge)).trans (hcodist a b (sInf (s : Set S))))
    refine le_inf (sup_le_sup_left inf_le_left a) ?_
    exact (sup_le_sup_left inf_le_right a).trans ih.le

end CompleteLattice

end DcSublattice

/-! ### Separating witnesses in `Set (Fin 3)` -/

section Witnesses

namespace Order

/-- Four-element diamond subset `{∅, {0}, {1}, univ}` inside `Set (Fin 3)`, isomorphic to `2 × 2`
while omitting ambient `{0, 1}`. -/
@[expose] def diamondFourFinThreeSet : Set (Set (Fin 3)) :=
  {∅, ({0} : Set (Fin 3)), {1}, Set.univ}

/-- Five-element modular non-distributive diamond subset `{∅, {0}, {1}, {2}, univ}` inside
`Set (Fin 3)`. -/
@[expose] def mThreeFinThreeSet : Set (Set (Fin 3)) :=
  {∅, ({0} : Set (Fin 3)), {1}, {2}, Set.univ}

private lemma diamondFourFinThreeSet_class {s : Set (Fin 3)} (hs : s ∈ diamondFourFinThreeSet) :
    s = ∅ ∨ s = Set.univ ∨ ∃ a : Fin 3, s = {a} := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inl rfl)

private lemma mThreeFinThreeSet_class {s : Set (Fin 3)} (hs : s ∈ mThreeFinThreeSet) :
    s = ∅ ∨ s = Set.univ ∨ ∃ a : Fin 3, s = {a} := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)
  · exact Or.inr (Or.inl rfl)

private lemma isLUB_of_le {α : Type*} [PartialOrder α] {x y : α} (hxy : x ≤ y) :
    IsLUB ({x, y} : Set α) y :=
  ⟨fun w hw ↦ by
    rcases hw with rfl | hw
    · exact hxy
    · exact (Set.mem_singleton_iff.mp hw).le,
   fun z hz ↦ hz (Set.mem_insert_of_mem _ rfl)⟩

private lemma isLUB_of_ge {α : Type*} [PartialOrder α] {x y : α} (hyx : y ≤ x) :
    IsLUB ({x, y} : Set α) x :=
  ⟨fun w hw ↦ by
    rcases hw with rfl | hw
    · exact le_rfl
    · exact (Set.mem_singleton_iff.mp hw).symm.ge.trans hyx,
   fun z hz ↦ hz (Set.mem_insert _ _)⟩

private lemma univ_subset_of_mem_empty_univ_singleton {S : Set (Set (Fin 3))}
    (hclass : ∀ ⦃s : Set (Fin 3)⦄, s ∈ S → s = ∅ ∨ s = Set.univ ∨ ∃ a : Fin 3, s = {a})
    {zs : Set (Fin 3)} (hzs : zs ∈ S) {a b : Fin 3} (hab : a ≠ b)
    (haz : ({a} : Set (Fin 3)) ⊆ zs) (hbz : ({b} : Set (Fin 3)) ⊆ zs) : Set.univ ⊆ zs := by
  rcases hclass hzs with rfl | rfl | ⟨c, rfl⟩
  · exact False.elim (haz rfl)
  · exact Subset.rfl
  · exact False.elim (hab ((haz rfl).trans (hbz rfl).symm))

private lemma isDcSublattice_of_mem_empty_univ_singleton {S : Set (Set (Fin 3))}
    (hfin : S.Finite) (hempty : (∅ : Set (Fin 3)) ∈ S) (huniv : (Set.univ : Set (Fin 3)) ∈ S)
    (hclass : ∀ ⦃s : Set (Fin 3)⦄, s ∈ S → s = ∅ ∨ s = Set.univ ∨ ∃ a : Fin 3, s = {a}) :
    IsDcSublattice S := by
  refine isDcSublattice_of_finite hfin
    ⟨⟨∅, hempty⟩, fun _ ↦ Subtype.coe_le_coe.mp (Set.empty_subset _)⟩ fun x y ↦ ?_
  by_cases hxy : x ≤ y
  · exact ⟨y, isLUB_of_le hxy⟩
  · by_cases hyx : y ≤ x
    · exact ⟨x, isLUB_of_ge hyx⟩
    · refine ⟨⟨Set.univ, huniv⟩, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
      · rcases hw with rfl | hw
        · exact Subtype.coe_le_coe.mp (Set.subset_univ _)
        · rw [Set.mem_singleton_iff.mp hw]
          exact Subtype.coe_le_coe.mp (Set.subset_univ _)
      · have hzx : (x : Set (Fin 3)) ⊆ z := hz (Set.mem_insert _ _)
        have hzy : (y : Set (Fin 3)) ⊆ z := hz (Set.mem_insert_of_mem _ rfl)
        rcases x with ⟨xs, hxs⟩
        rcases y with ⟨ys, hys⟩
        rcases hclass hxs with rfl | rfl | ⟨a, rfl⟩
        · exact absurd (Subtype.coe_le_coe.mp (Set.empty_subset _)) hxy
        · exact absurd (Subtype.coe_le_coe.mp (Set.subset_univ _)) hyx
        · rcases hclass hys with rfl | rfl | ⟨b, rfl⟩
          · exact absurd (Subtype.coe_le_coe.mp (Set.empty_subset _)) hyx
          · exact absurd (Subtype.coe_le_coe.mp (Set.subset_univ _)) hxy
          · have hab : a ≠ b := fun h ↦ hxy (Subtype.coe_le_coe.mp (h ▸ Subset.rfl))
            exact Subtype.coe_le_coe.mp
              (univ_subset_of_mem_empty_univ_singleton hclass z.2 hab hzx hzy)

/-- `Order.diamondFourFinThreeSet` is a down-complete sublattice of `Set (Fin 3)`. -/
theorem isDcSublattice_diamondFourFinThreeSet : IsDcSublattice diamondFourFinThreeSet :=
  isDcSublattice_of_mem_empty_univ_singleton
    ((((Set.finite_singleton _).insert _).insert _).insert _)
    (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
    fun _ hs ↦ diamondFourFinThreeSet_class hs

/-- `{{0}, {1}, univ}` inside `Set (Fin 3)` fails `Order.IsDcSublattice` because `{0}` and `{1}`
have no common lower bound in it. -/
theorem not_isDcSublattice_finThreeWithoutBot :
    ¬ IsDcSublattice ({({0} : Set (Fin 3)), {1}, Set.univ} : Set (Set (Fin 3))) := by
  rintro ⟨_, hglb⟩
  let S : Set (Set (Fin 3)) := {({0} : Set (Fin 3)), {1}, Set.univ}
  let a : S := ⟨{0}, Or.inl rfl⟩
  let b : S := ⟨{1}, Or.inr (Or.inl rfl)⟩
  obtain ⟨l, hl⟩ := hglb {a, b}
  have hla : (l : Set (Fin 3)) ⊆ {0} := hl.1 (Set.mem_insert a _)
  have hlb : (l : Set (Fin 3)) ⊆ {1} := hl.1 (Set.mem_insert_of_mem _ rfl)
  rcases l with ⟨ls, hls⟩
  rcases hls with rfl | rfl | rfl
  · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hlb rfl
    exact absurd h0 (by decide)
  · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hla rfl
    exact absurd h1 (by decide)
  · have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := hla (Set.mem_univ 2)
    exact absurd h2 (by decide)

/-- `Order.mThreeFinThreeSet` is a down-complete sublattice of `Set (Fin 3)`. -/
theorem isDcSublattice_mThreeFinThreeSet : IsDcSublattice mThreeFinThreeSet :=
  isDcSublattice_of_mem_empty_univ_singleton
    (((((Set.finite_singleton _).insert _).insert _).insert _).insert _)
    (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    fun _ hs ↦ mThreeFinThreeSet_class hs

end Order

namespace DcSublattice

/-- Non-sublattice separation witness: the ambient join `{0} ∪ {1}` does not lie in
`Order.diamondFourFinThreeSet`, even though the latter is a dc-sublattice of `Set (Fin 3)`. -/
theorem diamondFourFinThree_not_supClosed :
    (({0} : Set (Fin 3)) ⊔ {1}) ∉
      ofSet Order.diamondFourFinThreeSet Order.isDcSublattice_diamondFourFinThreeSet := by
  rintro (h | h | h | h)
  · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ Or.inl rfl
    exact this
  · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inr rfl
    exact absurd this (by decide)
  · have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ Or.inl rfl
    exact absurd this (by decide)
  · have : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) ⊔ {1} := h.symm ▸ Set.mem_univ 2
    rcases this with h0 | h1
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)

/-- Non-deflationary witness: down-interpretation in `Order.diamondFourFinThreeSet` sends `{0, 1}`
to `Set.univ`, which does not lie below `{0, 1}` in `Set (Fin 3)`. -/
theorem not_downInterp_coe_le_diamondFourFinThree :
    ¬ (((ofSet Order.diamondFourFinThreeSet Order.isDcSublattice_diamondFourFinThreeSet).downInterp
      ({0, 1} : Set (Fin 3)) : Set (Fin 3)) ≤ {0, 1}) := by
  let S := ofSet Order.diamondFourFinThreeSet Order.isDcSublattice_diamondFourFinThreeSet
  have ha : (⟨{0}, Or.inr (Or.inl rfl)⟩ : S) ≤ S.downInterp {0, 1} :=
    le_downInterp_of_le fun _ hx ↦ Or.inl hx
  have hb : (⟨{1}, Or.inr (Or.inr (Or.inl rfl))⟩ : S) ≤ S.downInterp {0, 1} :=
    le_downInterp_of_le fun _ hx ↦ Or.inr (Set.mem_singleton_iff.mp hx)
  intro hle
  rcases (S.downInterp ({0, 1} : Set (Fin 3))).2 with h | h | h | h
  · have h0 : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ ha rfl
    exact h0
  · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ hb rfl
    exact absurd h1 (by decide)
  · have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ ha rfl
    exact absurd h0 (by decide)
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hle (h.symm ▸ Set.mem_univ 2)
    rcases h2 with h20 | h21
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)

/-- Sharpness witness: on the non-distributive five-element modular lattice
`Order.mThreeFinThreeSet` inside `Set (Fin 3)`, `S.downInterp` fails to preserve binary meets at
`{0, 1}` and `{0, 2}`. -/
theorem downInterp_inf_ne_of_mThreeFinThree :
    let S := ofSet Order.mThreeFinThreeSet Order.isDcSublattice_mThreeFinThreeSet
    S.downInterp (({0, 1} : Set (Fin 3)) ⊓ {0, 2}) ≠
      S.downInterp {0, 1} ⊓ S.downInterp {0, 2} := by
  intro S hEq
  have h01 : ({0, 1} : Set (Fin 3)) ⊓ {0, 2} = {0} := by
    ext x
    refine ⟨?_, fun hx ↦ hx ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
    rintro ⟨rfl | rfl, h | h⟩
    · rfl
    all_goals exact absurd h (by decide)
  have h0_mem : ({0} : Set (Fin 3)) ∈ S := Or.inr (Or.inl rfl)
  have hlhs : (S.downInterp (({0, 1} : Set (Fin 3)) ⊓ {0, 2}) : Set (Fin 3)) = {0} := by
    rw [h01, coe_downInterp_eq_self h0_mem]
  have ha01 : (⟨{0}, Or.inr (Or.inl rfl)⟩ : S) ≤ S.downInterp {0, 1} :=
    le_downInterp_of_le fun _ hx ↦ Or.inl hx
  have hb01 : (⟨{1}, Or.inr (Or.inr (Or.inl rfl))⟩ : S) ≤ S.downInterp {0, 1} :=
    le_downInterp_of_le fun _ hx ↦ Or.inr (Set.mem_singleton_iff.mp hx)
  have ha02 : (⟨{0}, Or.inr (Or.inl rfl)⟩ : S) ≤ S.downInterp {0, 2} :=
    le_downInterp_of_le fun _ hx ↦ Or.inl hx
  have hb02 : (⟨{2}, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ : S) ≤ S.downInterp {0, 2} :=
    le_downInterp_of_le fun _ hx ↦ Or.inr (Set.mem_singleton_iff.mp hx)
  have htop01 : S.downInterp ({0, 1} : Set (Fin 3)) = ⊤ :=
    eq_top_iff.mpr (Subtype.coe_le_coe.mp fun x _ ↦
      Order.univ_subset_of_mem_empty_univ_singleton (fun _ hs ↦ Order.mThreeFinThreeSet_class hs)
        (S.downInterp {0, 1}).2 (by decide) ha01 hb01 trivial)
  have htop02 : S.downInterp ({0, 2} : Set (Fin 3)) = ⊤ :=
    eq_top_iff.mpr (Subtype.coe_le_coe.mp fun x _ ↦
      Order.univ_subset_of_mem_empty_univ_singleton (fun _ hs ↦ Order.mThreeFinThreeSet_class hs)
        (S.downInterp {0, 2}).2 (by decide) ha02 hb02 trivial)
  rw [htop01, htop02, inf_idem] at hEq
  have h2_mem : (2 : Fin 3) ∈ ((⊤ : S) : Set (Fin 3)) := by
    have hle : (⟨{2}, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ : S) ≤ (⊤ : S) := le_top
    exact hle rfl
  have h2_in_zero : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := by
    rw [← hlhs, hEq]
    exact h2_mem
  exact absurd h2_in_zero (by decide)

end DcSublattice

end Witnesses
