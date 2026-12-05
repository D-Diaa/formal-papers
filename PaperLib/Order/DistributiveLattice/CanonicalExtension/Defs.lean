module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Order.PrimeSeparator

/-!
# Canonical Extensions: Definitions, Open/Closed Elements, and Concrete Construction

This module defines open and closed elements relative to a bounded lattice homomorphism
`e : BoundedLatticeHom A C`, the density and compactness axioms
`PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension`, basic duality and
interpolation lemmas, and the concrete realization
`PaperLib.Order.DistributiveLattice.CanonicalExtension.CanonicalExt A` as lower sets of prime
filters ordered by reverse inclusion.

## Main declarations

- `PaperLib.Order.DistributiveLattice.BoundedLatticeHom.prodMap`: product of two bounded lattice
  homomorphisms.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.OpenElems`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.ClosedElems`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.IsDense`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.IsCompact`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension`: axioms and basic
  open/closed closure properties.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.exists_embed_between`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.inf_mem_openElems`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.IsCanonicalExtension.sup_mem_closedElems`:
  interpolation and finite lattice closure of open/closed elements.
- `PaperLib.Order.DistributiveLattice.CanonicalExtension.CanonicalExt`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.canonicalExtEmbed`,
  `PaperLib.Order.DistributiveLattice.CanonicalExtension.isCanonicalExtension_canonicalExtEmbed`:
  concrete existence of canonical extensions for every bounded distributive lattice `A`.
-/

public section

open Function OrderDual Set

namespace PaperLib.Order.DistributiveLattice

/-! ### Product of bounded lattice homomorphisms -/

namespace BoundedLatticeHom

variable {A B C D : Type*} [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
  [Lattice C] [BoundedOrder C] [Lattice D] [BoundedOrder D]

/-- Product of two bounded lattice homomorphisms `f : A → C` and `g : B → D`. -/
@[expose]
def prodMap (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B D) :
    BoundedLatticeHom (A × B) (C × D) where
  toFun p := (f p.1, g p.2)
  map_sup' p q := Prod.ext (map_sup f p.1 q.1) (map_sup g p.2 q.2)
  map_inf' p q := Prod.ext (map_inf f p.1 q.1) (map_inf g p.2 q.2)
  map_top' := Prod.ext (map_top f) (map_top g)
  map_bot' := Prod.ext (map_bot f) (map_bot g)

lemma prodMap_def (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B D) :
    ⇑(prodMap f g) = Prod.map f g := rfl

@[simp, grind =]
lemma prodMap_apply (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B D) (p : A × B) :
    prodMap f g p = (f p.1, g p.2) := rfl

end BoundedLatticeHom

/-! ### Open elements, closed elements, and canonical extensions -/

namespace CanonicalExtension

section CanonicalExtDefs

variable {A C : Type*}

section Lattice

variable [Lattice A] [BoundedOrder A] [CompleteLattice C] (e : BoundedLatticeHom A C)

/-- The set of open elements of `C` relative to `e`. -/
@[expose]
def OpenElems : Set C := {u : C | ∃ S : Set A, u = sSup (e '' S)}

/-- The set of closed elements of `C` relative to `e`. -/
@[expose]
def ClosedElems : Set C := {u : C | ∃ S : Set A, u = sInf (e '' S)}

lemma openElems_def : OpenElems e = {u : C | ∃ S : Set A, u = sSup (e '' S)} := rfl

lemma closedElems_def : ClosedElems e = {u : C | ∃ S : Set A, u = sInf (e '' S)} := rfl

@[grind =]
lemma mem_openElems_iff {u : C} : u ∈ OpenElems e ↔ ∃ S : Set A, u = sSup (e '' S) := Iff.rfl

@[grind =]
lemma mem_closedElems_iff {u : C} : u ∈ ClosedElems e ↔ ∃ S : Set A, u = sInf (e '' S) := Iff.rfl

namespace IsCanonicalExtension

/-- Density of `e : A → C`: every element of `C` is a join of closed elements and a meet of open
elements. -/
@[expose]
def IsDense : Prop :=
  (∀ u : C, ∃ S ⊆ ClosedElems e, u = sSup S) ∧ (∀ u : C, ∃ S ⊆ OpenElems e, u = sInf S)

lemma isDense_def :
    IsDense e = ((∀ u : C, ∃ S ⊆ ClosedElems e, u = sSup S) ∧
      (∀ u : C, ∃ S ⊆ OpenElems e, u = sInf S)) := rfl

lemma isDense_iff :
    IsDense e ↔ (∀ u : C, ∃ S ⊆ ClosedElems e, u = sSup S) ∧
      (∀ u : C, ∃ S ⊆ OpenElems e, u = sInf S) := Iff.rfl

/-- Compactness of `e : A → C`: whenever `sInf (e '' S) ≤ sSup (e '' T)`, there exist finite
subsets `S' ⊆ S` and `T' ⊆ T` such that `S'.inf e ≤ T'.sup e`. -/
@[expose]
def IsCompact : Prop :=
  ∀ S T : Set A, sInf (e '' S) ≤ sSup (e '' T) →
    ∃ S' T' : Finset A, ↑S' ⊆ S ∧ ↑T' ⊆ T ∧ S'.inf e ≤ T'.sup e

lemma isCompact_def :
    IsCompact e = (∀ S T : Set A, sInf (e '' S) ≤ sSup (e '' T) →
      ∃ S' T' : Finset A, ↑S' ⊆ S ∧ ↑T' ⊆ T ∧ S'.inf e ≤ T'.sup e) := rfl

lemma isCompact_iff :
    IsCompact e ↔ ∀ S T : Set A, sInf (e '' S) ≤ sSup (e '' T) →
      ∃ S' T' : Finset A, ↑S' ⊆ S ∧ ↑T' ⊆ T ∧ S'.inf e ≤ T'.sup e := Iff.rfl

end IsCanonicalExtension

end Lattice

/-- A bounded lattice homomorphism `e : A → C` from a bounded distributive lattice into a complete
lattice is a canonical extension if `e` is injective, dense, and compact. -/
class IsCanonicalExtension [DistribLattice A] [BoundedOrder A] [CompleteLattice C]
    (e : BoundedLatticeHom A C) : Prop where
  /-- The canonical extension map is injective. -/
  inj : Function.Injective e
  /-- Every element of `C` is a join of closed elements and a meet of open elements. -/
  isDense : IsCanonicalExtension.IsDense e
  /-- Every inequality between a closed element and an open element is witnessed finitely. -/
  isCompact : IsCanonicalExtension.IsCompact e

lemma isCanonicalExtension_iff [DistribLattice A] [BoundedOrder A] [CompleteLattice C]
    (e : BoundedLatticeHom A C) :
    IsCanonicalExtension e ↔
      Function.Injective e ∧ IsCanonicalExtension.IsDense e ∧ IsCanonicalExtension.IsCompact e :=
  ⟨fun h ↦ ⟨h.inj, h.isDense, h.isCompact⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end CanonicalExtDefs

/-! ### Basic properties of open and closed elements, duality, and interpolation -/

section OpenClosedBasics

variable {A C : Type*} [DistribLattice A] [BoundedOrder A] [CompleteLattice C]

lemma embed_mem_openElems (e : BoundedLatticeHom A C) (a : A) : e a ∈ OpenElems e := ⟨{a}, by simp⟩

lemma embed_mem_closedElems (e : BoundedLatticeHom A C) (a : A) :
    e a ∈ ClosedElems e := ⟨{a}, by simp⟩

lemma bot_mem_openElems (e : BoundedLatticeHom A C) : (⊥ : C) ∈ OpenElems e := ⟨∅, by simp⟩

lemma top_mem_openElems (e : BoundedLatticeHom A C) : (⊤ : C) ∈ OpenElems e := ⟨{⊤}, by simp⟩

lemma bot_mem_closedElems (e : BoundedLatticeHom A C) : (⊥ : C) ∈ ClosedElems e := ⟨{⊥}, by simp⟩

lemma top_mem_closedElems (e : BoundedLatticeHom A C) : (⊤ : C) ∈ ClosedElems e := ⟨∅, by simp⟩

/-- `OpenElems e` is closed under arbitrary suprema. -/
theorem sSup_mem_openElems (e : BoundedLatticeHom A C) {S : Set C} (hS : S ⊆ OpenElems e) :
    sSup S ∈ OpenElems e := by
  choose f hf using fun u : S ↦ hS u.2
  refine ⟨⋃ u : S, f u, le_antisymm (sSup_le fun u hu ↦ ?_) (sSup_le ?_)⟩
  · have h : u = sSup (e '' f ⟨u, hu⟩) := hf ⟨u, hu⟩
    exact h ▸ sSup_le_sSup (Set.image_mono (Set.subset_iUnion f ⟨u, hu⟩))
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hau⟩ := Set.mem_iUnion.mp ha
    exact (le_sSup (Set.mem_image_of_mem e hau)).trans_eq (hf u).symm |>.trans (le_sSup u.2)

/-- `ClosedElems e` is closed under arbitrary infima. -/
theorem sInf_mem_closedElems (e : BoundedLatticeHom A C) {S : Set C} (hS : S ⊆ ClosedElems e) :
    sInf S ∈ ClosedElems e := by
  choose f hf using fun u : S ↦ hS u.2
  refine ⟨⋃ u : S, f u, le_antisymm (le_sInf ?_) (le_sInf fun u hu ↦ ?_)⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hau⟩ := Set.mem_iUnion.mp ha
    exact (sInf_le u.2).trans_eq (hf u) |>.trans (sInf_le (Set.mem_image_of_mem e hau))
  · have h : u = sInf (e '' f ⟨u, hu⟩) := hf ⟨u, hu⟩
    exact h ▸ sInf_le_sInf (Set.image_mono (Set.subset_iUnion f ⟨u, hu⟩))

/-- An open element `u` equals `sSup (e '' {a | e a ≤ u})`. -/
theorem openElems_eq_sSup (e : BoundedLatticeHom A C) {u : C} (hu : u ∈ OpenElems e) :
    u = sSup (e '' {a : A | e a ≤ u}) := by
  obtain ⟨S, rfl⟩ := hu
  exact le_antisymm (sSup_le_sSup (Set.image_mono fun a ha ↦ le_sSup (Set.mem_image_of_mem e ha)))
    (sSup_le fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)

/-- A closed element `k` equals `sInf (e '' {a | k ≤ e a})`. -/
theorem closedElems_eq_sInf (e : BoundedLatticeHom A C) {k : C} (hk : k ∈ ClosedElems e) :
    k = sInf (e '' {a : A | k ≤ e a}) := by
  obtain ⟨S, rfl⟩ := hk
  exact le_antisymm (le_sInf fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)
    (sInf_le_sInf (Set.image_mono fun a ha ↦ sInf_le (Set.mem_image_of_mem e ha)))

private lemma dual_image_eq (e : BoundedLatticeHom A C) (S : Set A) :
    (BoundedLatticeHom.dual e '' (toDual '' S)) = ofDual ⁻¹' (e '' S) := by
  ext x
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨toDual a, ⟨a, ha, rfl⟩, congrArg toDual h⟩⟩

private lemma image_ofDual_eq (e : BoundedLatticeHom A C) (S : Set Aᵒᵈ) :
    e '' (ofDual '' S) = toDual ⁻¹' (BoundedLatticeHom.dual e '' S) := by
  ext x
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨ofDual a, ⟨a, ha, rfl⟩, congrArg ofDual h⟩⟩

@[grind =]
lemma openElems_dual (e : BoundedLatticeHom A C) {u : C} :
    toDual u ∈ OpenElems (BoundedLatticeHom.dual e) ↔ u ∈ ClosedElems e := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨ofDual '' S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨toDual '' S, ?_⟩⟩
  · have h := congrArg ofDual hS; rwa [ofDual_toDual, ofDual_sSup, ← image_ofDual_eq] at h
  · have h := congrArg toDual hS; rwa [toDual_sInf, ← dual_image_eq] at h

@[grind =]
lemma closedElems_dual (e : BoundedLatticeHom A C) {u : C} :
    toDual u ∈ ClosedElems (BoundedLatticeHom.dual e) ↔ u ∈ OpenElems e := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨ofDual '' S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨toDual '' S, ?_⟩⟩
  · have h := congrArg ofDual hS; rwa [ofDual_toDual, ofDual_sInf, ← image_ofDual_eq] at h
  · have h := congrArg toDual hS; rwa [toDual_sSup, ← dual_image_eq] at h

private lemma dual_finset_inf {e : BoundedLatticeHom A C} (S : Finset A) :
    (S.map toDual.toEmbedding).inf (BoundedLatticeHom.dual e) = toDual (S.sup e) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => simp only [Finset.map_cons, Finset.inf_cons, Finset.sup_cons, ih]; rfl

private lemma dual_finset_sup {e : BoundedLatticeHom A C} (S : Finset A) :
    (S.map toDual.toEmbedding).sup (BoundedLatticeHom.dual e) = toDual (S.inf e) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => simp only [Finset.map_cons, Finset.sup_cons, Finset.inf_cons, ih]; rfl

/-- Dualizing a canonical extension yields a canonical extension on the order-dual lattices. -/
instance IsCanonicalExtension.dual (e : BoundedLatticeHom A C) [he : IsCanonicalExtension e] :
    IsCanonicalExtension (BoundedLatticeHom.dual e) where
  inj a b hab := toDual.injective (he.inj (toDual.injective hab))
  isDense := ⟨fun u ↦ by
    obtain ⟨S, hS, hu⟩ := he.isDense.2 (ofDual u)
    refine ⟨ofDual ⁻¹' S, fun x hx ↦ ?_, ?_⟩
    · rw [← toDual_ofDual x]; exact (closedElems_dual e).mpr (hS hx)
    · have h := congrArg toDual hu; rw [toDual_ofDual, toDual_sInf] at h; exact h,
    fun u ↦ by
    obtain ⟨S, hS, hu⟩ := he.isDense.1 (ofDual u)
    refine ⟨ofDual ⁻¹' S, fun x hx ↦ ?_, ?_⟩
    · rw [← toDual_ofDual x]; exact (openElems_dual e).mpr (hS hx)
    · have h := congrArg toDual hu; rw [toDual_ofDual, toDual_sSup] at h; exact h⟩
  isCompact S T hST := by
    have hST' : sInf (e '' (ofDual '' T)) ≤ sSup (e '' (ofDual '' S)) := by
      have h : ofDual (sSup (BoundedLatticeHom.dual e '' T)) ≤
          ofDual (sInf (BoundedLatticeHom.dual e '' S)) := OrderDual.ofDual_le_ofDual.mpr hST
      rwa [ofDual_sSup, ofDual_sInf, ← image_ofDual_eq, ← image_ofDual_eq] at h
    obtain ⟨T', S', hT', hS', hle⟩ := he.isCompact (ofDual '' T) (ofDual '' S) hST'
    refine ⟨S'.map toDual.toEmbedding, T'.map toDual.toEmbedding, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hS' (Finset.mem_coe.mpr hy); simpa [← hzy] using hz
    · intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hT' (Finset.mem_coe.mpr hy); simpa [← hzy] using hz
    · rw [dual_finset_inf, dual_finset_sup]; exact OrderDual.toDual_le_toDual.mpr hle

namespace IsCanonicalExtension

lemma dense_closed (e : BoundedLatticeHom A C) [he : IsCanonicalExtension e] (u : C) :
    ∃ S ⊆ ClosedElems e, u = sSup S := he.isDense.1 u

lemma dense_open (e : BoundedLatticeHom A C) [he : IsCanonicalExtension e] (u : C) :
    ∃ S ⊆ OpenElems e, u = sInf S := he.isDense.2 u

lemma compact {e : BoundedLatticeHom A C} [he : IsCanonicalExtension e] {S T : Set A}
    (h : sInf (e '' S) ≤ sSup (e '' T)) :
    ∃ S' T' : Finset A, ↑S' ⊆ S ∧ ↑T' ⊆ T ∧ S'.inf e ≤ T'.sup e := he.isCompact S T h

@[simp, grind =]
lemma le_iff_le {e : BoundedLatticeHom A C} [he : IsCanonicalExtension e] {a b : A} :
    e a ≤ e b ↔ a ≤ b :=
  ⟨fun h ↦ inf_eq_left.mp (he.inj (by rw [map_inf, inf_eq_left.mpr h])),
    fun h ↦ OrderHomClass.mono e h⟩

lemma dense_closed_eq_sSup (e : BoundedLatticeHom A C) [he : IsCanonicalExtension e] (u : C) :
    u = sSup {k ∈ ClosedElems e | k ≤ u} := by
  obtain ⟨S, hS, rfl⟩ := he.isDense.1 u
  exact le_antisymm (sSup_le_sSup fun k hk ↦ ⟨hS hk, le_sSup hk⟩) (sSup_le fun _ hk ↦ hk.2)

lemma dense_open_eq_sInf (e : BoundedLatticeHom A C) [he : IsCanonicalExtension e] (u : C) :
    u = sInf {o ∈ OpenElems e | u ≤ o} := by
  obtain ⟨S, hS, rfl⟩ := he.isDense.2 u
  exact le_antisymm (le_sInf fun _ hk ↦ hk.2) (sInf_le_sInf fun o ho ↦ ⟨hS ho, sInf_le ho⟩)

variable {e : BoundedLatticeHom A C} [he : IsCanonicalExtension e]

/-- **Interpolation lemma**: any closed element below an open element is separated by `e a`. -/
theorem exists_embed_between {k u : C} (hk : k ∈ ClosedElems e) (hu : u ∈ OpenElems e)
    (hku : k ≤ u) : ∃ a : A, k ≤ e a ∧ e a ≤ u := by
  rw [closedElems_eq_sInf e hk, openElems_eq_sSup e hu] at hku
  obtain ⟨S', T', hS', hT', hle⟩ := he.isCompact _ _ hku
  refine ⟨T'.sup id, ?_, ?_⟩
  · calc k ≤ S'.inf e := by
          rw [closedElems_eq_sInf e hk, Finset.inf_eq_iInf]
          exact le_iInf₂ fun a ha ↦ sInf_le (Set.mem_image_of_mem e (hS' ha))
      _ ≤ T'.sup e := hle
      _ = e (T'.sup id) := by rw [map_finset_sup]; rfl
  · rw [map_finset_sup]
    exact Finset.sup_le fun b hb ↦ hT' hb

/-- `OpenElems e` is closed under binary meets. -/
theorem inf_mem_openElems {u₁ u₂ : C} (hu₁ : u₁ ∈ OpenElems e) (hu₂ : u₂ ∈ OpenElems e) :
    u₁ ⊓ u₂ ∈ OpenElems e := by
  refine ⟨{a : A | e a ≤ u₁ ⊓ u₂}, le_antisymm ?_ (sSup_le fun _ ⟨_, ha, h⟩ ↦ h ▸ ha)⟩
  conv_lhs => rw [dense_closed_eq_sSup e (u₁ ⊓ u₂)]
  refine sSup_le fun k ⟨hk, hku⟩ ↦ ?_
  obtain ⟨a₁, hka₁, ha₁u⟩ := exists_embed_between hk hu₁ (hku.trans inf_le_left)
  obtain ⟨a₂, hka₂, ha₂u⟩ := exists_embed_between hk hu₂ (hku.trans inf_le_right)
  refine (le_inf hka₁ hka₂).trans ?_
  rw [← map_inf]
  exact le_sSup (Set.mem_image_of_mem e
    (show e (a₁ ⊓ a₂) ≤ u₁ ⊓ u₂ by rw [map_inf]; exact inf_le_inf ha₁u ha₂u))

/-- `ClosedElems e` is closed under binary joins. -/
theorem sup_mem_closedElems {k₁ k₂ : C} (hk₁ : k₁ ∈ ClosedElems e) (hk₂ : k₂ ∈ ClosedElems e) :
    k₁ ⊔ k₂ ∈ ClosedElems e := by
  rw [← openElems_dual]
  exact inf_mem_openElems ((openElems_dual e).mpr hk₁) ((openElems_dual e).mpr hk₂)

end IsCanonicalExtension

end OpenClosedBasics

/-! ### Concrete existence: `CanonicalExt A` -/

section ConcreteCanonicalExt

section Defs

variable (A : Type*) [Preorder A]

/-- The canonical extension of a bounded distributive lattice `A`, realized concretely as the
complete lattice of lower sets of prime filters of `A` ordered by reverse inclusion. -/
@[expose]
def CanonicalExt : Type _ := LowerSet ({F : Order.PFilter A // F.IsPrime}ᵒᵈ)

namespace CanonicalExt

instance instCompleteLattice : CompleteLattice (CanonicalExt A) :=
  inferInstanceAs (CompleteLattice (LowerSet ({F : Order.PFilter A // F.IsPrime}ᵒᵈ)))

instance instInhabited : Inhabited (CanonicalExt A) := ⟨⊥⟩

instance instSetLike : SetLike (CanonicalExt A) ({F : Order.PFilter A // F.IsPrime}ᵒᵈ) :=
  inferInstanceAs (SetLike (LowerSet ({F : Order.PFilter A // F.IsPrime}ᵒᵈ)) _)

/-- Order isomorphism between `CanonicalExt A` and
`LowerSet ({F : Order.PFilter A // F.IsPrime}ᵒᵈ)`. -/
@[expose]
def orderIsoLowerSet :
    CanonicalExt A ≃o LowerSet ({F : Order.PFilter A // F.IsPrime}ᵒᵈ) := OrderIso.refl _

@[ext]
theorem ext {u v : CanonicalExt A} (h : ∀ F, F ∈ u ↔ F ∈ v) : u = v := SetLike.ext h

end CanonicalExt

end Defs

variable (A : Type*) [DistribLattice A] [BoundedOrder A]

/-- Prime filter separation: any filter disjoint from an ideal extends to a prime filter disjoint
from that ideal. -/
theorem primeFilter_of_disjoint_filter_ideal {L : Type*} [DistribLattice L]
    {F : Order.PFilter L} {I : Order.Ideal L} (hFI : Disjoint (F : Set L) (I : Set L)) :
    ∃ P : Order.PFilter L, P.IsPrime ∧ F ≤ P ∧ Disjoint (P : Set L) (I : Set L) := by
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let pair := hJprime.toPrimePair
  refine ⟨pair.F, pair.F_isPrime, fun x hx ↦ ?_, pair.disjoint.symm.mono_right hIJ⟩
  rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
  exact Set.disjoint_left.mp hFJ hx

/-- The canonical embedding `a ↦ {F | a ∈ F}` of `A` into `CanonicalExt A`. -/
@[expose]
def canonicalExtEmbed : BoundedLatticeHom A (CanonicalExt A) where
  toFun a :=
    { carrier := {F : {F : Order.PFilter A // F.IsPrime}ᵒᵈ | a ∈ (ofDual F).1}
      lower' := fun _ _ hle hF₂ ↦ (OrderDual.ofDual_le_ofDual.mp hle) hF₂ }
  map_sup' a b := CanonicalExt.ext A fun F ↦ by
    change a ⊔ b ∈ (ofDual F).1 ↔ a ∈ (ofDual F).1 ∨ b ∈ (ofDual F).1
    refine ⟨fun hab ↦ by_contra fun hcon ↦ ?_,
      fun h ↦ h.elim ((ofDual F).1.mem_of_le le_sup_left) ((ofDual F).1.mem_of_le le_sup_right)⟩
    push Not at hcon
    let pair := (ofDual F).2.toPrimePair
    have haI : a ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.1
    have hbI : b ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.2
    have habI : a ⊔ b ∈ pair.I := Order.Ideal.sup_mem haI hbI
    rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at habI; exact habI hab
  map_inf' a b := CanonicalExt.ext A fun _ ↦ Order.PFilter.inf_mem_iff
  map_top' := CanonicalExt.ext A fun _ ↦ iff_true_intro Order.PFilter.top_mem
  map_bot' := CanonicalExt.ext A fun F ↦ iff_false_intro fun hbot ↦ by
    let pair := (ofDual F).2.toPrimePair
    have hI : (⊥ : A) ∈ pair.I := Order.Ideal.bot_mem pair.I
    rw [← SetLike.mem_coe, ← pair.compl_F_eq_I] at hI; exact hI hbot

@[simp, grind =]
lemma mem_canonicalExtEmbed_iff (a : A) (F : {F : Order.PFilter A // F.IsPrime}ᵒᵈ) :
    F ∈ canonicalExtEmbed A a ↔ a ∈ (ofDual F).1 := Iff.rfl

private lemma mem_sSup_canonicalExt_iff {A : Type*} [Preorder A]
    (S : Set (CanonicalExt A)) (F : {F : Order.PFilter A // F.IsPrime}ᵒᵈ) :
    F ∈ sSup S ↔ ∃ u ∈ S, F ∈ u :=
  LowerSet.mem_sSup_iff (S := S)

private lemma mem_sInf_canonicalExt_iff {A : Type*} [Preorder A]
    (S : Set (CanonicalExt A)) (F : {F : Order.PFilter A // F.IsPrime}ᵒᵈ) :
    F ∈ sInf S ↔ ∀ u ∈ S, F ∈ u :=
  LowerSet.mem_sInf_iff (S := S)

/-- `canonicalExtEmbed A : A → CanonicalExt A` is a canonical extension of `A`. -/
instance isCanonicalExtension_canonicalExtEmbed : IsCanonicalExtension (canonicalExtEmbed A) where
  inj a b hab := by
    have hle : ∀ x y : A, canonicalExtEmbed A x ≤ canonicalExtEmbed A y → x ≤ y := by
      intro x y hxy; by_contra hnot
      have hdisj :
          Disjoint (Order.PFilter.principal x : Set A) (Order.Ideal.principal y : Set A) := by
        rw [Set.disjoint_left]
        exact fun z hzF hzI ↦ hnot
          ((Order.PFilter.mem_principal.mp hzF).trans (Order.Ideal.mem_principal.mp hzI))
      obtain ⟨P, hP, hxP, hPI⟩ := primeFilter_of_disjoint_filter_ideal hdisj
      have hy : y ∈ P := (mem_canonicalExtEmbed_iff A y (toDual ⟨P, hP⟩)).mp
        ((hxy : (canonicalExtEmbed A x : LowerSet _) ≤ _)
          (hxP (Order.PFilter.mem_principal.mpr le_rfl)))
      exact Set.disjoint_left.mp hPI hy Order.Ideal.mem_principal_self
    exact le_antisymm (hle a b hab.le) (hle b a hab.ge)
  isDense := ⟨fun u ↦ by
    refine ⟨{k | ∃ F ∈ u, k = sInf (canonicalExtEmbed A '' ((ofDual F).1 : Set A))},
      ?_, CanonicalExt.ext A fun G ↦ ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩⟩
    · rintro k ⟨F, _, hEq⟩; exact ⟨_, hEq⟩
    · refine (mem_sSup_canonicalExt_iff _ G).mpr ⟨_, ⟨G, hG, rfl⟩, ?_⟩
      rw [mem_sInf_canonicalExt_iff]; rintro _ ⟨a, ha, rfl⟩; exact ha
    · obtain ⟨k, ⟨F, hFu, rfl⟩, hGk⟩ := (mem_sSup_canonicalExt_iff _ G).mp hG
      rw [mem_sInf_canonicalExt_iff] at hGk
      exact (u : LowerSet _).lower (fun a ha ↦ hGk _ (Set.mem_image_of_mem _ ha)) hFu,
    fun u ↦ by
    refine ⟨{o | ∃ F ∉ u, o = sSup (canonicalExtEmbed A '' ((ofDual F).1 : Set A)ᶜ)},
      ?_, CanonicalExt.ext A fun G ↦ ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩⟩
    · rintro o ⟨F, _, hEq⟩; exact ⟨_, hEq⟩
    · rw [mem_sInf_canonicalExt_iff]; rintro _ ⟨F, hFu, rfl⟩
      rw [mem_sSup_canonicalExt_iff]; by_contra hnot; push Not at hnot
      exact hFu ((u : LowerSet _).lower (fun a ha ↦ by
        by_contra haF; exact hnot _ (Set.mem_image_of_mem _ haF) ha) hG)
    · by_contra hGu; rw [mem_sInf_canonicalExt_iff] at hG
      have hGG := hG _ ⟨G, hGu, rfl⟩; rw [mem_sSup_canonicalExt_iff] at hGG
      obtain ⟨_, ⟨a, haG, rfl⟩, haG'⟩ := hGG; exact haG haG'⟩
  isCompact S T hST := by
    by_contra hnot; push Not at hnot
    let Filt : Order.PFilter A := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
      (F := {a : A | ∃ S' : Finset A, ↑S' ⊆ S ∧ S'.inf id ≤ a}) ⟨⊤, ∅, by simp, le_top⟩
      (fun a₁ ⟨S₁, hS₁, ha₁⟩ a₂ ⟨S₂, hS₂, ha₂⟩ ↦ by
        classical exact ⟨a₁ ⊓ a₂, ⟨S₁ ∪ S₂, by simp [Finset.coe_union, hS₁, hS₂],
          (le_inf (Finset.inf_mono Finset.subset_union_left)
            (Finset.inf_mono Finset.subset_union_right)).trans (inf_le_inf ha₁ ha₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun {a b} hab ⟨S', hS', ha⟩ ↦ ⟨S', hS', ha.trans hab⟩)
    let Idl : Order.Ideal A :=
      { carrier := {a : A | ∃ T' : Finset A, ↑T' ⊆ T ∧ a ≤ T'.sup id}
        lower' := fun {a b} hab ⟨T', hT', hb⟩ ↦ ⟨T', hT', hab.trans hb⟩
        nonempty' := ⟨⊥, ∅, by simp, bot_le⟩
        directed' := fun a₁ ⟨T₁, hT₁, ha₁⟩ a₂ ⟨T₂, hT₂, ha₂⟩ ↦ by
          classical exact ⟨a₁ ⊔ a₂, ⟨T₁ ∪ T₂, by simp [Finset.coe_union, hT₁, hT₂],
            (sup_le_sup ha₁ ha₂).trans (sup_le (Finset.sup_mono Finset.subset_union_left)
              (Finset.sup_mono Finset.subset_union_right))⟩, le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (Filt : Set A) (Idl : Set A) := by
      rw [Set.disjoint_left]; rintro a ⟨S', hS', hSa⟩ ⟨T', hT', haT⟩
      refine hnot S' T' hS' hT' ?_
      have h1 : S'.inf (canonicalExtEmbed A) = canonicalExtEmbed A (S'.inf id) :=
        (map_finset_inf (canonicalExtEmbed A) S' id).symm
      have h2 : T'.sup (canonicalExtEmbed A) = canonicalExtEmbed A (T'.sup id) :=
        (map_finset_sup (canonicalExtEmbed A) T' id).symm
      rw [h1, h2]
      exact OrderHomClass.mono (canonicalExtEmbed A) (hSa.trans haT)
    obtain ⟨P, hP, hFP, hPI⟩ := primeFilter_of_disjoint_filter_ideal hdisj
    have hPin : toDual ⟨P, hP⟩ ∈ sInf (canonicalExtEmbed A '' S) := by
      rw [mem_sInf_canonicalExt_iff]; rintro _ ⟨s, hs, rfl⟩
      exact hFP ⟨{s}, by simpa using hs, by simp⟩
    have hPinSup : toDual ⟨P, hP⟩ ∈ sSup (canonicalExtEmbed A '' T) :=
      (hST : (sInf _ : LowerSet _) ≤ _) hPin
    rw [mem_sSup_canonicalExt_iff] at hPinSup
    obtain ⟨_, ⟨t, ht, htEq⟩, htP⟩ := hPinSup
    have htP' : t ∈ P := (mem_canonicalExtEmbed_iff A t (toDual ⟨P, hP⟩)).mp (htEq ▸ htP)
    exact Set.disjoint_left.mp hPI htP' ⟨{t}, by simpa using ht, by simp⟩

end ConcreteCanonicalExt

end CanonicalExtension

end PaperLib.Order.DistributiveLattice
