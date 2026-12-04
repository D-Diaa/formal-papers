/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import PaperLib.Order.Frame.ExtremallyDisconnected
public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Frame.Subframe

import PaperLib.Order.Frame.ClosedJoin

/-!
# Sublocale Calculus, Coframe Supplements, and Point-Free Separation

This module develops foundational calculus for sublocales, localic maps, coframe supplements,
and operator-based characterizations of point-free separation axioms (subfitness and fitness)
over arbitrary frames.

Built on `Order.Frame`, `Order.Coframe`, `FrameHom`, `Sublocale`, and `Nucleus` from `Mathlib`,
together with `FrameHom.rightAdjoint` (`PaperLib.Order.Frame.Subframe`),
`Sublocale.openSublocale` and `Sublocale.closedSublocale` (`PaperLib.Order.Frame.Nucleus`),
`Sublocale.mem_sSup_iff`, `Sublocale.mem_iSup_iff`, and `Sublocale.closedSublocale_sInf_image`
(`PaperLib.Order.Frame.ClosedJoin`), `Sublocale.closure`, `Sublocale.fitting`,
`Sublocale.openSublocale_sSup`, `Sublocale.openSublocale_iSup`, and `Sublocale.closedSublocale_iSup`
(`PaperLib.Order.Frame.ExtremallyDisconnected`), `Order.IsFitFrame` and `Order.IsSubfitFrame`
(`PaperLib.Order.Frame.Regular`), and `Order.IsIdempotentPosetComonad`
(`PaperLib.Order.CompleteLattice.InflationaryFixedPoint`). All results are proved under standard
Lean axioms.

## Main definitions

- `PaperLib.Sublocale.openSublocaleRange`, `PaperLib.Sublocale.closedSublocaleRange`,
  `PaperLib.Sublocale.openSublocaleRangeOrderIso`: the families $\mathfrak{o}L$ and $\mathfrak{c}L$
  of open and closed sublocales and the canonical order isomorphism $L \simeq_o \mathfrak{o}L$.
- `PaperLib.Sublocale.interior`, `PaperLib.Sublocale.closureOperator`: standard sublocale interior
  $S^\circ$ and bundled closure operator $S^-$.
- `PaperLib.Order.LocalicMap`, `PaperLib.Order.LocalicMap.star`,
  `PaperLib.Order.LocalicMap.ofFrameHom`, `PaperLib.Order.LocalicMap.equivFrameHom`,
  `PaperLib.Order.LocalicMap.id`, `PaperLib.Order.LocalicMap.comp`,
  `PaperLib.Order.LocalicMap.image`, `PaperLib.Order.LocalicMap.preimage`,
  `PaperLib.Sublocale.inclusionLocalicMap`: bundled localic maps $f : L \to M$ with left adjoint
  frame homomorphism $f^* : M \to L$, sublocale images $f[S]$, localic preimages $f_{-1}[T]$, and
  canonical sublocale embeddings.
- `PaperLib.Sublocale.cInterior`, `PaperLib.Sublocale.oClosure`,
  `PaperLib.Sublocale.oClosureOperator`: the $\mathfrak{c}$-interior $S^\Box$ and
  $\mathfrak{o}$-closure $S^\sim$ (fitting) operators on `Sublocale L`.

## Main results

- `PaperLib.Sublocale.coe_sSup_set`, `PaperLib.Sublocale.coe_iSup_set`,
  `PaperLib.Sublocale.coe_openSublocale_eq_range`, `PaperLib.Sublocale.sSup_openSublocale`,
  `PaperLib.Sublocale.iSup_openSublocale`, `PaperLib.Sublocale.openSublocale_sup`,
  `PaperLib.Sublocale.sInf_closedSublocale`, `PaperLib.Sublocale.iInf_closedSublocale`: carrier and
  lattice identities for joins and open/closed sublocales.
- `PaperLib.Sublocale.isIdempotentPosetComonad_interior`: `PaperLib.Sublocale.interior` is an
  idempotent poset comonad on `Sublocale L`.
- `PaperLib.Order.LocalicMap.gc`, `PaperLib.Order.LocalicMap.eq_rightAdjoint`,
  `PaperLib.Order.LocalicMap.comp_id`, `PaperLib.Order.LocalicMap.id_comp`,
  `PaperLib.Order.LocalicMap.comp_assoc`,
  `PaperLib.Order.LocalicMap.coe_preimage_subset`,
  `PaperLib.Order.LocalicMap.le_preimage_iff_subset`,
  `PaperLib.Order.LocalicMap.image_le_iff_le_preimage`,
  `PaperLib.Order.LocalicMap.gc_image_preimage`,
  `PaperLib.Order.LocalicMap.preimage_openSublocale`,
  `PaperLib.Order.LocalicMap.preimage_closedSublocale`: category laws, adjunction calculus
  for localic maps, and preimages of open and closed sublocales.
- `PaperLib.Order.hnot_eq_sInf_sup_eq_top`, `PaperLib.Order.hnot_le_iff_sup_eq_top`,
  `PaperLib.Order.sup_eq_top_iff_hnot_le`, `PaperLib.Order.hnot_sInf`, `PaperLib.Order.hnot_iInf`,
  `PaperLib.Order.isComplemented_iff_inf_hnot_eq_bot`, `PaperLib.Order.hnot_hnot_of_isComplemented`,
  `PaperLib.Order.le_hnot_iff_of_isComplemented`: coframe supplement $a^\#$ (`￢a`) calculus.
- `PaperLib.Sublocale.hnot_openSublocale`, `PaperLib.Sublocale.hnot_closedSublocale`,
  `PaperLib.Sublocale.interior_eq_hnot_closure_hnot`: mutual complementation of $\mathfrak{o}a$ and
  $\mathfrak{c}a$ and the duality identity $S^\circ = S^{\#-\#}$.
- `PaperLib.Sublocale.isIdempotentPosetComonad_cInterior`,
  `PaperLib.Sublocale.oClosure_eq_fitting`,
  `PaperLib.Order.isSubfitFrame_iff_forall_ne_top_exists_openSublocale_lt_top`,
  `PaperLib.Order.isSubfitFrame_iff_forall_cInterior_openSublocale_eq`,
  `PaperLib.Order.isSubfitFrame_iff_forall_oClosure_eq_top_iff`,
  `PaperLib.Order.subfitFrame_sublocale_tfae`,
  `PaperLib.Order.subfitFrame_cInterior_oClosure_tfae`,
  `PaperLib.Order.isFitFrame_iff_forall_oClosure_closedSublocale_eq`,
  `PaperLib.Order.isFitFrame_iff_forall_oClosure_eq`,
  `PaperLib.Order.fitFrame_sublocale_tfae`, `PaperLib.Order.fitFrame_oClosure_tfae`: sublocale and
  operator characterizations of subfitness and fitness.
- `PaperLib.Sublocale.cInterior_openSublocale_bool`, `PaperLib.Sublocale.oClosure_eq_bool`,
  `PaperLib.Sublocale.cInterior_openSublocale_one_fin_three`,
  `PaperLib.Sublocale.cInterior_openSublocale_one_ne_fin_three`,
  `PaperLib.Sublocale.closedSublocale_one_ne_top_fin_three`,
  `PaperLib.Sublocale.oClosure_closedSublocale_one_fin_three`,
  `PaperLib.Sublocale.oClosure_closedSublocale_one_ne_fin_three`: concrete finite-frame
  evaluations and counterexamples on `Bool` and `Fin 3`.

## References

* [J. Picado and A. Pultr, *Frames and Locales: Topology without points*][picado2012], Frontiers
  in Mathematics, Birkhäuser Basel, 2012, Ch. III & Ch. V, doi:10.1007/978-3-0348-0154-6,
  ISBN 978-3-0348-0153-9.

## Tags

locale, frame, sublocale, localic map, coframe supplement, subfit, fit
-/

public section

namespace PaperLib

/-! ### Sublocale carrier joins, open/closed systems, interior, and closure -/

namespace Sublocale

open _root_.Sublocale

section CarrierJoins
variable {L : Type*} [_root_.Order.Frame L]

/-- Carrier formula for `sSup ℬ` in `Sublocale L` as all infima of subsets of
`⋃ S ∈ ℬ, (S : Set L)`. -/
theorem coe_sSup_set (ℬ : Set (_root_.Sublocale L)) :
    ((sSup ℬ : _root_.Sublocale L) : Set L) =
      {x : L | ∃ M ⊆ ⋃ S ∈ ℬ, (S : Set L), sInf M = x} := by
  ext x
  rw [SetLike.mem_coe, mem_sSup_iff]
  simp only [Set.mem_ofPred_eq, Set.subset_def, Set.mem_iUnion, exists_prop, SetLike.mem_coe,
    eq_comm]

/-- Carrier formula for `⨆ i, S i` in `Sublocale L` as all infima of subsets of
`⋃ i, (S i : Set L)`. -/
theorem coe_iSup_set {ι : Sort*} (S : ι → _root_.Sublocale L) :
    ((⨆ i, S i : _root_.Sublocale L) : Set L) =
      {x : L | ∃ M ⊆ ⋃ i, (S i : Set L), sInf M = x} := by
  ext x
  rw [SetLike.mem_coe, mem_iSup_iff]
  simp only [Set.mem_ofPred_eq, Set.subset_def, Set.mem_iUnion, SetLike.mem_coe, eq_comm]

/-- The carrier of the open sublocale `openSublocale a` equals `{a ⇨ x | x : L}`. -/
theorem coe_openSublocale_eq_range (a : L) :
    (openSublocale a : Set L) = Set.range (fun x : L ↦ a ⇨ x) := by
  ext y
  simp only [SetLike.mem_coe, mem_openSublocale_iff, Set.mem_range]
  exact ⟨fun hy ↦ ⟨y, hy⟩, by rintro ⟨x, rfl⟩; rw [himp_himp, inf_idem]⟩

/-- Arbitrary supremum of open sublocales `openSublocale '' A` equals `openSublocale (sSup A)`. -/
theorem sSup_openSublocale (A : Set L) :
    sSup (openSublocale '' A) = openSublocale (sSup A) :=
  (openSublocale_sSup A).symm

/-- Indexed supremum of open sublocales equals the open sublocale of the indexed supremum. -/
theorem iSup_openSublocale {ι : Sort*} (a : ι → L) :
    (⨆ i, openSublocale (a i)) = openSublocale (⨆ i, a i) :=
  (openSublocale_iSup a).symm

/-- Binary join of open sublocales corresponds to binary join in `L`. -/
theorem openSublocale_sup (a b : L) :
    openSublocale a ⊔ openSublocale b = openSublocale (a ⊔ b) := by
  rw [← sSup_pair, ← Set.image_pair, sSup_openSublocale, sSup_pair]

/-- Arbitrary infimum of closed sublocales `closedSublocale '' A` equals
`closedSublocale (sSup A)`. -/
theorem sInf_closedSublocale (A : Set L) :
    sInf (closedSublocale '' A) = closedSublocale (sSup A) :=
  closedSublocale_sInf_image A

/-- Indexed infimum of closed sublocales equals the closed sublocale of the indexed supremum. -/
theorem iInf_closedSublocale {ι : Sort*} (a : ι → L) :
    (⨅ i, closedSublocale (a i)) = closedSublocale (⨆ i, a i) :=
  (closedSublocale_iSup a).symm

end CarrierJoins

section OpenClosedSystems

/-- The system $\mathfrak{o}L$ of all open sublocales of a frame `L`. -/
@[expose]
def openSublocaleRange (L : Type*) [_root_.Order.Frame L] : Set (_root_.Sublocale L) :=
  Set.range openSublocale

/-- Unfolding equation for `PaperLib.Sublocale.openSublocaleRange`. -/
theorem openSublocaleRange_def (L : Type*) [_root_.Order.Frame L] :
    openSublocaleRange L = Set.range openSublocale := rfl

/-- The system $\mathfrak{c}L$ of all closed sublocales of a frame `L`. -/
def closedSublocaleRange (L : Type*) [_root_.Order.Frame L] : Set (_root_.Sublocale L) :=
  Set.range closedSublocale

/-- Unfolding equation for `PaperLib.Sublocale.closedSublocaleRange`. -/
theorem closedSublocaleRange_def (L : Type*) [_root_.Order.Frame L] :
    closedSublocaleRange L = Set.range closedSublocale := by
  rw [closedSublocaleRange]

/-- Canonical order isomorphism $L \simeq_o \mathfrak{o}L$ sending `a` to
`Sublocale.openSublocale a`. -/
noncomputable def openSublocaleRangeOrderIso (L : Type*) [_root_.Order.Frame L] :
    L ≃o openSublocaleRange L where
  toEquiv := Equiv.ofInjective (openSublocale : L → _root_.Sublocale L) fun _ _ h ↦
    le_antisymm (openSublocale_le_openSublocale_iff.mp h.le)
      (openSublocale_le_openSublocale_iff.mp h.ge)
  map_rel_iff' := openSublocale_le_openSublocale_iff

/-- Unfolding equation for the forward map of `PaperLib.Sublocale.openSublocaleRangeOrderIso`. -/
theorem openSublocaleRangeOrderIso_def (L : Type*) [_root_.Order.Frame L] (a : L) :
    openSublocaleRangeOrderIso L a = ⟨openSublocale a, a, rfl⟩ := by
  rw [openSublocaleRangeOrderIso]
  rfl

end OpenClosedSystems

section InteriorClosure
variable {L : Type*} [_root_.Order.Frame L]

/-- Membership characterization for the system `openSublocaleRange L` of open sublocales. -/
@[grind =]
lemma mem_openSublocaleRange_iff {U : _root_.Sublocale L} :
    U ∈ openSublocaleRange L ↔ ∃ a : L, openSublocale a = U := Iff.rfl

/-- Membership characterization for the system `closedSublocaleRange L` of closed sublocales. -/
@[grind =]
lemma mem_closedSublocaleRange_iff {C : _root_.Sublocale L} :
    C ∈ closedSublocaleRange L ↔ ∃ a : L, closedSublocale a = C := by
  rw [closedSublocaleRange]; rfl

/-- Coercion of `openSublocaleRangeOrderIso L a` to `Sublocale L` equals `openSublocale a`. -/
@[simp, grind =]
lemma openSublocaleRangeOrderIso_apply (a : L) :
    ((openSublocaleRangeOrderIso L a : openSublocaleRange L) : _root_.Sublocale L) =
      openSublocale a := by
  rw [openSublocaleRangeOrderIso_def]

/-- Applying the inverse of `openSublocaleRangeOrderIso L` to `openSublocale a` recovers `a`. -/
@[simp, grind =]
lemma openSublocaleRangeOrderIso_symm_apply (a : L)
    (ha : openSublocale a ∈ openSublocaleRange L) :
    (openSublocaleRangeOrderIso L).symm ⟨openSublocale a, ha⟩ = a :=
  (openSublocaleRangeOrderIso L).symm_apply_apply a

/-- The interior $S^\circ = \bigvee \{U \in \mathfrak{o}L \mid U \le S\}$ of a sublocale `S`,
defined as the largest open sublocale contained in `S`. -/
def interior (S : _root_.Sublocale L) : _root_.Sublocale L :=
  sSup {U ∈ openSublocaleRange L | U ≤ S}

/-- Unfolding equation for `PaperLib.Sublocale.interior`. -/
theorem interior_def (S : _root_.Sublocale L) :
    interior S = sSup {U ∈ openSublocaleRange L | U ≤ S} := by
  rw [interior]

/-- The interior of a sublocale `S` is contained in `S`. -/
theorem interior_le (S : _root_.Sublocale L) : interior S ≤ S := sSup_le fun _ hU ↦ hU.2

/-- Sublocale interior is monotone with respect to inclusion. -/
theorem interior_mono : Monotone (interior (L := L)) :=
  fun _ _ hST ↦ sSup_le_sSup fun _ hU ↦ ⟨hU.1, hU.2.trans hST⟩

/-- Monotonicity of `PaperLib.Sublocale.interior` as a `gcongr` lemma. -/
@[gcongr]
theorem interior_le_interior {S T : _root_.Sublocale L} (h : S ≤ T) :
    interior S ≤ interior T :=
  interior_mono h

/-- Every open sublocale equals its own interior. -/
@[simp, grind =] theorem interior_openSublocale (a : L) :
    interior (openSublocale a) = openSublocale a :=
  le_antisymm (interior_le _) (le_sSup ⟨⟨a, rfl⟩, le_rfl⟩)

/-- Sublocale interior is idempotent. -/
@[simp, grind =] theorem interior_idem (S : _root_.Sublocale L) :
    interior (interior S) = interior S :=
  le_antisymm (interior_le _) (sSup_le_sSup fun _ hU ↦ ⟨hU.1, le_sSup hU⟩)

/-- The interior of the bottom sublocale `⊥` is `⊥`. -/
@[simp, grind =] lemma interior_bot : interior (⊥ : _root_.Sublocale L) = ⊥ :=
  le_bot_iff.mp (interior_le ⊥)

/-- The interior of the top sublocale `⊤` is `⊤`. -/
@[simp, grind =] lemma interior_top : interior (⊤ : _root_.Sublocale L) = ⊤ := by
  rw [← openSublocale_top, interior_openSublocale]

/-- `PaperLib.Sublocale.interior` is an idempotent poset comonad (interior operator) on
`Sublocale L`. -/
theorem isIdempotentPosetComonad_interior :
    _root_.Order.IsIdempotentPosetComonad (interior (L := L)) :=
  (_root_.Order.isIdempotentPosetComonad_iff _).mpr ⟨interior_mono, interior_le, interior_idem⟩

/-- `Sublocale.closure` bundled as a `ClosureOperator` on `Sublocale L`. -/
def closureOperator : ClosureOperator (_root_.Sublocale L) where
  toFun := closure
  monotone' := closure_mono
  le_closure' := le_closure
  idempotent' := closure_idem

/-- Evaluation of `PaperLib.Sublocale.closureOperator` on a sublocale `S` equals `S.closure`. -/
@[simp, grind =]
lemma closureOperator_apply (S : _root_.Sublocale L) :
    (closureOperator : ClosureOperator (_root_.Sublocale L)) S = S.closure := by
  rw [closureOperator]; rfl

end InteriorClosure
end Sublocale

/-! ### Localic maps, sublocale images, and localic preimages -/

namespace Order

/-- A localic map `f : L → M` between frames (locales) is a map admitting a left adjoint frame
homomorphism `f^* : FrameHom M L`. -/
structure LocalicMap (L M : Type*) [_root_.Order.Frame L] [_root_.Order.Frame M] where
  /-- The underlying function `L → M` of a localic map. -/
  toFun : L → M
  /-- Existence of a left adjoint `FrameHom M L` forming a Galois connection with `toFun`. -/
  exists_frameHom_gc : ∃ fStar : FrameHom M L, GaloisConnection fStar toFun

namespace LocalicMap

section Basic
variable {L M N : Type*} [_root_.Order.Frame L] [_root_.Order.Frame M] [_root_.Order.Frame N]

/-- `FunLike` instance coercing a `LocalicMap L M` to its underlying map `L → M`. -/
instance instFunLike : FunLike (LocalicMap L M) L M where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of `LocalicMap.mk toFun h` reduces to `toFun`. -/
@[simp]
lemma coe_mk (toFun : L → M) (h : ∃ fStar : FrameHom M L, GaloisConnection fStar toFun) :
    ⇑(mk toFun h) = toFun := rfl

/-- Two localic maps are equal if they agree pointwise on `L`. -/
@[ext] theorem ext {f g : LocalicMap L M} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The left adjoint frame homomorphism $f^* : M \to L$ of a localic map $f : L \to M$. -/
noncomputable def star (f : LocalicMap L M) : FrameHom M L := f.exists_frameHom_gc.choose

/-- Unfolding equation for `PaperLib.Order.LocalicMap.star`. -/
theorem star_def (f : LocalicMap L M) : f.star = f.exists_frameHom_gc.choose := by
  rw [star]

/-- Galois connection `f.star b ≤ x ↔ b ≤ f x` between `f.star` and `f`. -/
theorem gc (f : LocalicMap L M) : GaloisConnection f.star f := by
  rw [star]; exact f.exists_frameHom_gc.choose_spec

/-- Any `FrameHom M L` left adjoint to `f : LocalicMap L M` coincides with `f.star`. -/
theorem star_eq_of_gc {f : LocalicMap L M} {h : FrameHom M L} (hgc : GaloisConnection h f) :
    f.star = h :=
  DFunLike.ext _ _ fun _ ↦ f.gc.l_unique hgc fun _ ↦ rfl

/-- Every localic map coincides with the right adjoint of its left adjoint `f.star`. -/
theorem eq_rightAdjoint (f : LocalicMap L M) : ⇑f = ⇑f.star.rightAdjoint :=
  funext fun _ ↦ f.gc.u_unique f.star.gc fun _ ↦ rfl

/-- Every localic map is monotone. -/
theorem monotone (f : LocalicMap L M) : Monotone f := f.gc.monotone_u

/-- Monotonicity of a localic map `f` as a `gcongr` lemma. -/
@[gcongr]
theorem map_le_map (f : LocalicMap L M) {a b : L} (h : a ≤ b) : f a ≤ f b :=
  f.monotone h

/-- Every localic map preserves `⊤`. -/
@[simp, grind =] theorem map_top (f : LocalicMap L M) : f ⊤ = ⊤ := f.gc.u_top

/-- Every localic map preserves binary meets. -/
@[simp, grind =] theorem map_inf (f : LocalicMap L M) (a b : L) : f (a ⊓ b) = f a ⊓ f b :=
  f.gc.u_inf

/-- Every localic map preserves arbitrary infima: `f (sInf A) = sInf (f '' A)`. -/
theorem map_sInf (f : LocalicMap L M) (A : Set L) : f (sInf A) = sInf (f '' A) := by
  rw [f.gc.u_sInf, sInf_image]

/-- Every localic map preserves indexed infima: `f (⨅ i, a i) = ⨅ i, f (a i)`. -/
theorem map_iInf (f : LocalicMap L M) {ι : Sort*} (a : ι → L) :
    f (⨅ i, a i) = ⨅ i, f (a i) :=
  f.gc.u_iInf

/-- Frobenius–Heyting reciprocity for a localic map: `f (f.star b ⇨ x) = b ⇨ f x`. -/
theorem map_star_himp (f : LocalicMap L M) (b : M) (x : L) :
    f (f.star b ⇨ x) = b ⇨ f x := by
  rw [f.eq_rightAdjoint, FrameHom.rightAdjoint_himp]

/-- The localic map `L → M` induced as the right adjoint of a frame homomorphism `FrameHom M L`. -/
def ofFrameHom (h : FrameHom M L) : LocalicMap L M where
  toFun := h.rightAdjoint
  exists_frameHom_gc := ⟨h, h.gc⟩

/-- Unfolding equation for `PaperLib.Order.LocalicMap.ofFrameHom`. -/
theorem ofFrameHom_def (h : FrameHom M L) : ofFrameHom h = ⟨h.rightAdjoint, ⟨h, h.gc⟩⟩ := by
  rw [ofFrameHom]

/-- Pointwise evaluation of `ofFrameHom h` equals `h.rightAdjoint x`. -/
@[simp, grind =]
lemma ofFrameHom_apply (h : FrameHom M L) (x : L) :
    ofFrameHom h x = h.rightAdjoint x := by
  rw [ofFrameHom_def]; rfl

/-- Taking `star` of `ofFrameHom h` recovers `h`. -/
@[simp, grind =] theorem star_ofFrameHom (h : FrameHom M L) : (ofFrameHom h).star = h :=
  star_eq_of_gc h.gc

/-- Rebuilding a localic map from `f.star` via `ofFrameHom` recovers `f`. -/
@[simp, grind =] theorem ofFrameHom_star (f : LocalicMap L M) : ofFrameHom f.star = f :=
  ext fun x ↦ (congrFun f.eq_rightAdjoint x).symm

/-- Composition `g ∘ f : LocalicMap L N` of `f : LocalicMap L M` and `g : LocalicMap M N`. -/
def comp (g : LocalicMap M N) (f : LocalicMap L M) : LocalicMap L N where
  toFun := g ∘ f
  exists_frameHom_gc := ⟨f.star.comp g.star, g.gc.compose f.gc⟩

/-- Unfolding equation for `PaperLib.Order.LocalicMap.comp`. -/
theorem comp_def (g : LocalicMap M N) (f : LocalicMap L M) :
    g.comp f = ⟨g ∘ f, ⟨f.star.comp g.star, g.gc.compose f.gc⟩⟩ := by
  rw [comp]

/-- Coercion of `g.comp f` to a function equals `g ∘ f`. -/
@[simp, grind =]
lemma coe_comp (g : LocalicMap M N) (f : LocalicMap L M) :
    ⇑(g.comp f) = g ∘ f := by
  rw [comp_def]; rfl

/-- Contravariant functoriality `(g.comp f).star = f.star.comp g.star` of `star`. -/
@[simp, grind =] theorem star_comp (g : LocalicMap M N) (f : LocalicMap L M) :
    (g.comp f).star = f.star.comp g.star :=
  star_eq_of_gc (g.gc.compose f.gc)

end Basic

section EquivId

/-- Canonical bijection between localic maps `LocalicMap L M` and frame homomorphisms
`FrameHom M L` in the opposite direction. -/
noncomputable def equivFrameHom (L M : Type*) [_root_.Order.Frame L] [_root_.Order.Frame M] :
    LocalicMap L M ≃ FrameHom M L where
  toFun := star
  invFun := ofFrameHom
  left_inv := ofFrameHom_star
  right_inv := star_ofFrameHom

/-- Unfolding equation for `PaperLib.Order.LocalicMap.equivFrameHom`. -/
theorem equivFrameHom_def (L M : Type*) [_root_.Order.Frame L] [_root_.Order.Frame M]
    (f : LocalicMap L M) :
    equivFrameHom L M f = f.star := by
  rw [equivFrameHom]; rfl

/-- Identity localic map `LocalicMap L L` on a frame `L`. -/
protected def id (L : Type*) [_root_.Order.Frame L] : LocalicMap L L where
  toFun := _root_.id
  exists_frameHom_gc := ⟨FrameHom.id L, GaloisConnection.id⟩

/-- Unfolding equation for `PaperLib.Order.LocalicMap.id`. -/
theorem id_def (L : Type*) [_root_.Order.Frame L] :
    LocalicMap.id L = ⟨_root_.id, ⟨FrameHom.id L, GaloisConnection.id⟩⟩ := by
  rw [LocalicMap.id]

/-- Canonical `Inhabited` instance for `LocalicMap L L` via `LocalicMap.id L`. -/
instance instInhabited (L : Type*) [_root_.Order.Frame L] : Inhabited (LocalicMap L L) :=
  ⟨LocalicMap.id L⟩

end EquivId

section ImagePreimage
variable {L M : Type*} [_root_.Order.Frame L] [_root_.Order.Frame M]

/-- Forward application of `equivFrameHom L M` sends `f` to `f.star`. -/
@[simp, grind =]
lemma equivFrameHom_apply (f : LocalicMap L M) : equivFrameHom L M f = f.star := by
  rw [equivFrameHom_def]

/-- Inverse application of `equivFrameHom L M` sends `h` to `ofFrameHom h`. -/
@[simp, grind =]
lemma equivFrameHom_symm_apply (h : FrameHom M L) :
    (equivFrameHom L M).symm h = ofFrameHom h := by
  rw [equivFrameHom]; rfl

/-- Coercion of `LocalicMap.id L` to a function equals `_root_.id`. -/
@[simp, grind =]
lemma coe_id : ⇑(LocalicMap.id L) = _root_.id := by
  rw [id_def]; rfl

/-- The left adjoint of `LocalicMap.id L` is `FrameHom.id L`. -/
@[simp, grind =] theorem star_id : (LocalicMap.id L).star = FrameHom.id L :=
  star_eq_of_gc GaloisConnection.id

/-- Composing a localic map on the right with `LocalicMap.id` returns itself. -/
@[simp] theorem comp_id (f : LocalicMap L M) : f.comp (LocalicMap.id L) = f :=
  ext fun _ ↦ rfl

/-- Composing a localic map on the left with `LocalicMap.id` returns itself. -/
@[simp] theorem id_comp (f : LocalicMap L M) : (LocalicMap.id M).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of localic maps. -/
@[simp] theorem comp_assoc {N P : Type*} [_root_.Order.Frame N] [_root_.Order.Frame P]
    (h : LocalicMap N P) (g : LocalicMap M N) (f : LocalicMap L M) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

/-- The sublocale image $f[S]$ of `S : Sublocale L` along `f : LocalicMap L M`, whose carrier is
the set-theoretic image `f '' (S : Set L)`. -/
def image (f : LocalicMap L M) (S : _root_.Sublocale L) : _root_.Sublocale M where
  carrier := f '' (S : Set L)
  sInf_mem' A hA := by
    let U : Set L := {x : L | x ∈ S ∧ f x ∈ A}
    have hUS : U ⊆ (S : Set L) := fun _ hx ↦ hx.1
    have hfU : f '' U = A := Set.Subset.antisymm
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
      (fun y hy ↦ by
        obtain ⟨x, hxS, hfx⟩ := hA hy
        exact ⟨x, ⟨hxS, hfx.symm ▸ hy⟩, hfx⟩)
    exact ⟨sInf U, S.sInf_mem hUS, by rw [f.map_sInf, hfU]⟩
  himp_mem' b _ := by
    rintro ⟨s, hs, rfl⟩
    exact ⟨f.star b ⇨ s, S.himp_mem hs, f.map_star_himp b s⟩

/-- The underlying carrier of `f.image S` is the set-theoretic image `f '' (S : Set L)`. -/
@[simp, norm_cast, grind =] theorem coe_image (f : LocalicMap L M) (S : _root_.Sublocale L) :
    ((f.image S : _root_.Sublocale M) : Set M) = f '' (S : Set L) := by
  rw [image]; rfl

/-- Membership characterization for the sublocale image `f.image S`. -/
@[grind =]
lemma mem_image_iff {f : LocalicMap L M} {S : _root_.Sublocale L} {y : M} :
    y ∈ f.image S ↔ ∃ x ∈ S, f x = y := by
  rw [← SetLike.mem_coe, coe_image]; rfl

/-- The localic preimage $f_{-1}[T]$ of `T : Sublocale M` along `f : LocalicMap L M`, defined as
the supremum of all sublocales contained in `f ⁻¹' T`. -/
def preimage (f : LocalicMap L M) (T : _root_.Sublocale M) : _root_.Sublocale L :=
  sSup {S : _root_.Sublocale L | (S : Set L) ⊆ f ⁻¹' (T : Set M)}

/-- Unfolding equation for `PaperLib.Order.LocalicMap.preimage`. -/
theorem preimage_def (f : LocalicMap L M) (T : _root_.Sublocale M) :
    f.preimage T = sSup {S : _root_.Sublocale L | (S : Set L) ⊆ f ⁻¹' (T : Set M)} := by
  rw [preimage]

/-- The carrier of `f.preimage T` is contained in the set-theoretic preimage
`f ⁻¹' (T : Set M)`. -/
theorem coe_preimage_subset (f : LocalicMap L M) (T : _root_.Sublocale M) :
    (f.preimage T : Set L) ⊆ f ⁻¹' (T : Set M) := by
  intro x hx
  obtain ⟨A, hA, rfl⟩ := _root_.Sublocale.mem_sSup_iff.mp hx
  rw [Set.mem_preimage, SetLike.mem_coe, f.map_sInf]
  refine T.sInf_mem ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨S, hS, haS⟩ := hA a ha
  exact hS haS

/-- Universal property of `f.preimage T` as the largest sublocale contained in `f ⁻¹' T`. -/
theorem le_preimage_iff_subset {f : LocalicMap L M} {S : _root_.Sublocale L}
    {T : _root_.Sublocale M} :
    S ≤ f.preimage T ↔ (S : Set L) ⊆ f ⁻¹' (T : Set M) :=
  ⟨fun h ↦ (SetLike.coe_subset_coe.mpr h).trans (f.coe_preimage_subset T), fun h ↦ le_sSup h⟩

/-- Adjunction equivalence `f.image S ≤ T ↔ S ≤ f.preimage T`. -/
theorem image_le_iff_le_preimage {f : LocalicMap L M} {S : _root_.Sublocale L}
    {T : _root_.Sublocale M} :
    f.image S ≤ T ↔ S ≤ f.preimage T := by
  rw [← SetLike.coe_subset_coe, coe_image, Set.image_subset_iff, le_preimage_iff_subset]

/-- Monotone Galois connection between `f.image` and `f.preimage` on sublocale coframes. -/
theorem gc_image_preimage (f : LocalicMap L M) : GaloisConnection f.image f.preimage :=
  fun _ _ ↦ image_le_iff_le_preimage

/-- Monotonicity of `LocalicMap.image` as a `gcongr` lemma. -/
@[gcongr]
theorem image_le_image (f : LocalicMap L M) {S T : _root_.Sublocale L} (h : S ≤ T) :
    f.image S ≤ f.image T :=
  f.gc_image_preimage.monotone_l h

/-- Monotonicity of `LocalicMap.preimage` as a `gcongr` lemma. -/
@[gcongr]
theorem preimage_le_preimage (f : LocalicMap L M) {S T : _root_.Sublocale M} (h : S ≤ T) :
    f.preimage S ≤ f.preimage T :=
  f.gc_image_preimage.monotone_u h

/-- Sublocale image along `f` preserves the bottom sublocale `⊥`. -/
@[simp, grind =] theorem image_bot (f : LocalicMap L M) : f.image ⊥ = ⊥ :=
  f.gc_image_preimage.l_bot

/-- Localic preimage along `f` preserves the top sublocale `⊤`. -/
@[simp, grind =] theorem preimage_top (f : LocalicMap L M) : f.preimage ⊤ = ⊤ :=
  f.gc_image_preimage.u_top

/-- Localic preimage of an open sublocale: $f_{-1}[\mathfrak{o}(b)] = \mathfrak{o}(f^*(b))$. -/
@[simp, grind =] theorem preimage_openSublocale (f : LocalicMap L M) (b : M) :
    f.preimage (_root_.Sublocale.openSublocale b) = _root_.Sublocale.openSublocale (f.star b) := by
  refine le_antisymm (fun s hs ↦ ?_) (le_preimage_iff_subset.mpr fun s hs ↦ ?_)
  · rw [_root_.Sublocale.mem_openSublocale_iff]
    let x : L := (f.star b ⇨ s) ⇨ s
    have hxS : x ∈ f.preimage (_root_.Sublocale.openSublocale b) :=
      (f.preimage (_root_.Sublocale.openSublocale b)).himp_mem hs
    have hfx : b ⇨ f x = f x :=
      _root_.Sublocale.mem_openSublocale_iff.mp
        (f.coe_preimage_subset (_root_.Sublocale.openSublocale b) hxS)
    have hx_top : f.star b ⇨ x = ⊤ := by rw [himp_himp, himp_eq_top_iff]; exact inf_himp_le
    have hfx_top : f x = ⊤ := by rw [← hfx, ← f.map_star_himp, hx_top, f.map_top]
    have htop_le : ⊤ ≤ x := by rw [← TopHomClass.map_top f.star, f.gc.le_iff_le, hfx_top]
    exact le_antisymm (himp_eq_top_iff.mp (top_unique htop_le)) le_himp
  · rw [Set.mem_preimage, SetLike.mem_coe, _root_.Sublocale.mem_openSublocale_iff,
      ← f.map_star_himp, _root_.Sublocale.mem_openSublocale_iff.mp hs]

/-- Localic preimage of a closed sublocale: $f_{-1}[\mathfrak{c}(b)] = \mathfrak{c}(f^*(b))$. -/
@[simp, grind =] theorem preimage_closedSublocale (f : LocalicMap L M) (b : M) :
    f.preimage (_root_.Sublocale.closedSublocale b) =
      _root_.Sublocale.closedSublocale (f.star b) := by
  refine le_antisymm (fun x hx ↦ ?_) (le_preimage_iff_subset.mpr fun x hx ↦ ?_)
  · have hfx : b ≤ f x := _root_.Sublocale.mem_closedSublocale_iff.mp
      (f.coe_preimage_subset (_root_.Sublocale.closedSublocale b) hx)
    exact _root_.Sublocale.mem_closedSublocale_iff.mpr ((f.gc b x).mpr hfx)
  · rw [Set.mem_preimage, SetLike.mem_coe, _root_.Sublocale.mem_closedSublocale_iff]
    exact (f.gc b x).mp (_root_.Sublocale.mem_closedSublocale_iff.mp hx)

end ImagePreimage
end LocalicMap
end Order

namespace Sublocale
section InclusionLocalicMap
variable {L : Type*} [_root_.Order.Frame L]

/-- The canonical localic embedding `S → L` of a sublocale `S : Sublocale L` into `L`, with left
adjoint `S.restrict : FrameHom L S`. -/
def inclusionLocalicMap (S : _root_.Sublocale L) : Order.LocalicMap S L where
  toFun := Subtype.val
  exists_frameHom_gc := ⟨S.restrict, S.giRestrict.gc⟩

/-- Coercion of `inclusionLocalicMap S` to a function equals `Subtype.val`. -/
@[simp, grind =]
lemma coe_inclusionLocalicMap (S : _root_.Sublocale L) :
    ⇑(inclusionLocalicMap S) = (Subtype.val : S → L) := by
  rw [inclusionLocalicMap]; rfl

/-- Pointwise evaluation of `inclusionLocalicMap S` on `x : S` equals `(x : L)`. -/
lemma inclusionLocalicMap_apply (S : _root_.Sublocale L) (x : S) :
    inclusionLocalicMap S x = (x : L) := by
  rw [coe_inclusionLocalicMap]

/-- The left adjoint frame homomorphism of `inclusionLocalicMap S` is `S.restrict`. -/
@[simp, grind =] theorem star_inclusionLocalicMap (S : _root_.Sublocale L) :
    (inclusionLocalicMap S).star = S.restrict :=
  Order.LocalicMap.star_eq_of_gc S.giRestrict.gc

/-- The sublocale image of `⊤ : Sublocale S` along `inclusionLocalicMap S` equals `S`. -/
@[simp, grind =] theorem image_top_inclusionLocalicMap (S : _root_.Sublocale L) :
    (inclusionLocalicMap S).image ⊤ = S := by
  ext x; simp [Order.LocalicMap.mem_image_iff]

end InclusionLocalicMap
end Sublocale

/-! ### Supplements in coframes and sublocales -/

namespace Order
section CoframeSupplements
variable {K : Type*} [_root_.Order.Coframe K]

/-- In a coframe `K`, the supplement `￢a` ($a^\#$) equals `sInf {y : K | a ⊔ y = ⊤}`. -/
theorem hnot_eq_sInf_sup_eq_top (a : K) : ￢a = sInf {y : K | a ⊔ y = ⊤} := by
  simp_rw [hnot_eq_sInf_codisjoint, codisjoint_iff]

/-- Universal adjunction property of the supplement in a coframe: `￢a ≤ b ↔ a ⊔ b = ⊤`. -/
theorem hnot_le_iff_sup_eq_top {a b : K} : ￢a ≤ b ↔ a ⊔ b = ⊤ :=
  hnot_le_iff_codisjoint_right.trans codisjoint_iff

/-- Symmetric form of the supplement adjunction: `a ⊔ b = ⊤ ↔ ￢b ≤ a`. -/
theorem sup_eq_top_iff_hnot_le {a b : K} : a ⊔ b = ⊤ ↔ ￢b ≤ a := by
  rw [sup_comm, ← hnot_le_iff_sup_eq_top]

/-- De Morgan law for the supplement of an arbitrary infimum in a coframe:
`￢(sInf A) = ⨆ a ∈ A, ￢a`. -/
theorem hnot_sInf (A : Set K) : ￢(sInf A) = ⨆ a ∈ A, ￢a := by
  refine eq_of_forall_ge_iff fun b ↦ ?_
  rw [hnot_le_iff_sup_eq_top, sup_comm, sup_sInf_eq, iInf₂_eq_top, iSup₂_le_iff]
  exact forall₂_congr fun a _ ↦ by rw [sup_comm, hnot_le_iff_sup_eq_top]

/-- De Morgan law for the supplement of an indexed infimum in a coframe:
`￢(⨅ i, a i) = ⨆ i, ￢(a i)`. -/
theorem hnot_iInf {ι : Sort*} (a : ι → K) : ￢(⨅ i, a i) = ⨆ i, ￢(a i) := by
  refine eq_of_forall_ge_iff fun b ↦ ?_
  rw [hnot_le_iff_sup_eq_top, sup_comm, sup_iInf_eq, iInf_eq_top, iSup_le_iff]
  exact forall_congr' fun i ↦ by rw [sup_comm, hnot_le_iff_sup_eq_top]

/-- An element `a` of a coframe is complemented if and only if `a ⊓ ￢a = ⊥`. -/
theorem isComplemented_iff_inf_hnot_eq_bot {a : K} : IsComplemented a ↔ a ⊓ ￢a = ⊥ :=
  ⟨fun ⟨_, hb⟩ ↦ hb.hnot_eq.symm ▸ hb.disjoint.eq_bot,
    fun h ↦ ⟨￢a, IsCompl.of_eq h (sup_hnot_self a)⟩⟩

/-- For a complemented element `a` of a coframe, double supplement recovers `a`: `￢￢a = a`. -/
theorem hnot_hnot_of_isComplemented {a : K} (ha : IsComplemented a) : ￢￢a = a := by
  refine le_antisymm hnot_hnot_le ?_
  calc a = a ⊓ (￢a ⊔ ￢￢a) := by rw [sup_hnot_self, inf_top_eq]
    _ = (a ⊓ ￢a) ⊔ (a ⊓ ￢￢a) := inf_sup_left a (￢a) (￢￢a)
    _ = a ⊓ ￢￢a := by rw [isComplemented_iff_inf_hnot_eq_bot.mp ha, bot_sup_eq]
    _ ≤ ￢￢a := inf_le_right

/-- Contraposition symmetry `a ≤ ￢b ↔ b ≤ ￢a` for complemented elements `a, b` of a coframe. -/
theorem le_hnot_iff_of_isComplemented {a b : K} (ha : IsComplemented a) (hb : IsComplemented b) :
    a ≤ ￢b ↔ b ≤ ￢a :=
  ⟨fun h ↦ hnot_hnot_of_isComplemented hb ▸ hnot_anti h,
    fun h ↦ hnot_hnot_of_isComplemented ha ▸ hnot_anti h⟩

end CoframeSupplements
end Order

namespace Sublocale

open _root_.Sublocale

section Supplements
variable {L : Type*} [_root_.Order.Frame L]

/-- The supplement of `openSublocale a` in `Sublocale L` is `closedSublocale a`. -/
@[simp, grind =] theorem hnot_openSublocale (a : L) : ￢(openSublocale a) = closedSublocale a :=
  (isCompl_closedSublocale_openSublocale a).symm.hnot_eq

/-- The supplement of `closedSublocale a` in `Sublocale L` is `openSublocale a`. -/
@[simp, grind =] theorem hnot_closedSublocale (a : L) : ￢(closedSublocale a) = openSublocale a :=
  (isCompl_closedSublocale_openSublocale a).hnot_eq

/-- Duality between sublocale interior and closure via supplements: $S^\circ = S^{\#-\#}$. -/
theorem interior_eq_hnot_closure_hnot (S : _root_.Sublocale L) :
    interior S = ￢(￢S).closure := by
  rw [interior_def, closure_def, Order.hnot_sInf]
  refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
  · rintro _ ⟨⟨a, rfl⟩, haS⟩
    have hle : ￢S ≤ closedSublocale a := by
      rw [Order.hnot_le_iff_sup_eq_top, sup_comm, ← Order.hnot_le_iff_sup_eq_top,
        hnot_closedSublocale]
      exact haS
    exact le_iSup₂_of_le (closedSublocale a) ⟨⟨a, rfl⟩, hle⟩ (hnot_closedSublocale a).ge
  · rintro _ ⟨⟨a, rfl⟩, hSC⟩
    rw [hnot_closedSublocale]
    refine le_sSup ⟨⟨a, rfl⟩, ?_⟩
    rw [← hnot_closedSublocale a, Order.hnot_le_iff_sup_eq_top, sup_comm,
      ← Order.hnot_le_iff_sup_eq_top]
    exact hSC

end Supplements

/-! ### Separation on locales via $\mathfrak{c}$-interior and $\mathfrak{o}$-closure -/

section CInteriorOClosure
variable {L : Type*} [_root_.Order.Frame L]

/-- The $\mathfrak{c}$-interior $S^\Box = \bigvee \{C \in \mathfrak{c}L \mid C \le S\}$ of a
sublocale `S : Sublocale L`, defined as the join of all closed sublocales contained in `S`. -/
def cInterior (S : _root_.Sublocale L) : _root_.Sublocale L :=
  sSup {C ∈ closedSublocaleRange L | C ≤ S}

/-- Unfolding equation for `PaperLib.Sublocale.cInterior`. -/
theorem cInterior_def (S : _root_.Sublocale L) :
    cInterior S = sSup {C ∈ closedSublocaleRange L | C ≤ S} := by
  rw [cInterior]

/-- The $\mathfrak{c}$-interior of a sublocale `S` is contained in `S`. -/
theorem cInterior_le (S : _root_.Sublocale L) : cInterior S ≤ S := sSup_le fun _ hC ↦ hC.2

/-- The $\mathfrak{c}$-interior operator is monotone on `Sublocale L`. -/
theorem cInterior_mono : Monotone (cInterior (L := L)) :=
  fun _ _ hST ↦ sSup_le_sSup fun _ hC ↦ ⟨hC.1, hC.2.trans hST⟩

/-- Monotonicity of `PaperLib.Sublocale.cInterior` as a `gcongr` lemma. -/
@[gcongr]
theorem cInterior_le_cInterior {S T : _root_.Sublocale L} (h : S ≤ T) :
    cInterior S ≤ cInterior T :=
  cInterior_mono h

/-- Every closed sublocale is fixed by `PaperLib.Sublocale.cInterior`. -/
@[simp, grind =] theorem cInterior_closedSublocale (a : L) :
    cInterior (closedSublocale a) = closedSublocale a :=
  le_antisymm (cInterior_le _) (le_sSup ⟨⟨a, rfl⟩, le_rfl⟩)

/-- The $\mathfrak{c}$-interior operator is idempotent on `Sublocale L`. -/
@[simp, grind =] theorem cInterior_idem (S : _root_.Sublocale L) :
    cInterior (cInterior S) = cInterior S :=
  le_antisymm (cInterior_le _) (sSup_le_sSup fun _ hC ↦ ⟨hC.1, le_sSup hC⟩)

/-- The $\mathfrak{c}$-interior of the bottom sublocale `⊥` is `⊥`. -/
@[simp, grind =] lemma cInterior_bot : cInterior (⊥ : _root_.Sublocale L) = ⊥ :=
  le_bot_iff.mp (cInterior_le ⊥)

/-- The $\mathfrak{c}$-interior of the top sublocale `⊤` is `⊤`. -/
@[simp, grind =] lemma cInterior_top : cInterior (⊤ : _root_.Sublocale L) = ⊤ := by
  rw [← closedSublocale_bot, cInterior_closedSublocale]

/-- `PaperLib.Sublocale.cInterior` is an idempotent poset comonad (interior operator) on
`Sublocale L`. -/
theorem isIdempotentPosetComonad_cInterior :
    _root_.Order.IsIdempotentPosetComonad (cInterior (L := L)) :=
  (_root_.Order.isIdempotentPosetComonad_iff _).mpr ⟨cInterior_mono, cInterior_le, cInterior_idem⟩

/-- The $\mathfrak{o}$-closure $S^\sim = \bigwedge \{U \in \mathfrak{o}L \mid S \le U\}$ of a
sublocale `S : Sublocale L`, defined as the intersection of all open sublocales containing `S`. -/
def oClosure (S : _root_.Sublocale L) : _root_.Sublocale L :=
  sInf {U ∈ openSublocaleRange L | S ≤ U}

/-- Unfolding equation for `PaperLib.Sublocale.oClosure`. -/
theorem oClosure_def (S : _root_.Sublocale L) :
    oClosure S = sInf {U ∈ openSublocaleRange L | S ≤ U} := by
  rw [oClosure]

/-- `PaperLib.Sublocale.oClosure` coincides with the fitting operator `Sublocale.fitting`. -/
theorem oClosure_eq_fitting (S : _root_.Sublocale L) : oClosure S = S.fitting := by
  rw [oClosure_def, fitting_def]
  congr 1
  ext U
  simp [mem_openSublocaleRange_iff, eq_comm]

/-- Every sublocale `S` is contained in its $\mathfrak{o}$-closure `oClosure S`. -/
theorem le_oClosure (S : _root_.Sublocale L) : S ≤ oClosure S := le_sInf fun _ hU ↦ hU.2

/-- The $\mathfrak{o}$-closure operator is monotone on `Sublocale L`. -/
theorem oClosure_mono : Monotone (oClosure (L := L)) :=
  fun _ _ hST ↦ sInf_le_sInf fun _ hU ↦ ⟨hU.1, hST.trans hU.2⟩

/-- Monotonicity of `PaperLib.Sublocale.oClosure` as a `gcongr` lemma. -/
@[gcongr]
theorem oClosure_le_oClosure {S T : _root_.Sublocale L} (h : S ≤ T) :
    oClosure S ≤ oClosure T :=
  oClosure_mono h

/-- Every open sublocale is fixed by `PaperLib.Sublocale.oClosure`. -/
@[simp, grind =] theorem oClosure_openSublocale (a : L) :
    oClosure (openSublocale a) = openSublocale a :=
  le_antisymm (sInf_le ⟨⟨a, rfl⟩, le_rfl⟩) (le_oClosure _)

/-- The $\mathfrak{o}$-closure operator is idempotent on `Sublocale L`. -/
@[simp, grind =] theorem oClosure_idem (S : _root_.Sublocale L) :
    oClosure (oClosure S) = oClosure S :=
  le_antisymm (sInf_le_sInf fun _ hU ↦ ⟨hU.1, sInf_le hU⟩) (le_oClosure _)

/-- The $\mathfrak{o}$-closure of the bottom sublocale `⊥` is `⊥`. -/
@[simp, grind =] lemma oClosure_bot : oClosure (⊥ : _root_.Sublocale L) = ⊥ := by
  rw [← openSublocale_bot, oClosure_openSublocale]

/-- The $\mathfrak{o}$-closure of the top sublocale `⊤` is `⊤`. -/
@[simp, grind =] lemma oClosure_top : oClosure (⊤ : _root_.Sublocale L) = ⊤ :=
  top_unique (le_oClosure ⊤)

/-- `PaperLib.Sublocale.oClosure` bundled as a `ClosureOperator` on `Sublocale L`. -/
def oClosureOperator : ClosureOperator (_root_.Sublocale L) where
  toFun := oClosure
  monotone' := oClosure_mono
  le_closure' := le_oClosure
  idempotent' := oClosure_idem

/-- Evaluation of `PaperLib.Sublocale.oClosureOperator` on `S` equals `oClosure S`. -/
@[simp, grind =]
lemma oClosureOperator_apply (S : _root_.Sublocale L) :
    (oClosureOperator : ClosureOperator (_root_.Sublocale L)) S = oClosure S := by
  rw [oClosureOperator]; rfl

end CInteriorOClosure
end Sublocale

namespace Order
section SeparationIffs
variable {L : Type*} [_root_.Order.Frame L]

/-- A frame `L` is subfit if and only if every proper sublocale `S ≠ ⊤` is contained in a proper
open sublocale `Sublocale.openSublocale a < ⊤`. -/
theorem isSubfitFrame_iff_forall_ne_top_exists_openSublocale_lt_top :
    _root_.Order.IsSubfitFrame L ↔
      ∀ S : _root_.Sublocale L, S ≠ ⊤ →
        ∃ a : L, S ≤ _root_.Sublocale.openSublocale a ∧ _root_.Sublocale.openSublocale a < ⊤ where
  mp hsub S hSne := by
    -- Step 1: Pick `x ∉ S` and set `a = S.toNucleus x ∈ S`, so `¬ a ≤ x`.
    have hex : ∃ x : L, x ∉ S := by
      by_contra! hall
      exact hSne (top_unique fun x _ ↦ hall x)
    obtain ⟨x, hxS⟩ := hex
    let a : L := S.toNucleus x
    have haS : a ∈ S := by
      have hr : a ∈ Set.range S.toNucleus := ⟨x, rfl⟩
      rwa [_root_.Sublocale.range_toNucleus] at hr
    have hnot_le : ¬ a ≤ x := fun hle ↦ hxS (le_antisymm hle S.toNucleus.le_apply ▸ haS)
    -- Step 2: Apply subfitness to obtain `d` with `a ⊔ d = ⊤` and `x ⊔ d ≠ ⊤`.
    have : _root_.Order.IsSubfitFrame L := hsub
    obtain ⟨d, had, hxd⟩ :=
      _root_.Order.IsSubfitFrame.exists_sup_eq_top_and_ne_top_of_not_le hnot_le
    refine ⟨x ⊔ d, fun z hz ↦ ?_,
      lt_top_iff_ne_top.mpr (_root_.Sublocale.openSublocale_eq_top_iff.not.mpr hxd)⟩
    -- Step 3: Verify `z ∈ openSublocale (x ⊔ d)` via Heyting bounds for `a` and `d`.
    rw [_root_.Sublocale.mem_openSublocale_iff]
    refine le_antisymm ?_ le_himp
    rw [sup_himp_distrib]
    have hax : a ≤ (x ⇨ z) ⇨ z := by
      have hle : x ≤ (x ⇨ z) ⇨ z := le_himp_iff.mpr (inf_comm x (x ⇨ z) ▸ himp_inf_le)
      calc S.toNucleus x ≤ S.toNucleus ((x ⇨ z) ⇨ z) := S.toNucleus.monotone hle
        _ = (x ⇨ z) ⇨ z := by
          have hr : (x ⇨ z) ⇨ z ∈ Set.range S.toNucleus := by
            rw [_root_.Sublocale.range_toNucleus]; exact S.himp_mem hz
          exact Nucleus.mem_range.mp hr
    have haz : a ⊓ (x ⇨ z) ≤ z := le_himp_iff.mp hax
    have hdz : d ⇨ z ≤ a ⊔ z := by
      have hd' : d ⇨ (a ⊔ z) = a ⊔ z := _root_.Sublocale.mem_openSublocale_iff.mp <|
        (_root_.Sublocale.closedSublocale_le_openSublocale_iff.mpr had)
          (_root_.Sublocale.mem_closedSublocale_iff.mpr le_sup_left)
      exact (himp_le_himp_left le_sup_right).trans_eq hd'
    calc (x ⇨ z) ⊓ (d ⇨ z) ≤ (x ⇨ z) ⊓ (a ⊔ z) := inf_le_inf_left _ hdz
      _ = ((x ⇨ z) ⊓ a) ⊔ ((x ⇨ z) ⊓ z) := inf_sup_left _ _ _
      _ ≤ z ⊔ z := sup_le_sup (inf_comm (x ⇨ z) a ▸ haz) inf_le_right
      _ = z := sup_idem z
  mpr h := _root_.Order.isSubfitFrame_iff.mpr fun a b hab ↦ by
    by_contra hnot
    let S : _root_.Sublocale L :=
      _root_.Sublocale.closedSublocale a ⊔ _root_.Sublocale.openSublocale b
    have hSne : S ≠ ⊤ := fun htop ↦ hnot <| by
      rw [← _root_.Sublocale.closedSublocale_le_closedSublocale_iff,
        ← Sublocale.hnot_openSublocale, Order.hnot_le_iff_sup_eq_top, sup_comm]
      exact htop
    obtain ⟨c, hSc, hclt⟩ := h S hSne
    have hac : a ⊔ c = ⊤ :=
      _root_.Sublocale.closedSublocale_le_openSublocale_iff.mp (le_sup_left.trans hSc)
    have hbc : b ≤ c :=
      _root_.Sublocale.openSublocale_le_openSublocale_iff.mp (le_sup_right.trans hSc)
    have hctop : c = ⊤ := sup_eq_right.mpr hbc ▸ hab c hac
    exact hclt.ne (_root_.Sublocale.openSublocale_eq_top_iff.mpr hctop)

/-- A frame `L` is subfit if and only if every open sublocale equals its $\mathfrak{c}$-interior:
`∀ a : L, Sublocale.cInterior (Sublocale.openSublocale a) = Sublocale.openSublocale a`. -/
theorem isSubfitFrame_iff_forall_cInterior_openSublocale_eq :
    _root_.Order.IsSubfitFrame L ↔
      ∀ a : L, Sublocale.cInterior (_root_.Sublocale.openSublocale a) =
        _root_.Sublocale.openSublocale a := by
  rw [_root_.Order.isSubfitFrame_iff_forall_open_eq_sSup_closed]
  refine forall_congr' fun a ↦ ?_
  have hset : {C ∈ Sublocale.closedSublocaleRange L | C ≤ _root_.Sublocale.openSublocale a} =
      {S : _root_.Sublocale L |
        (∃ c : L, S = _root_.Sublocale.closedSublocale c) ∧
          S ≤ _root_.Sublocale.openSublocale a} := by
    ext C; simp [Sublocale.mem_closedSublocaleRange_iff, eq_comm]
  rw [Sublocale.cInterior_def, hset, eq_comm]

/-- A frame `L` is subfit if and only if `Sublocale.oClosure S = ⊤ ↔ S = ⊤` holds for every
sublocale `S : Sublocale L`. -/
theorem isSubfitFrame_iff_forall_oClosure_eq_top_iff :
    _root_.Order.IsSubfitFrame L ↔ ∀ S : _root_.Sublocale L, Sublocale.oClosure S = ⊤ ↔ S = ⊤ := by
  rw [isSubfitFrame_iff_forall_ne_top_exists_openSublocale_lt_top]
  refine ⟨fun h S ↦ ⟨fun htop ↦ ?_, by rintro rfl; exact Sublocale.oClosure_top⟩,
    fun h S hSne ↦ ?_⟩
  · by_contra hSne
    obtain ⟨a, hSa, halt⟩ := h S hSne
    have hle : Sublocale.oClosure S ≤ _root_.Sublocale.openSublocale a := sInf_le ⟨⟨a, rfl⟩, hSa⟩
    exact halt.not_ge (htop ▸ hle)
  · have hne : Sublocale.oClosure S ≠ ⊤ := mt (h S).mp hSne
    rw [Sublocale.oClosure_def, Ne, sInf_eq_top] at hne
    push Not at hne
    obtain ⟨_, ⟨⟨a, rfl⟩, hSa⟩, hane⟩ := hne
    exact ⟨a, hSa, lt_top_iff_ne_top.mpr hane⟩

/-- A frame `L` is fit if and only if every closed sublocale equals its $\mathfrak{o}$-closure:
`∀ a : L, Sublocale.oClosure (Sublocale.closedSublocale a) = Sublocale.closedSublocale a`. -/
theorem isFitFrame_iff_forall_oClosure_closedSublocale_eq :
    _root_.Order.IsFitFrame L ↔
      ∀ a : L, Sublocale.oClosure (_root_.Sublocale.closedSublocale a) =
        _root_.Sublocale.closedSublocale a := by
  rw [_root_.Order.isFitFrame_iff_forall_closed_eq_sInf_open]
  refine forall_congr' fun a ↦ ?_
  have hset : {U ∈ Sublocale.openSublocaleRange L | _root_.Sublocale.closedSublocale a ≤ U} =
      {U : _root_.Sublocale L |
        (∃ c : L, U = _root_.Sublocale.openSublocale c) ∧
          _root_.Sublocale.closedSublocale a ≤ U} := by
    ext U; simp [Sublocale.mem_openSublocaleRange_iff, eq_comm]
  rw [Sublocale.oClosure_def, hset, eq_comm]

/-- A frame `L` is fit if and only if every sublocale `S : Sublocale L` equals its
$\mathfrak{o}$-closure `Sublocale.oClosure S`. -/
theorem isFitFrame_iff_forall_oClosure_eq :
    _root_.Order.IsFitFrame L ↔ ∀ S : _root_.Sublocale L, Sublocale.oClosure S = S where
  mp hfit S := by
    obtain ⟨𝒪, h𝒪, heq⟩ := _root_.Order.isFitFrame_iff_forall_sublocale_eq_sInf_open.mp hfit S
    refine le_antisymm ?_ (Sublocale.le_oClosure S)
    calc Sublocale.oClosure S
      _ ≤ sInf 𝒪 := sInf_le_sInf fun U hU ↦
        ⟨let ⟨c, hc⟩ := h𝒪 U hU; ⟨c, hc.symm⟩, heq ▸ sInf_le hU⟩
      _ = S := heq.symm
  mpr hall := isFitFrame_iff_forall_oClosure_closedSublocale_eq.mpr fun a ↦
    hall (_root_.Sublocale.closedSublocale a)

end SeparationIffs

section SeparationTFAE

/-- Equivalence of the three sublocale characterizations of subfit frames:
1. `Order.IsSubfitFrame L`;
2. every open sublocale of `L` is a join of closed sublocales;
3. every proper sublocale `S ≠ ⊤` is contained in a proper open sublocale. -/
theorem subfitFrame_sublocale_tfae (L : Type*) [_root_.Order.Frame L] :
    List.TFAE [_root_.Order.IsSubfitFrame L,
      ∀ a : L, ∃ 𝒞 : Set (_root_.Sublocale L),
        (∀ C ∈ 𝒞, ∃ c : L, C = _root_.Sublocale.closedSublocale c) ∧
        _root_.Sublocale.openSublocale a = sSup 𝒞,
      ∀ S : _root_.Sublocale L, S ≠ ⊤ →
        ∃ a : L, S ≤ _root_.Sublocale.openSublocale a ∧ _root_.Sublocale.openSublocale a < ⊤] := by
  have h12 : _root_.Order.IsSubfitFrame L ↔
      ∀ a : L, ∃ 𝒞 : Set (_root_.Sublocale L),
        (∀ C ∈ 𝒞, ∃ c : L, C = _root_.Sublocale.closedSublocale c) ∧
        _root_.Sublocale.openSublocale a = sSup 𝒞 := by
    rw [_root_.Order.isSubfitFrame_iff_forall_open_eq_sSup_closed]
    refine ⟨fun h a ↦ ⟨{S : _root_.Sublocale L |
      (∃ c : L, S = _root_.Sublocale.closedSublocale c) ∧
        S ≤ _root_.Sublocale.openSublocale a},
      fun _ hC ↦ hC.1, h a⟩, fun h a ↦ ?_⟩
    obtain ⟨𝒞, h𝒞, heq⟩ := h a
    refine le_antisymm ?_ (sSup_le fun _ hS ↦ hS.2)
    exact heq.trans_le (sSup_le_sSup fun C hC ↦ ⟨h𝒞 C hC, heq ▸ le_sSup hC⟩)
  refine List.tfae_of_forall (b := _root_.Order.IsSubfitFrame L) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact isSubfitFrame_iff_forall_ne_top_exists_openSublocale_lt_top.symm

/-- Equivalence of the three sublocale characterizations of fit frames:
1. `Order.IsFitFrame L`;
2. every closed sublocale of `L` is an intersection of open sublocales;
3. every sublocale of `L` is an intersection of open sublocales. -/
theorem fitFrame_sublocale_tfae (L : Type*) [_root_.Order.Frame L] :
    List.TFAE [_root_.Order.IsFitFrame L,
      ∀ a : L, ∃ 𝒪 : Set (_root_.Sublocale L),
        (∀ U ∈ 𝒪, ∃ c : L, U = _root_.Sublocale.openSublocale c) ∧
        _root_.Sublocale.closedSublocale a = sInf 𝒪,
      ∀ S : _root_.Sublocale L, ∃ 𝒪 : Set (_root_.Sublocale L),
        (∀ U ∈ 𝒪, ∃ c : L, U = _root_.Sublocale.openSublocale c) ∧ S = sInf 𝒪] := by
  have h12 : _root_.Order.IsFitFrame L ↔
      ∀ a : L, ∃ 𝒪 : Set (_root_.Sublocale L),
        (∀ U ∈ 𝒪, ∃ c : L, U = _root_.Sublocale.openSublocale c) ∧
        _root_.Sublocale.closedSublocale a = sInf 𝒪 := by
    rw [_root_.Order.isFitFrame_iff_forall_closed_eq_sInf_open]
    refine ⟨fun h a ↦ ⟨{U : _root_.Sublocale L |
      (∃ c : L, U = _root_.Sublocale.openSublocale c) ∧
        _root_.Sublocale.closedSublocale a ≤ U},
      fun _ hU ↦ hU.1, h a⟩, fun h a ↦ ?_⟩
    obtain ⟨𝒪, h𝒪, heq⟩ := h a
    refine le_antisymm (le_sInf fun _ hU ↦ hU.2) ?_
    calc sInf {U : _root_.Sublocale L |
          (∃ c : L, U = _root_.Sublocale.openSublocale c) ∧
            _root_.Sublocale.closedSublocale a ≤ U}
      _ ≤ sInf 𝒪 := sInf_le_sInf fun U hU ↦ ⟨h𝒪 U hU, heq ▸ sInf_le hU⟩
      _ = _root_.Sublocale.closedSublocale a := heq.symm
  refine List.tfae_of_forall (b := _root_.Order.IsFitFrame L) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact _root_.Order.isFitFrame_iff_forall_sublocale_eq_sInf_open.symm

/-- Equivalence of the operator characterizations of subfit frames via `cInterior` and `oClosure`:
`IsSubfitFrame L`, `∀ a, cInterior (openSublocale a) = openSublocale a`, and
`∀ S, oClosure S = ⊤ ↔ S = ⊤`. -/
theorem subfitFrame_cInterior_oClosure_tfae (L : Type*) [_root_.Order.Frame L] :
    List.TFAE [_root_.Order.IsSubfitFrame L,
      ∀ a : L, Sublocale.cInterior (_root_.Sublocale.openSublocale a) =
        _root_.Sublocale.openSublocale a,
      ∀ S : _root_.Sublocale L, Sublocale.oClosure S = ⊤ ↔ S = ⊤] := by
  refine List.tfae_of_forall (b := _root_.Order.IsSubfitFrame L) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSubfitFrame_iff_forall_cInterior_openSublocale_eq.symm
  · exact isSubfitFrame_iff_forall_oClosure_eq_top_iff.symm

/-- Equivalence of the operator characterizations of fit frames via `oClosure`: `IsFitFrame L`,
`∀ a, oClosure (closedSublocale a) = closedSublocale a`, and `∀ S, oClosure S = S`. -/
theorem fitFrame_oClosure_tfae (L : Type*) [_root_.Order.Frame L] :
    List.TFAE [_root_.Order.IsFitFrame L,
      ∀ a : L, Sublocale.oClosure (_root_.Sublocale.closedSublocale a) =
        _root_.Sublocale.closedSublocale a,
      ∀ S : _root_.Sublocale L, Sublocale.oClosure S = S] := by
  refine List.tfae_of_forall (b := _root_.Order.IsFitFrame L) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isFitFrame_iff_forall_oClosure_closedSublocale_eq.symm
  · exact isFitFrame_iff_forall_oClosure_eq.symm

end SeparationTFAE
end Order

/-! ### Finite-frame evaluations and counterexamples on `Bool` and `Fin 3` -/

namespace Sublocale

open _root_.Sublocale

section FiniteFrameExamples

/-- On the two-element Boolean frame `Bool`, every open sublocale equals its
$\mathfrak{c}$-interior. -/
theorem cInterior_openSublocale_bool (a : Bool) :
    cInterior (openSublocale a) = openSublocale a :=
  Order.isSubfitFrame_iff_forall_cInterior_openSublocale_eq.mp _root_.Order.isSubfitFrame_bool a

/-- On the two-element Boolean frame `Bool`, every sublocale equals its $\mathfrak{o}$-closure. -/
theorem oClosure_eq_bool (S : _root_.Sublocale Bool) : oClosure S = S :=
  Order.isFitFrame_iff_forall_oClosure_eq.mp _root_.Order.isFitFrame_bool S

/-- On the three-element linear frame `Fin 3`, the $\mathfrak{c}$-interior of `openSublocale 1`
collapses to `⊥`. -/
theorem cInterior_openSublocale_one_fin_three :
    cInterior (openSublocale (1 : Fin 3)) = ⊥ := by
  refine le_bot_iff.mp (sSup_le ?_)
  rintro _ ⟨⟨c, rfl⟩, hc⟩
  have hsup : c ⊔ (1 : Fin 3) = ⊤ := closedSublocale_le_openSublocale_iff.mp hc
  fin_cases c
  · exact absurd hsup (by decide)
  · exact absurd hsup (by decide)
  · exact closedSublocale_top.le

/-- On the three-element linear frame `Fin 3`, `cInterior (openSublocale 1) ≠ openSublocale 1`. -/
theorem cInterior_openSublocale_one_ne_fin_three :
    cInterior (openSublocale (1 : Fin 3)) ≠ openSublocale 1 := by
  rw [cInterior_openSublocale_one_fin_three]
  intro h
  have hmem : (0 : Fin 3) ∈ openSublocale (1 : Fin 3) := by rw [mem_openSublocale_iff]; decide
  rw [← h, mem_bot_iff] at hmem
  exact absurd hmem (by decide)

/-- On `Fin 3`, `closedSublocale 1` is a proper sublocale (`closedSublocale 1 ≠ ⊤`). -/
theorem closedSublocale_one_ne_top_fin_three :
    closedSublocale (1 : Fin 3) ≠ ⊤ := fun h ↦ by
  have hmem : (0 : Fin 3) ∈ closedSublocale (1 : Fin 3) := h.symm ▸ mem_top 0
  rw [mem_closedSublocale_iff] at hmem
  exact absurd hmem (by decide)

/-- On `Fin 3`, the $\mathfrak{o}$-closure of the proper sublocale `closedSublocale 1` is `⊤`. -/
theorem oClosure_closedSublocale_one_fin_three :
    oClosure (closedSublocale (1 : Fin 3)) = ⊤ := by
  refine top_unique (le_sInf ?_)
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  have hsup : (1 : Fin 3) ⊔ a = ⊤ := closedSublocale_le_openSublocale_iff.mp ha
  fin_cases a
  · exact absurd hsup (by decide)
  · exact absurd hsup (by decide)
  · exact openSublocale_top.ge

/-- On the three-element linear frame `Fin 3`, `oClosure (closedSublocale 1) ≠ closedSublocale 1`.
-/
theorem oClosure_closedSublocale_one_ne_fin_three :
    oClosure (closedSublocale (1 : Fin 3)) ≠ closedSublocale 1 := by
  rw [oClosure_closedSublocale_one_fin_three]
  exact closedSublocale_one_ne_top_fin_three.symm

end FiniteFrameExamples
end Sublocale

end PaperLib
