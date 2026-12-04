/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.LocallyFinite
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Circle

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pointed Simplicial Circle and Locally Finite Simplicial Sets

This module bridges pointed simplicial sets (`TauCeti.PointedSSet`) and the pointed simplicial
circle (`TauCeti.PointedSSet.circle`, underlying `SSet.S1`) with combinatorial local finiteness
(`SSet.LocallyFinite`), local compactness of geometric realization, and properness of canonical
nondegenerate cell covers. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.SimplicialSet.PointedLocallyFinite`: pointed local finiteness of a
  pointed simplicial set `X`, defined as local finiteness of `X.right`.
- `PaperLib.AlgebraicTopology.SimplicialSet.simplicialPointedHomEquiv`: hom-set equivalence induced
  by `TauCeti.PointedSSet.simplicialPointedEquivalence`.
- `PaperLib.AlgebraicTopology.SimplicialSet.nonDegenerateOrderEmbeddingOfMono`: order embedding
  `X.N ↪o Y.N` on nondegenerate simplices induced by a monomorphism `f : X ⟶ Y`.
- `PaperLib.AlgebraicTopology.SimplicialSet.basepointSubcomplex`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedSubcomplex`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedSubcomplexIncl`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedBasepointSubcomplex`: basepoint subcomplex and
  canonically pointed subcomplexes containing the `0`-dimensional basepoint.
- `PaperLib.AlgebraicTopology.SimplicialSet.pointedIntervalConst`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedCircleConst`,
  `PaperLib.AlgebraicTopology.SimplicialSet.toSimplicialPointedCircleHomEquiv`: constant based maps
  and universal descent equivalence for `TauCeti.PointedSSet.toSimplicialPointed.obj circle`.
- `PaperLib.AlgebraicTopology.SimplicialSet.pointedNerveDiscreteNat`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedNerveNat`: pointed nerves separating finiteness
  from pointed local finiteness.

## Main results

- `PaperLib.AlgebraicTopology.SimplicialSet.pointedLocallyFinite_tfae`: six-way characterization of
  pointed local finiteness combining upper intervals, vertex stars, local compactness of
  `|X.right|`, and properness of canonical nondegenerate cell covers.
- `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_of_iso`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedLocallyFinite_of_iso`,
  `PaperLib.AlgebraicTopology.SimplicialSet.unitIso_hom_app_point`,
  `PaperLib.AlgebraicTopology.SimplicialSet.unitIso_inv_app_point`,
  `PaperLib.AlgebraicTopology.SimplicialSet.counitIso_hom_app_point`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedLocallyFinite_iff_roundtrip`: isomorphism
  invariance, basepoint preservation, and transfer across
  `TauCeti.PointedSSet.simplicialPointedEquivalence`.
- `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_of_mono`,
  `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_subcomplex_hereditary`,
  `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_iSup_subcomplex_iff`,
  `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_sup_subcomplex_iff`: hereditary local
  finiteness along monomorphisms, subcomplexes, and finite suprema.
- `PaperLib.AlgebraicTopology.SimplicialSet.finite_simplicialCircle`,
  `PaperLib.AlgebraicTopology.SimplicialSet.locallyFinite_simplicialCircle`,
  `PaperLib.AlgebraicTopology.SimplicialSet.simplicialCircle_isPointedLocallyFinite`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedInterval_isPointedLocallyFinite`: finiteness,
  local finiteness, local compactness, and proper covers of `SSet.S1` and
  `TauCeti.PointedSSet.circle`.
- `PaperLib.AlgebraicTopology.SimplicialSet.s1_desc_comp`,
  `PaperLib.AlgebraicTopology.SimplicialSet.circleDesc_app_point`,
  `PaperLib.AlgebraicTopology.SimplicialSet.circleDesc_comp`,
  `PaperLib.AlgebraicTopology.SimplicialSet.circleDesc_unique`,
  `PaperLib.AlgebraicTopology.SimplicialSet.pointedCircleConst_app`: unpointed and based universal
  descent properties out of `SSet.S1` and `TauCeti.PointedSSet.circle`.
- `PaperLib.AlgebraicTopology.SimplicialSet.pointedLocallyFinite_pointedNerveDiscreteNat`,
  `PaperLib.AlgebraicTopology.SimplicialSet.not_finite_pointedNerveDiscreteNat`,
  `PaperLib.AlgebraicTopology.SimplicialSet.not_pointedLocallyFinite_pointedNerveNat`: separation
  between finiteness, pointed local finiteness, and arbitrary pointed simplicial sets.

## References

* [R. Fritsch and R. A. Piccinini, *Cellular Structures in Topology*][fritsch-piccinini1990]
  (1990), Cambridge Studies in Advanced Mathematics, Cambridge University Press, Theorem 1.5.16 and
  Chapter 4, §4.3, doi:10.1017/CBO9780511983948.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Modern Birkhäuser Classics, Birkhäuser Verlag, Basel, Chapter I, §§1–3, ISBN 978-3-0346-0188-7,
  MR2840650, doi:10.1007/978-3-0346-0189-4.

## Tags

pointed simplicial set, simplicial circle, locally finite simplicial set, geometric realization,
proper map, local compactness, subcomplex
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.SimplicialSet

universe u

open CategoryTheory Limits Opposite Set Topology
open TauCeti (PointedSSet)
open scoped Simplicial

/-! ## Section 1: Pointed local finiteness, isomorphism invariance, and carrier roundtrips -/

/-- A pointed simplicial set `X` is *pointed locally finite* when `X.right` is locally finite. -/
def PointedLocallyFinite (X : PointedSSet.{u}) : Prop :=
  X.right.LocallyFinite

/-- Definitional characterization of `PointedLocallyFinite`. -/
theorem pointedLocallyFinite_def (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔ X.right.LocallyFinite := Iff.rfl

/-- `PointedLocallyFinite` in terms of finiteness of principal upper sets in `X.right.N`. -/
theorem pointedLocallyFinite_iff_forall_Ici (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔ ∀ t : X.right.N, (Set.Ici t).Finite :=
  SSet.locallyFinite_def X.right

/-- `PointedLocallyFinite X` holds iff the geometric realization `|X.right|` is locally compact. -/
theorem pointedLocallyFinite_iff_locallyCompactSpace (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔ LocallyCompactSpace |X.right| :=
  (SSet.locallyCompactSpace_toTop_iff_locallyFinite X.right).symm

/-- `PointedLocallyFinite X` holds iff the standard-simplex cover of `|X.right|` is proper. -/
theorem pointedLocallyFinite_iff_isProperMap_stdCover (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔ IsProperMap (SSet.nonDegenerateStdCover X.right) :=
  (SSet.isProperMap_nonDegenerateStdCover_iff_locallyFinite X.right).symm

/-- `PointedLocallyFinite X` holds iff the monogenous-subcomplex cover of `|X.right|` is proper. -/
theorem pointedLocallyFinite_iff_isProperMap_subcomplexCover (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔ IsProperMap (SSet.nonDegenerateSubcomplexCover X.right) :=
  (SSet.isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite X.right).symm

/-- Six-way equivalence for `PointedLocallyFinite X` combining combinatorial upper intervals,
vertex stars, local compactness of `|X.right|`, and properness of both nondegenerate covers. -/
theorem pointedLocallyFinite_tfae (X : PointedSSet.{u}) :
    List.TFAE
      [ PointedLocallyFinite X,
        ∀ t : X.right.N, (Set.Ici t).Finite,
        ∀ v : X.right _⦋0⦌,
          (Set.ofPred fun s : X.right.N ↦ v ∈ s.subcomplex.obj (op ⦋0⦌)).Finite,
        LocallyCompactSpace |X.right|,
        IsProperMap (SSet.nonDegenerateStdCover X.right),
        IsProperMap (SSet.nonDegenerateSubcomplexCover X.right) ] := by
  have htfae := SSet.locallyFinite_tfae X.right
  tfae_have 1 ↔ 2 := pointedLocallyFinite_iff_forall_Ici X
  tfae_have 1 ↔ 3 := htfae.out 1 2
  tfae_have 1 ↔ 4 := pointedLocallyFinite_iff_locallyCompactSpace X
  tfae_have 1 ↔ 5 := pointedLocallyFinite_iff_isProperMap_stdCover X
  tfae_have 1 ↔ 6 := pointedLocallyFinite_iff_isProperMap_subcomplexCover X
  tfae_finish

/-- Every pointed simplicial set with finite underlying simplicial set is pointed locally finite. -/
theorem pointedLocallyFinite_of_finite (X : PointedSSet.{u}) [X.right.Finite] :
    PointedLocallyFinite X := SSet.LocallyFinite.of_finite X.right

/-- Pointed local finiteness of `Under.mk p` reduces to `SSet.LocallyFinite` of its target. -/
theorem pointedLocallyFinite_mk {X : SSet.{u}} (p : Δ[0] ⟶ X) :
    PointedLocallyFinite (Under.mk p) ↔ X.LocallyFinite := Iff.rfl

/-- Local finiteness of simplicial sets is invariant under isomorphism. -/
theorem locallyFinite_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.LocallyFinite] : Y.LocallyFinite := by
  refine ⟨fun t ↦ ?_⟩
  let φ : Y.N ≃o X.N := SSet.N.orderIsoOfIso e.symm
  exact (((SSet.locallyFinite_def X).1 inferInstance (φ t)).preimage
    φ.injective.injOn).subset fun s hs ↦ φ.monotone hs

/-- Isomorphic simplicial sets have equivalent local finiteness. -/
theorem locallyFinite_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    X.LocallyFinite ↔ Y.LocallyFinite :=
  ⟨fun h ↦ @locallyFinite_of_iso X Y e h, fun h ↦ @locallyFinite_of_iso Y X e.symm h⟩

/-- Pointed local finiteness is invariant under isomorphism in `TauCeti.PointedSSet`. -/
theorem pointedLocallyFinite_of_iso {X Y : PointedSSet.{u}} (e : X ≅ Y)
    (hX : PointedLocallyFinite X) : PointedLocallyFinite Y :=
  @locallyFinite_of_iso X.right Y.right ((Under.forget (Δ[0] : SSet.{u})).mapIso e) hX

/-- Isomorphic pointed simplicial sets have equivalent pointed local finiteness. -/
theorem pointedLocallyFinite_iff_of_iso {X Y : PointedSSet.{u}} (e : X ≅ Y) :
    PointedLocallyFinite X ↔ PointedLocallyFinite Y :=
  ⟨pointedLocallyFinite_of_iso e, pointedLocallyFinite_of_iso e.symm⟩

/-- Conjugating `fromSimplicialPointed.map (toSimplicialPointed.map f)` by `unitIso` recovers `f`
for every morphism `f : X ⟶ Y` of pointed simplicial sets. -/
@[scoped simp]
theorem toFromSimplicialPointed_roundtrip_simp {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    PointedSSet.unitIso.hom.app X ≫
      PointedSSet.fromSimplicialPointed.map (PointedSSet.toSimplicialPointed.map f) ≫
      PointedSSet.unitIso.inv.app Y = f := by
  have hnat := PointedSSet.unitIso.hom.naturality f
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]; exact Category.comp_id f

/-- Conjugating `toSimplicialPointed.map (fromSimplicialPointed.map f)` by `counitIso` recovers
`f` for every morphism `f : X ⟶ Y` of simplicial pointed types. -/
@[scoped simp]
theorem fromToSimplicialPointed_roundtrip_simp {X Y : SimplicialObject Pointed.{u}} (f : X ⟶ Y) :
    PointedSSet.counitIso.inv.app X ≫
      PointedSSet.toSimplicialPointed.map (PointedSSet.fromSimplicialPointed.map f) ≫
      PointedSSet.counitIso.hom.app Y = f := by
  have hnat := PointedSSet.counitIso.inv.naturality f
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id f

/-- Evaluating `unitIso.hom` on `X.point n` gives the basepoint of the roundtripped carrier. -/
theorem unitIso_hom_app_point (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.unitIso.hom.app X).right.app n (X.point n) =
      (PointedSSet.fromSimplicialPointed.obj (PointedSSet.toSimplicialPointed.obj X)).point n :=
  PointedSSet.app_point (PointedSSet.unitIso.hom.app X) n

/-- Evaluating `unitIso.inv` on the roundtripped basepoint recovers `X.point n`. -/
theorem unitIso_inv_app_point (X : PointedSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.unitIso.inv.app X).right.app n
      ((PointedSSet.fromSimplicialPointed.obj (PointedSSet.toSimplicialPointed.obj X)).point n) =
      X.point n :=
  PointedSSet.app_point (PointedSSet.unitIso.inv.app X) n

/-- Evaluating `counitIso.hom` preserves the degreewise basepoints of simplicial pointed types. -/
theorem counitIso_hom_app_point (Y : SimplicialObject Pointed.{u}) (n : SimplexCategoryᵒᵖ) :
    ((PointedSSet.counitIso.hom.app Y).app n).toFun
      (((PointedSSet.toSimplicialPointed.obj
        (PointedSSet.fromSimplicialPointed.obj Y)).obj n).point) = (Y.obj n).point :=
  ((PointedSSet.counitIso.hom.app Y).app n).map_point

private lemma toSimplicialPointed_map_surjective {X Y : PointedSSet.{u}}
    (g : PointedSSet.toSimplicialPointed.obj X ⟶ PointedSSet.toSimplicialPointed.obj Y) :
    ∃ f : X ⟶ Y, PointedSSet.toSimplicialPointed.map f = g := by
  have hfull : PointedSSet.toSimplicialPointed.{u}.Full := by
    rw [← PointedSSet.simplicialPointedEquivalence_functor]; infer_instance
  exact ⟨PointedSSet.toSimplicialPointed.preimage g,
    PointedSSet.toSimplicialPointed.map_preimage g⟩

/-- Equivalence of morphism sets induced by `TauCeti.PointedSSet.simplicialPointedEquivalence`. -/
def simplicialPointedHomEquiv (X Y : PointedSSet.{u}) :
    (X ⟶ Y) ≃
      (PointedSSet.toSimplicialPointed.obj X ⟶ PointedSSet.toSimplicialPointed.obj Y) where
  toFun f := PointedSSet.toSimplicialPointed.map f
  invFun g :=
    PointedSSet.unitIso.hom.app X ≫
      PointedSSet.fromSimplicialPointed.map g ≫ PointedSSet.unitIso.inv.app Y
  left_inv f := toFromSimplicialPointed_roundtrip_simp f
  right_inv g := by
    obtain ⟨f, rfl⟩ := toSimplicialPointed_map_surjective g
    dsimp only; rw [toFromSimplicialPointed_roundtrip_simp f]

/-- Forward action of `simplicialPointedHomEquiv` is `toSimplicialPointed.map`. -/
@[simp]
theorem simplicialPointedHomEquiv_apply {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    simplicialPointedHomEquiv X Y f = PointedSSet.toSimplicialPointed.map f := by rfl

/-- Inverse action of `simplicialPointedHomEquiv` conjugates `fromSimplicialPointed.map` by
`unitIso`. -/
@[simp]
theorem simplicialPointedHomEquiv_symm_apply {X Y : PointedSSet.{u}}
    (g : PointedSSet.toSimplicialPointed.obj X ⟶ PointedSSet.toSimplicialPointed.obj Y) :
    (simplicialPointedHomEquiv X Y).symm g =
      PointedSSet.unitIso.hom.app X ≫
        PointedSSet.fromSimplicialPointed.map g ≫ PointedSSet.unitIso.inv.app Y := by rfl

/-- Roundtrip invariance of `PointedLocallyFinite` along
`fromSimplicialPointed ∘ toSimplicialPointed`. -/
theorem pointedLocallyFinite_iff_roundtrip (X : PointedSSet.{u}) :
    PointedLocallyFinite X ↔
      PointedLocallyFinite
        (PointedSSet.fromSimplicialPointed.obj (PointedSSet.toSimplicialPointed.obj X)) :=
  pointedLocallyFinite_iff_of_iso (PointedSSet.unitIso.app X)

/-- `Y ⋙ forget Pointed` is locally finite iff `fromSimplicialPointed.obj Y` is pointed locally
finite. -/
theorem simplicialObjectPointed_locallyFinite_iff_from (Y : SimplicialObject Pointed.{u}) :
    SSet.LocallyFinite (Y ⋙ forget Pointed) ↔
      PointedLocallyFinite (PointedSSet.fromSimplicialPointed.obj Y) := by
  rw [pointedLocallyFinite_def, PointedSSet.fromSimplicialPointed_obj_right]

/-- `toSimplicialPointed.obj X ⋙ forget Pointed` is locally finite iff `X` is pointed locally
finite. -/
theorem toSimplicialPointed_forget_locallyFinite_iff (X : PointedSSet.{u}) :
    SSet.LocallyFinite (PointedSSet.toSimplicialPointed.obj X ⋙ forget Pointed) ↔
      PointedLocallyFinite X :=
  locallyFinite_iff_of_iso (PointedSSet.forgetIso.app X)

/-! ## Section 2: Hereditary local finiteness for monomorphisms, subcomplexes, and finite joins -/

/-- Any monomorphism `f : X ⟶ Y` induces an order embedding `X.N ↪o Y.N` on nondegenerate
simplices, sending `s` to `f.app _ s.simplex`. -/
def nonDegenerateOrderEmbeddingOfMono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : X.N ↪o Y.N where
  toFun s := SSet.N.mk (f.app _ s.simplex)
    ((SSet.nonDegenerate_iff_of_mono f s.simplex).2 s.nonDegenerate)
  inj' s₁ s₂ h := by
    apply SSet.N.subcomplex_injective
    have heq : s₁.subcomplex.image f = s₂.subcomplex.image f := by
      rw [SSet.Subcomplex.image_ofSimplex, SSet.Subcomplex.image_ofSimplex]
      exact congrArg (fun t : Y.N ↦ t.subcomplex) h
    exact le_antisymm ((SSet.Subcomplex.image_le_image_iff f).1 heq.le)
      ((SSet.Subcomplex.image_le_image_iff f).1 heq.ge)
  map_rel_iff' {s₁ s₂} := by
    rw [SSet.N.le_iff, SSet.N.le_iff]
    change SSet.Subcomplex.ofSimplex (f.app _ s₁.simplex) ≤
      SSet.Subcomplex.ofSimplex (f.app _ s₂.simplex) ↔ s₁.subcomplex ≤ s₂.subcomplex
    rw [← SSet.Subcomplex.image_ofSimplex s₁.simplex f,
      ← SSet.Subcomplex.image_ofSimplex s₂.simplex f]
    exact SSet.Subcomplex.image_le_image_iff f

/-- `nonDegenerateOrderEmbeddingOfMono` preserves simplex dimension. -/
@[simp]
theorem nonDegenerateOrderEmbeddingOfMono_dim {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (s : X.N) :
    (nonDegenerateOrderEmbeddingOfMono f s).dim = s.dim := by rfl

/-- The monogenous subcomplex of `nonDegenerateOrderEmbeddingOfMono f s` is `s.subcomplex.image f`.
-/
@[simp]
theorem nonDegenerateOrderEmbeddingOfMono_subcomplex {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (s : X.N) : (nonDegenerateOrderEmbeddingOfMono f s).subcomplex = s.subcomplex.image f :=
  (SSet.Subcomplex.image_ofSimplex s.simplex f).symm

/-- Local finiteness is hereditary along any monomorphism `f : X ⟶ Y` of simplicial sets. -/
theorem locallyFinite_of_mono {X Y : SSet.{u}} [Y.LocallyFinite] (f : X ⟶ Y) [Mono f] :
    X.LocallyFinite := by
  refine ⟨fun t ↦ ?_⟩
  let e : X.N ↪o Y.N := nonDegenerateOrderEmbeddingOfMono f
  exact (((SSet.locallyFinite_def Y).1 inferInstance (e t)).preimage
    e.injective.injOn).subset fun s hs ↦ e.monotone hs

/-- Every subcomplex `A` of a locally finite simplicial set `X` is itself locally finite. -/
theorem locallyFinite_subcomplex_hereditary {X : SSet.{u}} [X.LocallyFinite] (A : X.Subcomplex) :
    (A : SSet.{u}).LocallyFinite := locallyFinite_of_mono A.ι

/-- Every subcomplex `A` of a locally finite simplicial set `X` has locally compact realization. -/
theorem locallyCompactSpace_subcomplex_of_locallyFinite {X : SSet.{u}} [X.LocallyFinite]
    (A : X.Subcomplex) : LocallyCompactSpace |(A : SSet.{u})| :=
  (SSet.locallyCompactSpace_toTop_iff_locallyFinite (A : SSet.{u})).2
    (locallyFinite_subcomplex_hereditary A)

/-- For every subcomplex `A` of a locally finite simplicial set `X`, `nonDegenerateStdCover A`
is a proper map. -/
theorem isProperMap_nonDegenerateStdCover_subcomplex {X : SSet.{u}} [X.LocallyFinite]
    (A : X.Subcomplex) : IsProperMap (SSet.nonDegenerateStdCover (A : SSet.{u})) :=
  (SSet.isProperMap_nonDegenerateStdCover_iff_locallyFinite (A : SSet.{u})).2
    (locallyFinite_subcomplex_hereditary A)

/-- For every subcomplex `A` of a locally finite simplicial set `X`,
`nonDegenerateSubcomplexCover A` is a proper map. -/
theorem isProperMap_nonDegenerateSubcomplexCover_subcomplex {X : SSet.{u}} [X.LocallyFinite]
    (A : X.Subcomplex) : IsProperMap (SSet.nonDegenerateSubcomplexCover (A : SSet.{u})) :=
  (SSet.isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite (A : SSet.{u})).2
    (locallyFinite_subcomplex_hereditary A)

/-- Local finiteness passes downward along subcomplex inclusions `A ≤ B`. -/
theorem locallyFinite_of_subcomplex_le {X : SSet.{u}} {A B : X.Subcomplex} (hAB : A ≤ B)
    [(B : SSet.{u}).LocallyFinite] : (A : SSet.{u}).LocallyFinite :=
  locallyFinite_of_mono (SSet.Subcomplex.homOfLE hAB)

/-- The image subcomplex `SSet.Subcomplex.range f` into a locally finite target is locally finite.
-/
theorem locallyFinite_range_of_locallyFinite {X Y : SSet.{u}} [Y.LocallyFinite] (f : X ⟶ Y) :
    (SSet.Subcomplex.range f : SSet.{u}).LocallyFinite :=
  locallyFinite_subcomplex_hereditary (SSet.Subcomplex.range f)

private lemma mem_subcomplex_of_le_in_sup {X : SSet.{u}} {A B : X.Subcomplex}
    {t s : (B : SSet.{u}).N} (hts : t ≤ s) (hs : s.simplex.1 ∈ A.obj (op ⦋s.dim⦌)) :
    t.simplex.1 ∈ A.obj (op ⦋t.dim⦌) := by
  have hle_X : t.subcomplex.image B.ι ≤ s.subcomplex.image B.ι :=
    SSet.Subcomplex.image_monotone B.ι (SSet.N.le_iff.1 hts)
  rw [SSet.Subcomplex.image_ofSimplex, SSet.Subcomplex.image_ofSimplex] at hle_X
  exact (SSet.Subcomplex.ofSimplex_le_iff t.simplex.1 A).1
    (hle_X.trans ((SSet.Subcomplex.ofSimplex_le_iff s.simplex.1 A).2 hs))

/-- Any finite supremum of locally finite subcomplexes is locally finite. -/
theorem locallyFinite_iSup_subcomplex {X : SSet.{u}} {ι : Type*} [Finite ι]
    (A : ι → X.Subcomplex) (hA : ∀ i, (A i : SSet.{u}).LocallyFinite) :
    ((⨆ i, A i : X.Subcomplex) : SSet.{u}).LocallyFinite := by
  let U : X.Subcomplex := ⨆ i, A i
  refine ⟨fun t ↦ ?_⟩
  let piece (i : ι) : Set (U : SSet.{u}).N :=
    { s | s ∈ Set.Ici t ∧ s.simplex.1 ∈ (A i).obj (op ⦋s.dim⦌) }
  have hcov : Set.Ici t ⊆ ⋃ i : ι, piece i := by
    intro s hs
    have hmem : s.simplex.1 ∈ ⋃ i, (A i).obj (op ⦋s.dim⦌) := by
      simpa only [Subfunctor.iSup_obj] using s.simplex.2
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    exact Set.mem_iUnion.2 ⟨i, hs, hi⟩
  refine (Set.finite_iUnion fun i ↦ ?_).subset hcov
  by_cases ht : t.simplex.1 ∈ (A i).obj (op ⦋t.dim⦌)
  · let e : (A i : SSet.{u}).N ↪o (U : SSet.{u}).N :=
      nonDegenerateOrderEmbeddingOfMono (SSet.Subcomplex.homOfLE (le_iSup A i))
    let liftN : ∀ (x : (U : SSet.{u}).N), x.simplex.1 ∈ (A i).obj (op ⦋x.dim⦌) →
        (A i : SSet.{u}).N := fun x hx ↦
      SSet.N.mk ⟨x.simplex.1, hx⟩ (by
        have h1 := x.nonDegenerate; rw [SSet.Subcomplex.mem_nonDegenerate_iff] at h1 ⊢; exact h1)
    have hlift : ∀ x hx, e (liftN x hx) = x := fun _ _ ↦
      (SSet.N.ext_iff _ _).2 ((SSet.S.ext_iff' _ _).2 ⟨rfl, Subtype.ext rfl⟩)
    let ti := liftN t ht
    have hsub_img : piece i ⊆ e '' Set.Ici ti := by
      rintro s ⟨hts, hs⟩
      exact ⟨liftN s hs, by change ti ≤ liftN s hs; rw [← e.le_iff_le, hlift, hlift]; exact hts,
        hlift s hs⟩
    exact (((SSet.locallyFinite_def (A i : SSet.{u})).1 (hA i) ti).image e).subset hsub_img
  · have hempty : piece i = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro s ⟨hts, hs⟩
      exact ht (mem_subcomplex_of_le_in_sup hts hs)
    rw [hempty]; exact Set.finite_empty

/-- A finite supremum of subcomplexes is locally finite iff each summand is locally finite. -/
theorem locallyFinite_iSup_subcomplex_iff {X : SSet.{u}} {ι : Type*} [Finite ι]
    (A : ι → X.Subcomplex) :
    ((⨆ i, A i : X.Subcomplex) : SSet.{u}).LocallyFinite ↔ ∀ i, (A i : SSet.{u}).LocallyFinite :=
  ⟨fun h i ↦ @locallyFinite_of_subcomplex_le X (A i) (⨆ j, A j) (le_iSup A i) h,
    locallyFinite_iSup_subcomplex A⟩

/-- The binary union `A ⊔ B` of two locally finite subcomplexes is locally finite. -/
theorem locallyFinite_sup_subcomplex {X : SSet.{u}} (A B : X.Subcomplex)
    [(A : SSet.{u}).LocallyFinite] [(B : SSet.{u}).LocallyFinite] :
    ((A ⊔ B : X.Subcomplex) : SSet.{u}).LocallyFinite := by
  have heq : A ⊔ B = ⨆ b : Bool, cond b A B :=
    le_antisymm (sup_le (le_iSup (fun b : Bool ↦ cond b A B) true)
        (le_iSup (fun b : Bool ↦ cond b A B) false))
      (iSup_le fun b ↦ by cases b <;> [exact le_sup_right; exact le_sup_left])
  rw [heq]
  exact locallyFinite_iSup_subcomplex (fun b : Bool ↦ cond b A B) fun b ↦ by
    cases b <;> dsimp only [cond] <;> exact inferInstance

/-- The binary union `A ⊔ B` is locally finite iff both `A` and `B` are locally finite. -/
theorem locallyFinite_sup_subcomplex_iff {X : SSet.{u}} (A B : X.Subcomplex) :
    ((A ⊔ B : X.Subcomplex) : SSet.{u}).LocallyFinite ↔
      (A : SSet.{u}).LocallyFinite ∧ (B : SSet.{u}).LocallyFinite :=
  ⟨fun h ↦ ⟨@locallyFinite_of_subcomplex_le X A (A ⊔ B) le_sup_left h,
      @locallyFinite_of_subcomplex_le X B (A ⊔ B) le_sup_right h⟩,
    fun ⟨hA, hB⟩ ↦ @locallyFinite_sup_subcomplex X A B hA hB⟩

/-- The canonical basepoint subcomplex of `X`, generated by `X.point (op ⦋0⦌)`. -/
def basepointSubcomplex (X : PointedSSet.{u}) : X.right.Subcomplex :=
  SSet.Subcomplex.ofSimplex (X.point (op ⦋0⦌))

/-- The `0`-dimensional basepoint lies in `basepointSubcomplex X`. -/
theorem mem_basepointSubcomplex (X : PointedSSet.{u}) :
    X.point (op ⦋0⦌) ∈ (basepointSubcomplex X).obj (op ⦋0⦌) :=
  SSet.Subcomplex.mem_ofSimplex_obj (X.point (op ⦋0⦌))

/-- `basepointSubcomplex X` coincides with the range of `X.hom : Δ[0] ⟶ X.right`. -/
theorem basepointSubcomplex_eq_range (X : PointedSSet.{u}) :
    basepointSubcomplex X = SSet.Subcomplex.range X.hom := by
  rw [SSet.Subcomplex.range_eq_ofSimplex, basepointSubcomplex]
  exact congrArg SSet.Subcomplex.ofSimplex (PointedSSet.hom_app X (op ⦋0⦌) _).symm

/-- A subcomplex `A` contains `range X.hom` iff it contains `X.point (op ⦋0⦌)`. -/
theorem range_hom_le_iff_mem_point (X : PointedSSet.{u}) (A : X.right.Subcomplex) :
    SSet.Subcomplex.range X.hom ≤ A ↔ X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌) := by
  rw [← basepointSubcomplex_eq_range, basepointSubcomplex, SSet.Subcomplex.ofSimplex_le_iff]

/-- If `A` contains `X.point (op ⦋0⦌)`, then `A` contains `X.point n` in all degrees. -/
theorem mem_obj_point_of_mem_zero {X : PointedSSet.{u}} {A : X.right.Subcomplex}
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) (n : SimplexCategoryᵒᵖ) : X.point n ∈ A.obj n :=
  (Subfunctor.le_def _ _).1 ((range_hom_le_iff_mem_point X A).2 hA) n
    ⟨SSet.stdSimplex.const 0 0 n, PointedSSet.hom_app X n _⟩

/-- A subcomplex `A` containing `X.point (op ⦋0⦌)` as a pointed simplicial set. Its underlying
simplicial set is definitionally `A`. -/
abbrev pointedSubcomplex {X : PointedSSet.{u}} (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) : PointedSSet.{u} :=
  Under.mk (SSet.Subcomplex.lift X.hom ((range_hom_le_iff_mem_point X A).2 hA))

/-- The canonical based inclusion `pointedSubcomplex A hA ⟶ X`. -/
def pointedSubcomplexIncl {X : PointedSSet.{u}} (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) : pointedSubcomplex A hA ⟶ X :=
  Under.homMk A.ι (SSet.Subcomplex.lift_ι X.hom ((range_hom_le_iff_mem_point X A).2 hA))

/-- The underlying map of `pointedSubcomplexIncl A hA` is `A.ι`. -/
@[simp]
theorem pointedSubcomplexIncl_right {X : PointedSSet.{u}} (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) : (pointedSubcomplexIncl A hA).right = A.ι := by
  rfl

/-- In every degree, the basepoint of `pointedSubcomplex A hA` coerces to `X.point n`. -/
theorem pointedSubcomplex_point_val {X : PointedSSet.{u}} (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    ((pointedSubcomplex A hA).point n).1 = X.point n := by
  have h := PointedSSet.app_point (pointedSubcomplexIncl A hA) n
  rw [pointedSubcomplexIncl_right] at h; exact h

/-- The underlying map of `pointedSubcomplexIncl A hA` is a monomorphism. -/
theorem mono_pointedSubcomplexIncl_right {X : PointedSSet.{u}} (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) : Mono (pointedSubcomplexIncl A hA).right := by
  rw [pointedSubcomplexIncl_right]; infer_instance

/-- Pointed local finiteness is hereditary along based maps with monic underlying morphism. -/
theorem pointedLocallyFinite_of_mono {X Y : PointedSSet.{u}} (f : X ⟶ Y) [Mono f.right]
    (hY : PointedLocallyFinite Y) : PointedLocallyFinite X :=
  @locallyFinite_of_mono X.right Y.right hY f.right _

/-- Every pointed subcomplex of a pointed locally finite simplicial set is pointed locally
finite. -/
theorem pointedLocallyFinite_pointedSubcomplex {X : PointedSSet.{u}}
    (hX : PointedLocallyFinite X) (A : X.right.Subcomplex)
    (hA : X.point (op ⦋0⦌) ∈ A.obj (op ⦋0⦌)) : PointedLocallyFinite (pointedSubcomplex A hA) :=
  @locallyFinite_subcomplex_hereditary X.right hX A

/-- The basepoint subcomplex `basepointSubcomplex X` is always finite. -/
theorem finite_basepointSubcomplex (X : PointedSSet.{u}) :
    (basepointSubcomplex X : SSet.{u}).Finite := by
  dsimp only [basepointSubcomplex]; infer_instance

/-- The basepoint subcomplex `basepointSubcomplex X` is always locally finite. -/
theorem locallyFinite_basepointSubcomplex (X : PointedSSet.{u}) :
    (basepointSubcomplex X : SSet.{u}).LocallyFinite :=
  @SSet.LocallyFinite.of_finite _ (finite_basepointSubcomplex X)

/-- The basepoint subcomplex of `X` equipped with its canonical pointing. -/
abbrev pointedBasepointSubcomplex (X : PointedSSet.{u}) : PointedSSet.{u} :=
  pointedSubcomplex (basepointSubcomplex X) (mem_basepointSubcomplex X)

/-- `pointedBasepointSubcomplex X` is always pointed locally finite. -/
theorem pointedLocallyFinite_pointedBasepointSubcomplex (X : PointedSSet.{u}) :
    PointedLocallyFinite (pointedBasepointSubcomplex X) := locallyFinite_basepointSubcomplex X

/-! ## Section 3: Simplicial circle local finiteness, universal descent, and witnesses -/

/-- The simplicial circle `SSet.S1` is a finite simplicial set, as a quotient of `Δ[1]`. -/
theorem finite_simplicialCircle : (SSet.S1).Finite := SSet.finite_of_epi TauCeti.SSet.S1.quotient

/-- The simplicial circle `SSet.S1` is locally finite. -/
theorem locallyFinite_simplicialCircle : (SSet.S1).LocallyFinite :=
  @SSet.LocallyFinite.of_finite SSet.S1 finite_simplicialCircle

/-- The geometric realization `|SSet.S1|` is locally compact. -/
theorem locallyCompactSpace_simplicialCircle : LocallyCompactSpace |SSet.S1| :=
  (SSet.locallyCompactSpace_toTop_iff_locallyFinite SSet.S1).2 locallyFinite_simplicialCircle

/-- The standard-simplex cover of `|SSet.S1|` is a proper map. -/
theorem isProperMap_nonDegenerateStdCover_simplicialCircle :
    IsProperMap (SSet.nonDegenerateStdCover SSet.S1) :=
  (SSet.isProperMap_nonDegenerateStdCover_iff_locallyFinite SSet.S1).2
    locallyFinite_simplicialCircle

/-- The monogenous-subcomplex cover of `|SSet.S1|` is a proper map. -/
theorem isProperMap_nonDegenerateSubcomplexCover_simplicialCircle :
    IsProperMap (SSet.nonDegenerateSubcomplexCover SSet.S1) :=
  (SSet.isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite SSet.S1).2
    locallyFinite_simplicialCircle

/-- The pointed simplicial circle `TauCeti.PointedSSet.circle` is pointed locally finite. -/
theorem simplicialCircle_isPointedLocallyFinite : PointedLocallyFinite PointedSSet.circle :=
  locallyFinite_simplicialCircle

/-- The pointed simplicial interval `TauCeti.PointedSSet.interval` is pointed locally finite. -/
theorem pointedInterval_isPointedLocallyFinite : PointedLocallyFinite PointedSSet.interval :=
  SSet.LocallyFinite.of_finite (Δ[1] : SSet.{0})

/-- Postcomposing `TauCeti.SSet.S1.desc f h` with `g : X ⟶ Y` agrees with descending `f ≫ g`. -/
@[reassoc]
theorem s1_desc_comp {X Y : SSet.{0}} (f : Δ[1] ⟶ X)
    (h : SSet.stdSimplex.δ 0 ≫ f = SSet.stdSimplex.δ 1 ≫ f) (g : X ⟶ Y) :
    TauCeti.SSet.S1.desc f h ≫ g =
      TauCeti.SSet.S1.desc (f ≫ g) (by rw [← Category.assoc, h, Category.assoc]) := by
  apply TauCeti.SSet.S1.hom_ext; simp only [← Category.assoc, TauCeti.SSet.S1.quotient_desc]

/-- Evaluating an unpointed circle descent on `TauCeti.SSet.S1.basepoint` recovers `δ 0 ≫ f`. -/
@[reassoc]
theorem s1_basepoint_comp_desc {X : SSet.{0}} (f : Δ[1] ⟶ X)
    (h : SSet.stdSimplex.δ 0 ≫ f = SSet.stdSimplex.δ 1 ≫ f) :
    TauCeti.SSet.S1.basepoint ≫ TauCeti.SSet.S1.desc f h = SSet.stdSimplex.δ 0 ≫ f := by
  rw [← TauCeti.SSet.S1.δ_quotient 0, Category.assoc, TauCeti.SSet.S1.quotient_desc]

/-- Descending `TauCeti.SSet.S1.quotient` gives the identity morphism on `SSet.S1`. -/
theorem s1_desc_quotient :
    TauCeti.SSet.S1.desc TauCeti.SSet.S1.quotient
      (by rw [TauCeti.SSet.S1.δ_quotient 0, TauCeti.SSet.S1.δ_quotient 1]) = 𝟙 SSet.S1 := by
  apply TauCeti.SSet.S1.hom_ext; rw [TauCeti.SSet.S1.quotient_desc, Category.comp_id]

/-- For any pushout cocone `s` for `TauCeti.SSet.S1.isPushout`, its colimit descent agrees with
`TauCeti.SSet.S1.desc s.inl`. -/
theorem s1_isPushout_desc_eq
    (s : PushoutCocone (SSet.boundary 1).ι TauCeti.SSet.S1.boundaryCollapse)
    (h : SSet.stdSimplex.δ 0 ≫ s.inl = SSet.stdSimplex.δ 1 ≫ s.inl) :
    TauCeti.SSet.S1.isPushout.isColimit.desc s = TauCeti.SSet.S1.desc s.inl h := by
  apply TauCeti.SSet.S1.hom_ext
  have hfac : TauCeti.SSet.S1.quotient ≫ TauCeti.SSet.S1.isPushout.isColimit.desc s = s.inl :=
    TauCeti.SSet.S1.isPushout.isColimit.fac s WalkingSpan.left
  rw [hfac, TauCeti.SSet.S1.quotient_desc]

/-- Any based circle descent `circleDesc f h` preserves basepoints in every degree. -/
theorem circleDesc_app_point {X : PointedSSet.{0}} (f : PointedSSet.interval ⟶ X)
    (h : SSet.stdSimplex.δ 1 ≫ f.right = X.hom) (n : SimplexCategoryᵒᵖ) :
    (PointedSSet.circleDesc f h).right.app n (PointedSSet.circle.point n) = X.point n :=
  PointedSSet.app_point (PointedSSet.circleDesc f h) n

/-- Postcomposing `circleDesc f h` with `g : X ⟶ Y` agrees with descending `f ≫ g`. -/
@[reassoc]
theorem circleDesc_comp {X Y : PointedSSet.{0}} (f : PointedSSet.interval ⟶ X)
    (h : SSet.stdSimplex.δ 1 ≫ f.right = X.hom) (g : X ⟶ Y) :
    PointedSSet.circleDesc f h ≫ g =
      PointedSSet.circleDesc (f ≫ g) (by rw [Under.comp_right, ← Category.assoc, h,
        Under.w g]) := by
  apply PointedSSet.circleHom_ext
  rw [← Category.assoc, PointedSSet.circleQuotient_circleDesc,
    PointedSSet.circleQuotient_circleDesc]

/-- Uniqueness of based descent out of `TauCeti.PointedSSet.circle`. -/
theorem circleDesc_unique {X : PointedSSet.{0}} (f : PointedSSet.interval ⟶ X)
    (h : SSet.stdSimplex.δ 1 ≫ f.right = X.hom) (g : PointedSSet.circle ⟶ X)
    (hg : PointedSSet.circleQuotient ≫ g = f) : g = PointedSSet.circleDesc f h := by
  apply PointedSSet.circleHom_ext; rw [hg, PointedSSet.circleQuotient_circleDesc]

/-- Descending `TauCeti.PointedSSet.circleQuotient` recovers `𝟙 TauCeti.PointedSSet.circle`. -/
theorem circleDesc_circleQuotient :
    PointedSSet.circleDesc PointedSSet.circleQuotient
      (by rw [PointedSSet.circleQuotient_right, TauCeti.SSet.S1.δ_quotient 1]; rfl) =
      𝟙 PointedSSet.circle :=
  (circleDesc_unique _ _ (𝟙 PointedSSet.circle) (Category.comp_id _)).symm

/-- `circleHomEquiv` sends the identity loop on `circle` to `circleQuotient`. -/
theorem circleHomEquiv_id_val :
    (PointedSSet.circleHomEquiv PointedSSet.circle (𝟙 PointedSSet.circle)).1 =
      PointedSSet.circleQuotient := by
  rw [PointedSSet.circleHomEquiv_apply, Category.comp_id]

private lemma δ_comp_terminal_hom (X : PointedSSet.{0}) (i : Fin 2) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ X.hom = X.hom := by
  rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
    (SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[0]), Category.id_comp]

/-- The constant based morphism from `TauCeti.PointedSSet.interval` to `X`. -/
def pointedIntervalConst (X : PointedSSet.{0}) : PointedSSet.interval ⟶ X :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ X.hom) (δ_comp_terminal_hom X 0)

private lemma pointedIntervalConst_right (X : PointedSSet.{0}) :
    (pointedIntervalConst X).right = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ X.hom := by
  rfl

/-- The constant based loop from `TauCeti.PointedSSet.circle` to `X`, via `circleDesc`. -/
def pointedCircleConst (X : PointedSSet.{0}) : PointedSSet.circle ⟶ X :=
  PointedSSet.circleDesc (pointedIntervalConst X)
    (by rw [pointedIntervalConst_right]; exact δ_comp_terminal_hom X 1)

/-- The underlying morphism of `pointedCircleConst X` factors through the terminal `0`-simplex. -/
theorem pointedCircleConst_right (X : PointedSSet.{0}) :
    (pointedCircleConst X).right = SSet.stdSimplex.isTerminalObj₀.from SSet.S1 ≫ X.hom := by
  apply TauCeti.SSet.S1.hom_ext
  have hq : TauCeti.SSet.S1.quotient ≫ (pointedCircleConst X).right =
      (pointedIntervalConst X).right := by
    rw [pointedCircleConst, PointedSSet.circleDesc_right, TauCeti.SSet.S1.quotient_desc]
  rw [hq, pointedIntervalConst_right, ← Category.assoc]
  exact congrArg (· ≫ X.hom) <| SSet.stdSimplex.isTerminalObj₀.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (TauCeti.SSet.S1.quotient ≫ SSet.stdSimplex.isTerminalObj₀.from SSet.S1)

/-- In every degree, `pointedCircleConst X` sends every simplex of `SSet.S1` to `X.point n`. -/
theorem pointedCircleConst_app (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ) (x : SSet.S1.obj n) :
    (pointedCircleConst X).right.app n x = X.point n := by
  rw [pointedCircleConst_right, NatTrans.comp_app, types_comp_apply, PointedSSet.hom_app]

/-- `pointedCircleConst` is natural with respect to postcomposition with any based morphism. -/
@[simp, reassoc]
theorem pointedCircleConst_comp {X Y : PointedSSet.{0}} (g : X ⟶ Y) :
    pointedCircleConst X ≫ g = pointedCircleConst Y := by
  apply Under.UnderMorphism.ext
  rw [Under.comp_right, pointedCircleConst_right, pointedCircleConst_right, Category.assoc,
    Under.w g]

/-- Transporting `circleDesc f h` along `toSimplicialPointed` preserves the degreewise basepoint
in `SimplicialObject Pointed`. -/
theorem toSimplicialPointed_circleDesc_app_point {X : PointedSSet.{0}}
    (f : PointedSSet.interval ⟶ X) (h : SSet.stdSimplex.δ 1 ≫ f.right = X.hom)
    (n : SimplexCategoryᵒᵖ) :
    ((PointedSSet.toSimplicialPointed.map (PointedSSet.circleDesc f h)).app n).toFun
      ((PointedSSet.toSimplicialPointed.obj PointedSSet.circle).obj n).point =
      ((PointedSSet.toSimplicialPointed.obj X).obj n).point :=
  ((PointedSSet.toSimplicialPointed.map (PointedSSet.circleDesc f h)).app n).map_point

/-- Equivalence identifying morphisms out of `toSimplicialPointed.obj circle` in
`SimplicialObject Pointed` with based interval maps collapsing `δ 1` to the basepoint. -/
def toSimplicialPointedCircleHomEquiv (X : PointedSSet.{0}) :
    (PointedSSet.toSimplicialPointed.obj PointedSSet.circle ⟶
      PointedSSet.toSimplicialPointed.obj X) ≃
      { f : PointedSSet.interval ⟶ X // SSet.stdSimplex.δ 1 ≫ f.right = X.hom } :=
  (simplicialPointedHomEquiv PointedSSet.circle X).symm.trans (PointedSSet.circleHomEquiv X)

/-- Inverse action of `toSimplicialPointedCircleHomEquiv` applies `toSimplicialPointed.map` to
`circleDesc`. -/
@[simp]
theorem toSimplicialPointedCircleHomEquiv_symm_apply (X : PointedSSet.{0})
    (f : { f : PointedSSet.interval ⟶ X // SSet.stdSimplex.δ 1 ≫ f.right = X.hom }) :
    (toSimplicialPointedCircleHomEquiv X).symm f =
      PointedSSet.toSimplicialPointed.map (PointedSSet.circleDesc f.1 f.2) := by
  rw [toSimplicialPointedCircleHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    PointedSSet.circleHomEquiv_symm_apply, simplicialPointedHomEquiv_apply]

-- Non-vacuity witness for the pointed simplicial circle bridge: the identity loop
-- `𝟙 TauCeti.PointedSSet.circle` arises via `circleDesc`, preserves basepoints in all degrees,
-- and `TauCeti.PointedSSet.circle` is pointed locally finite with locally compact realization.
example :
    ∃ (f : PointedSSet.interval ⟶ PointedSSet.circle)
      (h : SSet.stdSimplex.δ 1 ≫ f.right = PointedSSet.circle.hom),
      PointedSSet.circleDesc f h = 𝟙 PointedSSet.circle ∧
      (∀ n : SimplexCategoryᵒᵖ,
        (PointedSSet.circleDesc f h).right.app n (PointedSSet.circle.point n) =
        PointedSSet.circle.point n) ∧
      PointedLocallyFinite PointedSSet.circle ∧
      LocallyCompactSpace |SSet.S1| :=
  ⟨PointedSSet.circleQuotient,
    by rw [PointedSSet.circleQuotient_right, TauCeti.SSet.S1.δ_quotient 1]; rfl,
    circleDesc_circleQuotient,
    fun n ↦ circleDesc_app_point PointedSSet.circleQuotient _ n,
    simplicialCircle_isPointedLocallyFinite,
    locallyCompactSpace_simplicialCircle⟩

/-- The nerve of the discrete category on `ULift ℕ`, pointed at vertex `0`. -/
abbrev pointedNerveDiscreteNat : PointedSSet.{u} :=
  Under.mk (SSet.const (X := Δ[0]) (Y := nerve (Discrete (ULift.{u} ℕ)))
    (ComposableArrows.mk₀ (Discrete.mk (ULift.up 0))))

/-- The nerve of the linear order `ULift ℕ`, pointed at vertex `0`. -/
abbrev pointedNerveNat : PointedSSet.{u} :=
  Under.mk (SSet.const (X := Δ[0]) (Y := nerve (ULift.{u} ℕ)) (ComposableArrows.mk₀ (ULift.up 0)))

/-- `pointedNerveDiscreteNat` is pointed locally finite. -/
theorem pointedLocallyFinite_pointedNerveDiscreteNat :
    PointedLocallyFinite pointedNerveDiscreteNat.{u} :=
  SSet.instLocallyFiniteNerveDiscrete (ULift.{u} ℕ)

/-- The underlying simplicial set of `pointedNerveDiscreteNat` is not finite. -/
theorem not_finite_pointedNerveDiscreteNat : ¬ pointedNerveDiscreteNat.{u}.right.Finite :=
  SSet.not_finite_nerve_discrete_nat

/-- `pointedNerveNat` is not pointed locally finite. -/
theorem not_pointedLocallyFinite_pointedNerveNat : ¬ PointedLocallyFinite pointedNerveNat.{u} :=
  SSet.not_locallyFinite_nerve_nat

-- Separation witness showing pointed local finiteness strictly sits between finiteness and
-- arbitrary pointed simplicial sets.
example :
    PointedLocallyFinite pointedNerveDiscreteNat.{u} ∧
      ¬ pointedNerveDiscreteNat.{u}.right.Finite ∧
      ¬ PointedLocallyFinite pointedNerveNat.{u} :=
  ⟨pointedLocallyFinite_pointedNerveDiscreteNat, not_finite_pointedNerveDiscreteNat,
    not_pointedLocallyFinite_pointedNerveNat⟩

end PaperLib.AlgebraicTopology.SimplicialSet
