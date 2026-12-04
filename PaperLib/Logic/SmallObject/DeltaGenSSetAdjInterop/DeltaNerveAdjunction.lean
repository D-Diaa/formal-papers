/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.LocallyFinite
public import PaperLib.AlgebraicTopology.SimplicialSet.PosetFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic

/-!
# Pointed and Locally Finite Delta-Generated Nerve Adjunction Bridge

Transports `SSet.toDeltaGeneratedAdj`, `CategoryTheory.nerve.orderComplexStratum`,
`CategoryTheory.nerve.stratumContinuousMap`, `PartOrd.nerveToDeltaGenerated`, and
`SSet.FilteredSimplex` onto pointed simplicial sets (`TauCeti.PointedSSet`) and locally finite
simplicial sets (`SSet.LocallyFinite`):

1. **Adjunction triangles and pointed lift**: triangle identities, unit/counit comparisons with
   `sSetTopAdj`, native pointed delta-generated spaces
   `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.PointedDeltaGenerated`, pointed functors
   `pointedToDeltaGenerated ⊣ pointedDeltaGeneratedToSSet`, and the local-finiteness /
   local-compactness / proper-cover equivalences on `SSet.toDeltaGenerated`.
2. **Colimit, nerve-colimit, pushout, and retract preservation**: preservation of arbitrary
   colimits and limits by the unpointed and pointed adjoints, nerve colimit preservation
   (`PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGenerated_preservesColimits_nerve`),
   pushout and isomorphism preservation, retract preservation, and retract heredity of
   `SSet.LocallyFinite`
   (`PaperLib.AlgebraicTopology.PointedKanDeltaInterop.locallyFinite_of_retract_delta`).
3. **Poset-stratum filtration monotonicity and filtered-simplex transport**: sublevel and upper
   strata in `Realization (orderComplex P)` and `|nerve P|`, openness of upper strata, vertex
   evaluation, threshold monotonicity, support monotonicity, order-map naturality, and covariant
   pushforward `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.filteredSimplexMap` preserving
   `IsAdmissible` and `IsStrictlyAdmissible`.
4. **Concrete evaluations on finite linear orders**: explicit retract, local finiteness, strict
   stratum inclusion, and strict admissibility evaluations on `Fin 2` and `Fin 3` along
   `Fin.castSucc`.

## Main definitions

- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.PointedDeltaGenerated`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGenerated`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedDeltaGeneratedToSSet`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGeneratedHomEquiv`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGeneratedAdj`: pointed
  delta-generated spaces and the pointed realization–singular adjunction.
- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGeneratedNerveColimit`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGeneratedMapIso`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGeneratedMapRetract`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.deltaGeneratedToSSetMapRetract`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGeneratedMapRetract`: nerve
  colimit cocones, isomorphism preservation, and retract preservation witnesses.
- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.orderComplexSublevelStratum`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.orderComplexUpperStratum`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.nerveSublevelStratum`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.nerveUpperStratum`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.filteredSimplexMap`: poset-stratum
  filtrations and covariant pushforward of filtered simplices.

## Main results

- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGeneratedAdj_left_triangle`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGeneratedAdj_right_triangle`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGeneratedAdj_left_triangle`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedToDeltaGeneratedAdj_right_triangle`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop`
  (`locallyFinite_iff_locallyCompactSpace_toDeltaGenerated`): triangle identities and
  local-finiteness / local-compactness equivalences.
- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGenerated_preservesColimits_nerve`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.toDeltaGenerated_preservesPushout`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.locallyCompactSpace_of_continuous_retract`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.locallyFinite_of_retract`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.locallyFinite_of_retract_delta`:
  colimit, pushout, and retract-heredity results.
- `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.orderComplexUpperStratum_isOpen`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.nerveUpperStratum_isOpen`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.orderComplexStratum_monotone_inclusion`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.orderComplexStratum_orderComplexMap`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.isAdmissible_filteredSimplexMap`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.isStrictlyAdmissible_filteredSimplexMap`:
  openness, monotonicity, naturality, and admissibility preservation.

## References

* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics **43**,
  Springer-Verlag, Berlin-New York, Ch. II, §3, MR223432.
* [R. Fritsch and R. Piccinini, *Cellular Structures in Topology*][fritsch-piccinini1990] (1990),
  Cambridge University Press, Ch. 3–4, doi:10.1017/cbo9780511983948.
* [P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. I, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7, MR2840650.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 4, ISBN
  048680903X.

## Tags

simplicial set, delta-generated space, nerve, adjunction, locally finite, order complex
-/

public section

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite Set Topology

namespace PaperLib.AlgebraicTopology.PointedKanDeltaInterop

/-! ### 1. Adjunction Triangle Identities, Pointed Lift, and Local Finiteness -/

section AdjunctionBridge

/-- Evaluating `SSet.toDeltaGeneratedAdj.homEquiv` reduces to `sSetTopAdj.homEquiv`. -/
theorem toDeltaGeneratedAdj_homEquiv_apply (X : SSet.{u}) (T : DeltaGenerated.{u})
    (f : SSet.toDeltaGenerated.obj X ⟶ T) :
    SSet.toDeltaGeneratedAdj.homEquiv X T f = sSetTopAdj.homEquiv X T.obj f.hom :=
  rfl

/-- Evaluating `(SSet.toDeltaGeneratedAdj.homEquiv X T).symm` on underlying continuous maps
reduces to `(sSetTopAdj.homEquiv X T.obj).symm`. -/
theorem toDeltaGeneratedAdj_homEquiv_symm_hom (X : SSet.{u}) (T : DeltaGenerated.{u})
    (g : X ⟶ DeltaGenerated.toSSet.obj T) :
    ((SSet.toDeltaGeneratedAdj.homEquiv X T).symm g).hom =
      (sSetTopAdj.homEquiv X T.obj).symm g := by
  have hEq : SSet.toDeltaGeneratedAdj.homEquiv X T
      ((SSet.toDeltaGeneratedAdj.homEquiv X T).symm g) = g :=
    (SSet.toDeltaGeneratedAdj.homEquiv X T).apply_symm_apply g
  rw [toDeltaGeneratedAdj_homEquiv_apply] at hEq
  exact ((sSetTopAdj.homEquiv X T.obj).eq_symm_apply).mpr hEq

/-- The unit component of `SSet.toDeltaGeneratedAdj` agrees with that of `sSetTopAdj`. -/
@[simp]
theorem toDeltaGeneratedAdj_unit_app (X : SSet.{u}) :
    SSet.toDeltaGeneratedAdj.unit.app X = sSetTopAdj.unit.app X := by
  rw [← SSet.toDeltaGeneratedAdj.homEquiv_id X, ← sSetTopAdj.homEquiv_id X]
  rfl

/-- The underlying map of `SSet.toDeltaGeneratedAdj.counit.app T` agrees with
`sSetTopAdj.counit.app T.obj`. -/
@[simp]
theorem toDeltaGeneratedAdj_counit_app_hom (T : DeltaGenerated.{u}) :
    (SSet.toDeltaGeneratedAdj.counit.app T).hom = sSetTopAdj.counit.app T.obj := by
  rw [← SSet.toDeltaGeneratedAdj.homEquiv_symm_id T, ← sSetTopAdj.homEquiv_symm_id T.obj,
    toDeltaGeneratedAdj_homEquiv_symm_hom]
  rfl

/-- Explicit left triangle identity for `SSet.toDeltaGeneratedAdj`. -/
theorem toDeltaGeneratedAdj_left_triangle (X : SSet.{u}) :
    SSet.toDeltaGenerated.map (SSet.toDeltaGeneratedAdj.unit.app X) ≫
      SSet.toDeltaGeneratedAdj.counit.app (SSet.toDeltaGenerated.obj X) =
      𝟙 (SSet.toDeltaGenerated.obj X) :=
  SSet.toDeltaGeneratedAdj.left_triangle_components X

/-- Explicit right triangle identity for `SSet.toDeltaGeneratedAdj`. -/
theorem toDeltaGeneratedAdj_right_triangle (T : DeltaGenerated.{u}) :
    SSet.toDeltaGeneratedAdj.unit.app (DeltaGenerated.toSSet.obj T) ≫
      DeltaGenerated.toSSet.map (SSet.toDeltaGeneratedAdj.counit.app T) =
      𝟙 (DeltaGenerated.toSSet.obj T) :=
  SSet.toDeltaGeneratedAdj.right_triangle_components T

/-- Expresses `SSet.toDeltaGeneratedAdj.homEquiv` via the unit and `DeltaGenerated.toSSet`. -/
theorem toDeltaGeneratedAdj_homEquiv_eq_unit_comp (X : SSet.{u}) (T : DeltaGenerated.{u})
    (f : SSet.toDeltaGenerated.obj X ⟶ T) :
    SSet.toDeltaGeneratedAdj.homEquiv X T f =
      SSet.toDeltaGeneratedAdj.unit.app X ≫ DeltaGenerated.toSSet.map f :=
  SSet.toDeltaGeneratedAdj.homEquiv_unit X T f

/-- Expresses `(SSet.toDeltaGeneratedAdj.homEquiv X T).symm` via `SSet.toDeltaGenerated` and the
counit. -/
theorem toDeltaGeneratedAdj_homEquiv_symm_eq_comp_counit (X : SSet.{u}) (T : DeltaGenerated.{u})
    (g : X ⟶ DeltaGenerated.toSSet.obj T) :
    (SSet.toDeltaGeneratedAdj.homEquiv X T).symm g =
      SSet.toDeltaGenerated.map g ≫ SSet.toDeltaGeneratedAdj.counit.app T :=
  SSet.toDeltaGeneratedAdj.homEquiv_counit X T g

/-- Pointed delta-generated spaces as the native undercategory `Under (toDeltaGenerated Δ[0])`. -/
abbrev PointedDeltaGenerated : Type (u + 1) :=
  CategoryTheory.Under (SSet.toDeltaGenerated.obj (Δ[0] : SSet.{u}))

/-- Geometric realization functor `TauCeti.PointedSSet.{u} ⥤ PointedDeltaGenerated.{u}`. -/
@[expose]
def pointedToDeltaGenerated : TauCeti.PointedSSet.{u} ⥤ PointedDeltaGenerated.{u} where
  obj X := Under.mk (SSet.toDeltaGenerated.map X.hom)
  map f := Under.homMk (SSet.toDeltaGenerated.map f.right) (by
    apply ObjectProperty.hom_ext
    simp [← Functor.map_comp, Under.w])
  map_id X := by
    apply Under.UnderMorphism.ext
    apply ObjectProperty.hom_ext
    simp
  map_comp f g := by
    apply Under.UnderMorphism.ext
    apply ObjectProperty.hom_ext
    simp

/-- Underlying delta-generated space of `pointedToDeltaGenerated.obj X`. -/
@[simp]
theorem pointedToDeltaGenerated_obj_right (X : TauCeti.PointedSSet.{u}) :
    (pointedToDeltaGenerated.obj X).right = SSet.toDeltaGenerated.obj X.right :=
  rfl

/-- Basepoint morphism of `pointedToDeltaGenerated.obj X`. -/
@[simp]
theorem pointedToDeltaGenerated_obj_hom (X : TauCeti.PointedSSet.{u}) :
    (pointedToDeltaGenerated.obj X).hom = SSet.toDeltaGenerated.map X.hom :=
  rfl

/-- Underlying morphism of `pointedToDeltaGenerated.map f`. -/
@[simp]
theorem pointedToDeltaGenerated_map_right {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y) :
    (pointedToDeltaGenerated.map f).right = SSet.toDeltaGenerated.map f.right :=
  rfl

/-- Singular simplicial set functor `PointedDeltaGenerated.{u} ⥤ TauCeti.PointedSSet.{u}`. -/
@[expose]
def pointedDeltaGeneratedToSSet : PointedDeltaGenerated.{u} ⥤ TauCeti.PointedSSet.{u} where
  obj T :=
    Under.mk (SSet.toDeltaGeneratedAdj.unit.app (Δ[0] : SSet.{u}) ≫ DeltaGenerated.toSSet.map T.hom)
  map f := Under.homMk (DeltaGenerated.toSSet.map f.right) (by
    dsimp only [Under.mk_hom]
    rw [Category.assoc, ← Functor.map_comp, Under.w])
  map_id T := by
    apply Under.UnderMorphism.ext
    simp
  map_comp f g := by
    apply Under.UnderMorphism.ext
    simp

/-- Underlying simplicial set of `pointedDeltaGeneratedToSSet.obj T`. -/
@[simp]
theorem pointedDeltaGeneratedToSSet_obj_right (T : PointedDeltaGenerated.{u}) :
    (pointedDeltaGeneratedToSSet.obj T).right = DeltaGenerated.toSSet.obj T.right :=
  rfl

/-- Basepoint morphism of `pointedDeltaGeneratedToSSet.obj T`. -/
@[simp]
theorem pointedDeltaGeneratedToSSet_obj_hom (T : PointedDeltaGenerated.{u}) :
    (pointedDeltaGeneratedToSSet.obj T).hom =
      SSet.toDeltaGeneratedAdj.unit.app (Δ[0] : SSet.{u}) ≫ DeltaGenerated.toSSet.map T.hom :=
  rfl

/-- Underlying morphism of `pointedDeltaGeneratedToSSet.map f`. -/
@[simp]
theorem pointedDeltaGeneratedToSSet_map_right {T₁ T₂ : PointedDeltaGenerated.{u}} (f : T₁ ⟶ T₂) :
    (pointedDeltaGeneratedToSSet.map f).right = DeltaGenerated.toSSet.map f.right :=
  rfl

/-- Natural hom-set equivalence lifting `SSet.toDeltaGeneratedAdj.homEquiv` to pointed objects. -/
@[expose]
def pointedToDeltaGeneratedHomEquiv (X : TauCeti.PointedSSet.{u}) (T : PointedDeltaGenerated.{u}) :
    (pointedToDeltaGenerated.obj X ⟶ T) ≃ (X ⟶ pointedDeltaGeneratedToSSet.obj T) where
  toFun f :=
    Under.homMk (SSet.toDeltaGeneratedAdj.homEquiv X.right T.right f.right) (by
      have hnat := SSet.toDeltaGeneratedAdj.homEquiv_naturality_left X.hom f.right
      have hw : SSet.toDeltaGenerated.map X.hom ≫ f.right = T.hom := f.w
      change X.hom ≫ SSet.toDeltaGeneratedAdj.homEquiv X.right T.right f.right =
        SSet.toDeltaGeneratedAdj.unit.app (Δ[0] : SSet.{u}) ≫ DeltaGenerated.toSSet.map T.hom
      rw [← hnat, hw, SSet.toDeltaGeneratedAdj.homEquiv_unit])
  invFun g :=
    Under.homMk ((SSet.toDeltaGeneratedAdj.homEquiv X.right T.right).symm g.right) (by
      let g' : X.right ⟶ DeltaGenerated.toSSet.obj T.right := g.right
      have hnat := SSet.toDeltaGeneratedAdj.homEquiv_naturality_left_symm X.hom g'
      have hw : X.hom ≫ g' =
          SSet.toDeltaGeneratedAdj.homEquiv (Δ[0] : SSet.{u}) T.right T.hom := by
        rw [SSet.toDeltaGeneratedAdj.homEquiv_unit]
        exact g.w
      change SSet.toDeltaGenerated.map X.hom ≫
          (SSet.toDeltaGeneratedAdj.homEquiv X.right T.right).symm g' = T.hom
      rw [← hnat, hw, Equiv.symm_apply_apply])
  left_inv f := by
    apply Under.UnderMorphism.ext
    exact (SSet.toDeltaGeneratedAdj.homEquiv X.right T.right).symm_apply_apply f.right
  right_inv g := by
    apply Under.UnderMorphism.ext
    exact (SSet.toDeltaGeneratedAdj.homEquiv X.right T.right).apply_symm_apply g.right

/-- Underlying morphism of `pointedToDeltaGeneratedHomEquiv`. -/
@[simp]
theorem pointedToDeltaGeneratedHomEquiv_right (X : TauCeti.PointedSSet.{u})
    (T : PointedDeltaGenerated.{u}) (f : pointedToDeltaGenerated.obj X ⟶ T) :
    (pointedToDeltaGeneratedHomEquiv X T f).right =
      SSet.toDeltaGeneratedAdj.homEquiv X.right T.right f.right :=
  rfl

/-- Underlying morphism of `(pointedToDeltaGeneratedHomEquiv X T).symm`. -/
@[simp]
theorem pointedToDeltaGeneratedHomEquiv_symm_right (X : TauCeti.PointedSSet.{u})
    (T : PointedDeltaGenerated.{u}) (g : X ⟶ pointedDeltaGeneratedToSSet.obj T) :
    ((pointedToDeltaGeneratedHomEquiv X T).symm g).right =
      (SSet.toDeltaGeneratedAdj.homEquiv X.right T.right).symm g.right :=
  rfl

/-- Left naturality of `(pointedToDeltaGeneratedHomEquiv _ _).symm`. -/
theorem pointedToDeltaGeneratedHomEquiv_naturality_left_symm
    {X' X : TauCeti.PointedSSet.{u}} {T : PointedDeltaGenerated.{u}}
    (h : X' ⟶ X) (g : X ⟶ pointedDeltaGeneratedToSSet.obj T) :
    (pointedToDeltaGeneratedHomEquiv X' T).symm (h ≫ g) =
      pointedToDeltaGenerated.map h ≫ (pointedToDeltaGeneratedHomEquiv X T).symm g := by
  apply Under.UnderMorphism.ext
  simpa [pointedToDeltaGeneratedHomEquiv_symm_right] using
    SSet.toDeltaGeneratedAdj.homEquiv_naturality_left_symm h.right g.right

/-- Right naturality of `pointedToDeltaGeneratedHomEquiv`. -/
theorem pointedToDeltaGeneratedHomEquiv_naturality_right
    {X : TauCeti.PointedSSet.{u}} {T T' : PointedDeltaGenerated.{u}}
    (f : pointedToDeltaGenerated.obj X ⟶ T) (k : T ⟶ T') :
    pointedToDeltaGeneratedHomEquiv X T' (f ≫ k) =
      pointedToDeltaGeneratedHomEquiv X T f ≫ pointedDeltaGeneratedToSSet.map k := by
  apply Under.UnderMorphism.ext
  simpa [pointedToDeltaGeneratedHomEquiv_right] using
    SSet.toDeltaGeneratedAdj.homEquiv_naturality_right f.right k.right

/-- Pointed geometric realization–singular adjunction
`pointedToDeltaGenerated ⊣ pointedDeltaGeneratedToSSet`. -/
@[expose]
def pointedToDeltaGeneratedAdj :
    pointedToDeltaGenerated.{u} ⊣ pointedDeltaGeneratedToSSet.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pointedToDeltaGeneratedHomEquiv
      homEquiv_naturality_left_symm := fun h g ↦
        pointedToDeltaGeneratedHomEquiv_naturality_left_symm h g
      homEquiv_naturality_right := fun f k ↦
        pointedToDeltaGeneratedHomEquiv_naturality_right f k }

/-- Underlying simplicial morphism of the unit of `pointedToDeltaGeneratedAdj`. -/
@[simp]
theorem pointedToDeltaGeneratedAdj_unit_right (X : TauCeti.PointedSSet.{u}) :
    (pointedToDeltaGeneratedAdj.unit.app X).right = SSet.toDeltaGeneratedAdj.unit.app X.right := by
  rw [pointedToDeltaGeneratedAdj, Adjunction.mkOfHomEquiv_unit_app,
    pointedToDeltaGeneratedHomEquiv_right, ← SSet.toDeltaGeneratedAdj.homEquiv_id X.right]
  rfl

/-- Underlying delta-generated morphism of the counit of `pointedToDeltaGeneratedAdj`. -/
@[simp]
theorem pointedToDeltaGeneratedAdj_counit_right (T : PointedDeltaGenerated.{u}) :
    (pointedToDeltaGeneratedAdj.counit.app T).right =
      SSet.toDeltaGeneratedAdj.counit.app T.right := by
  rw [pointedToDeltaGeneratedAdj, Adjunction.mkOfHomEquiv_counit_app,
    pointedToDeltaGeneratedHomEquiv_symm_right,
    ← SSet.toDeltaGeneratedAdj.homEquiv_symm_id T.right]
  rfl

/-- Left triangle identity for `pointedToDeltaGeneratedAdj`. -/
theorem pointedToDeltaGeneratedAdj_left_triangle (X : TauCeti.PointedSSet.{u}) :
    pointedToDeltaGenerated.map (pointedToDeltaGeneratedAdj.unit.app X) ≫
      pointedToDeltaGeneratedAdj.counit.app (pointedToDeltaGenerated.obj X) =
      𝟙 (pointedToDeltaGenerated.obj X) :=
  pointedToDeltaGeneratedAdj.left_triangle_components X

/-- Right triangle identity for `pointedToDeltaGeneratedAdj`. -/
theorem pointedToDeltaGeneratedAdj_right_triangle (T : PointedDeltaGenerated.{u}) :
    pointedToDeltaGeneratedAdj.unit.app (pointedDeltaGeneratedToSSet.obj T) ≫
      pointedDeltaGeneratedToSSet.map (pointedToDeltaGeneratedAdj.counit.app T) =
      𝟙 (pointedDeltaGeneratedToSSet.obj T) :=
  pointedToDeltaGeneratedAdj.right_triangle_components T

/-- `X.LocallyFinite` is equivalent to local compactness of `(SSet.toDeltaGenerated.obj X).obj`. -/
theorem locallyFinite_iff_locallyCompactSpace_toDeltaGenerated (X : SSet.{u}) :
    X.LocallyFinite ↔ LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj :=
  (SSet.locallyCompactSpace_toTop_iff_locallyFinite X).symm

/-- Locally finite simplicial sets realize to delta-generated locally compact spaces. -/
theorem deltaGenerated_and_locallyCompactSpace_of_locallyFinite (X : SSet.{u}) [X.LocallyFinite] :
    DeltaGeneratedSpace (SSet.toDeltaGenerated.obj X).obj ∧
      LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj :=
  ⟨(SSet.toDeltaGenerated.obj X).property,
    (locallyFinite_iff_locallyCompactSpace_toDeltaGenerated X).mp inferInstance⟩

/-- Local compactness of `(SSet.toDeltaGenerated.obj X).obj` is equivalent to properness of
`SSet.nonDegenerateStdCover X`. -/
theorem locallyCompactSpace_toDeltaGenerated_iff_isProperMap_nonDegenerateStdCover (X : SSet.{u}) :
    LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj ↔
      IsProperMap (SSet.nonDegenerateStdCover X) :=
  (locallyFinite_iff_locallyCompactSpace_toDeltaGenerated X).symm.trans
    (SSet.isProperMap_nonDegenerateStdCover_iff_locallyFinite X).symm

/-- Local compactness of `(SSet.toDeltaGenerated.obj X).obj` is equivalent to properness of
`SSet.nonDegenerateSubcomplexCover X`. -/
theorem locallyCompactSpace_toDeltaGenerated_iff_isProperMap_nonDegenerateSubcomplexCover
    (X : SSet.{u}) :
    LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj ↔
      IsProperMap (SSet.nonDegenerateSubcomplexCover X) :=
  (locallyFinite_iff_locallyCompactSpace_toDeltaGenerated X).symm.trans
    (SSet.isProperMap_nonDegenerateSubcomplexCover_iff_locallyFinite X).symm

end AdjunctionBridge

/-! ### 2. Colimit, Nerve-Colimit, Pushout, and Retract Preservation -/

section ColimitAndRetractPreservation

/-- `SSet.toDeltaGenerated` preserves colimits of arbitrary size. -/
theorem toDeltaGenerated_preservesColimitsOfSize :
    Limits.PreservesColimitsOfSize.{v, w} SSet.toDeltaGenerated.{u} :=
  SSet.toDeltaGeneratedAdj.leftAdjoint_preservesColimits

/-- `SSet.toDeltaGenerated` preserves colimits of any diagram `F : J ⥤ SSet.{u}`. -/
theorem toDeltaGenerated_preservesColimit {J : Type w} [Category.{v} J] (F : J ⥤ SSet.{u}) :
    Limits.PreservesColimit F SSet.toDeltaGenerated.{u} :=
  let _ := toDeltaGenerated_preservesColimitsOfSize.{u, v, w}
  inferInstance

/-- `DeltaGenerated.toSSet` preserves limits of arbitrary size. -/
theorem deltaGeneratedToSSet_preservesLimitsOfSize :
    Limits.PreservesLimitsOfSize.{v, w} DeltaGenerated.toSSet.{u} :=
  SSet.toDeltaGeneratedAdj.rightAdjoint_preservesLimits

/-- `pointedToDeltaGenerated` preserves colimits of arbitrary size. -/
theorem pointedToDeltaGenerated_preservesColimitsOfSize :
    Limits.PreservesColimitsOfSize.{v, w} pointedToDeltaGenerated.{u} :=
  pointedToDeltaGeneratedAdj.leftAdjoint_preservesColimits

/-- `pointedDeltaGeneratedToSSet` preserves limits of arbitrary size. -/
theorem pointedDeltaGeneratedToSSet_preservesLimitsOfSize :
    Limits.PreservesLimitsOfSize.{v, w} pointedDeltaGeneratedToSSet.{u} :=
  pointedToDeltaGeneratedAdj.rightAdjoint_preservesLimits

/-- Helper constructing the colimit cocone witness in `DeltaGenerated.{u}` for nerve diagrams. -/
def toDeltaGeneratedNerveColimit {J : Type w} [Category.{v} J]
    (F : J ⥤ PartOrd.{u}) (c : Limits.Cocone (F ⋙ PartOrd.nerveFunctor.{u}))
    (hc : Limits.IsColimit c) :
    Limits.IsColimit (SSet.toDeltaGenerated.{u}.mapCocone c) :=
  let _ := toDeltaGenerated_preservesColimitsOfSize.{u, v, w}
  Limits.isColimitOfPreserves (K := F ⋙ PartOrd.nerveFunctor.{u})
    SSet.toDeltaGenerated.{u} (c := c) hc

/-- For any diagram `F : J ⥤ PartOrd.{u}` and colimit cocone `c` for `F ⋙ PartOrd.nerveFunctor`
in `SSet.{u}`, `SSet.toDeltaGenerated.mapCocone c` is a colimit cocone in `DeltaGenerated.{u}`. -/
theorem toDeltaGenerated_preservesColimits_nerve {J : Type w} [Category.{v} J]
    (F : J ⥤ PartOrd.{u}) (c : Limits.Cocone (F ⋙ PartOrd.nerveFunctor.{u}))
    (hc : Limits.IsColimit c) :
    Nonempty (Limits.IsColimit (SSet.toDeltaGenerated.{u}.mapCocone c)) :=
  ⟨toDeltaGeneratedNerveColimit F c hc⟩

/-- `SSet.toDeltaGenerated` preserves pushout squares in `SSet.{u}`. -/
theorem toDeltaGenerated_preservesPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) :
    IsPushout (SSet.toDeltaGenerated.map f) (SSet.toDeltaGenerated.map g)
      (SSet.toDeltaGenerated.map inl) (SSet.toDeltaGenerated.map inr) :=
  let _ := toDeltaGenerated_preservesColimitsOfSize.{u, 0, 0}
  h.map SSet.toDeltaGenerated.{u}

/-- `SSet.toDeltaGenerated` preserves pushout squares of poset nerves. -/
theorem toDeltaGenerated_preservesPushout_nerve {A B C D : PartOrd.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout (PartOrd.nerveFunctor.map f) (PartOrd.nerveFunctor.map g)
      (PartOrd.nerveFunctor.map inl) (PartOrd.nerveFunctor.map inr)) :
    IsPushout (SSet.toDeltaGenerated.map (PartOrd.nerveFunctor.map f))
      (SSet.toDeltaGenerated.map (PartOrd.nerveFunctor.map g))
      (SSet.toDeltaGenerated.map (PartOrd.nerveFunctor.map inl))
      (SSet.toDeltaGenerated.map (PartOrd.nerveFunctor.map inr)) :=
  toDeltaGenerated_preservesPushout h

/-- Explicit isomorphism preservation for `SSet.toDeltaGenerated`. -/
@[expose]
def toDeltaGeneratedMapIso {X Y : SSet.{u}} (e : X ≅ Y) :
    SSet.toDeltaGenerated.obj X ≅ SSet.toDeltaGenerated.obj Y :=
  SSet.toDeltaGenerated.mapIso e

/-- Forward component of `toDeltaGeneratedMapIso`. -/
@[simp]
theorem toDeltaGeneratedMapIso_hom {X Y : SSet.{u}} (e : X ≅ Y) :
    (toDeltaGeneratedMapIso e).hom = SSet.toDeltaGenerated.map e.hom :=
  rfl

/-- Inverse component of `toDeltaGeneratedMapIso`. -/
@[simp]
theorem toDeltaGeneratedMapIso_inv {X Y : SSet.{u}} (e : X ≅ Y) :
    (toDeltaGeneratedMapIso e).inv = SSet.toDeltaGenerated.map e.inv :=
  rfl

/-- `SSet.toDeltaGenerated` preserves retracts. -/
@[expose]
def toDeltaGeneratedMapRetract {X Y : SSet.{u}} (r : Retract X Y) :
    Retract (SSet.toDeltaGenerated.obj X) (SSet.toDeltaGenerated.obj Y) :=
  r.map SSet.toDeltaGenerated

/-- `DeltaGenerated.toSSet` preserves retracts. -/
@[expose]
def deltaGeneratedToSSetMapRetract {T₁ T₂ : DeltaGenerated.{u}} (r : Retract T₁ T₂) :
    Retract (DeltaGenerated.toSSet.obj T₁) (DeltaGenerated.toSSet.obj T₂) :=
  r.map DeltaGenerated.toSSet

/-- `pointedToDeltaGenerated` preserves retracts of pointed simplicial sets. -/
@[expose]
def pointedToDeltaGeneratedMapRetract {X Y : TauCeti.PointedSSet.{u}} (r : Retract X Y) :
    Retract (pointedToDeltaGenerated.obj X) (pointedToDeltaGenerated.obj Y) :=
  r.map pointedToDeltaGenerated

/-- Any continuous retract of a locally compact space is locally compact. -/
private theorem locallyCompactSpace_of_continuous_retract {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [LocallyCompactSpace β]
    (i : C(α, β)) (r : C(β, α)) (hri : ∀ x : α, r (i x) = x) :
    LocallyCompactSpace α := by
  refine LocallyCompactSpace.mk fun x U hU ↦ ?_
  have hrU : r ⁻¹' U ∈ 𝓝 (i x) := by
    have hcont : ContinuousAt r (i x) := r.continuous.continuousAt
    rw [ContinuousAt, hri x] at hcont
    exact hcont hU
  obtain ⟨K, hKnhds, hKU, hKcomp⟩ := local_compact_nhds hrU
  refine ⟨r '' K, ?_, Set.image_subset_iff.mpr hKU, hKcomp.image r.continuous⟩
  have hiK : i ⁻¹' K ∈ 𝓝 x := i.continuous.continuousAt.preimage_mem_nhds hKnhds
  exact Filter.mem_of_superset hiK fun z hz ↦ ⟨i z, hz, hri z⟩

/-- Retracts of locally finite simplicial sets remain locally finite and realize to locally
compact delta-generated spaces. -/
theorem locallyFinite_of_retract_delta {X Y : SSet.{u}} (r : Retract X Y) [Y.LocallyFinite] :
    X.LocallyFinite ∧ LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj := by
  let dr := toDeltaGeneratedMapRetract r
  have : LocallyCompactSpace (SSet.toDeltaGenerated.obj Y).obj :=
    (locallyFinite_iff_locallyCompactSpace_toDeltaGenerated Y).mp inferInstance
  have hlc : LocallyCompactSpace (SSet.toDeltaGenerated.obj X).obj :=
    locallyCompactSpace_of_continuous_retract dr.i.hom.hom dr.r.hom.hom fun x ↦
      congrArg (fun m ↦ m.hom.hom x) dr.retract
  exact ⟨(locallyFinite_iff_locallyCompactSpace_toDeltaGenerated X).mpr hlc, hlc⟩

end ColimitAndRetractPreservation

/-! ### 3. Poset-Stratum Filtration Monotonicity and Filtered-Simplex Transport -/

section PosetStratumMonotonicity

/-- Sublevel stratum `{z | orderComplexStratum P z ≤ p}` in `Realization (orderComplex P)`. -/
def orderComplexSublevelStratum (P : Type u) [PartialOrder P] (p : P) :
    Set (AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  {z | CategoryTheory.nerve.orderComplexStratum P z ≤ p}

/-- Upper stratum `{z | p ≤ orderComplexStratum P z}` in `Realization (orderComplex P)`. -/
def orderComplexUpperStratum (P : Type u) [PartialOrder P] (p : P) :
    Set (AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  {z | p ≤ CategoryTheory.nerve.orderComplexStratum P z}

/-- Sublevel stratum in `|nerve P|` cut out by `CategoryTheory.nerve.stratumContinuousMap P`. -/
def nerveSublevelStratum (P : Type u) [PartialOrder P] (p : P) : Set |CategoryTheory.nerve P| :=
  {x | Topology.WithUpperSet.ofUpperSet (CategoryTheory.nerve.stratumContinuousMap P x) ≤ p}

/-- Upper stratum in `|nerve P|` cut out by `CategoryTheory.nerve.stratumContinuousMap P`. -/
def nerveUpperStratum (P : Type u) [PartialOrder P] (p : P) : Set |CategoryTheory.nerve P| :=
  {x | p ≤ Topology.WithUpperSet.ofUpperSet (CategoryTheory.nerve.stratumContinuousMap P x)}

/-- Membership characterization for `orderComplexSublevelStratum`. -/
@[simp]
theorem mem_orderComplexSublevelStratum_iff {P : Type u} [PartialOrder P] (p : P)
    (z : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    z ∈ orderComplexSublevelStratum P p ↔ CategoryTheory.nerve.orderComplexStratum P z ≤ p :=
  Iff.rfl

/-- Membership characterization for `orderComplexUpperStratum`. -/
@[simp]
theorem mem_orderComplexUpperStratum_iff {P : Type u} [PartialOrder P] (p : P)
    (z : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    z ∈ orderComplexUpperStratum P p ↔ p ≤ CategoryTheory.nerve.orderComplexStratum P z :=
  Iff.rfl

/-- Membership characterization for `nerveSublevelStratum`. -/
@[simp]
theorem mem_nerveSublevelStratum_iff {P : Type u} [PartialOrder P] (p : P)
    (x : |CategoryTheory.nerve P|) :
    x ∈ nerveSublevelStratum P p ↔
      Topology.WithUpperSet.ofUpperSet (CategoryTheory.nerve.stratumContinuousMap P x) ≤ p :=
  Iff.rfl

/-- Membership characterization for `nerveUpperStratum`. -/
@[simp]
theorem mem_nerveUpperStratum_iff {P : Type u} [PartialOrder P] (p : P)
    (x : |CategoryTheory.nerve P|) :
    x ∈ nerveUpperStratum P p ↔
      p ≤ Topology.WithUpperSet.ofUpperSet (CategoryTheory.nerve.stratumContinuousMap P x) :=
  Iff.rfl

/-- `nerveSublevelStratum P p` pulls back `orderComplexSublevelStratum P p` along the canonical
homeomorphism `|nerve P| ≃ₜ Realization (orderComplex P)`. -/
theorem nerveSublevelStratum_eq_preimage (P : Type u) [PartialOrder P] (p : P) :
    nerveSublevelStratum P p =
      CategoryTheory.nerve.toTopOrderComplexHomeomorph P ⁻¹' orderComplexSublevelStratum P p := by
  ext x
  simp [CategoryTheory.nerve.stratumContinuousMap_apply]

/-- `nerveUpperStratum P p` pulls back `orderComplexUpperStratum P p` along the canonical
homeomorphism `|nerve P| ≃ₜ Realization (orderComplex P)`. -/
theorem nerveUpperStratum_eq_preimage (P : Type u) [PartialOrder P] (p : P) :
    nerveUpperStratum P p =
      CategoryTheory.nerve.toTopOrderComplexHomeomorph P ⁻¹' orderComplexUpperStratum P p := by
  ext x
  simp [CategoryTheory.nerve.stratumContinuousMap_apply]

/-- Every upper stratum `orderComplexUpperStratum P p` is open. -/
theorem orderComplexUpperStratum_isOpen (P : Type u) [PartialOrder P] (p : P) :
    IsOpen (orderComplexUpperStratum P p) := by
  have hU : IsOpen (Set.Ici (Topology.WithUpperSet.toUpperSet p)) := by
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    exact IsUpperSet.Ici (Topology.WithUpperSet.toUpperSet p)
  have hpre :
      orderComplexUpperStratum P p =
        CategoryTheory.nerve.orderComplexStratumContinuousMap P ⁻¹'
          Set.Ici (Topology.WithUpperSet.toUpperSet p) := by
    ext z
    simp [Topology.WithUpperSet.toUpperSet_le_iff]
  rw [hpre]
  exact hU.preimage (CategoryTheory.nerve.orderComplexStratumContinuousMap P).continuous

/-- Every upper stratum `nerveUpperStratum P p` is open in `|nerve P|`. -/
theorem nerveUpperStratum_isOpen (P : Type u) [PartialOrder P] (p : P) :
    IsOpen (nerveUpperStratum P p) := by
  rw [nerveUpperStratum_eq_preimage]
  exact (orderComplexUpperStratum_isOpen P p).preimage
    (CategoryTheory.nerve.toTopOrderComplexHomeomorph P).continuous

/-- Evaluating `orderComplexStratum` at vertex `p` returns `p`. -/
@[scoped simp]
theorem orderComplexStratum_vertex (P : Type u) [PartialOrder P] (p : P) :
    CategoryTheory.nerve.orderComplexStratum P
      (AbstractSimplicialComplex.vertex
        (TauCeti.AbstractSimplicialComplex.orderComplex P) p) = p := by
  let z := AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) p
  have hmem := CategoryTheory.nerve.orderComplexStratum_mem_support z
  rw [AbstractSimplicialComplex.support_vertex] at hmem
  exact Finset.mem_singleton.mp hmem

/-- A vertex `q` lies in `orderComplexSublevelStratum P p` iff `q ≤ p`. -/
theorem vertex_mem_orderComplexSublevelStratum_iff (P : Type u) [PartialOrder P] (p q : P) :
    AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) q ∈
      orderComplexSublevelStratum P p ↔ q ≤ p := by
  simp [orderComplexStratum_vertex]

/-- A vertex `q` lies in `orderComplexUpperStratum P p` iff `p ≤ q`. -/
theorem vertex_mem_orderComplexUpperStratum_iff (P : Type u) [PartialOrder P] (p q : P) :
    AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) q ∈
      orderComplexUpperStratum P p ↔ p ≤ q := by
  simp [orderComplexStratum_vertex]

/-- Sublevel strata of `Realization (orderComplex P)` are monotone in the threshold `p : P`. -/
@[gcongr]
theorem orderComplexStratum_monotone_inclusion {P : Type u} [PartialOrder P] {p q : P}
    (hpq : p ≤ q) :
    orderComplexSublevelStratum P p ⊆ orderComplexSublevelStratum P q :=
  fun _ hz ↦ le_trans hz hpq

/-- Upper strata of `Realization (orderComplex P)` are antitone in the threshold `p : P`. -/
@[gcongr]
theorem orderComplexUpperStratum_antitone {P : Type u} [PartialOrder P] {p q : P}
    (hpq : p ≤ q) :
    orderComplexUpperStratum P q ⊆ orderComplexUpperStratum P p :=
  fun _ hz ↦ le_trans hpq hz

/-- Sublevel strata of `|nerve P|` are monotone in the threshold `p : P`. -/
@[gcongr]
theorem nerveSublevelStratum_monotone {P : Type u} [PartialOrder P] {p q : P} (hpq : p ≤ q) :
    nerveSublevelStratum P p ⊆ nerveSublevelStratum P q :=
  fun _ hx ↦ le_trans hx hpq

/-- Support inclusion implies monotonicity of `orderComplexStratum`. -/
theorem orderComplexStratum_le_of_support_subset {P : Type u} [PartialOrder P]
    {z₁ z₂ : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)}
    (h : z₁.1.support ⊆ z₂.1.support) :
    CategoryTheory.nerve.orderComplexStratum P z₁ ≤
      CategoryTheory.nerve.orderComplexStratum P z₂ :=
  CategoryTheory.nerve.le_orderComplexStratum
    (h (CategoryTheory.nerve.orderComplexStratum_mem_support z₁))

/-- Naturality of `orderComplexStratum` along any monotone order map `f : P →o Q`. -/
theorem orderComplexStratum_orderComplexMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] (f : P →o Q)
    (z : AbstractSimplicialComplex.Realization
      (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    CategoryTheory.nerve.orderComplexStratum Q
        ((TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap z) =
      f (CategoryTheory.nerve.orderComplexStratum P z) := by
  let w := (TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap z
  have hsupp : w.1.support = z.1.support.image f := by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    simp [TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
  have hgreat : IsGreatest (w.1.support : Set Q)
      (f (CategoryTheory.nerve.orderComplexStratum P z)) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_coe, hsupp]
      exact Finset.mem_image_of_mem f (CategoryTheory.nerve.orderComplexStratum_mem_support z)
    · intro q hq
      rw [Finset.mem_coe, hsupp] at hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact f.monotone (CategoryTheory.nerve.le_orderComplexStratum hp)
  exact (CategoryTheory.nerve.isGreatest_support_orderComplexStratum w).unique hgreat

/-- Monotone maps `f : P →o Q` carry `orderComplexSublevelStratum P p` into
`orderComplexSublevelStratum Q (f p)`. -/
theorem image_orderComplexSublevelStratum_subset {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] (f : P →o Q) (p : P) :
    (TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap ''
      orderComplexSublevelStratum P p ⊆ orderComplexSublevelStratum Q (f p) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_orderComplexSublevelStratum_iff, orderComplexStratum_orderComplexMap]
  exact f.monotone hz

/-- Naturality of `CategoryTheory.nerve.stratumContinuousMap` evaluated in `Q`. -/
theorem nerveToDeltaGenerated_naturality_stratum {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (x : |CategoryTheory.nerve P|) :
    Topology.WithUpperSet.ofUpperSet
        (CategoryTheory.nerve.stratumContinuousMap Q
          (SSet.toTop.map (nerveMap f.monotone.functor) x)) =
      f (Topology.WithUpperSet.ofUpperSet (CategoryTheory.nerve.stratumContinuousMap P x)) := by
  rw [CategoryTheory.nerve.stratumContinuousMap_naturality f x,
    Preord.upperSetContinuousMap_apply, Topology.WithUpperSet.ofUpperSet_toUpperSet]

/-- Monotone maps `f : P →o Q` carry `nerveSublevelStratum P p` into
`nerveSublevelStratum Q (f p)`. -/
theorem image_nerveSublevelStratum_subset {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (p : P) :
    SSet.toTop.map (nerveMap f.monotone.functor) '' nerveSublevelStratum P p ⊆
      nerveSublevelStratum Q (f p) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_nerveSublevelStratum_iff, nerveToDeltaGenerated_naturality_stratum]
  exact f.monotone hx

/-- Covariant pushforward of a `P`-filtered `n`-simplex along `f : P →o Q`. -/
@[expose]
def filteredSimplexMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] {n : ℕ}
    (f : P →o Q) (J : SSet.FilteredSimplex P n) : SSet.FilteredSimplex Q n :=
  f.comp J

/-- Pointwise evaluation of `filteredSimplexMap`. -/
@[simp]
theorem filteredSimplexMap_apply {P Q : Type u} [PartialOrder P] [PartialOrder Q] {n : ℕ}
    (f : P →o Q) (J : SSet.FilteredSimplex P n) (i : Fin (n + 1)) :
    filteredSimplexMap f J i = f (J i) :=
  rfl

/-- Functoriality of `filteredSimplexMap` on identities. -/
@[simp]
theorem filteredSimplexMap_id {P : Type u} [PartialOrder P] {n : ℕ}
    (J : SSet.FilteredSimplex P n) :
    filteredSimplexMap OrderHom.id J = J :=
  OrderHom.id_comp J

/-- Functoriality of `filteredSimplexMap` on compositions. -/
@[simp]
theorem filteredSimplexMap_comp {P Q R : Type u} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] {n : ℕ} (g : Q →o R) (f : P →o Q) (J : SSet.FilteredSimplex P n) :
    filteredSimplexMap (g.comp f) J = filteredSimplexMap g (filteredSimplexMap f J) :=
  OrderHom.comp_assoc g f J

/-- `filteredSimplexMap f` corresponds to postcomposition with `nerveMap f.monotone.functor`. -/
theorem filteredSimplexMap_toNerve {P Q : Type u} [PartialOrder P] [PartialOrder Q] {n : ℕ}
    (f : P →o Q) (J : SSet.FilteredSimplex P n) :
    (filteredSimplexMap f J).toNerve = J.toNerve ≫ nerveMap f.monotone.functor := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hL : SSet.yonedaEquiv ((filteredSimplexMap f J).toNerve) =
      (filteredSimplexMap f J).monotone.functor :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  have hR : SSet.yonedaEquiv J.toNerve = J.monotone.functor :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  rw [hL, hR]
  rfl

/-- Every monotone map `f : P →o Q` preserves `IsAdmissible`. -/
theorem isAdmissible_filteredSimplexMap {P Q : Type u} [PartialOrder P] [PartialOrder Q] {n : ℕ}
    (f : P →o Q) {J : SSet.FilteredSimplex P n} {k : Fin (n + 1)} (h : J.IsAdmissible k) :
    (filteredSimplexMap f J).IsAdmissible k := by
  obtain ⟨i, hne, heq⟩ := h
  exact ⟨i, hne, congrArg f heq⟩

/-- Every monotone map `f : P →o Q` preserves `IsStrictlyAdmissible`. -/
theorem isStrictlyAdmissible_filteredSimplexMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {n : ℕ} (f : P →o Q) {J : SSet.FilteredSimplex P n} {k : Fin (n + 1)}
    (h : J.IsStrictlyAdmissible k) :
    (filteredSimplexMap f J).IsStrictlyAdmissible k :=
  ⟨isAdmissible_filteredSimplexMap f h.1, fun i ↦ f.monotone (h.2 i)⟩

end PosetStratumMonotonicity

/-! ### 4. Concrete Evaluations on `Fin 2` and `Fin 3` -/

section ConcreteEvaluations

/-- Canonical order-preserving inclusion `Fin.castSucc : Fin 2 →o Fin 3`. -/
@[expose]
def finTwoToFinThree : Fin 2 →o Fin 3 :=
  Fin.castSuccOrderEmb.toOrderHom

/-- Canonical order-preserving retraction `Fin 3 →o Fin 2` clamping `2` to `1`. -/
@[expose]
def finThreeToFinTwo : Fin 3 →o Fin 2 where
  toFun j := if h : j.val < 2 then ⟨j.val, h⟩ else 1
  monotone' i j hij := by
    dsimp only
    split_ifs with hi hj hj
    · exact hij
    · exact Fin.le_last _
    · exfalso
      exact Nat.not_le_of_gt (lt_of_lt_of_le hj (Nat.not_lt.mp hi)) hij
    · exact le_rfl

/-- `finThreeToFinTwo` retracts `finTwoToFinThree`. -/
theorem finThreeToFinTwo_comp_finTwoToFinThree :
    finThreeToFinTwo.comp finTwoToFinThree = OrderHom.id := by
  ext i
  fin_cases i <;> rfl

/-- Explicit retract presenting `nerve (Fin 2)` as a retract of `nerve (Fin 3)` in `SSet.{0}`. -/
@[expose]
def nerveFinTwoRetractFinThree :
    Retract (CategoryTheory.nerve (Fin 2)) (CategoryTheory.nerve (Fin 3)) where
  i := PartOrd.nerveFunctor.map (PartOrd.ofHom finTwoToFinThree)
  r := PartOrd.nerveFunctor.map (PartOrd.ofHom finThreeToFinTwo)
  retract := by
    change PartOrd.nerveFunctor.map (PartOrd.ofHom finTwoToFinThree) ≫
      PartOrd.nerveFunctor.map (PartOrd.ofHom finThreeToFinTwo) =
      𝟙 (PartOrd.nerveFunctor.obj (PartOrd.of (Fin 2)))
    rw [← PartOrd.nerveFunctor.map_comp]
    have hcomp : PartOrd.ofHom finTwoToFinThree ≫ PartOrd.ofHom finThreeToFinTwo =
        𝟙 (PartOrd.of (Fin 2)) := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp, PartOrd.nerveFunctor.map_id]

/-- `nerve (Fin 2)` is locally finite. -/
theorem locallyFinite_nerve_finTwo : (CategoryTheory.nerve (Fin 2)).LocallyFinite := by
  have : (CategoryTheory.nerve (Fin 3)).LocallyFinite :=
    SSet.LocallyFinite.of_finite (CategoryTheory.nerve (Fin 3))
  exact (locallyFinite_of_retract_delta nerveFinTwoRetractFinThree).1

/-- The delta-generated geometric realization of `nerve (Fin 2)` is locally compact. -/
theorem locallyCompactSpace_toDeltaGenerated_nerve_finTwo :
    LocallyCompactSpace (SSet.toDeltaGenerated.obj (CategoryTheory.nerve (Fin 2))).obj :=
  (locallyFinite_iff_locallyCompactSpace_toDeltaGenerated _).mp locallyFinite_nerve_finTwo

/-- On `Fin 2`, `orderComplexStratum` evaluates to `0` at vertex `0`. -/
theorem orderComplexStratum_finTwo_vertex_zero :
    CategoryTheory.nerve.orderComplexStratum (Fin 2)
      (AbstractSimplicialComplex.vertex
        (TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2)) 0) = 0 :=
  orderComplexStratum_vertex (Fin 2) 0

/-- On `Fin 2`, `orderComplexStratum` evaluates to `1` at vertex `1`. -/
theorem orderComplexStratum_finTwo_vertex_one :
    CategoryTheory.nerve.orderComplexStratum (Fin 2)
      (AbstractSimplicialComplex.vertex
        (TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2)) 1) = 1 :=
  orderComplexStratum_vertex (Fin 2) 1

/-- Strict inclusion `orderComplexSublevelStratum (Fin 2) 0 ⊂ ... 1`. -/
theorem orderComplexSublevelStratum_finTwo_ssubset :
    orderComplexSublevelStratum (Fin 2) 0 ⊂ orderComplexSublevelStratum (Fin 2) 1 := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨orderComplexStratum_monotone_inclusion (by decide : (0 : Fin 2) ≤ 1), ?_⟩
  intro hEq
  have hv1 :
      AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2)) 1 ∈
        orderComplexSublevelStratum (Fin 2) 1 :=
    (vertex_mem_orderComplexSublevelStratum_iff (Fin 2) 1 1).mpr le_rfl
  rw [← hEq, vertex_mem_orderComplexSublevelStratum_iff] at hv1
  exact absurd hv1 (by decide)

/-- Witness of strict admissibility preservation on `finTwoUpperFlag` along `finTwoToFinThree`. -/
theorem isStrictlyAdmissible_filteredSimplexMap_finTwoUpperFlag :
    (filteredSimplexMap finTwoToFinThree SSet.FilteredSimplex.finTwoUpperFlag).IsStrictlyAdmissible
      2 :=
  isStrictlyAdmissible_filteredSimplexMap finTwoToFinThree
    SSet.FilteredSimplex.isStrictlyAdmissible_finTwoUpperFlag_two

-- Sanity check: `SSet.toDeltaGenerated` preserves the colimit of the nerve pushout span
-- `Fin 2 ⟶ Fin 3` and `id : Fin 2 ⟶ Fin 2`.
example :
    Nonempty (Limits.IsColimit
      (SSet.toDeltaGenerated.{0}.mapCocone
        ((Limits.Cocone.precompose
          (Limits.spanCompIso PartOrd.nerveFunctor.{0}
            (PartOrd.ofHom finTwoToFinThree) (𝟙 (PartOrd.of (Fin 2)))).hom).obj
          (Limits.PushoutCocone.mk
            (f := PartOrd.nerveFunctor.map (PartOrd.ofHom finTwoToFinThree))
            (g := PartOrd.nerveFunctor.map (𝟙 (PartOrd.of (Fin 2))))
            (PartOrd.nerveFunctor.map (𝟙 (PartOrd.of (Fin 3))))
            (PartOrd.nerveFunctor.map (PartOrd.ofHom finTwoToFinThree))
            (by
              rw [PartOrd.nerveFunctor.map_id, PartOrd.nerveFunctor.map_id,
                Category.comp_id, Category.id_comp]))))) := by
  let f : PartOrd.of (Fin 2) ⟶ PartOrd.of (Fin 3) := PartOrd.ofHom finTwoToFinThree
  let g : PartOrd.of (Fin 2) ⟶ PartOrd.of (Fin 2) := 𝟙 (PartOrd.of (Fin 2))
  have heq : PartOrd.nerveFunctor.map f ≫ PartOrd.nerveFunctor.map (𝟙 (PartOrd.of (Fin 3))) =
      PartOrd.nerveFunctor.map g ≫ PartOrd.nerveFunctor.map f := by
    rw [PartOrd.nerveFunctor.map_id, Category.comp_id]
    simp only [g, PartOrd.nerveFunctor.map_id, Category.id_comp]
  have hsq : IsPushout (PartOrd.nerveFunctor.map f) (PartOrd.nerveFunctor.map g)
      (PartOrd.nerveFunctor.map (𝟙 (PartOrd.of (Fin 3)))) (PartOrd.nerveFunctor.map f) :=
    IsPushout.of_vert_isIso ⟨heq⟩
  have hc : Limits.IsColimit
      ((Limits.Cocone.precompose
        (Limits.spanCompIso PartOrd.nerveFunctor.{0} f g).hom).obj
        (Limits.PushoutCocone.mk
          (f := PartOrd.nerveFunctor.map f)
          (g := PartOrd.nerveFunctor.map g)
          (PartOrd.nerveFunctor.map (𝟙 (PartOrd.of (Fin 3))))
          (PartOrd.nerveFunctor.map f) heq)) :=
    (Limits.IsColimit.precomposeHomEquiv (Limits.spanCompIso PartOrd.nerveFunctor.{0} f g) _).symm
      hsq.isColimit
  exact toDeltaGenerated_preservesColimits_nerve (Limits.span f g) _ hc

end ConcreteEvaluations

end PaperLib.AlgebraicTopology.PointedKanDeltaInterop
