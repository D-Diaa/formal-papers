/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic

import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj

/-!
# Pointed Simplicial Homotopy Group Functor Bridge

This module connects `SSet.KanComplex.π` with `TauCeti.PointedSSet`, establishing functoriality,
universal descent, isomorphism and retract invariance, binary product preservation, and concrete
groupoid-nerve evaluations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedBaseVertex`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiMap`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiMapHom`: pointed homotopy groups
  and induced maps and homomorphisms.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiFunctor`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiFunctorUnitIso`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiFunctorCounitIso`: functor to
  `Pointed` and simplicial-pointed equivalence bridges.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiEquivOfIso`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiMulEquivOfIso`: equivalences and
  group isomorphisms induced by pointed isomorphisms.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedProd`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedProdFst`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedProdSnd`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedProdLift`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedProdIsLimit`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanHomotopyGroupProdEquiv`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanHomotopyGroupProdMulEquiv`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiProdEquiv`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiProdMulEquiv`: binary products of
  pointed simplicial sets and product equivalences of homotopy groups.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedStdSimplexZero`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedDiscretePUnit`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedNerveInt`: concrete terminal and
  groupoid-nerve pointed simplicial sets.

## Main results

* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanHomotopyGroup_map_id_comp`:
  functorial identity and composition laws.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPiFunctor_unitIso_counitIso_triangle`:
  triangle compatibility with `TauCeti.PointedSSet.simplicialPointedEquivalence`.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi_lift_unique`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi_lift_comp_map`: universal descent
  and naturality of lifting.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanComplex_of_iso`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanComplex_of_retract`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanHomotopyGroup_isoEquiv_pointed`:
  Kan complex closure under isomorphism and retract, pointed isomorphism invariance, and retract
  splitting.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanComplex_prod`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.kanComplex_pointedProd`: binary product
  closure for Kan complexes.
* `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi_stdSimplexZero_subsingleton`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi_discretePUnit_subsingleton`,
  `PaperLib.AlgebraicTopology.PointedKanDeltaInterop.pointedPi_nerveInt_nontrivial`: triviality
  for `Δ[0]` and discrete point nerves, and nontriviality of `π₁(Bℤ)`.

## References

* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. I, §§3, 7, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7,
  MR2840650.
* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Ch. 1, §1.1 &
  Ch. 4, §4.1, ISBN 0-521-79540-0, Zbl 1044.55001.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 3–4, ISBN
  048680903X.

## Tags

simplicial sets, Kan complex, homotopy group, pointed simplicial set, functor, binary product
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace PaperLib.AlgebraicTopology.PointedKanDeltaInterop

/-! ### Pointed base vertices, homotopy groups, and functoriality -/

/-- The distinguished `0`-simplex of a pointed simplicial set. -/
def pointedBaseVertex (X : TauCeti.PointedSSet.{u}) : X.right _⦋0⦌ := X.point (op ⦋0⦌)

/-- Unfolding lemma for `pointedBaseVertex`. -/
theorem pointedBaseVertex_def (X : TauCeti.PointedSSet.{u}) :
    pointedBaseVertex X = X.point (op ⦋0⦌) := (rfl)

/-- Base vertex of a pointed simplicial set constructed via `Under.mk p`. -/
@[simp]
theorem pointedBaseVertex_mk {X : SSet.{u}} (p : Δ[0] ⟶ X) :
    pointedBaseVertex (Under.mk p) = p.app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) := by
  rw [pointedBaseVertex_def, TauCeti.PointedSSet.point_mk]

/-- Base vertex of a simplicial set pointed via `SSet.const x`. -/
theorem pointedBaseVertex_mk_const {X : SSet.{u}} (x : X _⦋0⦌) :
    pointedBaseVertex (Under.mk (SSet.const x)) = x := by simp

/-- Every `0`-simplex of `Δ[0]` maps to `pointedBaseVertex X` under the pointing morphism. -/
theorem pointedBaseVertex_hom_app (X : TauCeti.PointedSSet.{u}) (x : Δ[0] _⦋0⦌) :
    X.hom.app (op ⦋0⦌) x = pointedBaseVertex X := by
  rw [pointedBaseVertex_def]
  exact TauCeti.PointedSSet.hom_app X (op ⦋0⦌) x

/-- Pointed morphisms preserve the distinguished `0`-simplex. -/
@[simp]
theorem map_pointedBaseVertex {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y) :
    f.right.app (op ⦋0⦌) (pointedBaseVertex X) = pointedBaseVertex Y := by
  rw [pointedBaseVertex_def, pointedBaseVertex_def]
  exact TauCeti.PointedSSet.app_point f (op ⦋0⦌)

/-- Compatibility of `pointedBaseVertex` with `TauCeti.PointedSSet.fromForgetIso`. -/
theorem fromForgetIso_pointedBaseVertex (X : SimplicialObject Pointed.{u}) :
    (TauCeti.PointedSSet.fromForgetIso.hom.app X).app (op ⦋0⦌)
      (pointedBaseVertex (TauCeti.PointedSSet.fromSimplicialPointed.obj X)) =
      (X.obj (op ⦋0⦌)).point := by
  rw [pointedBaseVertex_def]
  exact TauCeti.PointedSSet.fromForgetIso_hom_app_point X (op ⦋0⦌)

/-- The `n`-th combinatorial homotopy group (or pointed set for `n = 0`) of a pointed simplicial
set at its distinguished base vertex. -/
abbrev pointedPi (n : ℕ) (X : TauCeti.PointedSSet.{u}) : Type u :=
  SSet.KanComplex.π n X.right (pointedBaseVertex X)

/-- The basepoint `1 : pointedPi n X` is the class of the constant pointed `n`-simplex. -/
theorem pointedPi_one_def (n : ℕ) (X : TauCeti.PointedSSet.{u}) :
    (1 : pointedPi n X) = SSet.KanComplex.π.mk .const := SSet.KanComplex.π.one_def

/-- The induced map on pointed homotopy groups (or pointed sets) for a based morphism. -/
def pointedPiMap (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y) :
    pointedPi n X → pointedPi n Y := SSet.KanComplex.π.map f.right (map_pointedBaseVertex f)

/-- The induced group homomorphism on positive-degree pointed homotopy groups of Kan complexes. -/
noncomputable def pointedPiMapHom (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (f : X ⟶ Y) :
    pointedPi (n + 1) X →* pointedPi (n + 1) Y :=
  SSet.KanComplex.π.mapHom f.right (map_pointedBaseVertex f)

/-- Action of `pointedPiMap` on the class of a pointed `n`-simplex. -/
@[simp]
theorem pointedPiMap_mk (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y)
    (p : X.right.PtSimplex n (pointedBaseVertex X)) :
    pointedPiMap n f (SSet.KanComplex.π.mk p) = SSet.KanComplex.π.mk
      (p.comp (.ofSimplex₀ f.right (pointedBaseVertex X) (pointedBaseVertex Y)
        (map_pointedBaseVertex f)) (by simp)) :=
  SSet.KanComplex.π.map_mk f.right (map_pointedBaseVertex f) p

/-- Induced maps on pointed homotopy sets preserve the distinguished element `1`. -/
@[simp]
theorem pointedPiMap_one (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y) :
    pointedPiMap n f 1 = 1 := SSet.KanComplex.π.map_one f.right (map_pointedBaseVertex f)

/-- The identity morphism induces the identity map on `pointedPi n X`. -/
@[simp]
theorem pointedPiMap_id (n : ℕ) {X : TauCeti.PointedSSet.{u}} (a : pointedPi n X) :
    pointedPiMap n (𝟙 X) a = a := SSet.KanComplex.π.map_id a

/-- Composition law for `pointedPiMap`. -/
@[simp]
theorem pointedPiMap_comp (n : ℕ) {X Y Z : TauCeti.PointedSSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : pointedPi n X) :
    pointedPiMap n (f ≫ g) a = pointedPiMap n g (pointedPiMap n f a) :=
  (SSet.KanComplex.π.map_map f.right (map_pointedBaseVertex f) g.right
    (map_pointedBaseVertex g) a).symm

/-- `pointedPiMapHom` agrees pointwise with `pointedPiMap` in degree `n + 1`. -/
@[simp]
theorem pointedPiMapHom_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (f : X ⟶ Y) (a : pointedPi (n + 1) X) :
    pointedPiMapHom n f a = pointedPiMap (n + 1) f a :=
  SSet.KanComplex.π.mapHom_apply f.right (map_pointedBaseVertex f) a

/-- The identity morphism induces the identity group homomorphism on `pointedPi (n + 1) X`. -/
@[simp]
theorem pointedPiMapHom_id (n : ℕ) (X : TauCeti.PointedSSet.{u}) [SSet.KanComplex X.right] :
    pointedPiMapHom n (𝟙 X) = MonoidHom.id (pointedPi (n + 1) X) := by ext a; simp

/-- Composition law for `pointedPiMapHom`. -/
@[simp]
theorem pointedPiMapHom_comp (n : ℕ) {X Y Z : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] [SSet.KanComplex Z.right]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointedPiMapHom n (f ≫ g) = (pointedPiMapHom n g).comp (pointedPiMapHom n f) := by
  ext a; simp

/-- `pointedPiMap` in degree `n + 1` preserves group multiplication on Kan complexes. -/
@[simp]
theorem pointedPiMap_mul (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (f : X ⟶ Y) (a b : pointedPi (n + 1) X) :
    pointedPiMap (n + 1) f (a * b) = pointedPiMap (n + 1) f a * pointedPiMap (n + 1) f b :=
  SSet.KanComplex.π.map_mul f.right (map_pointedBaseVertex f) a b

/-- `pointedPiMap` in degree `n + 1` preserves group inverses on Kan complexes. -/
@[simp]
theorem pointedPiMap_inv (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (f : X ⟶ Y) (a : pointedPi (n + 1) X) :
    pointedPiMap (n + 1) f a⁻¹ = (pointedPiMap (n + 1) f a)⁻¹ := by
  simpa only [pointedPiMapHom_apply] using (pointedPiMapHom n f).map_inv a

/-- Functorial identity and composition laws for `pointedPiMap` and `pointedPiMapHom`. -/
theorem kanHomotopyGroup_map_id_comp (n : ℕ) :
    (∀ (X : TauCeti.PointedSSet.{u}) (a : pointedPi n X), pointedPiMap n (𝟙 X) a = a) ∧
    (∀ {X Y Z : TauCeti.PointedSSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : pointedPi n X),
      pointedPiMap n (f ≫ g) a = pointedPiMap n g (pointedPiMap n f a)) ∧
    (∀ (X : TauCeti.PointedSSet.{u}) [SSet.KanComplex X.right],
      pointedPiMapHom n (𝟙 X) = MonoidHom.id (pointedPi (n + 1) X)) ∧
    (∀ {X Y Z : TauCeti.PointedSSet.{u}} [SSet.KanComplex X.right]
      [SSet.KanComplex Y.right] [SSet.KanComplex Z.right] (f : X ⟶ Y) (g : Y ⟶ Z),
      pointedPiMapHom n (f ≫ g) = (pointedPiMapHom n g).comp (pointedPiMapHom n f)) :=
  ⟨fun _ _ ↦ pointedPiMap_id n _, fun f g a ↦ pointedPiMap_comp n f g a,
   fun X _ ↦ pointedPiMapHom_id n X, fun f g ↦ pointedPiMapHom_comp n f g⟩

/-- The `n`-th pointed homotopy group/set functor from `TauCeti.PointedSSet` to `Pointed`. -/
@[expose]
def pointedPiFunctor (n : ℕ) : TauCeti.PointedSSet.{u} ⥤ Pointed.{u} where
  obj X := Pointed.of (1 : pointedPi n X)
  map f := ⟨pointedPiMap n f, pointedPiMap_one n f⟩
  map_id _ := Pointed.Hom.ext (funext (pointedPiMap_id n))
  map_comp f g := Pointed.Hom.ext (funext (pointedPiMap_comp n f g))

/-- The distinguished point of `(pointedPiFunctor n).obj X` is `1 : pointedPi n X`. -/
@[simp]
theorem pointedPiFunctor_obj_point (n : ℕ) (X : TauCeti.PointedSSet.{u}) :
    ((pointedPiFunctor n).obj X).point = (1 : pointedPi n X) := (rfl)

/-- Action of `(pointedPiFunctor n).map f` on underlying elements. -/
@[simp]
theorem pointedPiFunctor_map_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (f : X ⟶ Y)
    (x : pointedPi n X) : ((pointedPiFunctor n).map f).toFun x = pointedPiMap n f x := (rfl)

/-- Bridge between `pointedPiFunctor` and `toSimplicialPointed ⋙ fromSimplicialPointed` via
`unitIso`. -/
def pointedPiFunctorUnitIso (n : ℕ) :
    pointedPiFunctor.{u} n ≅
      TauCeti.PointedSSet.toSimplicialPointed ⋙
        TauCeti.PointedSSet.fromSimplicialPointed ⋙ pointedPiFunctor n :=
  Functor.isoWhiskerRight TauCeti.PointedSSet.unitIso (pointedPiFunctor n)

/-- Bridge between `fromSimplicialPointed ⋙ toSimplicialPointed` and `pointedPiFunctor` via
`counitIso`. -/
def pointedPiFunctorCounitIso (n : ℕ) :
    (TauCeti.PointedSSet.fromSimplicialPointed ⋙ TauCeti.PointedSSet.toSimplicialPointed) ⋙
      TauCeti.PointedSSet.fromSimplicialPointed ⋙ pointedPiFunctor.{u} n ≅
      TauCeti.PointedSSet.fromSimplicialPointed ⋙ pointedPiFunctor n :=
  Functor.isoWhiskerRight TauCeti.PointedSSet.counitIso
    (TauCeti.PointedSSet.fromSimplicialPointed ⋙ pointedPiFunctor n)

/-- Forward component of `pointedPiFunctorUnitIso` at `X`. -/
@[simp]
theorem pointedPiFunctorUnitIso_hom_app (n : ℕ) (X : TauCeti.PointedSSet.{u}) :
    (pointedPiFunctorUnitIso n).hom.app X =
      (pointedPiFunctor n).map (TauCeti.PointedSSet.unitIso.hom.app X) := (rfl)

/-- Inverse component of `pointedPiFunctorUnitIso` at `X`. -/
@[simp]
theorem pointedPiFunctorUnitIso_inv_app (n : ℕ) (X : TauCeti.PointedSSet.{u}) :
    (pointedPiFunctorUnitIso n).inv.app X =
      (pointedPiFunctor n).map (TauCeti.PointedSSet.unitIso.inv.app X) := (rfl)

/-- Forward component of `pointedPiFunctorCounitIso` at `X`. -/
@[simp]
theorem pointedPiFunctorCounitIso_hom_app (n : ℕ) (X : SimplicialObject Pointed.{u}) :
    (pointedPiFunctorCounitIso n).hom.app X =
      (pointedPiFunctor n).map (TauCeti.PointedSSet.fromSimplicialPointed.map
        (TauCeti.PointedSSet.counitIso.hom.app X)) := (rfl)

/-- Inverse component of `pointedPiFunctorCounitIso` at `X`. -/
@[simp]
theorem pointedPiFunctorCounitIso_inv_app (n : ℕ) (X : SimplicialObject Pointed.{u}) :
    (pointedPiFunctorCounitIso n).inv.app X =
      (pointedPiFunctor n).map (TauCeti.PointedSSet.fromSimplicialPointed.map
        (TauCeti.PointedSSet.counitIso.inv.app X)) := (rfl)

/-- Triangle identity relating `pointedPiFunctorUnitIso` and `pointedPiFunctorCounitIso`. -/
theorem pointedPiFunctor_unitIso_counitIso_triangle (n : ℕ) (S : SimplicialObject Pointed.{u}) :
    (pointedPiFunctorUnitIso n).hom.app (TauCeti.PointedSSet.fromSimplicialPointed.obj S) ≫
      (pointedPiFunctorCounitIso n).hom.app S =
      𝟙 ((pointedPiFunctor n).obj (TauCeti.PointedSSet.fromSimplicialPointed.obj S)) := by
  rw [pointedPiFunctorUnitIso_hom_app, pointedPiFunctorCounitIso_hom_app, ← Functor.map_comp,
    ← (pointedPiFunctor n).map_id]
  congr 1; apply Under.UnderMorphism.ext; apply SSet.hom_ext; intro m
  rw [Under.comp_right, SSet.comp_app, Under.id_right, SSet.id_app,
    ← cancel_mono ((TauCeti.PointedSSet.fromForgetIso.hom.app S).app m), Category.assoc]
  have hnat : (TauCeti.PointedSSet.fromSimplicialPointed.map
      (TauCeti.PointedSSet.counitIso.hom.app S)).right.app m ≫
      (TauCeti.PointedSSet.fromForgetIso.hom.app S).app m =
      (TauCeti.PointedSSet.fromForgetIso.hom.app _).app m ≫
        (forget Pointed).map ((TauCeti.PointedSSet.counitIso.hom.app S).app m) := by
    ext x; exact TauCeti.PointedSSet.fromSimplicialPointed_map_app
      (TauCeti.PointedSSet.counitIso.hom.app S) m x
  rw [hnat, TauCeti.PointedSSet.unitIso_hom_app_right_app,
    TauCeti.PointedSSet.fromForgetIso_hom_app_app,
    TauCeti.PointedSSet.fromForgetIso_hom_app_app,
    TauCeti.PointedSSet.counitIso_hom_app_app,
    ← eqToHom_refl, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rfl

/-- Uniqueness of universal descent out of `pointedPi n X`. -/
theorem pointedPi_lift_unique {n : ℕ} {X : TauCeti.PointedSSet.{u}} {α : Sort*}
    (f : X.right.PtSimplex n (pointedBaseVertex X) → α)
    (hf : ∀ p q : X.right.PtSimplex n (pointedBaseVertex X), p.Homotopy q → f p = f q)
    (g : pointedPi n X → α)
    (hg : ∀ p : X.right.PtSimplex n (pointedBaseVertex X), g (SSet.KanComplex.π.mk p) = f p) :
    g = SSet.KanComplex.π.lift f hf := by
  funext a; induction a using SSet.KanComplex.π.rec with
  | mk p => rw [hg p, SSet.KanComplex.π.lift_mk]

/-- Compatibility of `SSet.KanComplex.π.lift` with precomposition by `pointedPiMap`. -/
theorem pointedPi_lift_comp_map {n : ℕ} {X Y : TauCeti.PointedSSet.{u}} {α : Sort*}
    (φ : X ⟶ Y) (f : Y.right.PtSimplex n (pointedBaseVertex Y) → α)
    (hf : ∀ p q : Y.right.PtSimplex n (pointedBaseVertex Y), p.Homotopy q → f p = f q) :
    SSet.KanComplex.π.lift f hf ∘ pointedPiMap n φ =
      SSet.KanComplex.π.lift
        (fun p : X.right.PtSimplex n (pointedBaseVertex X) ↦
          f (p.comp (.ofSimplex₀ φ.right (pointedBaseVertex X) (pointedBaseVertex Y)
            (map_pointedBaseVertex φ)) (by simp)))
        (fun _ _ h ↦ hf _ _ (h.postcomp (.ofSimplex₀ φ.right (pointedBaseVertex X)
          (pointedBaseVertex Y) (map_pointedBaseVertex φ)) (by simp))) := by
  refine pointedPi_lift_unique _ _ _ fun p ↦ ?_; simp

/-! ### Isomorphism invariance and retract splitting -/

/-- A simplicial set isomorphic to a Kan complex is a Kan complex. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.KanComplex X] :
    SSet.KanComplex Y := by
  rw [SSet.KanComplex.iff]; intro n i f hf
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ e.inv)
  refine ⟨φ ≫ e.hom, fun j hj ↦ ?_⟩
  have hφ' := reassoc_of% hφ
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, ← hφ', e.inv_hom_id, Category.comp_id, hf.ι_desc]

/-- A retract of a Kan complex is a Kan complex. -/
theorem kanComplex_of_retract {X Y : SSet.{u}} (r : CategoryTheory.Retract X Y)
    [SSet.KanComplex Y] : SSet.KanComplex X := by
  rw [SSet.KanComplex.iff]; intro n i f hf
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ r.i)
  refine ⟨φ ≫ r.r, fun j hj ↦ ?_⟩
  have hφ' := reassoc_of% hφ
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, ← hφ', r.retract, Category.comp_id, hf.ι_desc]

/-- Isomorphisms of pointed simplicial sets induce equivalences on `pointedPi n`. -/
def pointedPiEquivOfIso (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y) :
    pointedPi n X ≃ pointedPi n Y :=
  SSet.KanComplex.π.equivOfIso ((Under.forget (Δ[0] : SSet.{u})).mapIso e)
    (map_pointedBaseVertex e.hom)

/-- Forward evaluation of `pointedPiEquivOfIso`. -/
@[simp]
theorem pointedPiEquivOfIso_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y)
    (a : pointedPi n X) : pointedPiEquivOfIso n e a = pointedPiMap n e.hom a :=
  SSet.KanComplex.π.equivOfIso_apply _ (map_pointedBaseVertex e.hom) a

/-- Inverse evaluation of `pointedPiEquivOfIso`. -/
theorem pointedPiEquivOfIso_symm_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y)
    (a : pointedPi n Y) : (pointedPiEquivOfIso n e).symm a = pointedPiMap n e.inv a :=
  SSet.KanComplex.π.equivOfIso_symm_apply _ (map_pointedBaseVertex e.hom) a

/-- `pointedPiEquivOfIso` sends the identity isomorphism to the identity equivalence. -/
@[simp]
theorem pointedPiEquivOfIso_refl (n : ℕ) (X : TauCeti.PointedSSet.{u}) :
    pointedPiEquivOfIso n (Iso.refl X) = Equiv.refl (pointedPi n X) := by ext a; simp

/-- The inverse of `pointedPiEquivOfIso n e` is `pointedPiEquivOfIso n e.symm`. -/
@[simp]
theorem pointedPiEquivOfIso_symm (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y) :
    (pointedPiEquivOfIso n e).symm = pointedPiEquivOfIso n e.symm := by
  ext a; rw [pointedPiEquivOfIso_symm_apply, pointedPiEquivOfIso_apply]; rfl

/-- Composition compatibility of `pointedPiEquivOfIso`. -/
@[simp]
theorem pointedPiEquivOfIso_trans (n : ℕ) {X Y Z : TauCeti.PointedSSet.{u}}
    (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    pointedPiEquivOfIso n (e₁ ≪≫ e₂) =
      (pointedPiEquivOfIso n e₁).trans (pointedPiEquivOfIso n e₂) := by ext a; simp

/-- `pointedPiEquivOfIso` preserves the basepoint `1`. -/
theorem pointedPiEquivOfIso_map_one (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y) :
    pointedPiEquivOfIso n e 1 = 1 := by rw [pointedPiEquivOfIso_apply, pointedPiMap_one]

/-- Isomorphisms of pointed Kan complexes induce group isomorphisms on `pointedPi (n + 1)`. -/
noncomputable def pointedPiMulEquivOfIso (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (e : X ≅ Y) :
    pointedPi (n + 1) X ≃* pointedPi (n + 1) Y :=
  SSet.KanComplex.π.mulEquivOfIso ((Under.forget (Δ[0] : SSet.{u})).mapIso e)
    (map_pointedBaseVertex e.hom)

/-- Forward evaluation of `pointedPiMulEquivOfIso`. -/
@[simp]
theorem pointedPiMulEquivOfIso_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (e : X ≅ Y)
    (a : pointedPi (n + 1) X) : pointedPiMulEquivOfIso n e a = pointedPiMap (n + 1) e.hom a :=
  SSet.KanComplex.π.mulEquivOfIso_apply _ (map_pointedBaseVertex e.hom) a

/-- Inverse evaluation of `pointedPiMulEquivOfIso`. -/
theorem pointedPiMulEquivOfIso_symm_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (e : X ≅ Y)
    (a : pointedPi (n + 1) Y) :
    (pointedPiMulEquivOfIso n e).symm a = pointedPiMap (n + 1) e.inv a :=
  SSet.KanComplex.π.mulEquivOfIso_symm_apply _ (map_pointedBaseVertex e.hom) a

/-- `pointedPiMulEquivOfIso` sends `Iso.refl X` to `MulEquiv.refl`. -/
@[simp]
theorem pointedPiMulEquivOfIso_refl (n : ℕ) (X : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] :
    pointedPiMulEquivOfIso n (Iso.refl X) = MulEquiv.refl (pointedPi (n + 1) X) := by ext a; simp

/-- The inverse of `pointedPiMulEquivOfIso n e` is `pointedPiMulEquivOfIso n e.symm`. -/
@[simp]
theorem pointedPiMulEquivOfIso_symm (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (e : X ≅ Y) :
    (pointedPiMulEquivOfIso n e).symm = pointedPiMulEquivOfIso n e.symm := by
  ext a; rw [pointedPiMulEquivOfIso_symm_apply, pointedPiMulEquivOfIso_apply]; rfl

/-- Composition compatibility of `pointedPiMulEquivOfIso`. -/
@[simp]
theorem pointedPiMulEquivOfIso_trans (n : ℕ) {X Y Z : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] [SSet.KanComplex Z.right]
    (e₁ : X ≅ Y) (e₂ : Y ≅ Z) :
    pointedPiMulEquivOfIso n (e₁ ≪≫ e₂) =
      (pointedPiMulEquivOfIso n e₁).trans (pointedPiMulEquivOfIso n e₂) := by ext a; simp

/-- `pointedPiMulEquivOfIso` preserves the identity element `1`. -/
theorem pointedPiMulEquivOfIso_map_one (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (e : X ≅ Y) :
    pointedPiMulEquivOfIso n e 1 = 1 := by rw [pointedPiMulEquivOfIso_apply, pointedPiMap_one]

/-- Pointed isomorphism invariance combining pointed equivalence, basepoint preservation, inverse
roundtrips, functorial isomorphism, and group isomorphism for Kan complexes. -/
theorem kanHomotopyGroup_isoEquiv_pointed (n : ℕ) {X Y : TauCeti.PointedSSet.{u}} (e : X ≅ Y) :
    pointedPiEquivOfIso n e 1 = 1 ∧
      (∀ a, pointedPiMap n e.inv (pointedPiMap n e.hom a) = a) ∧
      (∀ b, pointedPiMap n e.hom (pointedPiMap n e.inv b) = b) ∧
      (((pointedPiFunctor n).mapIso e).hom ≫ ((pointedPiFunctor n).mapIso e).inv =
        𝟙 ((pointedPiFunctor n).obj X)) ∧
      (((pointedPiFunctor n).mapIso e).inv ≫ ((pointedPiFunctor n).mapIso e).hom =
        𝟙 ((pointedPiFunctor n).obj Y)) ∧
      (∀ [SSet.KanComplex X.right] [SSet.KanComplex Y.right],
        (∀ a b, pointedPiMulEquivOfIso n e (a * b) =
          pointedPiMulEquivOfIso n e a * pointedPiMulEquivOfIso n e b) ∧
        (∀ a, pointedPiMap (n + 1) e.inv (pointedPiMap (n + 1) e.hom a) = a)) := by
  refine ⟨pointedPiEquivOfIso_map_one n e, fun a ↦ ?_, fun b ↦ ?_, ?_, ?_, ?_⟩
  · rw [← pointedPiMap_comp, e.hom_inv_id, pointedPiMap_id]
  · rw [← pointedPiMap_comp, e.inv_hom_id, pointedPiMap_id]
  · exact ((pointedPiFunctor n).mapIso e).hom_inv_id
  · exact ((pointedPiFunctor n).mapIso e).inv_hom_id
  · intro _ _; refine ⟨fun a b ↦ map_mul (pointedPiMulEquivOfIso n e) a b, fun a ↦ ?_⟩
    rw [← pointedPiMap_comp, e.hom_inv_id, pointedPiMap_id]

/-- Retract splitting pointwise on `pointedPiMap`. -/
@[simp]
theorem pointedPiMap_retract_apply (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    (r : CategoryTheory.Retract X Y) (a : pointedPi n X) :
    pointedPiMap n r.r (pointedPiMap n r.i a) = a := by
  rw [← pointedPiMap_comp, r.retract, pointedPiMap_id]

/-- Retract splitting on `pointedPiMap` as a function composition. -/
theorem pointedPiMap_retract_comp (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    (r : CategoryTheory.Retract X Y) : pointedPiMap n r.r ∘ pointedPiMap n r.i = id :=
  funext (pointedPiMap_retract_apply n r)

/-- The section of a retract induces an injective map on `pointedPi n`. -/
theorem pointedPiMap_retract_injective (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    (r : CategoryTheory.Retract X Y) : Function.Injective (pointedPiMap n r.i) :=
  Function.HasLeftInverse.injective ⟨pointedPiMap n r.r, pointedPiMap_retract_apply n r⟩

/-- The retraction of a retract induces a surjective map on `pointedPi n`. -/
theorem pointedPiMap_retract_surjective (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    (r : CategoryTheory.Retract X Y) : Function.Surjective (pointedPiMap n r.r) :=
  Function.HasRightInverse.surjective ⟨pointedPiMap n r.i, pointedPiMap_retract_apply n r⟩

/-- Functorial transfer of a retract in `TauCeti.PointedSSet` to `Pointed`. -/
@[expose]
def pointedPiFunctorRetract (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    (r : CategoryTheory.Retract X Y) :
    CategoryTheory.Retract ((pointedPiFunctor n).obj X) ((pointedPiFunctor n).obj Y) :=
  r.map (pointedPiFunctor n)

/-- Retract splitting on `pointedPiMapHom` for Kan complexes. -/
@[simp]
theorem pointedPiMapHom_retract_comp (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (r : CategoryTheory.Retract X Y) :
    (pointedPiMapHom n r.r).comp (pointedPiMapHom n r.i) = MonoidHom.id (pointedPi (n + 1) X) := by
  ext a; simp

/-- The section of a retract of Kan complexes induces an injective group homomorphism on
`pointedPi (n + 1)`. -/
theorem pointedPiMapHom_retract_injective (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (r : CategoryTheory.Retract X Y) :
    Function.Injective (pointedPiMapHom n r.i) := fun _ _ h ↦
  pointedPiMap_retract_injective (n + 1) r (by simpa only [pointedPiMapHom_apply] using h)

/-- The retraction of a retract of Kan complexes induces a surjective group homomorphism on
`pointedPi (n + 1)`. -/
theorem pointedPiMapHom_retract_surjective (n : ℕ) {X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] (r : CategoryTheory.Retract X Y) :
    Function.Surjective (pointedPiMapHom n r.r) := fun b ↦
  let ⟨a, ha⟩ := pointedPiMap_retract_surjective (n + 1) r b
  ⟨a, by simpa only [pointedPiMapHom_apply] using ha⟩

/-! ### Binary product preservation of Kan complexes and homotopy groups -/

/-- The binary product of two Kan complexes in `SSet` is a Kan complex. -/
theorem kanComplex_prod {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] :
    SSet.KanComplex (X ⨯ Y) := by
  rw [SSet.KanComplex.iff]; intro n i f hf
  obtain ⟨φ₁, hφ₁⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ Limits.prod.fst)
  obtain ⟨φ₂, hφ₂⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ Limits.prod.snd)
  refine ⟨Limits.prod.lift φ₁ φ₂, fun j hj ↦ ?_⟩
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, ← SSet.horn.ι_ι i j hj, Category.assoc,
      ← hφ₁, hf.ι_desc_assoc]
  · rw [Category.assoc, Limits.prod.lift_snd, ← SSet.horn.ι_ι i j hj, Category.assoc,
      ← hφ₂, hf.ι_desc_assoc]

/-- Binary product of pointed simplicial sets. -/
noncomputable abbrev pointedProd (X Y : TauCeti.PointedSSet.{u}) : TauCeti.PointedSSet.{u} :=
  Under.mk (Limits.prod.lift X.hom Y.hom)

/-- The underlying simplicial set of `pointedProd X Y` is `X.right ⨯ Y.right`. -/
theorem pointedProd_right (X Y : TauCeti.PointedSSet.{u}) :
    (pointedProd X Y).right = (X.right ⨯ Y.right) := (rfl)

/-- First projection from `pointedProd X Y`. -/
noncomputable def pointedProdFst (X Y : TauCeti.PointedSSet.{u}) : pointedProd X Y ⟶ X :=
  Under.homMk Limits.prod.fst (Limits.prod.lift_fst X.hom Y.hom)

/-- Second projection from `pointedProd X Y`. -/
noncomputable def pointedProdSnd (X Y : TauCeti.PointedSSet.{u}) : pointedProd X Y ⟶ Y :=
  Under.homMk Limits.prod.snd (Limits.prod.lift_snd X.hom Y.hom)

/-- Universal pairing morphism into `pointedProd X Y`. -/
noncomputable def pointedProdLift {W X Y : TauCeti.PointedSSet.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    W ⟶ pointedProd X Y :=
  Under.homMk (Limits.prod.lift f.right g.right) (by
    rw [Limits.prod.comp_lift, Under.w f, Under.w g]; rfl)

/-- Underlying morphism of `pointedProdFst`. -/
@[simp]
theorem pointedProdFst_right (X Y : TauCeti.PointedSSet.{u}) :
    (pointedProdFst X Y).right = Limits.prod.fst := (rfl)

/-- Underlying morphism of `pointedProdSnd`. -/
@[simp]
theorem pointedProdSnd_right (X Y : TauCeti.PointedSSet.{u}) :
    (pointedProdSnd X Y).right = Limits.prod.snd := (rfl)

/-- Underlying morphism of `pointedProdLift`. -/
@[simp]
theorem pointedProdLift_right {W X Y : TauCeti.PointedSSet.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    (pointedProdLift f g).right = Limits.prod.lift f.right g.right := (rfl)

/-- First projection equation for `pointedProdLift`. -/
@[simp]
theorem pointedProdLift_fst {W X Y : TauCeti.PointedSSet.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    pointedProdLift f g ≫ pointedProdFst X Y = f := by ext1; simp

/-- Second projection equation for `pointedProdLift`. -/
@[simp]
theorem pointedProdLift_snd {W X Y : TauCeti.PointedSSet.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    pointedProdLift f g ≫ pointedProdSnd X Y = g := by ext1; simp

/-- Extensionality for morphisms into `pointedProd X Y`. -/
theorem pointedProd_hom_ext {W X Y : TauCeti.PointedSSet.{u}} {f g : W ⟶ pointedProd X Y}
    (h₁ : f ≫ pointedProdFst X Y = g ≫ pointedProdFst X Y)
    (h₂ : f ≫ pointedProdSnd X Y = g ≫ pointedProdSnd X Y) : f = g := by
  ext1; exact Limits.prod.hom_ext (congrArg Under.Hom.right h₁) (congrArg Under.Hom.right h₂)

/-- Naturality of `pointedProdLift` under precomposition. -/
@[simp]
theorem pointedProd_comp_lift {V W X Y : TauCeti.PointedSSet.{u}}
    (k : V ⟶ W) (f : W ⟶ X) (g : W ⟶ Y) :
    k ≫ pointedProdLift f g = pointedProdLift (k ≫ f) (k ≫ g) :=
  pointedProd_hom_ext
    (by rw [Category.assoc, pointedProdLift_fst, pointedProdLift_fst])
    (by rw [Category.assoc, pointedProdLift_snd, pointedProdLift_snd])

/-- Pairing the two projections recovers the identity on `pointedProd X Y`. -/
@[simp]
theorem pointedProd_lift_fst_snd (X Y : TauCeti.PointedSSet.{u}) :
    pointedProdLift (pointedProdFst X Y) (pointedProdSnd X Y) = 𝟙 (pointedProd X Y) :=
  pointedProd_hom_ext (by simp) (by simp)

/-- Witness that `(pointedProd X Y, pointedProdFst X Y, pointedProdSnd X Y)` is a binary product
limit cone in `TauCeti.PointedSSet`. -/
noncomputable def pointedProdIsLimit (X Y : TauCeti.PointedSSet.{u}) :
    Limits.IsLimit (Limits.BinaryFan.mk (pointedProdFst X Y) (pointedProdSnd X Y)) :=
  Limits.BinaryFan.IsLimit.mk _ pointedProdLift pointedProdLift_fst pointedProdLift_snd
    (fun _ _ _ hm₁ hm₂ ↦ pointedProd_hom_ext
      (by simpa only [pointedProdLift_fst, Limits.BinaryFan.mk_fst] using hm₁)
      (by simpa only [pointedProdLift_snd, Limits.BinaryFan.mk_snd] using hm₂))

/-- The binary product of two pointed Kan complexes is a Kan complex. -/
theorem kanComplex_pointedProd (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] :
    SSet.KanComplex (pointedProd X Y).right := kanComplex_prod

private noncomputable def ptSimplexProd {n : ℕ} {X Y : SSet.{u}} {z : (X ⨯ Y) _⦋0⦌}
    (p : X.PtSimplex n ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z))
    (q : Y.PtSimplex n ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)) :
    (X ⨯ Y).PtSimplex n z where
  map := Limits.prod.lift p.map q.map
  comm := by
    rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const, Limits.prod.comp_lift]
    have hp : ∂Δ[n].ι ≫ p.map = SSet.const z ≫ Limits.prod.fst := by
      have h := p.comm; rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const] at h
      rw [h, SSet.const_comp]
    have hq : ∂Δ[n].ι ≫ q.map = SSet.const z ≫ Limits.prod.snd := by
      have h := q.comm; rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const] at h
      rw [h, SSet.const_comp]
    rw [hp, hq]; apply Limits.prod.hom_ext <;> simp

private noncomputable def ptSimplexHomotopyProd {n : ℕ} {X Y : SSet.{u}} {z : (X ⨯ Y) _⦋0⦌}
    {p₁ p₂ : X.PtSimplex n ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z)}
    {q₁ q₂ : Y.PtSimplex n ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)}
    (hp : p₁.Homotopy p₂) (hq : q₁.Homotopy q₂) :
    (ptSimplexProd p₁ q₁).Homotopy (ptSimplexProd p₂ q₂) where
  h := Limits.prod.lift hp.h hq.h
  h₀ := by rw [Limits.prod.comp_lift, hp.h₀, hq.h₀]; rfl
  h₁ := by rw [Limits.prod.comp_lift, hp.h₁, hq.h₁]; rfl
  rel := by
    rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const, Limits.prod.comp_lift]
    have hpr : ∂Δ[n].ι ▷ Δ[1] ≫ hp.h =
        CartesianMonoidalCategory.fst _ _ ≫ SSet.const z ≫ Limits.prod.fst := by
      have h := hp.rel; rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const] at h
      rw [h, SSet.const_comp]
    have hqr : ∂Δ[n].ι ▷ Δ[1] ≫ hq.h =
        CartesianMonoidalCategory.fst _ _ ≫ SSet.const z ≫ Limits.prod.snd := by
      have h := hq.rel; rw [SSet.Subcomplex.ofSimplex_ι, SSet.comp_const] at h
      rw [h, SSet.const_comp]
    rw [hpr, hqr]; apply Limits.prod.hom_ext <;> simp

private noncomputable def prodLiftAux {n : ℕ} {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (a : SSet.KanComplex.π n X ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z))
    (b : SSet.KanComplex.π n Y ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)) :
    SSet.KanComplex.π n (X ⨯ Y) z :=
  SSet.KanComplex.π.lift
    (fun p ↦ SSet.KanComplex.π.lift
      (fun q ↦ SSet.KanComplex.π.mk (ptSimplexProd p q))
      (fun _ _ hq ↦ SSet.KanComplex.π.mk_eq_mk_of_homotopy
        (ptSimplexHomotopyProd (SSet.RelativeMorphism.Homotopy.refl p) hq))
      b)
    (fun _ _ hp ↦ by
      induction b using SSet.KanComplex.π.rec with
      | mk q =>
        simp only [SSet.KanComplex.π.lift_mk]
        exact SSet.KanComplex.π.mk_eq_mk_of_homotopy
          (ptSimplexHomotopyProd hp (SSet.RelativeMorphism.Homotopy.refl q)))
    a

private theorem prodLiftAux_mk {n : ℕ} {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (p : X.PtSimplex n ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z))
    (q : Y.PtSimplex n ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)) :
    prodLiftAux z (SSet.KanComplex.π.mk p) (SSet.KanComplex.π.mk q) =
      SSet.KanComplex.π.mk (ptSimplexProd p q) := by
  dsimp only [prodLiftAux]; rw [SSet.KanComplex.π.lift_mk, SSet.KanComplex.π.lift_mk]

/-- Binary product equivalence for `SSet.KanComplex.π` in every degree `n : ℕ`. -/
noncomputable def kanHomotopyGroupProdEquiv (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌) :
    SSet.KanComplex.π n (X ⨯ Y) z ≃
      SSet.KanComplex.π n X ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z) ×
        SSet.KanComplex.π n Y ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z) where
  toFun a := (SSet.KanComplex.π.map Limits.prod.fst rfl a,
    SSet.KanComplex.π.map Limits.prod.snd rfl a)
  invFun ab := prodLiftAux z ab.1 ab.2
  left_inv a := by
    induction a using SSet.KanComplex.π.rec with
    | mk s =>
      dsimp only; rw [SSet.KanComplex.π.map_mk, SSet.KanComplex.π.map_mk, prodLiftAux_mk]
      congr 1; ext1; apply Limits.prod.hom_ext <;> simp [ptSimplexProd]
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    induction a using SSet.KanComplex.π.rec with | mk p
    induction b using SSet.KanComplex.π.rec with | mk q
    dsimp only; rw [prodLiftAux_mk, SSet.KanComplex.π.map_mk, SSet.KanComplex.π.map_mk]
    refine Prod.ext ?_ ?_ <;> (dsimp only; congr 1; ext1; simp [ptSimplexProd])

/-- First coordinate of `kanHomotopyGroupProdEquiv n z a`. -/
@[simp]
theorem kanHomotopyGroupProdEquiv_apply_fst (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (a : SSet.KanComplex.π n (X ⨯ Y) z) :
    (kanHomotopyGroupProdEquiv n z a).1 = SSet.KanComplex.π.map Limits.prod.fst rfl a := by
  dsimp only [kanHomotopyGroupProdEquiv]; rfl

/-- Second coordinate of `kanHomotopyGroupProdEquiv n z a`. -/
@[simp]
theorem kanHomotopyGroupProdEquiv_apply_snd (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (a : SSet.KanComplex.π n (X ⨯ Y) z) :
    (kanHomotopyGroupProdEquiv n z a).2 = SSet.KanComplex.π.map Limits.prod.snd rfl a := by
  dsimp only [kanHomotopyGroupProdEquiv]; rfl

/-- First projection of the inverse of `kanHomotopyGroupProdEquiv`. -/
@[simp]
theorem kanHomotopyGroupProdEquiv_symm_fst (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (ab : SSet.KanComplex.π n X ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z) ×
      SSet.KanComplex.π n Y ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)) :
    SSet.KanComplex.π.map Limits.prod.fst rfl ((kanHomotopyGroupProdEquiv n z).symm ab) =
      ab.1 := by
  rw [← kanHomotopyGroupProdEquiv_apply_fst]
  exact congrArg Prod.fst ((kanHomotopyGroupProdEquiv n z).apply_symm_apply ab)

/-- Second projection of the inverse of `kanHomotopyGroupProdEquiv`. -/
@[simp]
theorem kanHomotopyGroupProdEquiv_symm_snd (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌)
    (ab : SSet.KanComplex.π n X ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z) ×
      SSet.KanComplex.π n Y ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z)) :
    SSet.KanComplex.π.map Limits.prod.snd rfl ((kanHomotopyGroupProdEquiv n z).symm ab) =
      ab.2 := by
  rw [← kanHomotopyGroupProdEquiv_apply_snd]
  exact congrArg Prod.snd ((kanHomotopyGroupProdEquiv n z).apply_symm_apply ab)

/-- `kanHomotopyGroupProdEquiv` maps `1` to `(1, 1)`. -/
@[simp]
theorem kanHomotopyGroupProdEquiv_one (n : ℕ) {X Y : SSet.{u}} (z : (X ⨯ Y) _⦋0⦌) :
    kanHomotopyGroupProdEquiv n z 1 = (1, 1) := by ext <;> simp

/-- Binary product group isomorphism for positive-degree homotopy groups of Kan complexes. -/
noncomputable def kanHomotopyGroupProdMulEquiv (n : ℕ) {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (z : (X ⨯ Y) _⦋0⦌) :
    have _ : SSet.KanComplex (X ⨯ Y) := kanComplex_prod
    SSet.KanComplex.π (n + 1) (X ⨯ Y) z ≃*
      SSet.KanComplex.π (n + 1) X ((Limits.prod.fst : X ⨯ Y ⟶ X).app _ z) ×
        SSet.KanComplex.π (n + 1) Y ((Limits.prod.snd : X ⨯ Y ⟶ Y).app _ z) :=
  have _ : SSet.KanComplex (X ⨯ Y) := kanComplex_prod
  { __ := kanHomotopyGroupProdEquiv (n + 1) z
    map_mul' a b := Prod.ext
      (SSet.KanComplex.π.map_mul Limits.prod.fst rfl a b)
      (SSet.KanComplex.π.map_mul Limits.prod.snd rfl a b) }

/-- First coordinate of `kanHomotopyGroupProdMulEquiv n z a`. -/
@[simp]
theorem kanHomotopyGroupProdMulEquiv_apply_fst (n : ℕ) {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (z : (X ⨯ Y) _⦋0⦌)
    (a : SSet.KanComplex.π (n + 1) (X ⨯ Y) z) :
    (kanHomotopyGroupProdMulEquiv n z a).1 = SSet.KanComplex.π.map Limits.prod.fst rfl a := by
  dsimp only [kanHomotopyGroupProdMulEquiv]; exact kanHomotopyGroupProdEquiv_apply_fst (n + 1) z a

/-- Second coordinate of `kanHomotopyGroupProdMulEquiv n z a`. -/
@[simp]
theorem kanHomotopyGroupProdMulEquiv_apply_snd (n : ℕ) {X Y : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] (z : (X ⨯ Y) _⦋0⦌)
    (a : SSet.KanComplex.π (n + 1) (X ⨯ Y) z) :
    (kanHomotopyGroupProdMulEquiv n z a).2 = SSet.KanComplex.π.map Limits.prod.snd rfl a := by
  dsimp only [kanHomotopyGroupProdMulEquiv]; exact kanHomotopyGroupProdEquiv_apply_snd (n + 1) z a

private theorem pointedProd_fst_baseVertex (X Y : TauCeti.PointedSSet.{u}) :
    (Limits.prod.fst : X.right ⨯ Y.right ⟶ X.right).app (op ⦋0⦌)
      (pointedBaseVertex (pointedProd X Y)) = pointedBaseVertex X :=
  map_pointedBaseVertex (pointedProdFst X Y)

private theorem pointedProd_snd_baseVertex (X Y : TauCeti.PointedSSet.{u}) :
    (Limits.prod.snd : X.right ⨯ Y.right ⟶ Y.right).app (op ⦋0⦌)
      (pointedBaseVertex (pointedProd X Y)) = pointedBaseVertex Y :=
  map_pointedBaseVertex (pointedProdSnd X Y)

/-- Binary product equivalence for `pointedPi n` in every degree `n : ℕ`. -/
noncomputable def pointedPiProdEquiv (n : ℕ) (X Y : TauCeti.PointedSSet.{u}) :
    pointedPi n (pointedProd X Y) ≃ pointedPi n X × pointedPi n Y :=
  (kanHomotopyGroupProdEquiv n (pointedBaseVertex (pointedProd X Y))).trans
    (Equiv.prodCongr
      (SSet.KanComplex.π.equivOfIso (Iso.refl X.right) (pointedProd_fst_baseVertex X Y))
      (SSet.KanComplex.π.equivOfIso (Iso.refl Y.right) (pointedProd_snd_baseVertex X Y)))

/-- First coordinate of `pointedPiProdEquiv n X Y a`. -/
@[simp]
theorem pointedPiProdEquiv_apply_fst (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    (a : pointedPi n (pointedProd X Y)) :
    (pointedPiProdEquiv n X Y a).1 = pointedPiMap n (pointedProdFst X Y) a := by
  change SSet.KanComplex.π.equivOfIso (Iso.refl X.right) (pointedProd_fst_baseVertex X Y)
    ((kanHomotopyGroupProdEquiv n (pointedBaseVertex (pointedProd X Y)) a).1) = _
  rw [SSet.KanComplex.π.equivOfIso_apply, kanHomotopyGroupProdEquiv_apply_fst,
    SSet.KanComplex.π.map_map]; rfl

/-- Second coordinate of `pointedPiProdEquiv n X Y a`. -/
@[simp]
theorem pointedPiProdEquiv_apply_snd (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    (a : pointedPi n (pointedProd X Y)) :
    (pointedPiProdEquiv n X Y a).2 = pointedPiMap n (pointedProdSnd X Y) a := by
  change SSet.KanComplex.π.equivOfIso (Iso.refl Y.right) (pointedProd_snd_baseVertex X Y)
    ((kanHomotopyGroupProdEquiv n (pointedBaseVertex (pointedProd X Y)) a).2) = _
  rw [SSet.KanComplex.π.equivOfIso_apply, kanHomotopyGroupProdEquiv_apply_snd,
    SSet.KanComplex.π.map_map]; rfl

/-- First projection of the inverse of `pointedPiProdEquiv`. -/
@[simp]
theorem pointedPiProdEquiv_symm_fst (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    (ab : pointedPi n X × pointedPi n Y) :
    pointedPiMap n (pointedProdFst X Y) ((pointedPiProdEquiv n X Y).symm ab) = ab.1 := by
  rw [← pointedPiProdEquiv_apply_fst]
  exact congrArg Prod.fst ((pointedPiProdEquiv n X Y).apply_symm_apply ab)

/-- Second projection of the inverse of `pointedPiProdEquiv`. -/
@[simp]
theorem pointedPiProdEquiv_symm_snd (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    (ab : pointedPi n X × pointedPi n Y) :
    pointedPiMap n (pointedProdSnd X Y) ((pointedPiProdEquiv n X Y).symm ab) = ab.2 := by
  rw [← pointedPiProdEquiv_apply_snd]
  exact congrArg Prod.snd ((pointedPiProdEquiv n X Y).apply_symm_apply ab)

/-- Compatibility of `pointedPiProdEquiv` with universal pairing `pointedProdLift`. -/
@[simp]
theorem pointedPiProdEquiv_lift (n : ℕ) {W X Y : TauCeti.PointedSSet.{u}}
    (f : W ⟶ X) (g : W ⟶ Y) (w : pointedPi n W) :
    pointedPiProdEquiv n X Y (pointedPiMap n (pointedProdLift f g) w) =
      (pointedPiMap n f w, pointedPiMap n g w) := by
  ext <;> simp only [pointedPiProdEquiv_apply_fst, pointedPiProdEquiv_apply_snd,
    ← pointedPiMap_comp, pointedProdLift_fst, pointedProdLift_snd]

/-- The inverse of `pointedPiProdEquiv` on a paired induced image equals the lift's image. -/
@[simp]
theorem pointedPiProdEquiv_symm_pair (n : ℕ) {W X Y : TauCeti.PointedSSet.{u}}
    (f : W ⟶ X) (g : W ⟶ Y) (w : pointedPi n W) :
    (pointedPiProdEquiv n X Y).symm (pointedPiMap n f w, pointedPiMap n g w) =
      pointedPiMap n (pointedProdLift f g) w := by
  rw [← pointedPiProdEquiv_lift]; exact (pointedPiProdEquiv n X Y).symm_apply_apply _

/-- `pointedPiProdEquiv` maps `1` to `(1, 1)`. -/
@[simp]
theorem pointedPiProdEquiv_one (n : ℕ) (X Y : TauCeti.PointedSSet.{u}) :
    pointedPiProdEquiv n X Y 1 = (1, 1) := by ext <;> simp

/-- The inverse of `pointedPiProdEquiv` maps `(1, 1)` to `1`. -/
@[simp]
theorem pointedPiProdEquiv_symm_one (n : ℕ) (X Y : TauCeti.PointedSSet.{u}) :
    (pointedPiProdEquiv n X Y).symm (1, 1) = 1 := by
  rw [← pointedPiProdEquiv_one n X Y]; exact (pointedPiProdEquiv n X Y).symm_apply_apply 1

/-- Binary product group isomorphism for positive-degree pointed homotopy groups. -/
noncomputable def pointedPiProdMulEquiv (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right] :
    have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
    pointedPi (n + 1) (pointedProd X Y) ≃* pointedPi (n + 1) X × pointedPi (n + 1) Y :=
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  have _ : SSet.KanComplex (X.right ⨯ Y.right) := kanComplex_prod
  (kanHomotopyGroupProdMulEquiv n (pointedBaseVertex (pointedProd X Y))).trans
    (MulEquiv.prodCongr
      (SSet.KanComplex.π.mulEquivOfIso (Iso.refl X.right) (pointedProd_fst_baseVertex X Y))
      (SSet.KanComplex.π.mulEquivOfIso (Iso.refl Y.right) (pointedProd_snd_baseVertex X Y)))

/-- First coordinate of `pointedPiProdMulEquiv n X Y a`. -/
@[simp]
theorem pointedPiProdMulEquiv_apply_fst (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (a : pointedPi (n + 1) (pointedProd X Y)) :
    (pointedPiProdMulEquiv n X Y a).1 = pointedPiMap (n + 1) (pointedProdFst X Y) a := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  have _ : SSet.KanComplex (X.right ⨯ Y.right) := kanComplex_prod
  dsimp only [pointedPiProdMulEquiv]; rw [MulEquiv.trans_apply]; dsimp only [MulEquiv.prodCongr]
  rw [MulEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_fst, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, SSet.KanComplex.π.mulEquivOfIso_apply,
    kanHomotopyGroupProdMulEquiv_apply_fst, SSet.KanComplex.π.map_map]; rfl

/-- Second coordinate of `pointedPiProdMulEquiv n X Y a`. -/
@[simp]
theorem pointedPiProdMulEquiv_apply_snd (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (a : pointedPi (n + 1) (pointedProd X Y)) :
    (pointedPiProdMulEquiv n X Y a).2 = pointedPiMap (n + 1) (pointedProdSnd X Y) a := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  have _ : SSet.KanComplex (X.right ⨯ Y.right) := kanComplex_prod
  dsimp only [pointedPiProdMulEquiv]; rw [MulEquiv.trans_apply]; dsimp only [MulEquiv.prodCongr]
  rw [MulEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_snd, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, SSet.KanComplex.π.mulEquivOfIso_apply,
    kanHomotopyGroupProdMulEquiv_apply_snd, SSet.KanComplex.π.map_map]; rfl

/-- First projection of the inverse of `pointedPiProdMulEquiv`. -/
@[simp]
theorem pointedPiProdMulEquiv_symm_fst (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (ab : pointedPi (n + 1) X × pointedPi (n + 1) Y) :
    have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
    pointedPiMap (n + 1) (pointedProdFst X Y) ((pointedPiProdMulEquiv n X Y).symm ab) =
      ab.1 := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  rw [← pointedPiProdMulEquiv_apply_fst]
  exact congrArg Prod.fst ((pointedPiProdMulEquiv n X Y).apply_symm_apply ab)

/-- Second projection of the inverse of `pointedPiProdMulEquiv`. -/
@[simp]
theorem pointedPiProdMulEquiv_symm_snd (n : ℕ) (X Y : TauCeti.PointedSSet.{u})
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (ab : pointedPi (n + 1) X × pointedPi (n + 1) Y) :
    have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
    pointedPiMap (n + 1) (pointedProdSnd X Y) ((pointedPiProdMulEquiv n X Y).symm ab) =
      ab.2 := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  rw [← pointedPiProdMulEquiv_apply_snd]
  exact congrArg Prod.snd ((pointedPiProdMulEquiv n X Y).apply_symm_apply ab)

/-- Compatibility of `pointedPiProdMulEquiv` with universal pairing `pointedProdLift`. -/
@[simp]
theorem pointedPiProdMulEquiv_lift (n : ℕ) {W X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (f : W ⟶ X) (g : W ⟶ Y) (w : pointedPi (n + 1) W) :
    pointedPiProdMulEquiv n X Y (pointedPiMap (n + 1) (pointedProdLift f g) w) =
      (pointedPiMap (n + 1) f w, pointedPiMap (n + 1) g w) := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  ext <;> simp only [pointedPiProdMulEquiv_apply_fst, pointedPiProdMulEquiv_apply_snd,
    ← pointedPiMap_comp, pointedProdLift_fst, pointedProdLift_snd]

/-- The inverse of `pointedPiProdMulEquiv` on a paired induced image equals the lift's image. -/
@[simp]
theorem pointedPiProdMulEquiv_symm_pair (n : ℕ) {W X Y : TauCeti.PointedSSet.{u}}
    [SSet.KanComplex X.right] [SSet.KanComplex Y.right]
    (f : W ⟶ X) (g : W ⟶ Y) (w : pointedPi (n + 1) W) :
    have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
    (pointedPiProdMulEquiv n X Y).symm (pointedPiMap (n + 1) f w, pointedPiMap (n + 1) g w) =
      pointedPiMap (n + 1) (pointedProdLift f g) w := by
  have _ : SSet.KanComplex (pointedProd X Y).right := kanComplex_pointedProd X Y
  rw [← pointedPiProdMulEquiv_lift]; exact (pointedPiProdMulEquiv n X Y).symm_apply_apply _

/-! ### Concrete trivial and nontrivial Kan groupoid evaluations -/

/-- The terminal pointed simplicial set `Δ[0]` pointed at its unique `0`-simplex. -/
@[expose]
def pointedStdSimplexZero : TauCeti.PointedSSet.{u} := Under.mk (𝟙 (Δ[0] : SSet.{u}))

/-- The terminal pointed simplicial set `Δ[0]` is a Kan complex. -/
theorem kanComplex_pointedStdSimplexZero : SSet.KanComplex pointedStdSimplexZero.{u}.right := by
  dsimp only [pointedStdSimplexZero]
  exact SSet.kanComplex_of_isTerminal SSet.stdSimplex.isTerminalObj₀

/-- Every element of `pointedPi n pointedStdSimplexZero` equals `1`. -/
theorem pointedPi_stdSimplexZero_eq_one (n : ℕ) (a : pointedPi n pointedStdSimplexZero.{u}) :
    a = 1 := by
  induction a using SSet.KanComplex.π.rec with
  | mk p =>
    rw [pointedPi_one_def]; congr 1; ext1
    dsimp only [pointedStdSimplexZero] at p ⊢; exact SSet.stdSimplex.ext₀

/-- Every pointed homotopy group/set of `Δ[0]` is a subsingleton. -/
theorem pointedPi_stdSimplexZero_subsingleton (n : ℕ) :
    Subsingleton (pointedPi n pointedStdSimplexZero.{u}) where
  allEq a b := (pointedPi_stdSimplexZero_eq_one n a).trans
    (pointedPi_stdSimplexZero_eq_one n b).symm

/-- Pointed nerve of the discrete groupoid `Discrete PUnit`. -/
def pointedDiscretePUnit : TauCeti.PointedSSet.{u} :=
  Under.mk (SSet.const (Y := nerve (Discrete PUnit.{u + 1}))
    (ComposableArrows.mk₀ (Discrete.mk PUnit.unit)))

/-- The underlying nerve of `pointedDiscretePUnit` is a Kan complex. -/
theorem kanComplex_pointedDiscretePUnit : SSet.KanComplex pointedDiscretePUnit.{u}.right := by
  dsimp only [pointedDiscretePUnit]
  have : IsGroupoid (Discrete PUnit.{u + 1}) := ⟨fun _ ↦ inferInstance⟩
  exact CategoryTheory.nerve.kanComplex_iff.2 this

/-- Every pointed homotopy group/set of the nerve of `Discrete PUnit` is a subsingleton. -/
theorem pointedPi_discretePUnit_subsingleton (n : ℕ) :
    Subsingleton (pointedPi n pointedDiscretePUnit.{u}) where
  allEq a b := by
    induction a using SSet.KanComplex.π.rec with | mk p
    induction b using SSet.KanComplex.π.rec with | mk q
    congr 1; ext1; ext ⟨m⟩ _
    dsimp only [pointedDiscretePUnit] at p q ⊢
    exact CategoryTheory.nerve.ext_of_isThin (funext fun _ ↦ Subsingleton.elim _ _)

/-- Pointed nerve of `SingleObj (Multiplicative ℤ)`, modeling `Bℤ ≃ S¹`. -/
def pointedNerveInt : TauCeti.PointedSSet.{0} :=
  Under.mk (SSet.const (Y := nerve (SingleObj (Multiplicative ℤ)))
    (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))

/-- The underlying nerve of `pointedNerveInt` is a Kan complex. -/
theorem kanComplex_pointedNerveInt : SSet.KanComplex pointedNerveInt.right := by
  dsimp only [pointedNerveInt]; exact CategoryTheory.nerve.kanComplex_iff.2 inferInstance

private noncomputable def nerveIntLoop :
    (nerve (SingleObj (Multiplicative ℤ))).PtSimplex 1
      (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))) where
  map := (SSet.yonedaEquiv (X := nerve (SingleObj (Multiplicative ℤ)))).symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative ℤ))
      (X₁ := SingleObj.star (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)))
  comm := by
    apply SSet.boundary.hom_ext; intro i
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> exact ComposableArrows.ext₀ rfl

private theorem nerveInt_pi_one_nontrivial :
    Nontrivial (SSet.KanComplex.π 1 (nerve (SingleObj (Multiplicative ℤ)))
      (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)))) := by
  have : SSet.KanComplex (nerve (SingleObj (Multiplicative ℤ))) :=
    CategoryTheory.nerve.kanComplex_iff.2 inferInstance
  refine ⟨⟨SSet.KanComplex.π.mk nerveIntLoop, SSet.KanComplex.π.mk .const, fun h ↦ ?_⟩⟩
  obtain ⟨r⟩ := (SSet.KanComplex.π.mk_eq_mk_iff (n := 0) (p := nerveIntLoop) (q := .const)).1 h
  have hrel := CategoryTheory.nerve.edgeElem_app_δ_one r.map (SSet.yonedaEquiv (𝟙 Δ[2]))
  have hface (i : Fin 3) :
      r.map.app _ ((Δ[2] : SSet.{0}).δ i (SSet.yonedaEquiv (𝟙 Δ[2]))) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ r.map) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
    have h1 := congrArg SSet.yonedaEquiv
      (SSet.yonedaEquiv_symm_comp (SSet.yonedaEquiv (SSet.stdSimplex.δ i)) r.map)
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1; exact h1.symm
  have h0 : CategoryTheory.nerve.edgeElem (r.map.app _ ((Δ[2] : SSet.{0}).δ 0
      (SSet.yonedaEquiv (𝟙 Δ[2])))) = Multiplicative.ofAdd (1 : ℤ) := by
    rw [hface 0, show (0 : Fin 3) = Fin.castSucc 0 from rfl, r.δ_castSucc_map]
    dsimp only [nerveIntLoop]
    exact congrArg CategoryTheory.nerve.edgeElem (Equiv.apply_symm_apply _ _)
  have h1 : CategoryTheory.nerve.edgeElem (r.map.app _ ((Δ[2] : SSet.{0}).δ 1
      (SSet.yonedaEquiv (𝟙 Δ[2])))) = (1 : Multiplicative ℤ) := by
    rw [hface 1, show (1 : Fin 3) = Fin.succ 0 from rfl, r.δ_succ_map]
    exact CategoryTheory.nerve.edgeElem_map _ _
  have h2 : CategoryTheory.nerve.edgeElem (r.map.app _ ((Δ[2] : SSet.{0}).δ 2
      (SSet.yonedaEquiv (𝟙 Δ[2])))) = (1 : Multiplicative ℤ) := by
    rw [hface 2, r.δ_map_of_gt 2 (by decide)]; exact CategoryTheory.nerve.edgeElem_map _ _
  rw [h0, h1, h2, mul_one] at hrel; exact absurd (congrArg Multiplicative.toAdd hrel) (by decide)

/-- The fundamental group `pointedPi 1 pointedNerveInt` of `Bℤ` is nontrivial. -/
theorem pointedPi_nerveInt_nontrivial : Nontrivial (pointedPi 1 pointedNerveInt) := by
  have hbase : pointedBaseVertex pointedNerveInt =
      ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)) := by
    dsimp only [pointedNerveInt]; exact pointedBaseVertex_mk_const _
  change Nontrivial (SSet.KanComplex.π 1 pointedNerveInt.right (pointedBaseVertex pointedNerveInt))
  dsimp only [pointedNerveInt] at hbase ⊢; rw [hbase]; exact nerveInt_pi_one_nontrivial

private theorem pointedKanBridge_witness_nerveInt :
    have _ : SSet.KanComplex pointedNerveInt.right := kanComplex_pointedNerveInt
    have _ : SSet.KanComplex pointedDiscretePUnit.{0}.right := kanComplex_pointedDiscretePUnit
    have _ : SSet.KanComplex (pointedProd pointedNerveInt pointedDiscretePUnit.{0}).right :=
      kanComplex_pointedProd _ _
    Nontrivial (pointedPi 1 pointedNerveInt) ∧
      (pointedPiMapHom 0 (𝟙 pointedNerveInt) = MonoidHom.id (pointedPi 1 pointedNerveInt)) ∧
      (pointedPiEquivOfIso 1 (Iso.refl pointedNerveInt) 1 = 1) ∧
      (∀ a b : pointedPi 1 (pointedProd pointedNerveInt pointedDiscretePUnit.{0}),
        pointedPiProdMulEquiv 0 pointedNerveInt pointedDiscretePUnit.{0} (a * b) =
          pointedPiProdMulEquiv 0 pointedNerveInt pointedDiscretePUnit.{0} a *
            pointedPiProdMulEquiv 0 pointedNerveInt pointedDiscretePUnit.{0} b) := by
  have _ : SSet.KanComplex pointedNerveInt.right := kanComplex_pointedNerveInt
  have _ : SSet.KanComplex pointedDiscretePUnit.{0}.right := kanComplex_pointedDiscretePUnit
  have _ : SSet.KanComplex (pointedProd pointedNerveInt pointedDiscretePUnit.{0}).right :=
    kanComplex_pointedProd _ _
  refine ⟨pointedPi_nerveInt_nontrivial,
    (kanHomotopyGroup_map_id_comp 0).2.2.1 pointedNerveInt,
    (kanHomotopyGroup_isoEquiv_pointed 1 (Iso.refl pointedNerveInt)).1,
    fun a b ↦ map_mul (pointedPiProdMulEquiv 0 pointedNerveInt pointedDiscretePUnit.{0}) a b⟩

end PaperLib.AlgebraicTopology.PointedKanDeltaInterop
