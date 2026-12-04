module

public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.Basic
public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.Category
public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.LocallyKan
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Basic
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Comparison
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Fibrancy
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Enrichment
public import TauCeti.AlgebraicTopology.Spectra.LevelFactorization

import TauCeti.AlgebraicTopology.Spectra.Suspension

/-!
# Pointed Homotopy Equivalences and Projective Cofibrancy of Symmetric Spectra

This module develops pointed simplicial homotopy equivalences in `PointedSSet` (unified onto
`CategoryTheory.SimplicialCategory.HomotopyEquiv` and `IsHomotopyEquiv`), projective cofibrancy
and functorial projective cofibrant replacement in `SymmetricSpectrum`, the counit pushout
presentation of based maps, the canonical sphere-augmentation trivial-action functor, projective
cofibrancy of free spectra and the sphere spectrum, and an explicit non-cofibrant symmetric
spectrum concentrated in degree `2`.

## Main declarations

* `TauCeti.PointedSSet.homEquivZeroSimplices`, `HomotopyEquiv`, `IsHomotopyEquivalence`: based
  simplicial homotopy equivalences unified directly as `abbrev`s onto
  `CategoryTheory.SimplicialCategory.{HomotopyEquiv, IsHomotopyEquiv}`, closure under
  isomorphisms, symmetry, `ihom`, `MonoidalClosed.pre`, and smashing, and forgetfulness to
  unpointed simplicial homotopy equivalences and weak equivalences; `[Nontrivial]` positive
  (`codiscreteBoolCollapse`) and negative (`unitBasepointEndo`) witnesses.
* `TauCeti.PointedSSet.isPushout_addBasepointForgetAdjunction_counit`,
  `TauCeti.PointedSSet.addBasepointObj₀Iso`: counit naturality pushout and canonical isomorphism
  `Δ[0]₊ ≅ 𝟙_ PointedSSet`.
* `TauCeti.SymmetricSpectrum.IsProjectivelyCofibrant`, `isProjectivelyCofibrant_initial`,
  `cofibrantReplacement`, `cofibrantReplacementπ`: projective cofibrancy, cofibrancy of the
  initial spectrum, and functorial replacement.
* `TauCeti.SymmetricSpectrum.projectiveCofibrations_free_map`, `llp_levelFibrations_free_map`,
  `isProjectivelyCofibrant_free_obj`, `isProjectivelyCofibrant_unit`,
  `isInitialSmashPowBasepointSucc`, `unitToSmashPowBasepoint`, `isIso_unitToSmashPowBasepoint`,
  `unitSmashPowBasepointIso`, `sphereToUnit`, `trivialActionFunctor`, `trivialSigmaTwoSpectrum`,
  `not_isProjectivelyCofibrant_trivialSigmaTwoSpectrum`: free spectra, the sphere spectrum, the
  sphere-augmentation trivial-action functor, and the non-cofibrant degree-`2` spectrum.
-/

public section

universe u

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial
open SSet.modelCategoryQuillen

namespace TauCeti

/-! ### Pointed simplicial homotopy equivalences -/

namespace PointedSSet

/-- The bijection identifying based morphisms `X ⟶ Y` with `0`-simplices of `Map_*(X, Y)`. -/
abbrev homEquivZeroSimplices (X Y : PointedSSet.{u}) :
    (X ⟶ Y) ≃ (((CategoryTheory.ihom X).obj Y).right) _⦋0⦌ := SimplicialCategory.homEquiv' X Y

/-- `homEquivZeroSimplices` is the `SimplicialCategory.homEquiv'` bijection of `PointedSSet`. -/
lemma homEquivZeroSimplices_def (X Y : PointedSSet.{u}) :
    homEquivZeroSimplices X Y = SimplicialCategory.homEquiv' X Y := by rfl

/-- Evaluating `homEquivZeroSimplices X Y f` on `(g, x)` yields `f.right.app m x`. -/
@[simp, grind =]
lemma homEquivZeroSimplices_apply_coe_app_apply {X Y : PointedSSet.{u}} (f : X ⟶ Y)
    {m : SimplexCategoryᵒᵖ} (g : op ⦋0⦌ ⟶ m) (x : X.right.obj m) :
    dsimp% (homEquivZeroSimplices X Y f : (basedMaps X Y).obj (op ⦋0⦌)).1.app m g x =
      f.right.app m x :=
  congrArg (fun ψ : (𝟙_ SSet.{u} ⟶ (CategoryTheory.ihom X.right).obj Y.right) ↦
    (ψ.app (op ⦋0⦌) PUnit.unit).app m g x) (eHomEquiv_basedMaps_ι f)

/-- Evaluating the morphism `(homEquivZeroSimplices X Y).symm φ` at `m` and `x` applies `φ` to the
constant map `m → ⦋0⦌`. -/
@[simp, grind =]
lemma homEquivZeroSimplices_symm_right_app_apply {X Y : PointedSSet.{u}}
    (φ : (((CategoryTheory.ihom X).obj Y).right) _⦋0⦌) (m : SimplexCategoryᵒᵖ)
    (x : X.right.obj m) :
    ((homEquivZeroSimplices X Y).symm φ).right.app m x =
      (φ : (basedMaps X Y).obj (op ⦋0⦌)).1.app m (SimplexCategory.const m.unop ⦋0⦌ 0).op x := by
  have h := congrArg (fun ψ : X.right ⟶ Y.right ↦ ψ.app m x)
    (eHomEquiv_symm_right ((SSet.unitHomEquiv _).symm φ))
  exact h.trans ((ihom_obj_right_map_coe_app_apply
    (SimplexCategory.const m.unop ⦋0⦌ 0).op φ (𝟙 m) x).trans
    (congrArg (fun k ↦ (φ : (basedMaps X Y).obj (op ⦋0⦌)).1.app m k x) (Category.comp_id _)))

/-- `Map_*(X, Y) ↪ Fun(X, Y)` sends the `0`-simplex of `f` to that of `f.right`. -/
lemma basedMaps_ι_app_homEquivZeroSimplices {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    (basedMaps X Y).ι.app (op ⦋0⦌) (homEquivZeroSimplices X Y f) =
      (SSet.ihomObj₀Equiv X.right Y.right).symm f.right := by
  apply (SSet.ihomObj₀Equiv X.right Y.right).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_epi (CartesianMonoidalCategory.fst X.right Δ[0])).1
  rw [SSet.fst_comp_ihomObj₀Equiv, SSet.ihomObjEquiv_apply]
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ?_)
  induction n using SimplexCategory.rec with | _ n
  exact ConcreteCategory.hom_ext _ _ fun ⟨x, a⟩ ↦
    homEquivZeroSimplices_apply_coe_app_apply f (SSet.stdSimplex.objEquiv a).op x

/-- A bundled pointed simplicial homotopy equivalence between `X` and `Y`, defined as a
`CategoryTheory.SimplicialCategory.HomotopyEquiv` in `PointedSSet`. -/
abbrev HomotopyEquiv (X Y : PointedSSet.{u}) :=
  CategoryTheory.SimplicialCategory.HomotopyEquiv X Y

/-- A based morphism `f : X ⟶ Y` is a *pointed simplicial homotopy equivalence* if it is a
simplicial homotopy equivalence (`CategoryTheory.SimplicialCategory.IsHomotopyEquiv`) in
`PointedSSet`. -/
abbrev IsHomotopyEquivalence {X Y : PointedSSet.{u}} (f : X ⟶ Y) : Prop :=
  CategoryTheory.SimplicialCategory.IsHomotopyEquiv f

/-- Existence of a based homotopy inverse `g` with connecting edges to the identities. -/
lemma IsHomotopyEquivalence.exists_inverse {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (h : IsHomotopyEquivalence f) :
    ∃ g : Y ⟶ X,
      Nonempty (SSet.Edge (homEquivZeroSimplices X X (f ≫ g)) (homEquivZeroSimplices X X (𝟙 X))) ∧
      Nonempty (SSet.Edge (homEquivZeroSimplices Y Y (g ≫ f)) (homEquivZeroSimplices Y Y (𝟙 Y))) :=
  h

/-- Definition expansion for `PointedSSet.IsHomotopyEquivalence`. -/
lemma isHomotopyEquivalence_iff {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    IsHomotopyEquivalence f ↔ ∃ g : Y ⟶ X,
      Nonempty (SSet.Edge (homEquivZeroSimplices X X (f ≫ g)) (homEquivZeroSimplices X X (𝟙 X))) ∧
      Nonempty (SSet.Edge (homEquivZeroSimplices Y Y (g ≫ f)) (homEquivZeroSimplices Y Y (𝟙 Y))) :=
  Iff.rfl

/-- Construct a `PointedSSet.IsHomotopyEquivalence` witness from a bundled `HomotopyEquiv`. -/
lemma HomotopyEquiv.isHomotopyEquivalence {X Y : PointedSSet.{u}} (e : HomotopyEquiv X Y) :
    IsHomotopyEquivalence e.toHom :=
  e.isHomotopyEquiv

/-- `IsHomotopyEquivalence f` holds iff `f` underlies a bundled `HomotopyEquiv`. -/
lemma isHomotopyEquivalence_iff_exists_homotopyEquiv {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    IsHomotopyEquivalence f ↔ ∃ e : HomotopyEquiv X Y, e.toHom = f :=
  CategoryTheory.SimplicialCategory.isHomotopyEquiv_iff_exists_homotopyEquiv f

/-- Symmetry: a pointed homotopy inverse of `f` is a pointed simplicial homotopy equivalence. -/
lemma IsHomotopyEquivalence.of_edges_symm {X Y : PointedSSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (eX : SSet.Edge (homEquivZeroSimplices X X (f ≫ g)) (homEquivZeroSimplices X X (𝟙 X)))
    (eY : SSet.Edge (homEquivZeroSimplices Y Y (g ≫ f)) (homEquivZeroSimplices Y Y (𝟙 Y))) :
    IsHomotopyEquivalence g :=
  ⟨f, ⟨eY⟩, ⟨eX⟩⟩

/-- Every isomorphism of pointed simplicial sets is a pointed simplicial homotopy equivalence. -/
lemma IsHomotopyEquivalence.of_isIso {X Y : PointedSSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsHomotopyEquivalence f :=
  CategoryTheory.SimplicialCategory.IsHomotopyEquiv.of_isIso f

/-- The identity morphism is a pointed simplicial homotopy equivalence. -/
lemma IsHomotopyEquivalence.id (X : PointedSSet.{u}) : IsHomotopyEquivalence (𝟙 X) :=
  IsHomotopyEquivalence.of_isIso (𝟙 X)

/-- Transport an edge of `Map_*(X, X)` along `φ : Map_*(X, X) ⟶ Map_*(A, A)`. -/
private def mapEndoEdge {X A : PointedSSet.{u}} {u : X ⟶ X} {u' : A ⟶ A}
    (φ : ((CategoryTheory.ihom X).obj X).right ⟶ ((CategoryTheory.ihom A).obj A).right)
    (e : SSet.Edge (homEquivZeroSimplices X X u) (homEquivZeroSimplices X X (𝟙 X)))
    (hu : φ.app (op ⦋0⦌) (homEquivZeroSimplices X X u) = homEquivZeroSimplices A A u')
    (hid : φ.app (op ⦋0⦌) (homEquivZeroSimplices X X (𝟙 X)) = homEquivZeroSimplices A A (𝟙 A)) :
    SSet.Edge (homEquivZeroSimplices A A u') (homEquivZeroSimplices A A (𝟙 A)) :=
  (e.map φ).ofEq hu hid

/-- Pointed homotopy equivalences are stable under pre- and post-composition with isomorphisms. -/
lemma IsHomotopyEquivalence.of_iso_comp_iso {A X Y B : PointedSSet.{u}} (e₁ : A ≅ X)
    {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) (e₂ : Y ≅ B) :
    IsHomotopyEquivalence (e₁.hom ≫ f ≫ e₂.hom) := by
  obtain ⟨g, ⟨eX⟩, ⟨eY⟩⟩ := hf
  let conj {U V : PointedSSet.{u}} (i : U ≅ V) :
      ((CategoryTheory.ihom V).obj V).right ⟶ ((CategoryTheory.ihom U).obj U).right :=
    (((MonoidalClosed.pre i.hom).app V) ≫ (CategoryTheory.ihom U).map i.inv).right
  have hconj {U V : PointedSSet.{u}} (i : U ≅ V) (u : V ⟶ V) :
      (conj i).app (op ⦋0⦌) (homEquivZeroSimplices V V u) =
        homEquivZeroSimplices U U (i.hom ≫ u ≫ i.inv) := ihom_obj_right_ext fun _ _ _ ↦ by
    simp [conj, ihom_map_right_app_coe_app_apply, pre_right_app_coe_app_apply,
      homEquivZeroSimplices_apply_coe_app_apply]
  exact ⟨e₂.inv ≫ g ≫ e₁.inv,
    ⟨mapEndoEdge (conj e₁) eX (by rw [hconj]; simp [Category.assoc]) (by rw [hconj]; simp)⟩,
    ⟨mapEndoEdge (conj e₂.symm) eY (by rw [hconj]; simp [Category.assoc]) (by rw [hconj]; simp)⟩⟩

/-- Pointed simplicial homotopy equivalences are preserved by `Map_*(K, -)`. -/
lemma IsHomotopyEquivalence.ihom_map (K : PointedSSet.{u}) {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) : IsHomotopyEquivalence ((CategoryTheory.ihom K).map f) := by
  obtain ⟨g, ⟨eX⟩, ⟨eY⟩⟩ := hf
  let post (A : PointedSSet.{u}) := (MonoidalClosed.curry (MonoidalClosed.curry (
    (α_ K ((CategoryTheory.ihom K).obj A) ((CategoryTheory.ihom A).obj A)).inv ≫
    ((ihom.ev K).app A ▷ (CategoryTheory.ihom A).obj A) ≫ (ihom.ev A).app A))).right
  have hpost (A : PointedSSet.{u}) (u : A ⟶ A) :
      (post A).app (op ⦋0⦌) (homEquivZeroSimplices A A u) =
      homEquivZeroSimplices _ _ ((CategoryTheory.ihom K).map u) := by
    refine ihom_obj_right_ext fun _ _ _ ↦ ihom_obj_right_ext fun _ _ _ ↦ ?_
    dsimp only [post]
    rw [curry_right_app_coe_app_apply, curry_right_app_coe_app_apply, comp_right_app_apply,
      comp_right_app_apply, map_smashMk, associator_inv_app_smashMk, whiskerRight_app_smashMk,
      ihom_ev_app_right_app_smashMk, ihom_ev_app_right_app_smashMk]
    simp only [ihom_obj_right_map_coe_app_apply, Category.comp_id,
      homEquivZeroSimplices_apply_coe_app_apply, ihom_map_right_app_coe_app_apply]
  exact ⟨(CategoryTheory.ihom K).map g,
    ⟨mapEndoEdge (post X) eX (by rw [hpost, CategoryTheory.Functor.map_comp])
      (by rw [hpost, CategoryTheory.Functor.map_id])⟩,
    ⟨mapEndoEdge (post Y) eY (by rw [hpost, CategoryTheory.Functor.map_comp])
      (by rw [hpost, CategoryTheory.Functor.map_id])⟩⟩

/-- Pointed simplicial homotopy equivalences are preserved by `Map_*(-, Z)`. -/
lemma IsHomotopyEquivalence.pre_app {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) (Z : PointedSSet.{u}) :
    IsHomotopyEquivalence ((MonoidalClosed.pre f).app Z) := by
  obtain ⟨g, ⟨eX⟩, ⟨eY⟩⟩ := hf
  let preM (A : PointedSSet.{u}) := (MonoidalClosed.curry (MonoidalClosed.curry (
    (A ◁ (β_ ((CategoryTheory.ihom A).obj Z) ((CategoryTheory.ihom A).obj A)).hom) ≫
    (α_ A ((CategoryTheory.ihom A).obj A) ((CategoryTheory.ihom A).obj Z)).inv ≫
    ((ihom.ev A).app A ▷ (CategoryTheory.ihom A).obj Z) ≫ (ihom.ev A).app Z))).right
  have hpre (A : PointedSSet.{u}) (u : A ⟶ A) :
      (preM A).app (op ⦋0⦌) (homEquivZeroSimplices A A u) =
      homEquivZeroSimplices _ _ ((MonoidalClosed.pre u).app Z) := by
    refine ihom_obj_right_ext fun _ _ _ ↦ ihom_obj_right_ext fun _ _ _ ↦ ?_
    dsimp only [preM]
    rw [curry_right_app_coe_app_apply, curry_right_app_coe_app_apply, comp_right_app_apply,
      comp_right_app_apply, comp_right_app_apply, map_smashMk, whiskerLeft_app_smashMk,
      braiding_hom_app_smashMk, associator_inv_app_smashMk, whiskerRight_app_smashMk,
      ihom_ev_app_right_app_smashMk, ihom_ev_app_right_app_smashMk]
    simp only [ihom_obj_right_map_coe_app_apply, Category.comp_id,
      homEquivZeroSimplices_apply_coe_app_apply, pre_right_app_coe_app_apply]
  exact ⟨(MonoidalClosed.pre g).app Z,
    ⟨mapEndoEdge (preM Y) eY (by rw [hpre, MonoidalClosed.pre_map, NatTrans.comp_app])
      (by rw [hpre, MonoidalClosed.pre_id, NatTrans.id_app])⟩,
    ⟨mapEndoEdge (preM X) eX (by rw [hpre, MonoidalClosed.pre_map, NatTrans.comp_app])
      (by rw [hpre, MonoidalClosed.pre_id, NatTrans.id_app])⟩⟩

/-- Pointed simplicial homotopy equivalences are preserved by left smashing `K ◁ -`. -/
lemma IsHomotopyEquivalence.whiskerLeft (K : PointedSSet.{u}) {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) : IsHomotopyEquivalence (K ◁ f) := by
  obtain ⟨g, ⟨eX⟩, ⟨eY⟩⟩ := hf
  let wl (A : PointedSSet.{u}) := (MonoidalClosed.curry (
    (α_ K A ((CategoryTheory.ihom A).obj A)).hom ≫ (K ◁ (ihom.ev A).app A))).right
  have hwl (A : PointedSSet.{u}) (u : A ⟶ A) : (wl A).app (op ⦋0⦌) (homEquivZeroSimplices A A u) =
      homEquivZeroSimplices _ _ (K ◁ u) := by
    refine ihom_obj_right_ext fun _ _ z ↦ ?_
    induction z using smashMk_induction with | h _ _
    dsimp only [wl]
    rw [curry_right_app_coe_app_apply]
    simp only [comp_right_app_apply, associator_hom_app_smashMk, whiskerLeft_app_smashMk,
      ihom_ev_app_right_app_smashMk, ihom_obj_right_map_coe_app_apply, Category.comp_id,
      homEquivZeroSimplices_apply_coe_app_apply]
  exact ⟨K ◁ g,
    ⟨mapEndoEdge (wl X) eX (by rw [hwl, MonoidalCategory.whiskerLeft_comp])
      (by rw [hwl, MonoidalCategory.whiskerLeft_id])⟩,
    ⟨mapEndoEdge (wl Y) eY (by rw [hwl, MonoidalCategory.whiskerLeft_comp])
      (by rw [hwl, MonoidalCategory.whiskerLeft_id])⟩⟩

/-- Pointed simplicial homotopy equivalences are preserved by right smashing `- ▷ K`. -/
lemma IsHomotopyEquivalence.whiskerRight {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) (K : PointedSSet.{u}) :
    IsHomotopyEquivalence (f ▷ K) := by
  have heq : f ▷ K = (β_ X K).hom ≫ (K ◁ f) ≫ (β_ K Y).hom := by simp
  rw [heq]
  exact IsHomotopyEquivalence.of_iso_comp_iso (β_ X K) (IsHomotopyEquivalence.whiskerLeft K hf)
    (β_ K Y)

/-- Convert a `1`-simplex in `Map_*(X, Y)` into an unpointed simplicial homotopy. -/
private noncomputable def edgeToUnpointedHomotopy {X Y : PointedSSet.{u}} {u v : X ⟶ Y}
    (e : SSet.Edge (homEquivZeroSimplices X Y u) (homEquivZeroSimplices X Y v)) :
    SSet.Homotopy u.right v.right :=
  SSet.ihomEdgeEquiv u.right v.right
    ((e.map (basedMaps X Y).ι).ofEq
      (basedMaps_ι_app_homEquivZeroSimplices u)
      (basedMaps_ι_app_homEquivZeroSimplices v))

/-- Every pointed simplicial homotopy equivalence forgets to an unpointed homotopy equiv. -/
theorem IsHomotopyEquivalence.exists_unpointed_homotopy_inverse {X Y : PointedSSet.{u}}
    {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) :
    ∃ g : Y.right ⟶ X.right,
      Nonempty (SSet.Homotopy (f.right ≫ g) (𝟙 X.right)) ∧
      Nonempty (SSet.Homotopy (g ≫ f.right) (𝟙 Y.right)) := by
  obtain ⟨g, ⟨eX⟩, ⟨eY⟩⟩ := hf
  exact ⟨g.right, ⟨edgeToUnpointedHomotopy eX⟩, ⟨edgeToUnpointedHomotopy eY⟩⟩

/-- Every pointed simplicial homotopy equivalence forgets to a weak homotopy equivalence. -/
theorem IsHomotopyEquivalence.isWeakHomotopyEquivalence_right {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) : SSet.IsWeakHomotopyEquivalence f.right := by
  obtain ⟨_, ⟨H₁⟩, ⟨H₂⟩⟩ := IsHomotopyEquivalence.exists_unpointed_homotopy_inverse hf
  exact SSet.IsWeakHomotopyEquivalence.of_homotopy f.right H₁ H₂

/-- Every pointed simplicial homotopy equivalence forgets to a Kan–Quillen weak equivalence. -/
theorem IsHomotopyEquivalence.weakEquivalence_right {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquivalence f) : HomotopicalAlgebra.WeakEquivalence f.right := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := IsHomotopyEquivalence.exists_unpointed_homotopy_inverse hf
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv f.right g H₁ H₂

/-! #### Non-vacuity and separation witnesses for `PointedSSet.IsHomotopyEquivalence` -/

/-- The nerve of the codiscrete groupoid on `ULift Bool`, pointed at `false`. -/
noncomputable def pointedCodiscreteBool : PointedSSet.{u} :=
  Under.mk (SSet.const (show (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ from
    Codiscrete.equivFun.symm fun _ ↦ ULift.up false))

/-- Definition expansion for `pointedCodiscreteBool`. -/
lemma pointedCodiscreteBool_def :
    pointedCodiscreteBool.{u} =
      Under.mk (SSet.const (show (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ from
        Codiscrete.equivFun.symm fun _ ↦ ULift.up false)) := by rfl

/-- The underlying simplicial set of `pointedCodiscreteBool` is
`nerve (Codiscrete (ULift Bool))`. -/
@[simp, grind =]
lemma pointedCodiscreteBool_right :
    pointedCodiscreteBool.{u}.right = nerve (Codiscrete (ULift.{u} Bool)) := by rfl

/-- `pointedCodiscreteBool` has `[Nontrivial]` `0`-simplices (`false` and `true`). -/
instance nontrivial_pointedCodiscreteBool :
    Nontrivial (pointedCodiscreteBool.{u}.right _⦋0⦌) :=
  ⟨⟨Codiscrete.equivFun.symm fun _ ↦ ULift.up false,
    Codiscrete.equivFun.symm fun _ ↦ ULift.up true, fun h ↦ by
      have hb := congrArg (fun q ↦ (Codiscrete.equivFun q 0).down) h
      exact Bool.false_ne_true hb⟩⟩

/-- The collapse morphism `pointedCodiscreteBool ⟶ *` onto the basepoint `Δ[0]`. -/
noncomputable def codiscreteBoolCollapse :
    pointedCodiscreteBool.{u} ⟶ Under.mk (𝟙 (Δ[0] : SSet.{u})) :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Definition expansion for `codiscreteBoolCollapse`. -/
lemma codiscreteBoolCollapse_def :
    codiscreteBoolCollapse.{u} =
      Under.homMk (SSet.stdSimplex.isTerminalObj₀.from pointedCodiscreteBool.{u}.right)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) := by rfl

/-- The underlying simplicial map of `codiscreteBoolCollapse` is the terminal map to `Δ[0]`. -/
@[simp, grind =]
lemma codiscreteBoolCollapse_right :
    codiscreteBoolCollapse.{u}.right =
      SSet.stdSimplex.isTerminalObj₀.from pointedCodiscreteBool.{u}.right := by rfl

/-- `codiscreteBoolCollapse` is a pointed simplicial homotopy equivalence. -/
theorem isHomotopyEquivalence_codiscreteBoolCollapse :
    IsHomotopyEquivalence codiscreteBoolCollapse.{u} := by
  classical
  let pt : PointedSSet.{u} := Under.mk (𝟙 (Δ[0] : SSet.{u}))
  let g : pt ⟶ pointedCodiscreteBool.{u} := Under.mkIdInitial.to pointedCodiscreteBool.{u}
  have hgf : g ≫ codiscreteBoolCollapse.{u} = 𝟙 pt :=
    Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hpt_val (k : ℕ) (j : Fin (k + 1)) :
      Codiscrete.equivFun (pointedCodiscreteBool.{u}.point (op ⦋k⦌)) j = ULift.up false :=
    congrArg (fun q ↦ Codiscrete.equivFun q j)
      (point_mk (SSet.const (show (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ from
        Codiscrete.equivFun.symm fun _ ↦ ULift.up false)) (op ⦋k⦌))
  let e1 : (((CategoryTheory.ihom pointedCodiscreteBool.{u}).obj
      pointedCodiscreteBool.{u}).right) _⦋1⦌ :=
    ⟨{ app := fun ⟨k⟩ α ↦ ↾fun x ↦ Codiscrete.equivFun.symm fun j ↦
          if α.unop.toOrderHom j = 0 then ULift.up false else Codiscrete.equivFun x j
       naturality := fun {c d} _ _ ↦ by
          rcases c with ⟨k⟩; rcases d with ⟨l⟩
          induction k using SimplexCategory.rec with | _ k
          induction l using SimplexCategory.rec with | _ l
          exact ConcreteCategory.hom_ext _ _ fun _ ↦ Codiscrete.equivFun.injective rfl },
      (mem_basedMaps_iff _).2 fun ⟨k⟩ α ↦ by
        induction k using SimplexCategory.rec with | _ k
        refine Codiscrete.equivFun.injective (funext fun j ↦ ?_)
        change (if α.unop.toOrderHom j = 0 then ULift.up false else _) = _
        rw [hpt_val, ite_self]⟩
  refine (isHomotopyEquivalence_iff _).2 ⟨g, ⟨SSet.Edge.mk e1 ?_ ?_⟩,
    ⟨(SSet.Edge.id (homEquivZeroSimplices pt pt (𝟙 pt))).ofEq
      (congrArg (homEquivZeroSimplices pt pt) hgf).symm rfl⟩⟩
  · refine ihom_obj_right_ext fun ⟨k⟩ α x ↦ ?_
    induction k using SimplexCategory.rec with | _ k
    refine Codiscrete.equivFun.injective (funext fun j ↦ ?_)
    have h0 : ((SimplexCategory.δ (1 : Fin 2)).op ≫ α).unop.toOrderHom j = 0 := by
      simp [SimplexCategory.δ, Fin.eq_zero (α.unop.toOrderHom j)]
    have hfg : (codiscreteBoolCollapse.{u} ≫ g).right.app (op ⦋k⦌) x =
        pointedCodiscreteBool.{u}.point (op ⦋k⦌) :=
      (congrArg (g.right.app (op ⦋k⦌)) (hom_app pt (op ⦋k⦌) _)).trans (app_point g (op ⦋k⦌))
    rw [homEquivZeroSimplices_apply_coe_app_apply, hfg, hpt_val]
    change (if ((SimplexCategory.δ (1 : Fin 2)).op ≫ α).unop.toOrderHom j = 0 then
      ULift.up false else Codiscrete.equivFun x j) = ULift.up false
    rw [h0]; rfl
  · refine ihom_obj_right_ext fun ⟨k⟩ α x ↦ ?_
    induction k using SimplexCategory.rec with | _ k
    refine Codiscrete.equivFun.injective (funext fun j ↦ ?_)
    have h1 : ((SimplexCategory.δ (0 : Fin 2)).op ≫ α).unop.toOrderHom j = 1 := by
      simp [SimplexCategory.δ, Fin.eq_zero (α.unop.toOrderHom j)]
    rw [homEquivZeroSimplices_apply_coe_app_apply]
    change (if ((SimplexCategory.δ (0 : Fin 2)).op ≫ α).unop.toOrderHom j = 0 then
      ULift.up false else Codiscrete.equivFun x j) = Codiscrete.equivFun x j
    rw [h1]; rfl

/-- `codiscreteBoolCollapse` is not an isomorphism. -/
theorem not_isIso_codiscreteBoolCollapse : ¬ IsIso codiscreteBoolCollapse.{u} := by
  intro hiso
  have hinj : Function.Injective (codiscreteBoolCollapse.{u}.right.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).1
      (inferInstanceAs (Mono ((forgetBasepoint.map codiscreteBoolCollapse.{u}).app (op ⦋0⦌))))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (pointedCodiscreteBool.{u}.right _⦋0⦌)
  exact hxy (hinj (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

/-- The constant-at-basepoint endomorphism `S⁰ ⟶ S⁰` of the `[Nontrivial]` unit `𝟙_ PointedSSet`. -/
def unitBasepointEndo : (𝟙_ PointedSSet.{u}) ⟶ 𝟙_ PointedSSet.{u} :=
  Under.homMk (SSet.const ((𝟙_ PointedSSet.{u}).point (op ⦋0⦌)))
    (by ext m x; exact (map_point _ _).trans (hom_app _ m x).symm)

/-- Definition expansion for `unitBasepointEndo`. -/
lemma unitBasepointEndo_def :
    unitBasepointEndo.{u} =
      Under.homMk (SSet.const ((𝟙_ PointedSSet.{u}).point (op ⦋0⦌)))
        (by ext m x; exact (map_point _ _).trans (hom_app _ m x).symm) := by rfl

/-- `unitBasepointEndo` sends every simplex of `𝟙_ PointedSSet` to the basepoint. -/
@[simp, grind =]
lemma unitBasepointEndo_right_app (m : SimplexCategoryᵒᵖ)
    (s : (𝟙_ PointedSSet.{u}).right.obj m) :
    unitBasepointEndo.{u}.right.app m s = (𝟙_ PointedSSet.{u}).point m := by
  exact map_point (𝟙_ PointedSSet.{u}) _

/-- The unit `𝟙_ PointedSSet` has `[Nontrivial]` `0`-simplices. -/
instance nontrivial_tensorUnit_zero : Nontrivial ((𝟙_ PointedSSet.{u}).right _⦋0⦌) :=
  ⟨⟨tensorUnitSimplex (op ⦋0⦌), (𝟙_ PointedSSet.{u}).point (op ⦋0⦌),
    tensorUnitSimplex_ne_point (op ⦋0⦌)⟩⟩

/-- `unitBasepointEndo` is not a pointed simplicial homotopy equivalence. -/
theorem not_isHomotopyEquivalence_unitBasepointEndo :
    ¬ IsHomotopyEquivalence unitBasepointEndo.{u} := by
  classical
  intro hf
  obtain ⟨g, ⟨H⟩, -⟩ := IsHomotopyEquivalence.exists_unpointed_homotopy_inverse hf
  let disc : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  let q : (𝟙_ PointedSSet.{u}).right ⟶ disc :=
    { app m := ↾fun s ↦ ULift.up (decide (s = tensorUnitSimplex m))
      naturality _ _ _ := by
        ext s; rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl <;>
          simp [disc, (tensorUnitSimplex_ne_point _).symm] }
  let Hq := H.postcomp q
  have hvert (v : (𝟙_ PointedSSet.{u}).right _⦋0⦌) :
      (unitBasepointEndo.right ≫ g ≫ q).app (op ⦋0⦌) v = q.app (op ⦋0⦌) v := by
    have h0 : disc.δ 1 (Hq.h.app (op ⦋1⦌) (SSet.verticalEdge v)) =
        (unitBasepointEndo.right ≫ g ≫ q).app (op ⦋0⦌) v := by
      rw [← SSet.δ_naturality_apply Hq.h 1, SSet.δ_one_verticalEdge,
        ← types_comp_apply (SSet.ι₀.app _), ← NatTrans.comp_app, Hq.h₀, Category.assoc]
    have h1 : disc.δ 0 (Hq.h.app (op ⦋1⦌) (SSet.verticalEdge v)) = q.app (op ⦋0⦌) v := by
      rw [← SSet.δ_naturality_apply Hq.h 0, SSet.δ_zero_verticalEdge,
        ← types_comp_apply (SSet.ι₁.app _), ← NatTrans.comp_app, Hq.h₁, Category.id_comp]
    exact h0.symm.trans h1
  have hneq := congrArg ULift.down
    (((hvert (tensorUnitSimplex (op ⦋0⦌))).symm.trans (by simp [unitBasepointEndo])).trans
      (hvert ((𝟙_ PointedSSet.{u}).point (op ⦋0⦌))))
  simp [q, (tensorUnitSimplex_ne_point (op ⦋0⦌)).symm] at hneq

/-! ### Pushout presentation of based morphisms via `addBasepoint ⊣ forgetBasepoint` -/

/-- The counit naturality square for `addBasepoint ⊣ forgetBasepoint` is a pushout square. -/
theorem isPushout_addBasepointForgetAdjunction_counit {X Y : PointedSSet.{u}} (i : X ⟶ Y) :
    IsPushout (addBasepoint.map i.right) (addBasepointForgetAdjunction.counit.app X)
      (addBasepointForgetAdjunction.counit.app Y) i := by
  have hcou {Z W : PointedSSet.{u}} (m : Z ⟶ W) :
      addBasepointForgetAdjunction.homEquiv Z.right W
        (addBasepointForgetAdjunction.counit.app Z ≫ m) = m.right := by
    have h1 : addBasepointForgetAdjunction.homEquiv Z.right ((𝟭 PointedSSet.{u}).obj Z)
        (addBasepointForgetAdjunction.counit.app Z) = 𝟙 Z.right := by
      rw [Adjunction.homEquiv_apply_eq, Adjunction.homEquiv_counit,
        CategoryTheory.Functor.map_id, Category.id_comp]; rfl
    rw [Adjunction.homEquiv_naturality_right, h1]; exact Category.id_comp _
  have hcond (s : PushoutCocone (addBasepoint.map i.right)
      (addBasepointForgetAdjunction.counit.app X)) :
      i.right ≫ addBasepointForgetAdjunction.homEquiv Y.right s.pt s.inl = s.inr.right := by
    have h := congrArg (addBasepointForgetAdjunction.homEquiv X.right s.pt) s.condition
    rwa [Adjunction.homEquiv_naturality_left, hcou] at h
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (addBasepointForgetAdjunction.counit.naturality i)
    (fun s ↦ Under.homMk (addBasepointForgetAdjunction.homEquiv Y.right s.pt s.inl) (by
      change Y.hom ≫ addBasepointForgetAdjunction.homEquiv Y.right s.pt s.inl = s.pt.hom
      rw [← Under.w i, Category.assoc, hcond s]; exact Under.w s.inr))
    (fun s ↦ (addBasepointForgetAdjunction.homEquiv Y.right s.pt).injective (hcou _))
    (fun s ↦ Under.UnderMorphism.ext (hcond s))
    (fun s m hml _ ↦ Under.UnderMorphism.ext (by
      have h := congrArg (addBasepointForgetAdjunction.homEquiv Y.right s.pt) hml
      rwa [hcou] at h)))

/-- The canonical isomorphism `Δ[0]₊ ≅ 𝟙_ PointedSSet` identifying `Δ[0]₊` with `S⁰`. -/
noncomputable def addBasepointObj₀Iso :
    addBasepoint.obj (Δ[0] : SSet.{u}) ≅ 𝟙_ PointedSSet.{u} := by
  classical
  let h := (addBasepointHomEquiv (Δ[0] : SSet.{u}) (𝟙_ PointedSSet.{u})).symm
    (SSet.const (tensorUnitSimplex (op ⦋0⦌)))
  have hh (n : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj n) : h.right.app n (some x) =
      tensorUnitSimplex n := (addBasepointHomEquiv_symm_app_some _ n x).trans
    (by rw [SSet.const_app]; exact map_tensorUnitSimplex _)
  refine ⟨h, Under.homMk
    { app n := ↾fun s ↦
        if s = tensorUnitSimplex n then some (SSet.stdSimplex.const 0 0 n) else none
      naturality n m θ := by
        ext s
        change (if (𝟙_ PointedSSet.{u}).right.map θ s = tensorUnitSimplex m then _ else none) =
          (if s = tensorUnitSimplex n then _ else none).map ((Δ[0] : SSet.{u}).map θ)
        rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
        · simp [(tensorUnitSimplex_ne_point _).symm]
        · simp only [map_tensorUnitSimplex, ↓reduceIte, Option.map_some]
          exact congrArg some (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) }
    (by ext n a; simp [hom_app, (tensorUnitSimplex_ne_point n).symm]; rfl), ?_, ?_⟩
  · apply (addBasepointHomEquiv (Δ[0] : SSet.{u}) _).injective
    rw [addBasepointHomEquiv_comp]
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, addBasepointHomEquiv_apply_app, hh]
    change (if tensorUnitSimplex.{u} n = tensorUnitSimplex.{u} n then _ else none) = some x
    rw [ite_eq_left rfl]
    exact congrArg some (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  · ext n s
    change h.right.app n (if s = tensorUnitSimplex n then _ else _) = s
    rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · simp [h, (tensorUnitSimplex_ne_point n).symm]
    · simp only [↓reduceIte]; exact hh n _

/-- `addBasepointObj₀Iso.hom` maps every non-basepoint simplex `some x` to `tensorUnitSimplex n`. -/
@[simp]
lemma addBasepointObj₀Iso_hom_right_app_some (n : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj n) :
    addBasepointObj₀Iso.{u}.hom.right.app n (some x) = tensorUnitSimplex n :=
  (addBasepointHomEquiv_symm_app_some _ n x).trans
    (by rw [SSet.const_app]; exact map_tensorUnitSimplex _)

/-- `addBasepointObj₀Iso.inv` maps `tensorUnitSimplex n` to the unique non-basepoint simplex of
`Δ[0]₊`. -/
@[simp]
lemma addBasepointObj₀Iso_inv_right_app_tensorUnitSimplex (n : SimplexCategoryᵒᵖ) :
    addBasepointObj₀Iso.{u}.inv.right.app n (tensorUnitSimplex n) =
      some (SSet.stdSimplex.const 0 0 n) := by
  classical
  change (if tensorUnitSimplex.{u} n = tensorUnitSimplex.{u} n then _ else none) = _; simp

end PointedSSet

/-! ### Projective cofibrancy and functorial cofibrant replacement in `SymmetricSpectrum` -/

namespace SymmetricSpectrum

open PointedSSet
open scoped DayFunctor

/-- `A` is *projectively cofibrant* if `initial.to A` is a projective cofibration. -/
class IsProjectivelyCofibrant (A : SymmetricSpectrum) : Prop where
  /-- The initial morphism `⊥ ⟶ A` is a projective cofibration. -/
  projectiveCofibrations_initial_to : projectiveCofibrations (initial.to A)

/-- Characterization of `IsProjectivelyCofibrant A` by the definition `initial.to A`. -/
@[simp, grind =]
lemma isProjectivelyCofibrant_iff (A : SymmetricSpectrum) :
    IsProjectivelyCofibrant A ↔ projectiveCofibrations (initial.to A) :=
  ⟨fun h ↦ h.projectiveCofibrations_initial_to, fun h ↦ ⟨h⟩⟩

/-- `A` is projectively cofibrant iff `initial.to A` lifts against level trivial fibrations. -/
lemma isProjectivelyCofibrant_iff_llp (A : SymmetricSpectrum) :
    IsProjectivelyCofibrant A ↔ levelTrivialFibrations.llp (initial.to A) := by
  rw [isProjectivelyCofibrant_iff,
    MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations]

/-- `A` is projectively cofibrant iff `B ⟶ A` is a projective cofibration for any initial `B`. -/
lemma isProjectivelyCofibrant_iff_of_isInitial {B A : SymmetricSpectrum} (hB : IsInitial B)
    (i : B ⟶ A) : IsProjectivelyCofibrant A ↔ projectiveCofibrations i := by
  rw [isProjectivelyCofibrant_iff,
    ← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations]
  exact MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (initialIsInitial.uniqueUpToIso hB) (Iso.refl A) (initialIsInitial.hom_ext _ _))

/-- Projective cofibrancy is preserved by isomorphisms of symmetric spectra. -/
lemma IsProjectivelyCofibrant.of_iso {A B : SymmetricSpectrum} (e : A ≅ B)
    [hA : IsProjectivelyCofibrant A] : IsProjectivelyCofibrant B := by
  rw [isProjectivelyCofibrant_iff,
    ← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hA ⊢
  rw [← (initial.hom_ext (initial.to A ≫ e.hom) (initial.to B))]
  exact MorphismProperty.comp_mem _ _ _ hA (MorphismProperty.llp_of_isIso _ _)

/-- Isomorphic symmetric spectra have equivalent projective cofibrancy. -/
lemma isProjectivelyCofibrant_iff_of_iso {A B : SymmetricSpectrum} (e : A ≅ B) :
    IsProjectivelyCofibrant A ↔ IsProjectivelyCofibrant B :=
  ⟨fun _ ↦ IsProjectivelyCofibrant.of_iso e, fun _ ↦ IsProjectivelyCofibrant.of_iso e.symm⟩

/-- Projective cofibrancy is stable under retracts. -/
lemma IsProjectivelyCofibrant.of_retract {A B : SymmetricSpectrum} (r : Retract A B)
    [hB : IsProjectivelyCofibrant B] : IsProjectivelyCofibrant A := by
  rw [isProjectivelyCofibrant_iff,
    ← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations] at hB ⊢
  exact MorphismProperty.of_retract (show RetractArrow (initial.to A) (initial.to B) from
    ⟨Arrow.homMk (𝟙 _) r.i (initial.hom_ext _ _), Arrow.homMk (𝟙 _) r.r (initial.hom_ext _ _),
      by ext <;> simp [r.retract]⟩) hB

/-- The initial symmetric spectrum `⊥_ SymmetricSpectrum` is projectively cofibrant. -/
instance isProjectivelyCofibrant_initial : IsProjectivelyCofibrant (⊥_ SymmetricSpectrum) := by
  rw [isProjectivelyCofibrant_iff, initial.hom_ext (initial.to (⊥_ SymmetricSpectrum)) (𝟙 _),
    ← MorphismProperty.llp_eq_of_wfs projectiveCofibrations levelTrivialFibrations]
  exact MorphismProperty.llp_of_isIso _ _

/-- Chosen functorial factorization data for `(projectiveCofibrations, levelTrivialFibrations)`. -/
private noncomputable def projectiveFactorization :
    MorphismProperty.FunctorialFactorizationData projectiveCofibrations levelTrivialFibrations :=
  MorphismProperty.functorialFactorizationData projectiveCofibrations levelTrivialFibrations

/-- The functor sending a symmetric spectrum `X` to the arrow `⊥_ SymmetricSpectrum ⟶ X`. -/
private noncomputable def initialArrowFunctor :
    SymmetricSpectrum ⥤ Arrow SymmetricSpectrum where
  obj X := Arrow.mk (initial.to X)
  map {X Y} f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- Functorial projective cofibrant replacement `Q : SymmetricSpectrum ⥤ SymmetricSpectrum`. -/
noncomputable def cofibrantReplacement : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  initialArrowFunctor ⋙ projectiveFactorization.Z

/-- Natural level trivial fibration `cofibrantReplacement ⟶ 𝟭 SymmetricSpectrum`. -/
noncomputable def cofibrantReplacementπ : cofibrantReplacement ⟶ 𝟭 SymmetricSpectrum :=
  Functor.whiskerLeft initialArrowFunctor projectiveFactorization.p

/-- For every symmetric spectrum `X`, `cofibrantReplacement.obj X` is projectively cofibrant. -/
instance isProjectivelyCofibrant_cofibrantReplacement_obj (X : SymmetricSpectrum) :
    IsProjectivelyCofibrant (cofibrantReplacement.obj X) := by
  rw [isProjectivelyCofibrant_iff]
  have hi : initial.to (cofibrantReplacement.obj X) =
      projectiveFactorization.i.app (initialArrowFunctor.obj X) := initial.hom_ext _ _
  rw [hi]; exact projectiveFactorization.hi _

/-- Each component `cofibrantReplacementπ.app X` is a level trivial fibration. -/
theorem levelTrivialFibrations_cofibrantReplacementπ_app (X : SymmetricSpectrum) :
    levelTrivialFibrations (cofibrantReplacementπ.app X) :=
  projectiveFactorization.hp _

/-- For every symmetric spectrum `X`, `cofibrantReplacementπ.app X` is a level fibration. -/
lemma levelFibrations_cofibrantReplacementπ_app (X : SymmetricSpectrum) :
    levelFibrations (cofibrantReplacementπ.app X) :=
  levelTrivialFibrations_le_levelFibrations _ (levelTrivialFibrations_cofibrantReplacementπ_app X)

/-- For every symmetric spectrum `X`, `cofibrantReplacementπ.app X` is a level equivalence. -/
lemma levelEquivalences_cofibrantReplacementπ_app (X : SymmetricSpectrum) :
    levelEquivalences (cofibrantReplacementπ.app X) :=
  levelTrivialFibrations_le_levelEquivalences _ (levelTrivialFibrations_cofibrantReplacementπ_app X)

/-! ### Projective cofibrancy of free spectra and the sphere spectrum -/

/-- If `i.right` is a monomorphism, `(free m).map i` is a projective cofibration. -/
theorem projectiveCofibrations_free_map (m : ℕ) {X Y : PointedSSet.{0}} (i : X ⟶ Y)
    [Mono i.right] : projectiveCofibrations ((free m).map i) :=
  free_map_mem_projectiveCofibrations i m

/-- Variant of `projectiveCofibrations_free_map` stated via `MorphismProperty.monomorphisms`. -/
lemma projectiveCofibrations_free_map_of_mem (m : ℕ) {X Y : PointedSSet.{0}} {i : X ⟶ Y}
    (hi : MorphismProperty.monomorphisms SSet.{0} i.right) :
    projectiveCofibrations ((free m).map i) := by
  have : Mono i.right := hi; exact projectiveCofibrations_free_map m i

/-- If `i.right` is anodyne, `(free m).map i` lifts against all level fibrations. -/
theorem llp_levelFibrations_free_map (m : ℕ) {X Y : PointedSSet.{0}} {i : X ⟶ Y}
    (hi : SSet.anodyneExtensions i.right) :
    levelFibrations.llp ((free m).map i) :=
  free_map_mem_llp_levelFibrations hi m

/-- Every free symmetric spectrum `(free m).obj X` is projectively cofibrant. -/
instance isProjectivelyCofibrant_free_obj (m : ℕ) (X : PointedSSet.{0}) :
    IsProjectivelyCofibrant ((free m).obj X) := by
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (free m) :=
    (freeEvaluationAdjunction m).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hinit := IsInitial.isInitialObj (free m) _ Under.mkIdInitial
  have : Mono (Under.mkIdInitial.to X).right := SSet.stdSimplex.isTerminalObj₀.mono_from _
  exact (isProjectivelyCofibrant_iff_of_isInitial hinit ((free m).map (Under.mkIdInitial.to X))).2
    (projectiveCofibrations_free_map m (Under.mkIdInitial.to X))

/-- The sphere spectrum `𝟙_ SymmetricSpectrum` is projectively cofibrant. -/
instance isProjectivelyCofibrant_unit : IsProjectivelyCofibrant (𝟙_ SymmetricSpectrum) :=
  IsProjectivelyCofibrant.of_iso suspensionUnitIso

/-! ### Sphere augmentation and trivial positive-degree sphere action -/

/-- For every `n : ℕ`, the `(n + 1)`-fold smash power of the basepoint `(Δ[0], 𝟙 Δ[0])` is
initial in `PointedSSet`. -/
noncomputable def isInitialSmashPowBasepointSucc (n : ℕ) :
    IsInitial (PointedSSet.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0}))) (Fin (n + 1))) :=
  IsInitial.ofIso Under.mkIdInitial
    { hom := Under.mkIdInitial.to
        (PointedSSet.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0}))) (Fin (n + 1)))
      inv := PointedSSet.smashPowLift (X := Under.mk (𝟙 (Δ[0] : SSet.{0})))
        (fun k _ ↦ PointedSSet.point (Under.mk (𝟙 (Δ[0] : SSet.{0}))) k)
        (fun _ _ _ _ ↦ rfl)
        (fun _ _ _ _ ↦ (map_point (Under.mk (𝟙 (Δ[0] : SSet.{0}))) _).symm)
      hom_inv_id := Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      inv_hom_id := smashPow_hom_ext fun k g ↦
        (comp_right_app_apply _ _ k (smashPowMk g)).trans
          ((congrArg _ (smashPowLift_app_smashPowMk _ _ _ g)).trans
            ((app_point _ k).trans (smashPowMk_eq_point_iff.2
              ⟨0, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩).symm)) }

/-- The monoid unit morphism `𝟙_ SymmetricSequence ⟶ smashPow (Δ[0], 𝟙 Δ[0])`. -/
noncomputable def unitToSmashPowBasepoint :
    𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0}))) :=
  MonObj.one

/-- Definition expansion for `unitToSmashPowBasepoint`. -/
lemma unitToSmashPowBasepoint_def :
    unitToSmashPowBasepoint =
      (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶
        SymmetricSequence.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0})))) := by rfl

/-- The monoid unit morphism `𝟙_ SymmetricSequence ⟶ smashPow (Δ[0], 𝟙 Δ[0])` is an
isomorphism. -/
lemma isIso_unitToSmashPowBasepoint : IsIso unitToSmashPowBasepoint := by
  have hn : ∀ c : FiniteBijection, IsIso (unitToSmashPowBasepoint.natTrans.app c) := by
    rintro ⟨_ | n⟩
    · have : IsIso (DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
          unitToSmashPowBasepoint.natTrans.app (𝟙_ FiniteBijection)) := by
        rw [unitToSmashPowBasepoint, DayFunctor.ν_comp_one_natTrans_app,
          show Functor.LaxMonoidal.ε
              (SymmetricSequence.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0})))).functor =
            (PointedSSet.smashPowUnitIso (Under.mk (𝟙 (Δ[0] : SSet.{0}))) (Fin 0)).hom from
            PointedSSet.smashPowFunctor_ε]
        infer_instance
      exact IsIso.of_isIso_comp_left (DayFunctor.ν FiniteBijection PointedSSet.{0}) _
    · exact isIso_of_isInitial (SymmetricSequence.isInitialUnitObj n)
        (isInitialSmashPowBasepointSucc n) _
  have : IsIso ((DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor.map
      unitToSmashPowBasepoint) := by
    rw [DayFunctor.equiv_functor_map]; exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hn
  exact isIso_of_reflects_iso _ (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor

/-- The canonical isomorphism `𝟙_ SymmetricSequence ≅ smashPow (Δ[0], 𝟙 Δ[0])`. -/
noncomputable def unitSmashPowBasepointIso :
    𝟙_ SymmetricSequence.{0} ≅ SymmetricSequence.smashPow (Under.mk (𝟙 (Δ[0] : SSet.{0}))) :=
  have := isIso_unitToSmashPowBasepoint; asIso unitToSmashPowBasepoint

/-- Forward morphism of `unitSmashPowBasepointIso` is `unitToSmashPowBasepoint`. -/
@[simp, grind =]
lemma unitSmashPowBasepointIso_hom :
    unitSmashPowBasepointIso.hom = unitToSmashPowBasepoint := by rfl

/-- `unitSmashPowBasepointIso.hom` is a morphism of Day-convolution monoids. -/
instance isMonHom_unitSmashPowBasepointIso_hom : IsMonHom unitSmashPowBasepointIso.hom where
  one_hom := Category.id_comp _
  mul_hom := by
    have h1 : unitSmashPowBasepointIso.hom = MonObj.one := rfl
    rw [h1, tensorHom_def', Category.assoc, MonObj.one_mul]; simp

/-- The augmentation monoid homomorphism `SymmetricSequence.sphere ⟶ 𝟙_ SymmetricSequence`. -/
noncomputable def sphereToUnit :
    SymmetricSequence.sphere ⟶ 𝟙_ SymmetricSequence.{0} :=
  SymmetricSequence.smashPowMap
      (SequentialPrespectrum.isTerminalBasepoint.from PointedSSet.circle) ≫
    unitSmashPowBasepointIso.inv

/-- Definition expansion for `sphereToUnit`. -/
lemma sphereToUnit_def :
    sphereToUnit =
      SymmetricSequence.smashPowMap
          (SequentialPrespectrum.isTerminalBasepoint.from PointedSSet.circle) ≫
        unitSmashPowBasepointIso.inv := by rfl

/-- Componentwise expansion of the sphere augmentation `sphereToUnit`. -/
lemma sphereToUnit_natTrans_app (c : FiniteBijection) :
    sphereToUnit.natTrans.app c =
      (SymmetricSequence.smashPowMap
          (SequentialPrespectrum.isTerminalBasepoint.from PointedSSet.circle)).natTrans.app c ≫
        unitSmashPowBasepointIso.inv.natTrans.app c := by rfl

/-- `sphereToUnit` is a morphism of Day-convolution monoids. -/
instance isMonHom_sphereToUnit : IsMonHom sphereToUnit := by
  dsimp [sphereToUnit]; infer_instance

/-- Equip a symmetric sequence with the trivial positive-degree sphere action by restricting
scalars along `sphereToUnit`. -/
@[expose] noncomputable def trivialActionFunctor : SymmetricSequence.{0} ⥤ SymmetricSpectrum where
  obj X := (CategoryTheory.Mod.comap sphereToUnit).obj (CategoryTheory.Mod.mk X)
  map f := (CategoryTheory.Mod.comap sphereToUnit).map (CategoryTheory.Mod.Hom.mk' f (by simp))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Object expansion of `trivialActionFunctor`. -/
lemma trivialActionFunctor_obj (X : SymmetricSequence.{0}) :
    trivialActionFunctor.obj X =
      (CategoryTheory.Mod.comap sphereToUnit).obj (CategoryTheory.Mod.mk X) := rfl

/-- Morphism expansion of `trivialActionFunctor`. -/
lemma trivialActionFunctor_map {X Y : SymmetricSequence.{0}} (f : X ⟶ Y) :
    trivialActionFunctor.map f =
      (CategoryTheory.Mod.comap sphereToUnit).map (CategoryTheory.Mod.Hom.mk' f (by simp)) := rfl

/-- The underlying symmetric sequence of `trivialActionFunctor.obj X` is `X`. -/
@[simp, grind =]
lemma trivialActionFunctor_obj_X (X : SymmetricSequence.{0}) :
    (trivialActionFunctor.obj X).X = X := rfl

/-- The underlying symmetric-sequence morphism of `trivialActionFunctor.map f` is `f`. -/
@[simp, grind =]
lemma trivialActionFunctor_map_hom {X Y : SymmetricSequence.{0}} (f : X ⟶ Y) :
    (trivialActionFunctor.map f).hom = f := rfl

/-! ### Non-cofibrant symmetric spectrum concentrated in degree `2` -/

/-- The one-point pointed simplicial set `* = (Δ[0], 𝟙 Δ[0])`. -/
private def pointedBasepoint : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))

/-- `nerve (Codiscrete Bool)₊ ⟶ Δ[0]₊` lifts against all monomorphisms of simplicial sets. -/
private lemma rlp_monomorphisms_addBasepoint_codiscreteBool :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (addBasepoint.map (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete Bool)))).right := by
  classical
  intro A B i (hi : Mono i)
  refine ⟨fun {f g} hsq ↦ ?_⟩
  let bit : ∀ {k : ℕ}, B _⦋k⦌ → Fin (k + 1) → Bool := fun b j ↦
    if h : ∃ a : A _⦋0⦌, i.app (op ⦋0⦌) a = B.map (SimplexCategory.const ⦋0⦌ ⦋_⦌ j).op b then
      match (f.app (op ⦋0⦌) h.choose : Option ((nerve (Codiscrete Bool)) _⦋0⦌)) with
      | some x => Codiscrete.equivFun x 0
      | none => false
    else false
  let lApp : ∀ {k : ℕ}, B _⦋k⦌ → Option ((nerve (Codiscrete Bool)) _⦋k⦌) := fun b ↦
    match (g.app (op ⦋_⦌) b : Option (Δ[0] _⦋_⦌)) with
    | none => none
    | some _ => some (Codiscrete.equivFun.symm (bit b))
  refine ⟨⟨{ l := { app := fun ⟨k⟩ ↦ ↾fun b ↦ (lApp b : (addBasepoint.obj _).right.obj (op k))
                    naturality := fun ⟨k⟩ ⟨l⟩ θ ↦ by
                      induction k using SimplexCategory.rec with | _ k
                      induction l using SimplexCategory.rec with | _ l
                      refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
                      have hg := NatTrans.naturality_apply g θ b
                      change lApp (B.map θ b) = (lApp b).map ((nerve (Codiscrete Bool)).map θ)
                      dsimp only [lApp]
                      cases hgb : (g.app (op ⦋k⦌) b : Option (Δ[0] _⦋k⦌)) with
                      | none =>
                        rw [hg, show (addBasepoint.obj (Δ[0] : SSet.{0})).right.map θ
                          (g.app (op ⦋k⦌) b) = none by rw [hgb]; rfl]; rfl
                      | some y =>
                        rw [hg, show (addBasepoint.obj (Δ[0] : SSet.{0})).right.map θ
                          (g.app (op ⦋k⦌) b) = some (Δ[0].map θ y) by rw [hgb]; rfl]
                        refine congrArg some (Codiscrete.equivFun.injective (funext fun j ↦ ?_))
                        have hv : B.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op (B.map θ b) =
                            B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (θ.unop.toOrderHom j)).op b := by
                          rw [← Functor.map_comp_apply]; rfl
                        change bit (B.map θ b) j = bit b (θ.unop.toOrderHom j)
                        simp only [bit, hv] }
             fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    have hcomm : g.app (op ⦋k⦌) (i.app (op ⦋k⦌) a) =
        (addBasepoint.map (SSet.stdSimplex.isTerminalObj₀.from _)).right.app (op ⦋k⦌)
          (f.app (op ⦋k⦌) a) := (congr_hom (NatTrans.congr_app hsq.w (op ⦋k⦌)) a).symm
    change lApp (i.app (op ⦋k⦌) a) = (f.app (op ⦋k⦌) a : Option _); dsimp only [lApp]
    cases hfa : (f.app (op ⦋k⦌) a : Option ((nerve (Codiscrete Bool)) _⦋k⦌)) with
    | none => rw [hcomm, hfa]; rfl
    | some x =>
      rw [hcomm, hfa]; refine congrArg some (Codiscrete.equivFun.injective (funext fun j ↦ ?_))
      have hv := (NatTrans.naturality_apply i (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op a).symm
      have hex : ∃ a₀ : A _⦋0⦌, i.app (op ⦋0⦌) a₀ =
          B.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op (i.app (op ⦋k⦌) a) := ⟨_, hv.symm⟩
      have hch : hex.choose = A.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op a :=
        (CategoryTheory.mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance
          (hex.choose_spec.trans hv)
      have hf0 : (f.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op a) : Option _) =
          some ((nerve (Codiscrete Bool)).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x) :=
        (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op a).trans
          (by rw [hfa]; rfl)
      change bit (i.app (op ⦋k⦌) a) j = Codiscrete.equivFun x j
      dsimp only [bit]; rw [dite_eq_left hex, hch, hf0]; rfl
  · refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    change (lApp b).map ((SSet.stdSimplex.isTerminalObj₀.from _).app (op ⦋k⦌)) =
      (g.app (op ⦋k⦌) b : Option _)
    dsimp only [lApp]
    cases hgb : (g.app (op ⦋k⦌) b : Option (Δ[0] _⦋k⦌)) with
    | none => rfl
    | some _ => exact congrArg some (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- Auxiliary object function concentrated in degree `2`. -/
private def degreeTwoObj (X : PointedSSet.{0}) (c : FiniteBijection) : PointedSSet.{0} :=
  match c.len with
  | 2 => X
  | _ => pointedBasepoint

/-- Construct a symmetric sequence concentrated in degree `2` with `Σ₂`-involution `α`. -/
private def degreeTwoSequence (X : PointedSSet.{0}) (α : X ⟶ X) (hα : α ≫ α = 𝟙 X) :
    SymmetricSequence.{0} :=
  DayFunctor.mk
    { obj := degreeTwoObj X
      map := fun {c _} f ↦ by
        cases FiniteBijection.eq_of_hom f
        exact match c with
          | ⟨2⟩ => if f.toEquiv 0 = 0 then 𝟙 X else α
          | ⟨0⟩ => 𝟙 pointedBasepoint
          | ⟨1⟩ => 𝟙 pointedBasepoint
          | ⟨_ + 3⟩ => 𝟙 pointedBasepoint
      map_id := fun ⟨n⟩ ↦ match n with
        | 2 => by
          change (if FiniteBijection.Hom.toEquiv (𝟙 (FiniteBijection.mk 2)) 0 = 0 then 𝟙 X
            else α) = 𝟙 X
          simp
        | 0 => rfl
        | 1 => rfl
        | _ + 3 => rfl
      map_comp := fun {c _ _} f g ↦ by
        cases FiniteBijection.eq_of_hom f; cases FiniteBijection.eq_of_hom g
        rcases c with ⟨_ | _ | _ | n⟩
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · change (if (f ≫ g).toEquiv 0 = 0 then 𝟙 X else α) =
            (if f.toEquiv 0 = 0 then 𝟙 X else α) ≫ (if g.toEquiv 0 = 0 then 𝟙 X else α)
          have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
          rcases hfin2 (f.toEquiv 0) with hf0 | hf0 <;> rcases hfin2 (g.toEquiv 0) with hg0 | hg0
          · simp [FiniteBijection.toEquiv_comp, hf0, hg0]
          · simp [FiniteBijection.toEquiv_comp, hf0, hg0]
          · have hg1 : g.toEquiv 1 = 1 := (hfin2 _).resolve_left fun h ↦
              absurd (g.toEquiv.injective (h.trans hg0.symm)) (by decide)
            simp [FiniteBijection.toEquiv_comp, hf0, hg0, hg1]
          · have hg1 : g.toEquiv 1 = 0 := (hfin2 _).resolve_right fun h ↦
              absurd (g.toEquiv.injective (h.trans hg0.symm)) (by decide)
            simp [FiniteBijection.toEquiv_comp, hf0, hg0, hg1, hα]
        · exact (Category.id_comp _).symm }

/-- Equivariant morphism between symmetric sequences concentrated in degree `2`. -/
private def degreeTwoSequenceHom {X Y : PointedSSet.{0}} {αX : X ⟶ X} {αY : Y ⟶ Y}
    (hαX : αX ≫ αX = 𝟙 X) (hαY : αY ≫ αY = 𝟙 Y) (f : X ⟶ Y) (hf : αX ≫ f = f ≫ αY) :
    degreeTwoSequence X αX hαX ⟶ degreeTwoSequence Y αY hαY :=
  DayFunctor.Hom.mk
    { app := fun ⟨n⟩ ↦ match n with
        | 2 => f
        | 0 => 𝟙 pointedBasepoint
        | 1 => 𝟙 pointedBasepoint
        | _ + 3 => 𝟙 pointedBasepoint
      naturality := fun c _ g ↦ by
        cases FiniteBijection.eq_of_hom g
        rcases c with ⟨_ | _ | _ | _⟩
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · change (if g.toEquiv 0 = 0 then 𝟙 X else αX) ≫ f =
            f ≫ (if g.toEquiv 0 = 0 then 𝟙 Y else αY)
          split_ifs <;> simp [hf]
        · exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- Degree-`2` spectrum with `S⁰` carrying the trivial `Σ₂`-action and `*` in degrees `n ≠ 2`. -/
noncomputable def trivialSigmaTwoSpectrum : SymmetricSpectrum :=
  trivialActionFunctor.obj (degreeTwoSequence (𝟙_ PointedSSet.{0}) (𝟙 _) (Category.id_comp _))

/-- Level `2` of `trivialSigmaTwoSpectrum` is the pointed `0`-sphere `𝟙_ PointedSSet`. -/
lemma evaluation_two_trivialSigmaTwoSpectrum :
    (evaluation 2).obj trivialSigmaTwoSpectrum = 𝟙_ PointedSSet.{0} := by rfl

/-- Every level `n ≠ 2` of `trivialSigmaTwoSpectrum` is initial (`*`). -/
noncomputable def isInitialEvaluationTrivialSigmaTwoSpectrum {n : ℕ} (hn : n ≠ 2) :
    IsInitial ((evaluation n).obj trivialSigmaTwoSpectrum) :=
  match n, hn with
  | 0, _ => Under.mkIdInitial
  | 1, _ => Under.mkIdInitial
  | _ + 3, _ => Under.mkIdInitial

/-- Level `2` of `trivialSigmaTwoSpectrum` has `[Nontrivial]` `0`-simplices. -/
instance nontrivial_trivialSigmaTwoSpectrum_level_two :
    Nontrivial (((evaluation 2).obj trivialSigmaTwoSpectrum).right _⦋0⦌) :=
  nontrivial_tensorUnit_zero.{0}

/-- The symmetric spectrum `trivialSigmaTwoSpectrum` is not projectively cofibrant. -/
theorem not_isProjectivelyCofibrant_trivialSigmaTwoSpectrum :
    ¬ IsProjectivelyCofibrant trivialSigmaTwoSpectrum := by
  rw [isProjectivelyCofibrant_iff]; intro hcof
  let W2 : PointedSSet.{0} := addBasepoint.obj (nerve (Codiscrete Bool))
  let swapBool : nerve (Codiscrete Bool) ⟶ nerve (Codiscrete Bool) :=
    { app := fun ⟨k⟩ ↦ ↾fun x ↦ Codiscrete.equivFun.symm (fun i ↦ !(Codiscrete.equivFun x i))
      naturality := fun ⟨k⟩ ⟨l⟩ _ ↦ by
        induction k using SimplexCategory.rec with | _ k
        induction l using SimplexCategory.rec with | _ l
        exact ConcreteCategory.hom_ext _ _ fun _ ↦ Codiscrete.equivFun.injective rfl }
  have hswap_sq : swapBool ≫ swapBool = 𝟙 _ := by
    refine NatTrans.ext (funext fun ⟨k⟩ ↦ ?_)
    induction k using SimplexCategory.rec with | _ k
    exact ConcreteCategory.hom_ext _ _ fun _ ↦
      Codiscrete.equivFun.injective (funext fun _ ↦ by simp [swapBool])
  let αW : W2 ⟶ W2 := addBasepoint.map swapBool
  have hαW_sq : αW ≫ αW = 𝟙 W2 := by rw [← addBasepoint.map_comp, hswap_sq, addBasepoint.map_id]
  let p2 : W2 ⟶ 𝟙_ PointedSSet.{0} :=
    addBasepoint.map (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete Bool))) ≫
      addBasepointObj₀Iso.{0}.hom
  have hp2_α : αW ≫ p2 = p2 ≫ 𝟙 (𝟙_ PointedSSet.{0}) := by
    rw [Category.comp_id, ← Category.assoc, ← addBasepoint.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (swapBool ≫ _) _]
  let W := trivialActionFunctor.obj (degreeTwoSequence W2 αW hαW_sq)
  let p : W ⟶ trivialSigmaTwoSpectrum :=
    trivialActionFunctor.map (degreeTwoSequenceHom hαW_sq (Category.id_comp _) p2 hp2_α)
  have hp_ltf : levelTrivialFibrations p := (levelTrivialFibrations_iff p).2 fun n ↦ match n with
    | 2 =>
      have : IsIso addBasepointObj₀Iso.{0}.hom.right :=
        inferInstanceAs (IsIso (forgetBasepoint.map addBasepointObj₀Iso.{0}.hom))
      MorphismProperty.comp_mem _ _ _ rlp_monomorphisms_addBasepoint_codiscreteBool
        (MorphismProperty.rlp_of_isIso _ _)
    | 0 => MorphismProperty.rlp_of_isIso _ (𝟙 _)
    | 1 => MorphismProperty.rlp_of_isIso _ (𝟙 _)
    | _ + 3 => MorphismProperty.rlp_of_isIso _ (𝟙 _)
  obtain ⟨⟨l⟩⟩ := (MorphismProperty.hasLiftingProperty_of_wfs _ _ hcof hp_ltf).sq_hasLift
    (CommSq.mk (initial.hom_ext _ _ :
      initial.to W ≫ p = initial.to trivialSigmaTwoSpectrum ≫ 𝟙 trivialSigmaTwoSpectrum))
  let s2 : 𝟙_ PointedSSet.{0} ⟶ W2 := (evaluation 2).map l.l
  have hs2_nat : s2 ≫ αW = s2 := by
    let τ : FiniteBijection.mk 2 ⟶ FiniteBijection.mk 2 := ⟨Equiv.swap (0 : Fin 2) 1⟩
    have hEτ : trivialSigmaTwoSpectrum.X.functor.map τ = 𝟙 (𝟙_ PointedSSet.{0}) := by
      change (if τ.toEquiv 0 = 0 then 𝟙 _ else 𝟙 _) = 𝟙 _; simp
    have hWτ : W.X.functor.map τ = αW := by
      change (if τ.toEquiv 0 = 0 then 𝟙 W2 else αW) = αW; simp [τ]
    have h1 : (𝟙 (𝟙_ PointedSSet.{0}) : 𝟙_ PointedSSet.{0} ⟶ 𝟙_ PointedSSet.{0}) ≫ s2 =
        trivialSigmaTwoSpectrum.X.functor.map τ ≫ s2 := congrArg (· ≫ s2) hEτ.symm
    have h2 : s2 ≫ W.X.functor.map τ = s2 ≫ αW := congrArg (s2 ≫ ·) hWτ
    exact ((h1.trans (l.l.hom.natTrans.naturality τ)).trans h2).symm.trans (Category.id_comp s2)
  have hs2_sec : s2 ≫ p2 = 𝟙 (𝟙_ PointedSSet.{0}) := congrArg (evaluation 2).map l.fac_right
  let v := s2.right.app (op ⦋0⦌) (tensorUnitSimplex (op ⦋0⦌))
  have hv_fix : αW.right.app (op ⦋0⦌) v = v :=
    congr_hom (NatTrans.congr_app (congrArg Under.Hom.right hs2_nat) (op ⦋0⦌)) _
  have hv_proj : p2.right.app (op ⦋0⦌) v = tensorUnitSimplex (op ⦋0⦌) :=
    congr_hom (NatTrans.congr_app (congrArg Under.Hom.right hs2_sec) (op ⦋0⦌)) _
  cases hv : (v : Option ((nerve (Codiscrete Bool)) _⦋0⦌)) with
  | none =>
    have hp_none : p2.right.app (op ⦋0⦌) v = (𝟙_ PointedSSet.{0}).point (op ⦋0⦌) := by
      rw [show v = W2.point (op ⦋0⦌) from hv.trans (addBasepoint_obj_point _ _).symm, app_point]
    exact tensorUnitSimplex_ne_point (op ⦋0⦌) (hv_proj.symm.trans hp_none)
  | some x =>
    have hswap_x : swapBool.app (op ⦋0⦌) x = x :=
      Option.some_injective _ (show αW.right.app (op ⦋0⦌) (some x) = some x by
        rw [← hv]; exact hv_fix)
    exact Bool.not_ne_self (Codiscrete.equivFun x 0)
      (congrArg (fun q : (nerve (Codiscrete Bool)) _⦋0⦌ ↦ Codiscrete.equivFun q 0) hswap_x)

end SymmetricSpectrum

end TauCeti
