module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarAnalyticMap
public import PaperLib.AlgebraicGeometry.Cohomology.KollarFlatPullback
public import TauCeti.Topology.Sheaves.Cohomology.Pullback

import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Pushforward Invariance and Base Cases for Serre GAGA Comparison

This module provides the foundational cohomology-comparison infrastructure for Serre GAGA under
standard Lean axioms
:

1. **Pushforward invariance**: given a commuting square `jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom` of locally
   ringed spaces where `j` and `jAn` are closed embeddings on underlying topological spaces and
   `modulePullbackPushforwardComparison hSq F : ι₂^* (j_* F) ⟶ jAn_* (ι₁^* F)` is an isomorphism,
   `gagaComparison ι₂ (j_* F) q` is bijective if and only if `gagaComparison ι₁ F q` is bijective.
2. **Five-lemma and biproduct closure**: bijectivity of `gagaComparison` is preserved by
   isomorphisms, exact short sequences whose pullback remains exact (2-out-of-3), and finite
   biproducts.
3. **Structure-sheaf base case on `projectiveSpace ℂ n`**: assuming higher analytic cohomology of
   the holomorphic structure sheaf on `TauCeti.ComplexProjectiveSpace n` vanishes, the comparison
   map on `𝒪_{ℙⁿ_ℂ}` is bijective in every degree.

## Main declarations

* `AlgebraicGeometry.Kollar.modulePushforwardSquareIso`: natural isomorphism
  `jAn_* ⋙ ι₂_* ≅ ι₁_* ⋙ j_*`.
* `AlgebraicGeometry.Kollar.modulePullbackPushforwardComparison`: the Beck–Chevalley comparison
  morphism `ι₂^* (j_* F) ⟶ jAn_* (ι₁^* F)`.
* `AlgebraicGeometry.Kollar.gagaComparison`: transparent sheaf cohomology comparison homomorphism
  `H^q(S, M) →+ H^q(Z, ι^* M)`.
* `AlgebraicGeometry.Kollar.bijective_gagaComparison_pushforward_iff`: pushforward invariance
  along closed embeddings.
* `AlgebraicGeometry.Kollar.bijective_gagaComparison_shortExact_X₁`,
  `bijective_gagaComparison_shortExact_X₂`, `bijective_gagaComparison_shortExact_X₃`:
  two-out-of-three closure on short exact sequences.
* `AlgebraicGeometry.Kollar.bijective_gagaComparison_biproduct`: closure under finite
  biproducts.
* `AlgebraicGeometry.Kollar.bijective_gagaComparison_unit_projectiveSpace`: structure sheaf
  base case on `projectiveSpace ℂ n`.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite Abelian
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory

namespace AlgebraicGeometry.Kollar

universe u

section PushforwardComparison

/-- Equality of preimages of an open set along two equal composites of morphisms of locally ringed
spaces. -/
lemma eq_opensMap_comp {A B₁ B₂ C : LocallyRingedSpace.{u}}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) (U : Opens C.toSheafedSpace) :
    (Opens.map f₁.base).obj ((Opens.map g₁.base).obj U) =
      (Opens.map f₂.base).obj ((Opens.map g₂.base).obj U) := by
  ext a; change (f₁ ≫ g₁).base a ∈ U ↔ (f₂ ≫ g₂).base a ∈ U; rw [h]

private lemma c_app_eq_of_eq {A C : LocallyRingedSpace.{u}} {φ₁ φ₂ : A ⟶ C} (h : φ₁ = φ₂)
    (U : Opens C.toSheafedSpace) :
    φ₁.c.app (op U) ≫ A.presheaf.map (eqToHom (by rw [h] :
        (Opens.map φ₂.base).obj U = (Opens.map φ₁.base).obj U)).op =
      φ₂.c.app (op U) := by subst h; simp

private lemma comp_c_app_eq {A B₁ B₂ C : LocallyRingedSpace.{u}}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) (U : Opens C.toSheafedSpace) :
    g₁.c.app (op U) ≫ f₁.c.app (op ((Opens.map g₁.base).obj U)) ≫
        A.presheaf.map (eqToHom (eq_opensMap_comp h U).symm).op =
      g₂.c.app (op U) ≫ f₂.c.app (op ((Opens.map g₂.base).obj U)) := by
  have h0 : (f₁ ≫ g₁).c.app (op U) ≫
        A.presheaf.map (eqToHom (eq_opensMap_comp h U).symm).op =
      (f₂ ≫ g₂).c.app (op U) := c_app_eq_of_eq h U
  change (g₁.c.app (op U) ≫ f₁.c.app (op ((Opens.map g₁.base).obj U))) ≫
      A.presheaf.map (eqToHom (eq_opensMap_comp h U).symm).op =
    g₂.c.app (op U) ≫ f₂.c.app (op ((Opens.map g₂.base).obj U)) at h0
  simpa only [Category.assoc] using h0

private lemma comp_c_app_apply_eq {A B₁ B₂ C : LocallyRingedSpace.{u}}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) (U : Opens C.toSheafedSpace) (r : C.presheaf.obj (op U)) :
    A.presheaf.map (eqToHom (eq_opensMap_comp h U).symm).op
        (f₁.c.app (op ((Opens.map g₁.base).obj U)) (g₁.c.app (op U) r)) =
      f₂.c.app (op ((Opens.map g₂.base).obj U)) (g₂.c.app (op U) r) :=
  ConcreteCategory.congr_hom (comp_c_app_eq h U) r

variable {X Y : Scheme.{u}} {j : X ⟶ Y}
  {Z₁ Z₂ : LocallyRingedSpace.{u}} {jAn : Z₁ ⟶ Z₂}
  {ι₁ : Z₁ ⟶ X.toLocallyRingedSpace} {ι₂ : Z₂ ⟶ Y.toLocallyRingedSpace}

/-- Natural isomorphism `jAn_* ⋙ ι₂_* ≅ ι₁_* ⋙ j_*` of module pushforward functors for a
commuting square `jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom` in `LocallyRingedSpace`. -/
noncomputable def modulePushforwardSquareIso (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) :
    SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom ⋙
        modulePushforward ι₂ ≅
      modulePushforward ι₁ ⋙ Scheme.Modules.pushforward j :=
  NatIso.ofComponents
    (fun G ↦
      { hom :=
          { val :=
              { app := fun U ↦
                  ModuleCat.ofHom
                    (X := ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base)
                        jAn.toRingCatSheafHom ⋙ modulePushforward ι₂).obj G).val.obj U)
                    (Y := ((modulePushforward ι₁ ⋙ Scheme.Modules.pushforward j).obj G).val.obj U)
                    { toFun := fun x ↦
                        G.val.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op x
                      map_add' := fun x y ↦ map_add _ x y
                      map_smul' := fun r x ↦ by
                        let x' : G.val.obj (op ((Opens.map jAn.base).obj
                            ((Opens.map ι₂.base).obj U.unop))) := x
                        let e := (eqToHom (eq_opensMap_comp hSq U.unop).symm).op
                        let y' : G.val.obj (op ((Opens.map ι₁.base).obj
                            ((Opens.map j.base).obj U.unop))) := G.val.map e x'
                        let r₁ : Z₁.toSheafedSpace.ringCatSheaf.obj.obj
                            (op ((Opens.map jAn.base).obj ((Opens.map ι₂.base).obj U.unop))) :=
                          jAn.toRingCatSheafHom.hom.app (op ((Opens.map ι₂.base).obj U.unop))
                            (ι₂.toRingCatSheafHom.hom.app U r)
                        let r₂ : Z₁.toSheafedSpace.ringCatSheaf.obj.obj
                            (op ((Opens.map ι₁.base).obj ((Opens.map j.base).obj U.unop))) :=
                          ι₁.toRingCatSheafHom.hom.app (op ((Opens.map j.base).obj U.unop))
                            (j.toRingCatSheafHom.hom.app U r)
                        have hsmul : G.val.map e (r₁ • x') =
                            (Z₁.toSheafedSpace.ringCatSheaf.obj.map e r₁) • y' :=
                          G.val.map_smul e r₁ x'
                        have hr : Z₁.toSheafedSpace.ringCatSheaf.obj.map e r₁ = r₂ := by
                          dsimp only [r₁, r₂]
                          rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def,
                            LocallyRingedSpace.Hom.toRingCatSheafHom_def,
                            LocallyRingedSpace.Hom.toRingCatSheafHom_def]
                          exact comp_c_app_apply_eq hSq U.unop r
                        simp only [RingHom.id_apply]
                        change G.val.map e (r₁ • x') = r₂ • y'
                        rw [hsmul, hr] }
                naturality := fun {U V} f ↦ by
                  ext x
                  let x' : G.val.obj (op ((Opens.map jAn.base).obj
                      ((Opens.map ι₂.base).obj U.unop))) := x
                  change G.val.map (eqToHom (eq_opensMap_comp hSq V.unop).symm).op
                      (G.val.map ((Opens.map jAn.base).map
                        ((Opens.map ι₂.base).map f.unop)).op x') =
                    G.val.map ((Opens.map ι₁.base).map ((Opens.map j.base).map f.unop)).op
                      (G.val.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op x')
                  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
                  exact PresheafOfModules.congr_map_apply G.val (Subsingleton.elim _ _) x' } }
        inv :=
          { val :=
              { app := fun U ↦
                  ModuleCat.ofHom
                    (X := ((modulePushforward ι₁ ⋙ Scheme.Modules.pushforward j).obj G).val.obj U)
                    (Y := ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base)
                        jAn.toRingCatSheafHom ⋙ modulePushforward ι₂).obj G).val.obj U)
                    { toFun := fun x ↦
                        G.val.map (eqToHom (eq_opensMap_comp hSq U.unop)).op x
                      map_add' := fun x y ↦ map_add _ x y
                      map_smul' := fun r x ↦ by
                        let x' : G.val.obj (op ((Opens.map ι₁.base).obj
                            ((Opens.map j.base).obj U.unop))) := x
                        let e := (eqToHom (eq_opensMap_comp hSq U.unop)).op
                        let y' : G.val.obj (op ((Opens.map jAn.base).obj
                            ((Opens.map ι₂.base).obj U.unop))) := G.val.map e x'
                        let r₁ : Z₁.toSheafedSpace.ringCatSheaf.obj.obj
                            (op ((Opens.map ι₁.base).obj ((Opens.map j.base).obj U.unop))) :=
                          ι₁.toRingCatSheafHom.hom.app (op ((Opens.map j.base).obj U.unop))
                            (j.toRingCatSheafHom.hom.app U r)
                        let r₂ : Z₁.toSheafedSpace.ringCatSheaf.obj.obj
                            (op ((Opens.map jAn.base).obj ((Opens.map ι₂.base).obj U.unop))) :=
                          jAn.toRingCatSheafHom.hom.app (op ((Opens.map ι₂.base).obj U.unop))
                            (ι₂.toRingCatSheafHom.hom.app U r)
                        have hsmul : G.val.map e (r₁ • x') =
                            (Z₁.toSheafedSpace.ringCatSheaf.obj.map e r₁) • y' :=
                          G.val.map_smul e r₁ x'
                        have hr : Z₁.toSheafedSpace.ringCatSheaf.obj.map e r₁ = r₂ := by
                          dsimp only [r₁, r₂]
                          rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def,
                            LocallyRingedSpace.Hom.toRingCatSheafHom_def,
                            LocallyRingedSpace.Hom.toRingCatSheafHom_def]
                          exact comp_c_app_apply_eq hSq.symm U.unop r
                        simp only [RingHom.id_apply]
                        change G.val.map e (r₁ • x') = r₂ • y'
                        rw [hsmul, hr] }
                naturality := fun {U V} f ↦ by
                  ext x
                  let x' : G.val.obj (op ((Opens.map ι₁.base).obj
                      ((Opens.map j.base).obj U.unop))) := x
                  change G.val.map (eqToHom (eq_opensMap_comp hSq V.unop)).op
                      (G.val.map ((Opens.map ι₁.base).map ((Opens.map j.base).map f.unop)).op x') =
                    G.val.map ((Opens.map jAn.base).map ((Opens.map ι₂.base).map f.unop)).op
                      (G.val.map (eqToHom (eq_opensMap_comp hSq U.unop)).op x')
                  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
                  exact PresheafOfModules.congr_map_apply G.val (Subsingleton.elim _ _) x' } }
        hom_inv_id := by
          ext U x
          let x' : G.val.obj (op ((Opens.map jAn.base).obj ((Opens.map ι₂.base).obj U))) := x
          change G.val.map (eqToHom (eq_opensMap_comp hSq U)).op
              (G.val.map (eqToHom (eq_opensMap_comp hSq U).symm).op x') = x'
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            G.val.map_id]
          rfl
        inv_hom_id := by
          ext U x
          let x' : G.val.obj (op ((Opens.map ι₁.base).obj ((Opens.map j.base).obj U))) := x
          change G.val.map (eqToHom (eq_opensMap_comp hSq U).symm).op
              (G.val.map (eqToHom (eq_opensMap_comp hSq U)).op x') = x'
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            G.val.map_id]
          rfl })
    (fun {G₁ G₂} φ ↦ by
      ext U x
      let x' : G₁.val.obj (op ((Opens.map jAn.base).obj ((Opens.map ι₂.base).obj U))) := x
      change G₂.val.map (eqToHom (eq_opensMap_comp hSq U).symm).op
          (φ.val.app (op ((Opens.map jAn.base).obj ((Opens.map ι₂.base).obj U))) x') =
        φ.val.app (op ((Opens.map ι₁.base).obj ((Opens.map j.base).obj U)))
          (G₁.val.map (eqToHom (eq_opensMap_comp hSq U).symm).op x')
      exact (ConcreteCategory.congr_hom
        (φ.val.naturality (eqToHom (eq_opensMap_comp hSq U).symm).op) x').symm)

/-- Evaluation of the forward component of `modulePushforwardSquareIso`. -/
lemma modulePushforwardSquareIso_hom_app_val_app_apply (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (G : SheafOfModules.{u} Z₁.toSheafedSpace.ringCatSheaf) (U : (Opens Y)ᵒᵖ) (x) :
    (((modulePushforwardSquareIso hSq).hom.app G).val.app U) x =
      G.val.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op x := by rfl

/-- Evaluation of the inverse component of `modulePushforwardSquareIso`. -/
lemma modulePushforwardSquareIso_inv_app_val_app_apply (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (G : SheafOfModules.{u} Z₁.toSheafedSpace.ringCatSheaf) (U : (Opens Y)ᵒᵖ) (x) :
    (((modulePushforwardSquareIso hSq).inv.app G).val.app U) x =
      G.val.map (eqToHom (eq_opensMap_comp hSq U.unop)).op x := by rfl

/-- The canonical Beck–Chevalley comparison morphism
`ι₂^* (j_* F) ⟶ jAn_* (ι₁^* F)` associated to a commuting square
`hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom` in `LocallyRingedSpace`. -/
noncomputable def modulePullbackPushforwardComparison (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (F : X.Modules) :
    (modulePullback ι₂).obj ((Scheme.Modules.pushforward j).obj F) ⟶
      (SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
        ((modulePullback ι₁).obj F) :=
  ((modulePullbackPushforwardAdjunction ι₂).homEquiv _ _).symm
    ((Scheme.Modules.pushforward j).map ((modulePullbackPushforwardAdjunction ι₁).unit.app F) ≫
      (modulePushforwardSquareIso hSq).inv.app ((modulePullback ι₁).obj F))

/-- Adjunction transpose of `modulePullbackPushforwardComparison`. -/
@[simp]
lemma homEquiv_modulePullbackPushforwardComparison (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (F : X.Modules) :
    (modulePullbackPushforwardAdjunction ι₂).homEquiv _ _
        (modulePullbackPushforwardComparison hSq F) =
      (Scheme.Modules.pushforward j).map ((modulePullbackPushforwardAdjunction ι₁).unit.app F) ≫
        (modulePushforwardSquareIso hSq).inv.app ((modulePullback ι₁).obj F) :=
  Equiv.apply_symm_apply _ _

private noncomputable def abPushforwardSquareIso (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) :
    ((Opens.map jAn.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Z₂.toSheafedSpace)
        (Opens.grothendieckTopology Z₁.toSheafedSpace) ⋙
      (Opens.map ι₂.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z₂.toSheafedSpace)) ≅
    ((Opens.map ι₁.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology Z₁.toSheafedSpace) ⋙
      (Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)) :=
  NatIso.ofComponents
    (fun G ↦
      { hom :=
          { hom :=
              { app := fun U ↦ G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op
                naturality := fun {U V} f ↦ by
                  change G.obj.map ((Opens.map jAn.base).map ((Opens.map ι₂.base).map f.unop)).op ≫
                      G.obj.map (eqToHom (eq_opensMap_comp hSq V.unop).symm).op =
                    G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op ≫
                      G.obj.map ((Opens.map ι₁.base).map ((Opens.map j.base).map f.unop)).op
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                  exact congrArg G.obj.map (Subsingleton.elim _ _) } }
        inv :=
          { hom :=
              { app := fun U ↦ G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop)).op
                naturality := fun {U V} f ↦ by
                  change G.obj.map ((Opens.map ι₁.base).map ((Opens.map j.base).map f.unop)).op ≫
                      G.obj.map (eqToHom (eq_opensMap_comp hSq V.unop)).op =
                    G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop)).op ≫
                      G.obj.map ((Opens.map jAn.base).map ((Opens.map ι₂.base).map f.unop)).op
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                  exact congrArg G.obj.map (Subsingleton.elim _ _) } }
        hom_inv_id := by
          refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
          change G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op ≫
              G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop)).op = 𝟙 _
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id]
        inv_hom_id := by
          refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
          change G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop)).op ≫
              G.obj.map (eqToHom (eq_opensMap_comp hSq U.unop).symm).op = 𝟙 _
          rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
            CategoryTheory.Functor.map_id] })
    (fun φ ↦ by
      refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
      exact (φ.hom.naturality (eqToHom (eq_opensMap_comp hSq U.unop).symm).op).symm)

private lemma toSheaf_modulePushforwardSquareIso_inv (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (G : SheafOfModules.{u} Z₁.toSheafedSpace.ringCatSheaf) :
    (toSheaf Y).map ((modulePushforwardSquareIso hSq).inv.app G) =
      (abPushforwardSquareIso hSq).inv.app
        ((SheafOfModules.toSheaf.{u} Z₁.toSheafedSpace.ringCatSheaf).obj G) := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
  ext x
  exact modulePushforwardSquareIso_inv_app_val_app_apply hSq G U x

private lemma cohomologyPullback_eq_H_pullback_apply {A B : TopCat.{u}} (f : A ⟶ B)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{u}) (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} F q) :
    f.cohomologyPullback F q x =
      CategoryTheory.Sheaf.H.pullback
        ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))
        (f.pullbackConstantSheafIso _).inv F q x := by
  rw [TopCat.Hom.cohomologyPullback_apply, CategoryTheory.Sheaf.H.pullback_apply]

private lemma pullback_natTrans_apply
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf J AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf K AddCommGrpCat.{u})]
    {pb₁ pb₂ : CategoryTheory.Sheaf J AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf K AddCommGrpCat.{u}}
    [pb₁.Additive] [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁]
    [pb₂.Additive] [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    (τ : pb₁ ⟶ pb₂)
    (c₁ : (constantSheaf K AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      pb₁.obj ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))))
    (c₂ : (constantSheaf K AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      pb₂.obj ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))))
    (hc : c₁ ≫ τ.app _ = c₂)
    (F : CategoryTheory.Sheaf J AddCommGrpCat.{u})
    (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} F q) :
    CategoryTheory.Sheaf.H.map (τ.app F) q (CategoryTheory.Sheaf.H.pullback pb₁ c₁ F q x) =
      CategoryTheory.Sheaf.H.pullback pb₂ c₂ F q x := by
  rw [CategoryTheory.Sheaf.H.map_apply, CategoryTheory.Sheaf.H.pullback_apply,
    CategoryTheory.Sheaf.H.pullback_apply,
    Abelian.Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (zero_add q),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x τ,
    ← Abelian.Ext.comp_assoc _ _ _ rfl (zero_add q) (zero_add q),
    Abelian.Ext.mk₀_comp_mk₀, hc]

private lemma cohomologyMap_id_apply {S : Scheme.{u}} {M : S.Modules} (q : ℕ)
    (x : Cohomology M q) : cohomologyMap (𝟙 M) q x = x := by
  change (AddCommGrpCat.ofHom (cohomologyMap (𝟙 M) q)) x = x
  rw [← cohomologyFunctor_map, CategoryTheory.Functor.map_id]
  rfl

private lemma cohomologyMap_comp_apply {S : Scheme.{u}} {M N P : S.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (q : ℕ) (x : Cohomology M q) :
    cohomologyMap (f ≫ g) q x = cohomologyMap g q (cohomologyMap f q x) := by
  change (AddCommGrpCat.ofHom (cohomologyMap (f ≫ g) q)) x = _
  rw [← cohomologyFunctor_map, CategoryTheory.Functor.map_comp,
    cohomologyFunctor_map, cohomologyFunctor_map]
  rfl

/-- Natural comparison `ι⁻¹ M ⟶ ι^* M` from the topological inverse image of the underlying abelian
sheaf of `M : S.Modules` to the underlying abelian sheaf of `modulePullback ι M`. -/
noncomputable def modulePullbackAbComparison {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) :
    toSheaf S ⋙ (Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology Z.toSheafedSpace) ⟶
      modulePullback ι ⋙ SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf :=
  (mateEquiv (modulePullbackPushforwardAdjunction ι)
    ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)).symm (𝟙 _)

private lemma modulePullbackAbComparison_unit {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) (M : S.Modules) :
    (toSheaf S).map ((modulePullbackPushforwardAdjunction ι).unit.app M) =
      ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology S)
          (Opens.grothendieckTopology Z.toSheafedSpace)).unit.app ((toSheaf S).obj M) ≫
        ((Opens.map ι.base).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology S)
          (Opens.grothendieckTopology Z.toSheafedSpace)).map
          ((modulePullbackAbComparison ι).app M) :=
  (Category.comp_id _).symm.trans (unit_mateEquiv_symm (G := toSheaf S)
    (H := SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf)
    (modulePullbackPushforwardAdjunction ι)
    ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology Z.toSheafedSpace)) (𝟙 _) M)

/-- The additive sheaf cohomology comparison homomorphism `H^q(S, M) →+ H^q(Z, ι^* M)` induced by a
morphism `ι : Z ⟶ S.toLocallyRingedSpace` in `LocallyRingedSpace`. -/
noncomputable def gagaComparison {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) (M : S.Modules) (q : ℕ) :
    Cohomology M q →+
      CategoryTheory.Sheaf.H.{u}
        ((SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf).obj
          ((modulePullback ι).obj M)) q :=
  (CategoryTheory.Sheaf.H.map ((modulePullbackAbComparison ι).app M) q).comp
    (ι.base.cohomologyPullback ((toSheaf S).obj M) q)

/-- Evaluation formula for `gagaComparison`. -/
lemma gagaComparison_apply {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) (M : S.Modules) (q : ℕ) (x : Cohomology M q) :
    gagaComparison ι M q x =
      CategoryTheory.Sheaf.H.map ((modulePullbackAbComparison ι).app M) q
        (ι.base.cohomologyPullback ((toSheaf S).obj M) q x) := by rfl

/-- Naturality of `gagaComparison` with respect to morphisms of `𝒪_S`-modules. -/
theorem gagaComparison_naturality {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) {M N : S.Modules} (α : M ⟶ N) (q : ℕ)
    (x : Cohomology M q) :
    gagaComparison ι N q (cohomologyMap α q x) =
      CategoryTheory.Sheaf.H.map
        ((SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf).map
          ((modulePullback ι).map α)) q
        (gagaComparison ι M q x) := by
  rw [gagaComparison_apply, gagaComparison_apply, cohomologyMap_eq]
  calc _ = CategoryTheory.Sheaf.H.map ((modulePullbackAbComparison ι).app N) q
        (CategoryTheory.Sheaf.H.map (((Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology S)
          (Opens.grothendieckTopology Z.toSheafedSpace)).map ((toSheaf S).map α)) q
          (ι.base.cohomologyPullback ((toSheaf S).obj M) q x)) :=
        congrArg _ (ι.base.cohomologyPullback_map ((toSheaf S).map α) x)
    _ = _ := (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q
        (ι.base.cohomologyPullback ((toSheaf S).obj M) q x))
          ((modulePullbackAbComparison ι).naturality α)).trans
        (CategoryTheory.Sheaf.H.map_comp_apply _ _ _))

/-- In degree `0`, `gagaComparison` agrees with pullback of global sections along `ι`. -/
@[simp]
theorem cohomologyZeroEquiv_gagaComparison {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) (M : S.Modules) (x : Cohomology M 0) :
    CategoryTheory.Sheaf.H.equiv₀
        ((SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf).obj
          ((modulePullback ι).obj M))
        (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
        (gagaComparison ι M 0 x) =
      ι.pullbackSections M ⊤ (cohomologyZeroEquiv M x) := by
  rw [cohomologyZeroEquiv_apply, gagaComparison_apply]
  refine (CategoryTheory.Sheaf.H.equiv₀_naturality
    (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
    ((modulePullbackAbComparison ι).app M) _).symm.trans ?_
  refine (congrArg (((modulePullbackAbComparison ι).app M).hom.app (op ⊤))
    (ι.base.cohomologyPullback_zero ((toSheaf S).obj M) x)).trans ?_
  refine Eq.trans ?_ (ι.pullbackSections_apply M ⊤ _).symm
  exact (congrArg (fun φ ↦ φ.hom.app (op ⊤)
    (CategoryTheory.Sheaf.H.equiv₀ _ (isTerminalTop : IsTerminal (⊤ : Opens S)) x))
    (modulePullbackAbComparison_unit ι M)).symm

/-- Compatibility of `gagaComparison` with connecting homomorphisms `δ` of short exact sequences
whose pullback along `ι` remains short exact. -/
theorem gagaComparison_δ {S : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ S.toLocallyRingedSpace) {C : ShortComplex S.Modules}
    (hC : C.ShortExact) (hC' : (C.map (modulePullback ι)).ShortExact) {q₀ q₁ : ℕ}
    (hq : q₀ + 1 = q₁) (x : Cohomology C.X₃ q₀) :
    gagaComparison ι C.X₁ q₁ (cohomologyδ hC q₀ q₁ hq x) =
      CategoryTheory.Sheaf.H.δ (TauCeti.SheafOfModules.shortExact_map_toSheaf hC') q₀ q₁ hq
        (gagaComparison ι C.X₃ q₀ x) := by
  let ψ : ((C.map (toSheaf S)).map ((Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology Z.toSheafedSpace))) ⟶
      (C.map (modulePullback ι)).map (SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf) :=
    C.mapNatTrans (modulePullbackAbComparison ι)
  rw [gagaComparison_apply, gagaComparison_apply, cohomologyδ_eq]
  exact (congrArg (CategoryTheory.Sheaf.H.map ((modulePullbackAbComparison ι).app C.X₁) q₁)
    (ι.base.cohomologyPullback_δ (shortExact_map_toSheaf hC) hq x)).trans
    (CategoryTheory.Sheaf.H.δ_naturality q₀ q₁ hq ((shortExact_map_toSheaf hC).map_of_exact _)
      (TauCeti.SheafOfModules.shortExact_map_toSheaf hC') ψ _).symm

private lemma sheaf_H_map_zero_apply {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (CategoryTheory.Sheaf J AddCommGrpCat.{u})]
    {M N : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} M q) :
    CategoryTheory.Sheaf.H.map (0 : M ⟶ N) q x = 0 := by
  rw [CategoryTheory.Sheaf.H.map_apply, Ext.mk₀_zero]
  exact Ext.comp_zero _ _ _ _ _

private lemma sheaf_H_map_bijective_of_iso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (CategoryTheory.Sheaf J AddCommGrpCat.{u})]
    {M N : CategoryTheory.Sheaf J AddCommGrpCat.{u}}
    (φ : M ⟶ N) [IsIso φ] (q : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map φ q) := by
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨CategoryTheory.Sheaf.H.map (inv φ) q y, ?_⟩⟩
  · have h := congrArg (CategoryTheory.Sheaf.H.map (inv φ) q) hab
    simpa only [← CategoryTheory.Sheaf.H.map_comp_apply, IsIso.hom_inv_id,
      CategoryTheory.Sheaf.H.map_id_apply] using h
  · simp only [← CategoryTheory.Sheaf.H.map_comp_apply, IsIso.inv_hom_id,
      CategoryTheory.Sheaf.H.map_id_apply]

private lemma lerayEdge_map_comp_pullback
    {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    {J₁ : GrothendieckTopology A} {J₂ : GrothendieckTopology B} {J₃ : GrothendieckTopology C}
    [HasSheafify J₁ AddCommGrpCat.{u}] [HasSheafify J₂ AddCommGrpCat.{u}]
    [HasSheafify J₃ AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf J₁ AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf J₂ AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf J₃ AddCommGrpCat.{u})]
    {pb₁ : CategoryTheory.Sheaf J₁ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₂ AddCommGrpCat.{u}}
    {pb₂ : CategoryTheory.Sheaf J₂ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₃ AddCommGrpCat.{u}}
    {pf₂ : CategoryTheory.Sheaf J₃ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₂ AddCommGrpCat.{u}}
    [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁] [pb₁.Additive]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂] [pb₂.Additive]
    [PreservesFiniteLimits (pb₁ ⋙ pb₂)] [PreservesFiniteColimits (pb₁ ⋙ pb₂)]
    [(pb₁ ⋙ pb₂).Additive]
    (adj₂ : pb₂ ⊣ pf₂)
    (c₁ : (constantSheaf J₂ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb₁.obj ((constantSheaf J₁ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (c₂ : (constantSheaf J₃ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb₂.obj ((constantSheaf J₂ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    {M₁ : CategoryTheory.Sheaf J₁ AddCommGrpCat.{u}}
    {M₂ : CategoryTheory.Sheaf J₂ AddCommGrpCat.{u}}
    {G₁ : CategoryTheory.Sheaf J₃ AddCommGrpCat.{u}}
    (f : pb₁.obj M₁ ⟶ M₂) (g : M₂ ⟶ pf₂.obj G₁) (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} M₁ q) :
    CategoryTheory.Sheaf.H.lerayEdge adj₂ c₂ G₁ q
        (CategoryTheory.Sheaf.H.map g q
          (CategoryTheory.Sheaf.H.map f q (CategoryTheory.Sheaf.H.pullback pb₁ c₁ M₁ q x))) =
      CategoryTheory.Sheaf.H.map (pb₂.map f ≫ pb₂.map g ≫ adj₂.counit.app G₁) q
        (CategoryTheory.Sheaf.H.pullback (pb₁ ⋙ pb₂) (c₂ ≫ pb₂.map c₁) M₁ q x) := by
  rw [CategoryTheory.Sheaf.H.lerayEdge_apply,
    CategoryTheory.Sheaf.H.pullback_naturality,
    CategoryTheory.Sheaf.H.pullback_naturality,
    ← CategoryTheory.Sheaf.H.pullback_comp_apply (pb := pb₁) (pb₂ := pb₂),
    ← CategoryTheory.Sheaf.H.map_comp_apply,
    ← CategoryTheory.Sheaf.H.map_comp_apply]

private lemma map_pullback_lerayEdge
    {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    {J₁ : GrothendieckTopology A} {J₂ : GrothendieckTopology B} {J₃ : GrothendieckTopology C}
    [HasSheafify J₁ AddCommGrpCat.{u}] [HasSheafify J₂ AddCommGrpCat.{u}]
    [HasSheafify J₃ AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf J₁ AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf J₂ AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf J₃ AddCommGrpCat.{u})]
    {pb₁ : CategoryTheory.Sheaf J₁ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₂ AddCommGrpCat.{u}}
    {pf₁ : CategoryTheory.Sheaf J₂ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₁ AddCommGrpCat.{u}}
    {pb₂ : CategoryTheory.Sheaf J₂ AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf J₃ AddCommGrpCat.{u}}
    [PreservesFiniteLimits pb₁] [PreservesFiniteColimits pb₁] [pb₁.Additive]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂] [pb₂.Additive]
    [PreservesFiniteLimits (pb₁ ⋙ pb₂)] [PreservesFiniteColimits (pb₁ ⋙ pb₂)]
    [(pb₁ ⋙ pb₂).Additive]
    (adj₁ : pb₁ ⊣ pf₁)
    (c₁ : (constantSheaf J₂ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb₁.obj ((constantSheaf J₁ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (c₂ : (constantSheaf J₃ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb₂.obj ((constantSheaf J₂ AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    {M₀ : CategoryTheory.Sheaf J₁ AddCommGrpCat.{u}}
    {M₁ : CategoryTheory.Sheaf J₂ AddCommGrpCat.{u}}
    {G₁ : CategoryTheory.Sheaf J₃ AddCommGrpCat.{u}}
    (e : M₀ ⟶ pf₁.obj M₁) (g : pb₂.obj M₁ ⟶ G₁) (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} M₀ q) :
    CategoryTheory.Sheaf.H.map g q
        (CategoryTheory.Sheaf.H.pullback pb₂ c₂ M₁ q
          (CategoryTheory.Sheaf.H.lerayEdge adj₁ c₁ M₁ q (CategoryTheory.Sheaf.H.map e q x))) =
      CategoryTheory.Sheaf.H.map (pb₂.map (pb₁.map e ≫ adj₁.counit.app M₁) ≫ g) q
        (CategoryTheory.Sheaf.H.pullback (pb₁ ⋙ pb₂) (c₂ ≫ pb₂.map c₁) M₀ q x) := by
  rw [CategoryTheory.Sheaf.H.lerayEdge_apply,
    CategoryTheory.Sheaf.H.pullback_naturality,
    CategoryTheory.Sheaf.H.pullback_naturality,
    CategoryTheory.Sheaf.H.pullback_naturality,
    ← CategoryTheory.Sheaf.H.pullback_comp_apply (pb := pb₁) (pb₂ := pb₂),
    ← CategoryTheory.Sheaf.H.map_comp_apply,
    ← CategoryTheory.Sheaf.H.map_comp_apply,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp]

private lemma comp_additive_of_additive {C D E : Type*} [Category C] [Category D] [Category E]
    [Preadditive C] [Preadditive D] [Preadditive E] (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] : (F ⋙ G).Additive where
  map_add := fun {X Y f g} ↦ by
    change G.map (F.map (f + g)) = G.map (F.map f) + G.map (F.map g)
    rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add]

private lemma pushforward_gaga_comm_aux
    {A B C D : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {JA : GrothendieckTopology A} {JB : GrothendieckTopology B}
    {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
    [HasSheafify JA AddCommGrpCat.{u}] [HasSheafify JB AddCommGrpCat.{u}]
    [HasSheafify JC AddCommGrpCat.{u}] [HasSheafify JD AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf JA AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf JB AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf JC AddCommGrpCat.{u})]
    [HasExt.{u} (CategoryTheory.Sheaf JD AddCommGrpCat.{u})]
    {pb_j : CategoryTheory.Sheaf JB AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JA AddCommGrpCat.{u}}
    {pf_j : CategoryTheory.Sheaf JA AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JB AddCommGrpCat.{u}}
    {pb_ι₁ : CategoryTheory.Sheaf JA AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JC AddCommGrpCat.{u}}
    {pb_ι₂ : CategoryTheory.Sheaf JB AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JD AddCommGrpCat.{u}}
    {pb_jAn : CategoryTheory.Sheaf JD AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JC AddCommGrpCat.{u}}
    {pf_jAn : CategoryTheory.Sheaf JC AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf JD AddCommGrpCat.{u}}
    [PreservesFiniteLimits pb_j] [PreservesFiniteColimits pb_j] [pb_j.Additive]
    [PreservesFiniteLimits pb_ι₁] [PreservesFiniteColimits pb_ι₁] [pb_ι₁.Additive]
    [PreservesFiniteLimits pb_ι₂] [PreservesFiniteColimits pb_ι₂] [pb_ι₂.Additive]
    [PreservesFiniteLimits pb_jAn] [PreservesFiniteColimits pb_jAn] [pb_jAn.Additive]
    [PreservesFiniteLimits (pb_ι₂ ⋙ pb_jAn)] [PreservesFiniteColimits (pb_ι₂ ⋙ pb_jAn)]
    [(pb_ι₂ ⋙ pb_jAn).Additive]
    [PreservesFiniteLimits (pb_j ⋙ pb_ι₁)] [PreservesFiniteColimits (pb_j ⋙ pb_ι₁)]
    [(pb_j ⋙ pb_ι₁).Additive]
    (adj_j : pb_j ⊣ pf_j) (adj_jAn : pb_jAn ⊣ pf_jAn)
    (τ : pb_ι₂ ⋙ pb_jAn ⟶ pb_j ⋙ pb_ι₁)
    (c_j : (constantSheaf JA AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb_j.obj ((constantSheaf JB AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (c_ι₁ : (constantSheaf JC AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb_ι₁.obj ((constantSheaf JA AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (c_ι₂ : (constantSheaf JD AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb_ι₂.obj ((constantSheaf JB AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (c_jAn : (constantSheaf JC AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb_jAn.obj ((constantSheaf JD AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))
    (hc : (c_jAn ≫ pb_jAn.map c_ι₂) ≫ τ.app _ = c_ι₁ ≫ pb_ι₁.map c_j)
    {FY : CategoryTheory.Sheaf JB AddCommGrpCat.{u}}
    {FX : CategoryTheory.Sheaf JA AddCommGrpCat.{u}}
    {G₂ : CategoryTheory.Sheaf JD AddCommGrpCat.{u}}
    {G₁ : CategoryTheory.Sheaf JC AddCommGrpCat.{u}}
    (ePfAlg : FY ⟶ pf_j.obj FX)
    (α₂ : pb_ι₂.obj FY ⟶ G₂) (cmpAb : G₂ ⟶ pf_jAn.obj G₁) (α₁ : pb_ι₁.obj FX ⟶ G₁)
    (hΦ : pb_jAn.map α₂ ≫ pb_jAn.map cmpAb ≫ adj_jAn.counit.app G₁ =
      τ.app FY ≫ pb_ι₁.map (pb_j.map ePfAlg ≫ adj_j.counit.app FX) ≫ α₁)
    (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} FY q) :
    CategoryTheory.Sheaf.H.lerayEdge adj_jAn c_jAn G₁ q
        (CategoryTheory.Sheaf.H.map cmpAb q
          (CategoryTheory.Sheaf.H.map α₂ q (CategoryTheory.Sheaf.H.pullback pb_ι₂ c_ι₂ FY q x))) =
      CategoryTheory.Sheaf.H.map α₁ q
        (CategoryTheory.Sheaf.H.pullback pb_ι₁ c_ι₁ FX q
          (CategoryTheory.Sheaf.H.lerayEdge adj_j c_j FX q
            (CategoryTheory.Sheaf.H.map ePfAlg q x))) := by
  rw [lerayEdge_map_comp_pullback adj_jAn c_ι₂ c_jAn α₂ cmpAb q x,
    map_pullback_lerayEdge adj_j c_j c_ι₁ ePfAlg α₁ q x,
    ← pullback_natTrans_apply τ (c_jAn ≫ pb_jAn.map c_ι₂) (c_ι₁ ≫ pb_ι₁.map c_j) hc,
    ← CategoryTheory.Sheaf.H.map_comp_apply, hΦ]

private noncomputable abbrev shPb {A B : TopCat.{u}} (f : A ⟶ B) :=
  (Opens.map f).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology B) (Opens.grothendieckTopology A)

private abbrev shPf {A B : TopCat.{u}} (f : A ⟶ B) :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology B) (Opens.grothendieckTopology A)

private noncomputable abbrev shAdj {A B : TopCat.{u}} (f : A ⟶ B) :=
  (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology B) (Opens.grothendieckTopology A)

private lemma sheafSections_map {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {M N : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (φ : M ⟶ N) (U : Cᵒᵖ) :
    ((sheafSections J AddCommGrpCat.{u}).obj U).map φ = φ.hom.app U := by rfl

private lemma sheaf_comp_app_apply {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {M N P : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (f : M ⟶ N) (g : N ⟶ P) (U : Cᵒᵖ)
    (x : M.obj.obj U) : (f ≫ g).hom.app U x = g.hom.app U (f.hom.app U x) := by rfl

private lemma hom_comp_eq_apply {A B C : AddCommGrpCat.{u}} {h : A ⟶ C}
    {f : A ⟶ B} {g : B ⟶ C} (heq : h = f ≫ g) (z : A) : h z = g (f z) := by
  rw [heq]; rfl

private lemma pushforward_gaga_hunit_eval (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {M₂ : CategoryTheory.Sheaf (Opens.grothendieckTopology Z₂.toSheafedSpace) AddCommGrpCat.{u}}
    {M₁ : CategoryTheory.Sheaf (Opens.grothendieckTopology Z₁.toSheafedSpace) AddCommGrpCat.{u}}
    {N₂ : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {N₁ : CategoryTheory.Sheaf (Opens.grothendieckTopology Z₁.toSheafedSpace) AddCommGrpCat.{u}}
    (u₁ : F ⟶ (shPf ι₂.base).obj M₂) (u₂ : M₂ ⟶ (shPf jAn.base).obj M₁)
    (u₃ : F ⟶ (shPf j.base).obj N₂) (u₄ : N₂ ⟶ (shPf ι₁.base).obj N₁) (τ : M₁ ⟶ N₁)
    (hu : u₁ ≫ (shPf ι₂.base).map u₂ ≫ (abPushforwardSquareIso hSq).hom.app M₁ ≫
        (shPf j.base).map ((shPf ι₁.base).map τ) = u₃ ≫ (shPf j.base).map u₄)
    (w : F.obj.obj (op ⊤)) :
    (τ.hom.app (op ⊤)) (u₂.hom.app (op ⊤) (u₁.hom.app (op ⊤) w)) =
      u₄.hom.app (op ⊤) (u₃.hom.app (op ⊤) w) := by
  have htop : ((abPushforwardSquareIso hSq).hom.app M₁).hom.app (op ⊤)
      (u₂.hom.app (op ⊤) (u₁.hom.app (op ⊤) w)) =
      u₂.hom.app (op ⊤) (u₁.hom.app (op ⊤) w) := by
    change M₁.obj.map (eqToHom (eq_opensMap_comp hSq ⊤).symm).op _ = _
    rw [Subsingleton.elim (eqToHom (eq_opensMap_comp hSq ⊤).symm).op (𝟙 _)]
    exact ConcreteCategory.congr_hom (M₁.obj.map_id _) _
  have hu' : (τ.hom.app (op ⊤))
      (((abPushforwardSquareIso hSq).hom.app M₁).hom.app (op ⊤)
        (u₂.hom.app (op ⊤) (u₁.hom.app (op ⊤) w))) =
      u₄.hom.app (op ⊤) (u₃.hom.app (op ⊤) w) := by
    have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op ⊤)) hu) w
    rw [sheaf_comp_app_apply, sheaf_comp_app_apply, sheaf_comp_app_apply,
      sheaf_comp_app_apply] at h
    exact h
  exact (congrArg (τ.hom.app (op ⊤)) htop).symm.trans hu'

private noncomputable def abPullbackSquareIso (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) :
    (shPb ι₂.base ⋙ shPb jAn.base) ≅ (shPb j.base ⋙ shPb ι₁.base) :=
  ((((shAdj ι₂.base).comp (shAdj jAn.base)).ofNatIsoRight
      (abPushforwardSquareIso hSq)).leftAdjointUniq
    ((shAdj j.base).comp (shAdj ι₁.base)))

private lemma pushforward_gaga_hc (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) :
    ((jAn.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
        (shPb jAn.base).map
          (ι₂.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv) ≫
      (abPullbackSquareIso hSq).hom.app
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) =
    (ι₁.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
      (shPb ι₁.base).map
        (j.base.pullbackConstantSheafIso (AddCommGrpCat.of (ULift.{u} ℤ))).inv := by
  let adjL := ((shAdj ι₂.base).comp (shAdj jAn.base)).ofNatIsoRight (abPushforwardSquareIso hSq)
  let adjR := (shAdj j.base).comp (shAdj ι₁.base)
  let ZAb := AddCommGrpCat.of (ULift.{u} ℤ)
  let cY := (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj ZAb
  let c₁ := (jAn.base.pullbackConstantSheafIso ZAb).inv ≫
    (shPb jAn.base).map (ι₂.base.pullbackConstantSheafIso ZAb).inv
  have hu : adjL.unit.app cY ≫
      (shPf ι₁.base ⋙ shPf j.base).map ((abPullbackSquareIso hSq).hom.app cY) =
      adjR.unit.app cY :=
    Adjunction.unit_leftAdjointUniq_hom_app adjL adjR cY
  dsimp only [adjL, adjR] at hu
  rw [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app, Adjunction.comp_unit_app, Functor.comp_map] at hu
  simp only [Category.assoc] at hu
  apply ((constantSheafAdj (Opens.grothendieckTopology Z₁.toSheafedSpace)
    AddCommGrpCat.{u} isTerminalTop).homEquiv _ _).injective
  have hL1 := TopCat.Hom.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv jAn.base
    (ι₂.base.pullbackConstantSheafIso ZAb).inv
  have hL2 := TopCat.Hom.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv ι₂.base (𝟙 cY)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hL2
  have hR1 := TopCat.Hom.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv ι₁.base
    (j.base.pullbackConstantSheafIso ZAb).inv
  have hR2 := TopCat.Hom.constantSheafAdj_homEquiv_pullbackConstantSheafIso_inv j.base (𝟙 cY)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hR2
  have hnat := (constantSheafAdj (Opens.grothendieckTopology Z₁.toSheafedSpace)
    AddCommGrpCat.{u} isTerminalTop).homEquiv_naturality_right c₁
      ((abPullbackSquareIso hSq).hom.app cY)
  rw [sheafSections_map] at hnat
  ext z
  let w₀ := ((constantSheafAdj (Opens.grothendieckTopology Y)
    AddCommGrpCat.{u} isTerminalTop).homEquiv ZAb cY (𝟙 cY)) z
  have h1 := hom_comp_eq_apply hnat z
  have h2 := hom_comp_eq_apply hL1 z
  have h3 := hom_comp_eq_apply hL2 z
  have h4 := hom_comp_eq_apply hR1 z
  have h5 := hom_comp_eq_apply hR2 z
  have h6 := pushforward_gaga_hunit_eval hSq ((shAdj ι₂.base).unit.app cY)
    ((shAdj jAn.base).unit.app ((shPb ι₂.base).obj cY)) ((shAdj j.base).unit.app cY)
    ((shAdj ι₁.base).unit.app ((shPb j.base).obj cY)) ((abPullbackSquareIso hSq).hom.app cY)
    hu w₀
  exact h1.trans ((congrArg (((abPullbackSquareIso hSq).hom.app cY).hom.app (op ⊤))
    (h2.trans (congrArg _ h3))).trans (h6.trans ((congrArg _ h5.symm).trans h4.symm)))

private lemma pushforward_gaga_hΦ (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) (F : X.Modules) :
    (shPb jAn.base).map ((modulePullbackAbComparison ι₂).app
        ((Scheme.Modules.pushforward j).obj F)) ≫
      (shPb jAn.base).map ((SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).map
          (modulePullbackPushforwardComparison hSq F) ≫
          ({ hom := 𝟙 _ } : (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).obj
            ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
              ((modulePullback ι₁).obj F)) ⟶
            (shPf jAn.base).obj ((SheafOfModules.toSheaf.{u} Z₁.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι₁).obj F)))) ≫
      (shAdj jAn.base).counit.app _ =
    (abPullbackSquareIso hSq).hom.app ((toSheaf Y).obj ((Scheme.Modules.pushforward j).obj F)) ≫
      (shPb ι₁.base).map ((shPb j.base).map
          ({ hom := 𝟙 _ } : (toSheaf Y).obj ((Scheme.Modules.pushforward j).obj F) ⟶
            (shPf j.base).obj ((toSheaf X).obj F)) ≫
          (shAdj j.base).counit.app ((toSheaf X).obj F)) ≫
      (modulePullbackAbComparison ι₁).app F := by
  let adjL := ((shAdj ι₂.base).comp (shAdj jAn.base)).ofNatIsoRight (abPushforwardSquareIso hSq)
  let adjR := (shAdj j.base).comp (shAdj ι₁.base)
  let cmp := modulePullbackPushforwardComparison hSq F
  let G₁ := (SheafOfModules.toSheaf.{u} Z₁.toSheafedSpace.ringCatSheaf).obj
    ((modulePullback ι₁).obj F)
  let FY := (toSheaf Y).obj ((Scheme.Modules.pushforward j).obj F)
  let ePfAlg : FY ⟶ (shPf j.base).obj ((toSheaf X).obj F) := { hom := 𝟙 _ }
  let ePfAn : (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).obj
      ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
        ((modulePullback ι₁).obj F)) ⟶ (shPf jAn.base).obj G₁ := { hom := 𝟙 _ }
  let ePfι₁ : (toSheaf X).obj ((modulePushforward ι₁).obj ((modulePullback ι₁).obj F)) ⟶
      (shPf ι₁.base).obj G₁ := { hom := 𝟙 _ }
  let cmpAb : (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).obj
      ((modulePullback ι₂).obj ((Scheme.Modules.pushforward j).obj F)) ⟶ (shPf jAn.base).obj G₁ :=
    (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).map cmp ≫ ePfAn
  apply (adjL.homEquiv FY G₁).injective
  have hL : adjL.homEquiv FY G₁
      ((shPb jAn.base).map ((modulePullbackAbComparison ι₂).app
        ((Scheme.Modules.pushforward j).obj F)) ≫
        (shPb jAn.base).map cmpAb ≫ (shAdj jAn.base).counit.app G₁) =
      ePfAlg ≫ (shPf j.base).map ((toSheaf X).map
        ((modulePullbackPushforwardAdjunction ι₁).unit.app F) ≫ ePfι₁) := by
    dsimp only [adjL]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Adjunction.homEquiv_counit,
      Equiv.apply_symm_apply, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      ← Category.assoc]
    have hunit2 := (modulePullbackAbComparison_unit ι₂ ((Scheme.Modules.pushforward j).obj F)).symm
    rw [hunit2]
    have hcmp : (toSheaf Y).map ((modulePullbackPushforwardAdjunction ι₂).unit.app
          ((Scheme.Modules.pushforward j).obj F)) ≫ (shPf ι₂.base).map cmpAb =
        (toSheaf Y).map ((modulePullbackPushforwardAdjunction ι₂).homEquiv _ _ cmp) ≫
          (shPf ι₂.base).map ePfAn := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp]
      rfl
    have hstep := congrArg (· ≫ (abPushforwardSquareIso hSq).hom.app G₁) hcmp
    refine hstep.trans ?_
    rw [homEquiv_modulePullbackPushforwardComparison, CategoryTheory.Functor.map_comp]
    refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
    ext x
    let u := (((toSheaf Y).map ((Scheme.Modules.pushforward j).map
      ((modulePullbackPushforwardAdjunction ι₁).unit.app F))).hom.app U) x
    have hinv : (((toSheaf Y).map ((modulePushforwardSquareIso hSq).inv.app
          ((modulePullback ι₁).obj F))).hom.app U) u =
        (((abPushforwardSquareIso hSq).inv.app G₁).hom.app U) u :=
      ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app U)
        (toSheaf_modulePushforwardSquareIso_inv hSq ((modulePullback ι₁).obj F))) u
    change (((abPushforwardSquareIso hSq).hom.app G₁).hom.app U)
        ((((toSheaf Y).map ((modulePushforwardSquareIso hSq).inv.app
          ((modulePullback ι₁).obj F))).hom.app U) u) = u
    exact (congrArg (((abPushforwardSquareIso hSq).hom.app G₁).hom.app U) hinv).trans
      (ConcreteCategory.congr_hom
        (congrArg (fun φ ↦ φ.hom.app U) (Iso.inv_hom_id_app (abPushforwardSquareIso hSq) G₁)) u)
  have hR : adjL.homEquiv FY G₁
      ((abPullbackSquareIso hSq).hom.app FY ≫
        (shPb ι₁.base).map ((shPb j.base).map ePfAlg ≫ (shAdj j.base).counit.app
          ((toSheaf X).obj F)) ≫ (modulePullbackAbComparison ι₁).app F) =
      ePfAlg ≫ (shPf j.base).map ((toSheaf X).map
        ((modulePullbackPushforwardAdjunction ι₁).unit.app F) ≫ ePfι₁) := by
    have huniq : adjL.unit.app FY ≫
        (shPf ι₁.base ⋙ shPf j.base).map ((abPullbackSquareIso hSq).hom.app FY) =
        adjR.unit.app FY :=
      Adjunction.unit_leftAdjointUniq_hom_app adjL adjR FY
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, huniq]
    change adjR.homEquiv _ _ ((shPb ι₁.base).map ((shPb j.base).map ePfAlg ≫
      (shAdj j.base).counit.app ((toSheaf X).obj F)) ≫ (modulePullbackAbComparison ι₁).app F) = _
    dsimp only [adjR]
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
    have hnatJ : (shAdj j.base).unit.app FY ≫ (shPf j.base).map ((shPb j.base).map ePfAlg) =
        ePfAlg ≫ (shAdj j.base).unit.app ((shPf j.base).obj ((toSheaf X).obj F)) :=
      ((shAdj j.base).unit.naturality ePfAlg).symm
    rw [hnatJ, Category.assoc ePfAlg, (shAdj j.base).right_triangle_components, Category.comp_id]
    congr 1
    have hunit1 : (shAdj ι₁.base).unit.app ((toSheaf X).obj F) ≫
          (shPf ι₁.base).map ((modulePullbackAbComparison ι₁).app F) =
        (toSheaf X).map ((modulePullbackPushforwardAdjunction ι₁).unit.app F) ≫ ePfι₁ := by
      refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
      have h := congrArg (fun φ ↦ φ.hom.app U) (modulePullbackAbComparison_unit ι₁ F).symm
      exact h.trans (Category.comp_id _).symm
    exact congrArg (shPf j.base).map hunit1
  exact hL.trans hR.symm

private lemma pushforward_gaga_hcomm (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom) (F : X.Modules) (q : ℕ)
    (x : Cohomology ((Scheme.Modules.pushforward j).obj F) q) :
    let ZAb := AddCommGrpCat.of (ULift.{u} ℤ)
    let G₁ := (SheafOfModules.toSheaf.{u} Z₁.toSheafedSpace.ringCatSheaf).obj
      ((modulePullback ι₁).obj F)
    let ePfAlg : (toSheaf Y).obj ((Scheme.Modules.pushforward j).obj F) ⟶
        (shPf j.base).obj ((toSheaf X).obj F) := { hom := 𝟙 _ }
    let ePfAn : (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).obj
        ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
          ((modulePullback ι₁).obj F)) ⟶ (shPf jAn.base).obj G₁ := { hom := 𝟙 _ }
    let cmpAb := (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).map
        (modulePullbackPushforwardComparison hSq F) ≫ ePfAn
    CategoryTheory.Sheaf.H.lerayEdge (shAdj jAn.base)
        (jAn.base.pullbackConstantSheafIso ZAb).inv G₁ q
        (CategoryTheory.Sheaf.H.map cmpAb q
          (gagaComparison ι₂ ((Scheme.Modules.pushforward j).obj F) q x)) =
      gagaComparison ι₁ F q
        (CategoryTheory.Sheaf.H.lerayEdge (shAdj j.base)
          (j.base.pullbackConstantSheafIso ZAb).inv ((toSheaf X).obj F) q
          (CategoryTheory.Sheaf.H.map ePfAlg q x)) := by
  intro ZAb G₁ ePfAlg ePfAn cmpAb
  have _ : PreservesFiniteLimits (shPb ι₂.base ⋙ shPb jAn.base) := comp_preservesFiniteLimits _ _
  have _ : PreservesFiniteColimits (shPb ι₂.base ⋙ shPb jAn.base) :=
    comp_preservesFiniteColimits _ _
  have _ : PreservesFiniteLimits (shPb j.base ⋙ shPb ι₁.base) := comp_preservesFiniteLimits _ _
  have _ : PreservesFiniteColimits (shPb j.base ⋙ shPb ι₁.base) :=
    comp_preservesFiniteColimits _ _
  have _ : (shPb ι₂.base ⋙ shPb jAn.base).Additive :=
    comp_additive_of_additive (shPb ι₂.base) (shPb jAn.base)
  have _ : (shPb j.base ⋙ shPb ι₁.base).Additive :=
    comp_additive_of_additive (shPb j.base) (shPb ι₁.base)
  refine (congrArg (fun t ↦ CategoryTheory.Sheaf.H.lerayEdge (shAdj jAn.base)
      (jAn.base.pullbackConstantSheafIso ZAb).inv G₁ q
      (CategoryTheory.Sheaf.H.map cmpAb q
        (CategoryTheory.Sheaf.H.map
          ((modulePullbackAbComparison ι₂).app ((Scheme.Modules.pushforward j).obj F)) q t)))
    (cohomologyPullback_eq_H_pullback_apply ι₂.base _ q x)).trans ?_
  refine (pushforward_gaga_comm_aux (shAdj j.base) (shAdj jAn.base) (abPullbackSquareIso hSq).hom
    (j.base.pullbackConstantSheafIso ZAb).inv (ι₁.base.pullbackConstantSheafIso ZAb).inv
    (ι₂.base.pullbackConstantSheafIso ZAb).inv (jAn.base.pullbackConstantSheafIso ZAb).inv
    (pushforward_gaga_hc hSq) ePfAlg
    ((modulePullbackAbComparison ι₂).app ((Scheme.Modules.pushforward j).obj F))
    cmpAb ((modulePullbackAbComparison ι₁).app F) (pushforward_gaga_hΦ hSq F) q x).trans ?_
  exact congrArg (CategoryTheory.Sheaf.H.map ((modulePullbackAbComparison ι₁).app F) q)
    (cohomologyPullback_eq_H_pullback_apply ι₁.base _ q _).symm

/-- **Pushforward invariance of cohomology comparison**: for a commuting square
`hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom` where `j.base` and `jAn.base` are closed embeddings and
`modulePullbackPushforwardComparison hSq F` is an isomorphism, `gagaComparison` of `ι₂` on `j_* F`
is bijective if and only if that of `ι₁` on `F` is bijective. -/
theorem bijective_gagaComparison_pushforward_iff
    (hSq : jAn ≫ ι₂ = ι₁ ≫ j.toLRSHom)
    (hj : IsClosedEmbedding j.base) (hjAn : IsClosedEmbedding jAn.base)
    (F : X.Modules) [IsIso (modulePullbackPushforwardComparison hSq F)] (q : ℕ) :
    Function.Bijective (gagaComparison ι₂ ((Scheme.Modules.pushforward j).obj F) q) ↔
      Function.Bijective (gagaComparison ι₁ F q) := by
  let ZAb := AddCommGrpCat.of (ULift.{u} ℤ)
  let G₁ := (SheafOfModules.toSheaf.{u} Z₁.toSheafedSpace.ringCatSheaf).obj
    ((modulePullback ι₁).obj F)
  let ePfAlg : (toSheaf Y).obj ((Scheme.Modules.pushforward j).obj F) ≅
      (shPf j.base).obj ((toSheaf X).obj F) :=
    { hom := { hom := 𝟙 _ }, inv := { hom := 𝟙 _ }, hom_inv_id := rfl, inv_hom_id := rfl }
  let ePfAn : (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).obj
        ((SheafOfModules.pushforward.{u} (F := Opens.map jAn.base) jAn.toRingCatSheafHom).obj
          ((modulePullback ι₁).obj F)) ≅ (shPf jAn.base).obj G₁ :=
    { hom := { hom := 𝟙 _ }, inv := { hom := 𝟙 _ }, hom_inv_id := rfl, inv_hom_id := rfl }
  let cmpAb := (SheafOfModules.toSheaf.{u} Z₂.toSheafedSpace.ringCatSheaf).map
      (modulePullbackPushforwardComparison hSq F) ≫ ePfAn.hom
  let eAlg : Cohomology ((Scheme.Modules.pushforward j).obj F) q →+ Cohomology F q :=
    (CategoryTheory.Sheaf.H.lerayEdge (shAdj j.base) (j.base.pullbackConstantSheafIso ZAb).inv
      ((toSheaf X).obj F) q).comp (CategoryTheory.Sheaf.H.map ePfAlg.hom q)
  let eCmp := CategoryTheory.Sheaf.H.map cmpAb q
  let eAn := CategoryTheory.Sheaf.H.lerayEdge (shAdj jAn.base)
    (jAn.base.pullbackConstantSheafIso ZAb).inv G₁ q
  have heAlg : Function.Bijective eAlg := by
    have _ : PreservesFiniteColimits (shPf j.base) :=
      TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding j.base hj
    have _ : (shPf j.base).PreservesEpimorphisms := inferInstance
    have _ : IsIso ePfAlg.hom := ePfAlg.isIso_hom
    exact (CategoryTheory.Sheaf.H.lerayEdge_bijective (shAdj j.base)
      (j.base.pullbackConstantSheafIso ZAb).inv ((toSheaf X).obj F) q).comp
      (sheaf_H_map_bijective_of_iso ePfAlg.hom q)
  have heAn : Function.Bijective eAn := by
    have _ : PreservesFiniteColimits (shPf jAn.base) :=
      TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding jAn.base hjAn
    have _ : (shPf jAn.base).PreservesEpimorphisms := inferInstance
    exact CategoryTheory.Sheaf.H.lerayEdge_bijective (shAdj jAn.base)
      (jAn.base.pullbackConstantSheafIso ZAb).inv G₁ q
  have heCmp : Function.Bijective eCmp := by
    have _ : IsIso ePfAn.hom := ePfAn.isIso_hom
    have _ : IsIso cmpAb := IsIso.comp_isIso
    exact sheaf_H_map_bijective_of_iso cmpAb q
  have hcompEq :
      (⇑eAn ∘ ⇑eCmp) ∘ ⇑(gagaComparison ι₂ ((Scheme.Modules.pushforward j).obj F) q) =
        ⇑(gagaComparison ι₁ F q) ∘ ⇑eAlg := funext (pushforward_gaga_hcomm hSq F q)
  rw [← (heAn.comp heCmp).of_comp_iff', hcompEq, heAlg.of_comp_iff]

/-- Bijectivity of `gagaComparison` is invariant under isomorphisms of `𝒪_X`-modules. -/
theorem bijective_gagaComparison_of_iso {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) {F G : X.Modules} (e : F ≅ G) (q : ℕ)
    (hF : Function.Bijective (gagaComparison ι F q)) :
    Function.Bijective (gagaComparison ι G q) := by
  have hL : Function.Bijective (cohomologyMap e.hom q) := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨cohomologyMap e.inv q y, ?_⟩⟩
    · have h := congrArg (cohomologyMap e.inv q) hab
      rw [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, e.hom_inv_id,
        cohomologyMap_id_apply, cohomologyMap_id_apply] at h
      exact h
    · rw [← cohomologyMap_comp_apply, e.inv_hom_id, cohomologyMap_id_apply]
  have hR : Function.Bijective (CategoryTheory.Sheaf.H.map
      ((SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf).map
        ((modulePullback ι).map e.hom)) q) :=
    sheaf_H_map_bijective_of_iso _ q
  have hsq : ⇑(gagaComparison ι G q) ∘ ⇑(cohomologyMap e.hom q) =
      ⇑(CategoryTheory.Sheaf.H.map
        ((SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf).map
          ((modulePullback ι).map e.hom)) q) ∘ ⇑(gagaComparison ι F q) :=
    funext fun x ↦ gagaComparison_naturality ι e.hom q x
  exact (hL.of_comp_iff _).mp (hsq ▸ hR.comp hF)

section FiveLemma
variable {A₁ A₂ A₃ B₁ B₂ B₃ : ℕ → Type u}
  [∀ q, AddCommGroup (A₁ q)] [∀ q, AddCommGroup (A₂ q)] [∀ q, AddCommGroup (A₃ q)]
  [∀ q, AddCommGroup (B₁ q)] [∀ q, AddCommGroup (B₂ q)] [∀ q, AddCommGroup (B₃ q)]
  (fA : ∀ q, A₁ q →+ A₂ q) (gA : ∀ q, A₂ q →+ A₃ q) (dA : ∀ q, A₃ q →+ A₁ (q + 1))
  (fB : ∀ q, B₁ q →+ B₂ q) (gB : ∀ q, B₂ q →+ B₃ q) (dB : ∀ q, B₃ q →+ B₁ (q + 1))
  (c₁ : ∀ q, A₁ q →+ B₁ q) (c₂ : ∀ q, A₂ q →+ B₂ q) (c₃ : ∀ q, A₃ q →+ B₃ q)

private lemma fiveLemma_X₂ (hf : ∀ q x, c₂ q (fA q x) = fB q (c₁ q x))
    (hg : ∀ q x, c₃ q (gA q x) = gB q (c₂ q x)) (hd : ∀ q x, c₁ (q + 1) (dA q x) = dB q (c₃ q x))
    (hA0 : Function.Injective (fA 0)) (hB0 : Function.Injective (fB 0))
    (hAfg : ∀ q, Function.Exact (fA q) (gA q)) (hAgd : ∀ q, Function.Exact (gA q) (dA q))
    (hAdf : ∀ q, Function.Exact (dA q) (fA (q + 1)))
    (hBfg : ∀ q, Function.Exact (fB q) (gB q)) (hBgd : ∀ q, Function.Exact (gB q) (dB q))
    (hBdf : ∀ q, Function.Exact (dB q) (fB (q + 1)))
    (h1 : ∀ q, Function.Bijective (c₁ q)) (h3 : ∀ q, Function.Bijective (c₃ q)) (q : ℕ) :
    Function.Bijective (c₂ q) := by
  cases q with
  | zero =>
    have hf1 : Function.Exact (0 : PUnit.{u + 1} →+ A₁ 0) (fA 0) := fun x ↦ by
      simp only [Set.mem_range, AddMonoidHom.zero_apply, exists_const]
      exact ⟨fun hx ↦ (hA0 (hx.trans (map_zero _).symm)).symm, fun hx ↦ hx ▸ map_zero _⟩
    have hg1 : Function.Exact (0 : PUnit.{u + 1} →+ B₁ 0) (fB 0) := fun x ↦ by
      simp only [Set.mem_range, AddMonoidHom.zero_apply, exists_const]
      exact ⟨fun hx ↦ (hB0 (hx.trans (map_zero _).symm)).symm, fun hx ↦ hx ▸ map_zero _⟩
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (0 : PUnit.{u + 1} →+ A₁ 0) (fA 0) (gA 0) (dA 0)
      (0 : PUnit.{u + 1} →+ B₁ 0) (fB 0) (gB 0) (dB 0)
      (0 : PUnit.{u + 1} →+ PUnit.{u + 1}) (c₁ 0) (c₂ 0) (c₃ 0) (c₁ 1)
      (by ext x; simp) (AddMonoidHom.ext fun x ↦ (hf 0 x).symm)
      (AddMonoidHom.ext fun x ↦ (hg 0 x).symm) (AddMonoidHom.ext fun x ↦ (hd 0 x).symm)
      hf1 (hAfg 0) (hAgd 0) hg1 (hBfg 0) (hBgd 0) (fun ⟨⟩ ↦ ⟨⟨⟩, rfl⟩) (h1 0) (h3 0) (h1 1).1
  | succ q =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (dA q) (fA (q + 1)) (gA (q + 1)) (dA (q + 1)) (dB q) (fB (q + 1)) (gB (q + 1)) (dB (q + 1))
      (c₃ q) (c₁ (q + 1)) (c₂ (q + 1)) (c₃ (q + 1)) (c₁ (q + 2))
      (AddMonoidHom.ext fun x ↦ (hd q x).symm) (AddMonoidHom.ext fun x ↦ (hf (q + 1) x).symm)
      (AddMonoidHom.ext fun x ↦ (hg (q + 1) x).symm) (AddMonoidHom.ext fun x ↦ (hd (q + 1) x).symm)
      (hAdf q) (hAfg (q + 1)) (hAgd (q + 1)) (hBdf q) (hBfg (q + 1)) (hBgd (q + 1))
      (h3 q).2 (h1 (q + 1)) (h3 (q + 1)) (h1 (q + 2)).1

private lemma fiveLemma_X₁ (hf : ∀ q x, c₂ q (fA q x) = fB q (c₁ q x))
    (hg : ∀ q x, c₃ q (gA q x) = gB q (c₂ q x)) (hd : ∀ q x, c₁ (q + 1) (dA q x) = dB q (c₃ q x))
    (hA0 : Function.Injective (fA 0)) (hB0 : Function.Injective (fB 0))
    (hAfg : ∀ q, Function.Exact (fA q) (gA q)) (hAgd : ∀ q, Function.Exact (gA q) (dA q))
    (hAdf : ∀ q, Function.Exact (dA q) (fA (q + 1)))
    (hBfg : ∀ q, Function.Exact (fB q) (gB q)) (hBgd : ∀ q, Function.Exact (gB q) (dB q))
    (hBdf : ∀ q, Function.Exact (dB q) (fB (q + 1)))
    (h2 : ∀ q, Function.Bijective (c₂ q)) (h3 : ∀ q, Function.Bijective (c₃ q)) (q : ℕ) :
    Function.Bijective (c₁ q) := by
  cases q with
  | zero =>
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      (fA 0) (gA 0) (fB 0) (gB 0) (c₁ 0) (c₂ 0) (c₃ 0)
      (AddMonoidHom.ext fun x ↦ (hf 0 x).symm) (AddMonoidHom.ext fun x ↦ (hg 0 x).symm)
      (hAfg 0) (hBfg 0) (h2 0) (h3 0).1 hA0 hB0
  | succ q =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (gA q) (dA q) (fA (q + 1)) (gA (q + 1)) (gB q) (dB q) (fB (q + 1)) (gB (q + 1))
      (c₂ q) (c₃ q) (c₁ (q + 1)) (c₂ (q + 1)) (c₃ (q + 1))
      (AddMonoidHom.ext fun x ↦ (hg q x).symm) (AddMonoidHom.ext fun x ↦ (hd q x).symm)
      (AddMonoidHom.ext fun x ↦ (hf (q + 1) x).symm) (AddMonoidHom.ext fun x ↦ (hg (q + 1) x).symm)
      (hAgd q) (hAdf q) (hAfg (q + 1)) (hBgd q) (hBdf q) (hBfg (q + 1))
      (h2 q).2 (h3 q) (h2 (q + 1)) (h3 (q + 1)).1

private lemma fiveLemma_X₃ (hf : ∀ q x, c₂ q (fA q x) = fB q (c₁ q x))
    (hg : ∀ q x, c₃ q (gA q x) = gB q (c₂ q x)) (hd : ∀ q x, c₁ (q + 1) (dA q x) = dB q (c₃ q x))
    (hAfg : ∀ q, Function.Exact (fA q) (gA q)) (hAgd : ∀ q, Function.Exact (gA q) (dA q))
    (hAdf : ∀ q, Function.Exact (dA q) (fA (q + 1)))
    (hBfg : ∀ q, Function.Exact (fB q) (gB q)) (hBgd : ∀ q, Function.Exact (gB q) (dB q))
    (hBdf : ∀ q, Function.Exact (dB q) (fB (q + 1)))
    (h1 : ∀ q, Function.Bijective (c₁ q)) (h2 : ∀ q, Function.Bijective (c₂ q)) (q : ℕ) :
    Function.Bijective (c₃ q) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (fA q) (gA q) (dA q) (fA (q + 1)) (fB q) (gB q) (dB q) (fB (q + 1))
    (c₁ q) (c₂ q) (c₃ q) (c₁ (q + 1)) (c₂ (q + 1))
    (AddMonoidHom.ext fun x ↦ (hf q x).symm) (AddMonoidHom.ext fun x ↦ (hg q x).symm)
    (AddMonoidHom.ext fun x ↦ (hd q x).symm) (AddMonoidHom.ext fun x ↦ (hf (q + 1) x).symm)
    (hAfg q) (hAgd q) (hAdf q) (hBfg q) (hBgd q) (hBdf q)
    (h1 q).2 (h2 q) (h1 (q + 1)) (h2 (q + 1)).1
end FiveLemma

private lemma bijective_gagaComparison_shortExact_all {X : Scheme.{u}}
    {Z : LocallyRingedSpace.{u}} (ι : Z ⟶ X.toLocallyRingedSpace)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (modulePullback ι)).ShortExact) :
    ((∀ q, Function.Bijective (gagaComparison ι S.X₁ q)) →
      (∀ q, Function.Bijective (gagaComparison ι S.X₃ q)) →
      ∀ q, Function.Bijective (gagaComparison ι S.X₂ q)) ∧
    ((∀ q, Function.Bijective (gagaComparison ι S.X₂ q)) →
      (∀ q, Function.Bijective (gagaComparison ι S.X₃ q)) →
      ∀ q, Function.Bijective (gagaComparison ι S.X₁ q)) ∧
    ((∀ q, Function.Bijective (gagaComparison ι S.X₁ q)) →
      (∀ q, Function.Bijective (gagaComparison ι S.X₂ q)) →
      ∀ q, Function.Bijective (gagaComparison ι S.X₃ q)) := by
  let toSh := SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf
  let hSAn := TauCeti.SheafOfModules.shortExact_map_toSheaf hS'
  have _ : Mono S.f := hS.mono_f
  have _ : Mono (toSh.map ((modulePullback ι).map S.f)) := hSAn.mono_f
  let fA := fun r ↦ cohomologyMap S.f r; let gA := fun r ↦ cohomologyMap S.g r
  let dA := fun r ↦ cohomologyδ hS r (r + 1) rfl
  let fB := fun r ↦ CategoryTheory.Sheaf.H.map (toSh.map ((modulePullback ι).map S.f)) r
  let gB := fun r ↦ CategoryTheory.Sheaf.H.map (toSh.map ((modulePullback ι).map S.g)) r
  let dB := fun r ↦ CategoryTheory.Sheaf.H.δ hSAn r (r + 1) rfl
  let c₁ := fun r ↦ gagaComparison ι S.X₁ r; let c₂ := fun r ↦ gagaComparison ι S.X₂ r
  let c₃ := fun r ↦ gagaComparison ι S.X₃ r
  have hf := fun r x ↦ gagaComparison_naturality ι S.f r x
  have hg := fun r x ↦ gagaComparison_naturality ι S.g r x
  have hd := fun (r : ℕ) x ↦ gagaComparison_δ ι hS hS' (q₀ := r) (q₁ := r + 1) rfl x
  have hA0 := cohomologyMap_injective S.f
  have hB0 := CategoryTheory.Sheaf.H.map_injective (toSh.map ((modulePullback ι).map S.f))
  have hAfg := fun r ↦ exact_cohomologyMap_cohomologyMap hS r
  have hAgd := fun r ↦ exact_cohomologyMap_cohomologyδ hS r (r + 1) rfl
  have hAdf := fun r ↦ exact_cohomologyδ_cohomologyMap hS r (r + 1) rfl
  have hBfg := fun r ↦ CategoryTheory.Sheaf.H.exact_map_map hSAn r
  have hBgd := fun r ↦ CategoryTheory.Sheaf.H.exact_map_δ hSAn r (r + 1) rfl
  have hBdf := fun r ↦ CategoryTheory.Sheaf.H.exact_δ_map hSAn r (r + 1) rfl
  exact ⟨fun h1 h3 q ↦ fiveLemma_X₂ fA gA dA fB gB dB c₁ c₂ c₃ hf hg hd hA0 hB0
      hAfg hAgd hAdf hBfg hBgd hBdf h1 h3 q,
    fun h2 h3 q ↦ fiveLemma_X₁ fA gA dA fB gB dB c₁ c₂ c₃ hf hg hd hA0 hB0
      hAfg hAgd hAdf hBfg hBgd hBdf h2 h3 q,
    fun h1 h2 q ↦ fiveLemma_X₃ fA gA dA fB gB dB c₁ c₂ c₃ hf hg hd
      hAfg hAgd hAdf hBfg hBgd hBdf h1 h2 q⟩

/-- Two-out-of-three for `gagaComparison` on short exact sequences (middle term `S.X₂`). -/
theorem bijective_gagaComparison_shortExact_X₂ {X : Scheme.{u}}
    {Z : LocallyRingedSpace.{u}} (ι : Z ⟶ X.toLocallyRingedSpace)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (modulePullback ι)).ShortExact)
    (h1 : ∀ q, Function.Bijective (gagaComparison ι S.X₁ q))
    (h3 : ∀ q, Function.Bijective (gagaComparison ι S.X₃ q)) (q : ℕ) :
    Function.Bijective (gagaComparison ι S.X₂ q) :=
  (bijective_gagaComparison_shortExact_all ι hS hS').1 h1 h3 q

/-- Two-out-of-three for `gagaComparison` on short exact sequences (left term `S.X₁`). -/
theorem bijective_gagaComparison_shortExact_X₁ {X : Scheme.{u}}
    {Z : LocallyRingedSpace.{u}} (ι : Z ⟶ X.toLocallyRingedSpace)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (modulePullback ι)).ShortExact)
    (h2 : ∀ q, Function.Bijective (gagaComparison ι S.X₂ q))
    (h3 : ∀ q, Function.Bijective (gagaComparison ι S.X₃ q)) (q : ℕ) :
    Function.Bijective (gagaComparison ι S.X₁ q) :=
  (bijective_gagaComparison_shortExact_all ι hS hS').2.1 h2 h3 q

/-- Two-out-of-three for `gagaComparison` on short exact sequences (right term `S.X₃`). -/
theorem bijective_gagaComparison_shortExact_X₃ {X : Scheme.{u}}
    {Z : LocallyRingedSpace.{u}} (ι : Z ⟶ X.toLocallyRingedSpace)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (modulePullback ι)).ShortExact)
    (h1 : ∀ q, Function.Bijective (gagaComparison ι S.X₁ q))
    (h2 : ∀ q, Function.Bijective (gagaComparison ι S.X₂ q)) (q : ℕ) :
    Function.Bijective (gagaComparison ι S.X₃ q) :=
  (bijective_gagaComparison_shortExact_all ι hS hS').2.2 h1 h2 q

private noncomputable def biproductEquiv_of_additive {C : Type*} [Category C] [Preadditive C]
    {J : Type*} [Fintype J] (F : J → C) [HasBiproduct F]
    (H : C → AddCommGrpCat.{u})
    (map : ∀ {M N : C}, (M ⟶ N) → (H M →+ H N))
    (map_id : ∀ M x, map (𝟙 M) x = x)
    (map_comp : ∀ {M N P} (f : M ⟶ N) (g : N ⟶ P) x, map (f ≫ g) x = map g (map f x))
    (map_zero : ∀ M N x, map (0 : M ⟶ N) x = 0)
    (map_add : ∀ {M N} (f g : M ⟶ N) x, map (f + g) x = map f x + map g x) :
    H (⨁ F) ≃+ (∀ j, H (F j)) where
  toFun x j := map (biproduct.π F j) x
  invFun v := ∑ j, map (biproduct.ι F j) (v j)
  map_add' x y := funext fun j ↦ _root_.map_add (map (biproduct.π F j)) x y
  left_inv x := by
    classical
    have hsum : ∀ (S : Finset J) (g : J → (⨁ F ⟶ ⨁ F)),
        map (∑ j ∈ S, g j) x = ∑ j ∈ S, map (g j) x := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [map_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]
    calc ∑ j, map (biproduct.ι F j) (map (biproduct.π F j) x)
        = ∑ j, map (biproduct.π F j ≫ biproduct.ι F j) x :=
          Finset.sum_congr rfl fun j _ ↦ (map_comp _ _ x).symm
      _ = map (∑ j, biproduct.π F j ≫ biproduct.ι F j) x := (hsum _ _).symm
      _ = map (𝟙 (⨁ F)) x := by rw [biproduct.total]
      _ = x := map_id _ x
  right_inv v := funext fun j ↦ by
    classical
    dsimp only
    rw [_root_.map_sum, Finset.sum_eq_single j]
    · rw [← map_comp, biproduct.ι_π_self, map_id]
    · intro k _ hkj
      rw [← map_comp, biproduct.ι_π_ne F hkj, map_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim

private noncomputable def sheafHBiproductEquiv {C : Type*} [Category C] [Preadditive C]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [HasSheafify K AddCommGrpCat.{u}] [HasExt.{u} (CategoryTheory.Sheaf K AddCommGrpCat.{u})]
    (P : C ⥤ CategoryTheory.Sheaf K AddCommGrpCat.{u}) [P.Additive]
    {J : Type*} [Fintype J] (F : J → C) [HasBiproduct F] (q : ℕ) :
    CategoryTheory.Sheaf.H.{u} (P.obj (⨁ F)) q ≃+
      (∀ j, CategoryTheory.Sheaf.H.{u} (P.obj (F j)) q) :=
  biproductEquiv_of_additive F (fun M ↦ AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (P.obj M) q))
    (fun f ↦ CategoryTheory.Sheaf.H.map (P.map f) q)
    (fun M x ↦
      (congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q x) (P.map_id M)).trans
        (CategoryTheory.Sheaf.H.map_id_apply x))
    (fun f g x ↦
      (congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q x) (P.map_comp f g)).trans
        (CategoryTheory.Sheaf.H.map_comp_apply (P.map f) (P.map g) x))
    (fun M N x ↦
      (congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q x) (P.map_zero M N)).trans
        (sheaf_H_map_zero_apply q x))
    (fun f g x ↦
      (congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q x) (P.map_add (f := f) (g := g))).trans
        (CategoryTheory.Sheaf.H.map_add_apply (P.map f) (P.map g) x))

/-- Bijectivity of `gagaComparison` is preserved by finite biproducts. -/
theorem bijective_gagaComparison_biproduct {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) {J : Type*} [Finite J] (F : J → X.Modules)
    [HasBiproduct F] (q : ℕ)
    (hF : ∀ j, Function.Bijective (gagaComparison ι (F j) q)) :
    Function.Bijective (gagaComparison ι (⨁ F) q) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let toSh := SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf
  have _ : (modulePullback ι ⋙ toSh).Additive :=
    comp_additive_of_additive (modulePullback ι) toSh
  let eAlg : Cohomology (⨁ F) q ≃+ (∀ j, Cohomology (F j) q) :=
    biproductEquiv_of_additive F (fun M ↦ AddCommGrpCat.of (Cohomology M q))
      (fun f ↦ cohomologyMap f q)
      (fun _ x ↦ cohomologyMap_id_apply q x) (fun f g x ↦ cohomologyMap_comp_apply f g q x)
      (fun _ _ x ↦ by
        change (AddCommGrpCat.ofHom (cohomologyMap (0 : _ ⟶ _) q)) x = 0
        rw [← cohomologyFunctor_map, CategoryTheory.Functor.map_zero]; rfl)
      (fun f g x ↦ by
        change (AddCommGrpCat.ofHom (cohomologyMap (f + g) q)) x = _
        rw [← cohomologyFunctor_map, CategoryTheory.Functor.map_add,
          cohomologyFunctor_map, cohomologyFunctor_map]; rfl)
  let eAn := sheafHBiproductEquiv (modulePullback ι ⋙ toSh) F q
  have hsq : (⇑eAn ∘ ⇑(gagaComparison ι (⨁ F) q)) =
      (Pi.map fun j ↦ ⇑(gagaComparison ι (F j) q)) ∘ ⇑eAlg := by
    ext x j
    exact (gagaComparison_naturality ι (biproduct.π F j) q x).symm
  have hpi : Function.Bijective (Pi.map fun j ↦ ⇑(gagaComparison ι (F j) q)) :=
    ⟨Function.Injective.piMap fun j ↦ (hF j).1, Function.Surjective.piMap fun j ↦ (hF j).2⟩
  exact (eAn.bijective.of_comp_iff' _).mp (hsq ▸ hpi.comp eAlg.bijective)

end PushforwardComparison

section UnitBaseCase

private noncomputable def modulePullbackUnitIso {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) :
    (modulePullback ι).obj (𝟙_ X.Modules) ≅
      SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf :=
  ((modulePullbackPushforwardAdjunction ι).leftAdjointUniq
    (SheafOfModules.pullbackPushforwardAdjunction.{u} (F := Opens.map ι.base)
      ι.toRingCatSheafHom)).app (𝟙_ X.Modules) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom)

private lemma modulePullbackUnitIso_app_top_eq_c_app {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (ι : Z ⟶ X.toLocallyRingedSpace) (s : Γ(𝟙_ X.Modules, ⊤)) :
    ((modulePullbackUnitIso ι).hom.val.app (op ⊤))
        (ι.pullbackSections (𝟙_ X.Modules) ⊤ s) =
      ι.c.app (op ⊤) s := by
  let adj₁ := modulePullbackPushforwardAdjunction ι
  let adj₂ := SheafOfModules.pullbackPushforwardAdjunction.{u}
    (F := Opens.map ι.base) ι.toRingCatSheafHom
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ (𝟙_ X.Modules)
  have h2 : adj₂.unit.app (𝟙_ X.Modules) ≫
        (modulePushforward ι).map (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom) =
      SheafOfModules.unitToPushforwardObjUnit (F := Opens.map ι.base) ι.toRingCatSheafHom := by
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      ι.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have h3 : adj₁.unit.app (𝟙_ X.Modules) ≫
        (modulePushforward ι).map (modulePullbackUnitIso ι).hom =
      SheafOfModules.unitToPushforwardObjUnit (F := Opens.map ι.base) ι.toRingCatSheafHom := by
    change adj₁.unit.app (𝟙_ X.Modules) ≫
        (modulePushforward ι).map (((adj₁.leftAdjointUniq adj₂).hom.app (𝟙_ X.Modules)) ≫
          SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom) = _
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) h1).trans h2
  have h4 := congrArg (fun φ : (𝟙_ X.Modules) ⟶
      (modulePushforward ι).obj (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf) ↦
      (φ.val.app (op ⊤)) s) h3
  have hcomp : ∀ {G H : SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf}
      (u : (𝟙_ X.Modules) ⟶ (modulePushforward ι).obj G) (ψ : G ⟶ H),
      (ψ.val.app (op ⊤)) ((u.app ⊤) s) = ((u ≫ (modulePushforward ι).map ψ).val.app (op ⊤)) s :=
    fun _ _ ↦ rfl
  rw [LocallyRingedSpace.Hom.pullbackSections_apply]
  refine (hcomp _ _).trans (h4.trans ?_)
  change ι.toRingCatSheafHom.hom.app (op ⊤) s = ι.c.app (op ⊤) s
  rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]; rfl

private lemma projectiveSpaceComparison_c_app_baseRing (n : ℕ) (c : ℂ) :
    (projectiveSpaceComparison n).c.app (op ⊤)
        (Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n) c) =
      holomorphicConstSectionHom (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) c := by
  refine Subtype.ext (funext fun ⟨p, _⟩ ↦ ?_)
  have h := holomorphicToScheme_c_app_apply (E := Fin n → ℂ)
    (cpnToAnalytification n) (continuous_cpnToAnalytification n)
    (contMDiff_evalSection_of_affine_cover (E := Fin n → ℂ) _ _
      (cpnToAnalytification_affine_cover n))
    ⊤ (Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n) c) ⟨p, trivial⟩
  refine h.trans ?_
  rw [Scheme.Analytification.evalSection_top, Scheme.Modules.baseRingToGlobalSections_apply]
  refine Eq.trans ?_ (holomorphicConstSectionHom_apply (E := Fin n → ℂ)
    (M := TauCeti.ComplexProjectiveSpace n) c ⟨p, trivial⟩).symm
  change (Scheme.ΓSpecIso (.of ℂ)).hom
      ((cpnToAnalytification n p).hom.appTop
        ((projectiveSpace ℂ n ↘ Spec (.of ℂ)).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) = c
  have happ : (cpnToAnalytification n p).hom.appTop
      ((projectiveSpace ℂ n ↘ Spec (.of ℂ)).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
      (Scheme.ΓSpecIso (.of ℂ)).inv c := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    change (((cpnToAnalytification n p).1 ≫ projectiveSpace ℂ n ↘ Spec (.of ℂ)).appTop) _ = _
    rw [(cpnToAnalytification n p).2, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  rw [happ]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id c

private lemma subsingleton_cohomology_of_iso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (q : ℕ) (hG : Subsingleton (Cohomology G q)) :
    Subsingleton (Cohomology F q) := by
  refine ⟨fun x y ↦ ?_⟩
  have h := Subsingleton.elim (cohomologyMap e.hom q x) (cohomologyMap e.hom q y)
  have h' := congrArg (cohomologyMap e.inv q) h
  rw [← cohomologyMap_comp_apply, ← cohomologyMap_comp_apply, e.hom_inv_id,
    cohomologyMap_id_apply, cohomologyMap_id_apply] at h'
  exact h'

private lemma subsingleton_sheafH_of_iso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (CategoryTheory.Sheaf J AddCommGrpCat.{u})]
    {F G : CategoryTheory.Sheaf J AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ)
    (hG : Subsingleton (CategoryTheory.Sheaf.H.{u} G q)) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} F q) := by
  refine ⟨fun a b ↦ ?_⟩
  have h := Subsingleton.elim (CategoryTheory.Sheaf.H.map e.hom q a)
    (CategoryTheory.Sheaf.H.map e.hom q b)
  have h' := congrArg (CategoryTheory.Sheaf.H.map e.inv q) h
  rw [← CategoryTheory.Sheaf.H.map_comp_apply, ← CategoryTheory.Sheaf.H.map_comp_apply,
    e.hom_inv_id, CategoryTheory.Sheaf.H.map_id_apply, CategoryTheory.Sheaf.H.map_id_apply] at h'
  exact h'

private lemma subsingleton_cohomology_unit_of_schemeIso {X Y : Scheme.{0}} (e : X ≅ Y) (q : ℕ)
    (hX : Subsingleton (Cohomology (𝟙_ X.Modules) q)) :
    Subsingleton (Cohomology (𝟙_ Y.Modules) q) := by
  let F := Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace
  have _ : IsIso (F.map e.hom) := CategoryTheory.Functor.map_isIso F e.hom
  have _ : IsIso e.hom.c := PresheafedSpace.c_isIso_of_iso (f := F.map e.hom)
  let eAb : (toSheaf Y).obj (𝟙_ Y.Modules) ≅
      (shPf e.hom.base).obj ((toSheaf X).obj (𝟙_ X.Modules)) :=
    { hom := { hom := { app := fun U ↦ AddCommGrpCat.ofHom (e.hom.c.app U).hom.toAddMonoidHom
                        naturality := fun {U V} f ↦ by
                          ext x; exact ConcreteCategory.congr_hom (e.hom.c.naturality f) x } }
      inv := { hom := { app := fun U ↦ AddCommGrpCat.ofHom ((inv e.hom.c).app U).hom.toAddMonoidHom
                        naturality := fun {U V} f ↦ by
                          ext x; exact ConcreteCategory.congr_hom ((inv e.hom.c).naturality f) x } }
      hom_inv_id := CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ by
        ext x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id e.hom.c) U) x))
      inv_hom_id := CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ by
        ext x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e.hom.c) U) x)) }
  have hcl : IsClosedEmbedding e.hom.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isClosedEmbedding
  have _ : PreservesFiniteColimits (shPf e.hom.base) :=
    TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding _ hcl
  have _ : (shPf e.hom.base).PreservesEpimorphisms := inferInstance
  have _ : Subsingleton (((toSheaf X).obj (𝟙_ X.Modules)).H q) := hX
  have hEdge : Function.Bijective (CategoryTheory.Sheaf.H.lerayEdge (shAdj e.hom.base)
      (e.hom.base.pullbackConstantSheafIso _).inv ((toSheaf X).obj (𝟙_ X.Modules)) q) :=
    CategoryTheory.Sheaf.H.lerayEdge_bijective (shAdj e.hom.base)
      (e.hom.base.pullbackConstantSheafIso _).inv ((toSheaf X).obj (𝟙_ X.Modules)) q
  have _ : IsIso eAb.hom := eAb.isIso_hom
  have hMap : Function.Bijective (CategoryTheory.Sheaf.H.map eAb.hom q) :=
    sheaf_H_map_bijective_of_iso eAb.hom q
  exact ⟨fun a b ↦ (hEdge.comp hMap).1 (Subsingleton.elim _ _)⟩

/-- **Structure-sheaf GAGA base case on `projectiveSpace ℂ n`**: assuming higher analytic cohomology
of the holomorphic structure sheaf on `TauCeti.ComplexProjectiveSpace n` vanishes, the cohomology
comparison map for `𝒪_{ℙⁿ_ℂ}` is bijective in every degree `q : ℕ`. -/
theorem bijective_gagaComparison_unit_projectiveSpace (n : ℕ)
    (hVan : ∀ r : ℕ, 0 < r →
      Subsingleton (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace (Fin n → ℂ)
            (TauCeti.ComplexProjectiveSpace n)).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace (Fin n → ℂ)
              (TauCeti.ComplexProjectiveSpace n)).toSheafedSpace.ringCatSheaf)) r))
    (q : ℕ) :
    Function.Bijective
      (gagaComparison (projectiveSpaceComparison n) (𝟙_ (projectiveSpace ℂ n).Modules) q) := by
  let ι := projectiveSpaceComparison n
  let Z := holomorphicLocallyRingedSpace (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)
  let eUnit : (modulePullback ι).obj (𝟙_ (projectiveSpace ℂ n).Modules) ≅
      SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf :=
    modulePullbackUnitIso ι
  let toShZ := SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf
  cases q with
  | zero =>
    have hUnitH : Function.Bijective (CategoryTheory.Sheaf.H.map (toShZ.map eUnit.hom) 0) :=
      sheaf_H_map_bijective_of_iso (toShZ.map eUnit.hom) 0
    let eH0 := CategoryTheory.Sheaf.H.equiv₀
      (toShZ.obj (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf))
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
    let eAlg := cohomologyZeroEquiv (𝟙_ (projectiveSpace ℂ n).Modules)
    have hcomp : (⇑eH0 ∘ ⇑(CategoryTheory.Sheaf.H.map (toShZ.map eUnit.hom) 0) ∘
          ⇑(gagaComparison ι (𝟙_ (projectiveSpace ℂ n).Modules) 0)) =
        ⇑(ι.c.app (op ⊤)) ∘ ⇑eAlg := by
      ext x
      dsimp only [Function.comp_apply, eH0, eAlg]
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality
        (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace)) (toShZ.map eUnit.hom),
        cohomologyZeroEquiv_gagaComparison]
      exact modulePullbackUnitIso_app_top_eq_c_app ι (cohomologyZeroEquiv _ x)
    have hbaseBij : Function.Bijective
        (Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n)) := by
      have heq : ⇑(Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n)) =
          ⇑(projectiveSpaceGlobalSectionsRingEquiv ℂ n) := funext fun c ↦ by
        rw [Scheme.Modules.baseRingToGlobalSections_apply,
          projectiveSpaceGlobalSectionsRingEquiv_apply]
      exact heq ▸ (projectiveSpaceGlobalSectionsRingEquiv ℂ n).bijective
    have hcBij : Function.Bijective (ι.c.app (op ⊤)) := by
      have hcompC : ⇑(ι.c.app (op ⊤)) ∘
          ⇑(Scheme.Modules.baseRingToGlobalSections ℂ (projectiveSpace ℂ n)) =
          ⇑(holomorphicConstSectionHom (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)) :=
        funext (projectiveSpaceComparison_c_app_baseRing n)
      exact (hbaseBij.of_comp_iff _).mp (hcompC ▸ bijective_holomorphicConstSectionHom)
    exact ((eH0.bijective.comp hUnitH).of_comp_iff' _).mp (hcomp ▸ hcBij.comp eAlg.bijective)
  | succ k =>
    have hAlgSub : Subsingleton (Cohomology (𝟙_ (projectiveSpace ℂ n).Modules) (k + 1)) := by
      let b := Pi.basisFun ℂ (Fin (n + 1))
      let eProj := projSymmetricAlgebraIsoProjectiveSpace b
      have hSymSub : Subsingleton
          (Cohomology (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
            (Fin (n + 1) → ℂ)) 0) (k + 1)) :=
        b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := 0) (by simp; omega)
          (Nat.succ_pos k)
      have hUnitSym : Subsingleton (Cohomology (𝟙_ (Proj
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (n + 1) → ℂ))).Modules)
          (k + 1)) :=
        subsingleton_cohomology_of_iso
          (Proj.unitIsoTwistingSheafZero
            (𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (n + 1) → ℂ)))
          (k + 1) hSymSub
      exact subsingleton_cohomology_unit_of_schemeIso eProj (k + 1) hUnitSym
    have hAnSub : Subsingleton (CategoryTheory.Sheaf.H.{0}
        (toShZ.obj ((modulePullback ι).obj (𝟙_ (projectiveSpace ℂ n).Modules))) (k + 1)) :=
      subsingleton_sheafH_of_iso (toShZ.mapIso eUnit) (k + 1) (hVan (k + 1) (Nat.succ_pos k))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

end UnitBaseCase

end AlgebraicGeometry.Kollar
