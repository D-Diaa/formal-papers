module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.HigherDirectImage
public import Mathlib.Geometry.RingedSpace.OpenImmersion

import PaperLib.Topology.Sheaves.LocallyFree.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Topology.Sheaves.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Topology.Sheaves.Over

/-!
# Coherence and Oka-Coherence Transfer on Locally Ringed Spaces

This module establishes the general invariance and descent properties of coherent `𝒪_Z`-modules
(`PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent`) and Oka-coherent locally
ringed spaces (`PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent`) under standard Lean
axioms:

* Module pullback `f.pullbackModule` along any morphism of locally ringed spaces `f : Y ⟶ Z`
  and its adjunction `f.pullbackModule ⊣ f.pushforwardModule`.
* Open-immersion restriction `M.restrict j` along `j : Y ⟶ Z`, preserving freeness,
  `SheafOfModules.IsFiniteType`, and
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent`, and compatible
  with identity, composition, and `inv f` for isomorphisms.
* Invariance of `IsCoherent` and `IsOkaCoherent` under isomorphisms and open-cover descent
  (`⨆ i, U i = ⊤`).

## Main declarations
* `AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackModule`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.pullbackPushforwardAdjunction`: module pullback and
  adjunction on locally ringed spaces.
* `AlgebraicGeometry.LocallyRingedSpace.Modules.restrictFunctor`, `restrict`,
  `restrictAdjunction`, `restrictFunctorIsoPullback`, `restrictUnitIso`: open-immersion module
  restriction and identification with pullback.
* `AlgebraicGeometry.LocallyRingedSpace.Modules.instIsCoherentRestrict`,
  `IsCoherent.of_lrsIso`, `isCoherent_restrict_iff_of_isIso`, `IsCoherent.pushforward_of_isIso`,
  `IsCoherent.of_iSup_eq_top`, `isCoherent_iff_of_iSup_eq_top`: invariance and open-cover descent
  for coherence.
* `AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent.restrict`, `of_iso`, `iff_of_iso`,
  `of_iSup_eq_top`, `iff_of_iSup_eq_top`: invariance and open-cover descent for Oka coherence.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry

universe u

namespace LocallyRingedSpace

/-- Module pullback functor `f^* : Z.Modules ⥤ Y.Modules` along a morphism of locally ringed
spaces `f : Y ⟶ Z`. -/
@[expose]
def Hom.pullbackModule {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    Z.Modules ⥤ Y.Modules :=
  @SheafOfModules.pullback.{u} _ _ _ _ _ _ _ _ _ _ f.toRingCatSheafHom
    (LocallyRingedSpace.instIsRightAdjointPushforwardModule f)

/-- Definitional unfolding of `LocallyRingedSpace.Hom.pullbackModule`. -/
theorem Hom.pullbackModule_def {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    f.pullbackModule = @SheafOfModules.pullback.{u} _ _ _ _ _ _ _ _ _ _ f.toRingCatSheafHom
      (LocallyRingedSpace.instIsRightAdjointPushforwardModule f) := rfl

/-- Adjunction `f^* ⊣ f_*` between module pullback and pushforward on locally ringed spaces. -/
def Hom.pullbackPushforwardAdjunction {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    f.pullbackModule ⊣ f.pushforwardModule :=
  @SheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ _ _ _ _ _ _ f.toRingCatSheafHom
    (LocallyRingedSpace.instIsRightAdjointPushforwardModule f)

/-- When the target of `ι : Y ⟶ X.toLocallyRingedSpace` is a scheme, `ι.pullbackModule`
coincides with `AlgebraicGeometry.modulePullback ι`. -/
@[simp]
theorem Hom.pullbackModule_eq_modulePullback {Y : LocallyRingedSpace.{u}} {X : Scheme.{u}}
    (ι : Y ⟶ X.toLocallyRingedSpace) :
    ι.pullbackModule = modulePullback ι := by
  rw [Hom.pullbackModule_def, modulePullback_def]

end LocallyRingedSpace

private def sheafUnitPushforwardIso
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (G : D ⥤ C) [G.IsContinuous K J]
    {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
    (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R) [IsIso φ] :
    (SheafOfModules.pushforward.{u} φ).obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S where
  hom :=
    { val :=
        { app U := ModuleCat.homMk
            ((forget₂ RingCat.{u} AddCommGrpCat.{u}).map ((inv φ).hom.app U))
            fun r ↦ by
              ext x
              let s : ((G.sheafPushforwardContinuous RingCat.{u} K J).obj R).obj.obj U :=
                (φ.hom.app U).hom r
              let y : ((G.sheafPushforwardContinuous RingCat.{u} K J).obj R).obj.obj U := x
              change r * ((inv φ).hom.app U).hom y = ((inv φ).hom.app U).hom (s * y)
              rw [map_mul]
              have hcomp : φ.hom ≫ (inv φ).hom = 𝟙 S.obj :=
                congrArg (fun k : S ⟶ S ↦ k.hom) (IsIso.hom_inv_id φ)
              have happ : ((inv φ).hom.app U).hom ((φ.hom.app U).hom r) = r :=
                congrArg (fun k : S.obj.obj U ⟶ S.obj.obj U ↦ k r)
                  (congrArg (fun n : S.obj ⟶ S.obj ↦ n.app U) hcomp)
              change r * ((inv φ).hom.app U).hom y =
                ((inv φ).hom.app U).hom s * ((inv φ).hom.app U).hom y
              have hs : ((inv φ).hom.app U).hom s = r := happ
              rw [hs]
          naturality {U V} g := by
            ext x
            change ((inv φ).hom.app V).hom ((R.obj.map (G.map g.unop).op).hom x) =
              (S.obj.map g).hom (((inv φ).hom.app U).hom x)
            have hnat := RingCat.hom_ext_iff.mp ((inv φ).hom.naturality g)
            exact congrFun (congrArg DFunLike.coe hnat) x } }
  inv := SheafOfModules.unitToPushforwardObjUnit φ
  hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change (φ.hom.app U).hom (((inv φ).hom.app U).hom x) = x
      have hcomp : (inv φ).hom ≫ φ.hom = 𝟙 _ :=
        congrArg (fun k ↦ k.hom) (IsIso.inv_hom_id φ)
      have hx := RingCat.hom_ext_iff.mp (congrArg (fun n ↦ n.app U) hcomp)
      exact congrFun (congrArg DFunLike.coe hx) x
  inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ((inv φ).hom.app U).hom ((φ.hom.app U).hom x) = x
      have hcomp : φ.hom ≫ (inv φ).hom = 𝟙 _ :=
        congrArg (fun k ↦ k.hom) (IsIso.hom_inv_id φ)
      have hx := RingCat.hom_ext_iff.mp (congrArg (fun n ↦ n.app U) hcomp)
      exact congrFun (congrArg DFunLike.coe hx) x

private lemma overPost_isContinuous_of_inf {A B : TopCat.{u}} (F : Opens A ⥤ Opens B)
    [F.IsContinuous (Opens.grothendieckTopology A) (Opens.grothendieckTopology B)]
    (hinf : ∀ U V : Opens A, F.obj U ⊓ F.obj V ≤ F.obj (U ⊓ V)) (X : Opens A) :
    (Over.post (X := X) F).IsContinuous ((Opens.grothendieckTopology A).over X)
      ((Opens.grothendieckTopology B).over (F.obj X)) := by
  have : RepresentablyFlat (Over.post (X := X) F) := by
    refine ⟨fun Y ↦ @IsCofiltered.mk _ _ ?_ ?_⟩
    · refine ⟨fun s₁ s₂ ↦ ?_, fun {a b} f g ↦ ⟨a, 𝟙 a, ?_⟩⟩
      · let W : Over X :=
          Over.mk (homOfLE (inf_le_of_left_le (b := s₂.right.left) s₁.right.hom.le))
        have hY : Y.left ≤ F.obj W.left := le_trans (le_inf s₁.hom.left.le s₂.hom.left.le)
          (hinf s₁.right.left s₂.right.left)
        refine ⟨StructuredArrow.mk (Y := W) (Over.homMk (homOfLE hY)),
          StructuredArrow.homMk (Over.homMk (homOfLE inf_le_left)),
          StructuredArrow.homMk (Over.homMk (homOfLE inf_le_right)), trivial⟩
      · ext; exact Subsingleton.elim _ _
    · exact ⟨StructuredArrow.mk (Y := Over.mk (𝟙 X))
        (Over.homMk (homOfLE (by simpa using Y.hom.le)))⟩
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ((CoverPreserving.of_isContinuous F _ _).overPost X)

private def isOpenImmersionRingCatIso {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] :
    Y.ringCatSheaf ≅
      ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).sheafPushforwardContinuous
        RingCat.{u} (Opens.grothendieckTopology Y.carrier)
        (Opens.grothendieckTopology Z.carrier)).obj Z.ringCatSheaf :=
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  let φ : Y.ringCatSheaf ⟶
      ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).sheafPushforwardContinuous
        RingCat.{u} _ _).obj Z.ringCatSheaf :=
    ⟨{ app U := (forget₂ CommRingCat RingCat.{u}).map
          (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U))
       naturality {U V} i := by
         simp only [Opens.grothendieckTopology]
         change (forget₂ CommRingCat RingCat.{u}).map (Y.presheaf.map i) ≫
             (forget₂ CommRingCat RingCat.{u}).map
               (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop V)) =
           (forget₂ CommRingCat RingCat.{u}).map
               (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U)) ≫
             (forget₂ CommRingCat RingCat.{u}).map
               (Z.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).op.map i))
         rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
         exact congrArg (forget₂ CommRingCat RingCat.{u}).map
           (PresheafedSpace.IsOpenImmersion.inv_naturality j.toHom i) }⟩
  let invAppInv (U : Opens Y.carrier) :
      Z.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj U)) ⟶
        Y.presheaf.obj (op U) :=
    j.toHom.c.app (op ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj U)) ≫
      Y.presheaf.map (eqToHom (Opens.ext (Set.preimage_image_eq (U : Set Y.carrier)
        (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).injective).symm)).op
  have hInvL (U : Opens Y.carrier) :
      PresheafedSpace.IsOpenImmersion.invApp j.toHom U ≫ invAppInv U = 𝟙 _ := by
    dsimp [invAppInv]
    rw [← Category.assoc, PresheafedSpace.IsOpenImmersion.invApp_app, ← Y.presheaf.map_comp,
      ← Y.presheaf.map_id]
    congr 1
  have hInvR (U : Opens Y.carrier) :
      invAppInv U ≫ PresheafedSpace.IsOpenImmersion.invApp j.toHom U = 𝟙 _ := by
    have hc : IsIso (j.toHom.c.app
        (op ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj U))) :=
      PresheafedSpace.IsOpenImmersion.c_iso U
    have hinv : IsIso (PresheafedSpace.IsOpenImmersion.invApp j.toHom U) := by
      unfold PresheafedSpace.IsOpenImmersion.invApp
      infer_instance
    refine (cancel_epi (PresheafedSpace.IsOpenImmersion.invApp j.toHom U)).mp ?_
    rw [← Category.assoc, hInvL U, Category.id_comp, Category.comp_id]
  let ψ : ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).sheafPushforwardContinuous
        RingCat.{u} _ _).obj Z.ringCatSheaf ⟶ Y.ringCatSheaf :=
    ⟨{ app U := (forget₂ CommRingCat RingCat.{u}).map (invAppInv (unop U))
       naturality {U V} i := by
         change (forget₂ CommRingCat RingCat.{u}).map
             (Z.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).op.map i)) ≫
           (forget₂ CommRingCat RingCat.{u}).map (invAppInv (unop V)) =
           (forget₂ CommRingCat RingCat.{u}).map (invAppInv (unop U)) ≫
           (forget₂ CommRingCat RingCat.{u}).map (Y.presheaf.map i)
         rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
         refine congrArg (forget₂ CommRingCat RingCat.{u}).map ?_
         calc Z.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).op.map i) ≫
               invAppInv (unop V)
             = (invAppInv (unop U) ≫ PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U)) ≫
               Z.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).op.map i) ≫
               invAppInv (unop V) := by rw [hInvR (unop U), Category.id_comp]
           _ = invAppInv (unop U) ≫
               (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U) ≫
                 Z.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).op.map i)) ≫
               invAppInv (unop V) := by simp only [Category.assoc]
           _ = invAppInv (unop U) ≫
               (Y.presheaf.map i ≫ PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop V)) ≫
               invAppInv (unop V) := by rw [PresheafedSpace.IsOpenImmersion.inv_naturality]
           _ = invAppInv (unop U) ≫ Y.presheaf.map i ≫
               (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop V) ≫ invAppInv (unop V)) := by
               simp only [Category.assoc]
           _ = invAppInv (unop U) ≫ Y.presheaf.map i := by
               rw [hInvL (unop V), Category.comp_id] }⟩
  { hom := φ
    inv := ψ
    hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
      change (forget₂ CommRingCat RingCat.{u}).map
          (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U)) ≫
        (forget₂ CommRingCat RingCat.{u}).map (invAppInv (unop U)) = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, hInvL (unop U), CategoryTheory.Functor.map_id]
    inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ by
      change (forget₂ CommRingCat RingCat.{u}).map (invAppInv (unop U)) ≫
        (forget₂ CommRingCat RingCat.{u}).map
          (PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U)) = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, hInvR (unop U), CategoryTheory.Functor.map_id] }

namespace LocallyRingedSpace.Modules

/-- Restriction functor `Z.Modules ⥤ Y.Modules` along an open immersion `j : Y ⟶ Z` of locally
ringed spaces, matching `Scheme.Modules.restrictFunctor`. -/
def restrictFunctor {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] : Z.Modules ⥤ Y.Modules :=
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  SheafOfModules.pushforward.{u} (isOpenImmersionRingCatIso j).hom

/-- Restriction of a sheaf of `𝒪_Z`-modules along an open immersion `j : Y ⟶ Z`. -/
abbrev restrict {Y Z : LocallyRingedSpace.{u}} (M : Z.Modules) (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] : Y.Modules :=
  (restrictFunctor j).obj M

/-- Restriction along an open immersion `j : Y ⟶ Z` is left adjoint to `j.pushforwardModule`. -/
def restrictAdjunction {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] :
    restrictFunctor j ⊣ j.pushforwardModule := by
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  refine SheafOfModules.pushforwardPushforwardAdj
    (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).isOpenMap.adjunction
    (isOpenImmersionRingCatIso j).hom j.toRingCatSheafHom ?_ ?_
  · ext U : 2
    dsimp [isOpenImmersionRingCatIso]
    rw [LocallyRingedSpace.Hom.toRingCatSheafHom_hom]
    have hcomm : Z.presheaf.map
        ((PresheafedSpace.IsOpenImmersion.base_open
          (f := j.toHom)).isOpenMap.adjunction.counit.app (unop U)).op =
        j.toHom.c.app U ≫
          PresheafedSpace.IsOpenImmersion.invApp j.toHom ((Opens.map j.base).obj (unop U)) :=
      (PresheafedSpace.IsOpenImmersion.app_invApp j.toHom (unop U)).symm
    have hcomm' := congrArg (forget₂ CommRingCat RingCat.{u}).map hcomm
    rw [CategoryTheory.Functor.map_comp] at hcomm'
    exact hcomm'
  · ext U : 2
    dsimp [isOpenImmersionRingCatIso]
    rw [LocallyRingedSpace.Hom.toRingCatSheafHom_hom]
    have hcomp : PresheafedSpace.IsOpenImmersion.invApp j.toHom (unop U) ≫
        j.toHom.c.app
          (op ((PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj (unop U))) ≫
        Y.presheaf.map
          ((PresheafedSpace.IsOpenImmersion.base_open
            (f := j.toHom)).isOpenMap.adjunction.unit.app (unop U)).op = 𝟙 _ := by
      rw [← Category.assoc, PresheafedSpace.IsOpenImmersion.invApp_app,
        ← Y.presheaf.map_comp, ← Y.presheaf.map_id]
      congr 1
    have hcomp' := congrArg (forget₂ CommRingCat RingCat.{u}).map hcomp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id] at hcomp'
    exact hcomp'

/-- Restriction along an open immersion `j : Y ⟶ Z` is canonically isomorphic to
`j.pullbackModule`. -/
def restrictFunctorIsoPullback {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] :
    restrictFunctor j ≅ j.pullbackModule :=
  (restrictAdjunction j).leftAdjointUniq (Hom.pullbackPushforwardAdjunction j)

/-- Restriction along an open immersion preserves the unit structure sheaf. -/
def restrictUnitIso {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] :
    restrict (.unit Z.ringCatSheaf) j ≅ .unit Y.ringCatSheaf :=
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  sheafUnitPushforwardIso (PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom)
    (isOpenImmersionRingCatIso j).hom

/-- Restriction along an open immersion `j : Y ⟶ Z` preserves finite type. -/
instance instIsFiniteTypeRestrict {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [hj : LocallyRingedSpace.IsOpenImmersion j] (M : Z.Modules) [hM : M.IsFiniteType] :
    (M.restrict j).IsFiniteType := by
  let F := PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  have : F.IsLeftAdjoint :=
    (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).isOpenMap.adjunction.isLeftAdjoint
  have : F.IsCocontinuous (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology Z.carrier) :=
    ((PresheafedSpace.IsOpenImmersion.base_open
      (f := j.toHom)).isOpenMap.adjunction.isCocontinuous_iff_coverPreserving _ _).mpr
      (CoverPreserving.of_isContinuous _ _ _)
  have hinf : ∀ U V : Opens Y.carrier, F.obj U ⊓ F.obj V ≤ F.obj (U ⊓ V) :=
    fun U V x ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ ↦ by
      have heq : y₁ = y₂ := hj.base_open.injective (h₁.trans h₂.symm)
      subst heq
      exact ⟨y₁, ⟨hy₁, hy₂⟩, h₁⟩
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (G := F)
    (φ := (isOpenImmersionRingCatIso j).hom) (restrictUnitIso j)
    (hG := fun V ↦ overPost_isContinuous_of_inf F hinf V) (hM := hM)

/-- Open-immersion restriction along a composition `f ≫ g` is naturally isomorphic to iterated
restriction `restrictFunctor g ⋙ restrictFunctor f`. -/
def restrictFunctorComp {X Y Z : LocallyRingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hf : LocallyRingedSpace.IsOpenImmersion f] [hg : LocallyRingedSpace.IsOpenImmersion g] :
    restrictFunctor (f ≫ g) ≅ restrictFunctor g ⋙ restrictFunctor f := by
  have hfg : LocallyRingedSpace.IsOpenImmersion (f ≫ g) := inferInstance
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := f.toHom)).functor_isContinuous
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := g.toHom)).functor_isContinuous
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := (f ≫ g).toHom)).functor_isContinuous
  let α : PresheafedSpace.IsOpenImmersion.opensFunctor (f ≫ g).toHom ≅
      PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom ⋙
        PresheafedSpace.IsOpenImmersion.opensFunctor g.toHom :=
    NatIso.ofComponents fun U ↦ eqToIso <| Opens.ext <| Set.image_comp g.base f.base U
  refine (SheafOfModules.pushforwardCongr₂ _ α ?_).symm ≪≫ (SheafOfModules.pushforwardComp _ _).symm
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ?_
  change (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp f.toHom (unop U)) ≫
    (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp g.toHom
        ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj (unop U))) ≫
    (forget₂ CommRingCat RingCat.{u}).map (Z.presheaf.map (α.hom.app (unop U)).op) =
    (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp (f ≫ g).toHom (unop U))
  let W : Opens X.carrier := unop U
  have hMono : Mono ((f ≫ g).toHom.c.app
      (op ((PresheafedSpace.IsOpenImmersion.opensFunctor (f ≫ g).toHom).obj W))) := inferInstance
  let V₁ : Opens Z.carrier := (PresheafedSpace.IsOpenImmersion.opensFunctor (f ≫ g).toHom).obj W
  let V₂ : Opens Z.carrier :=
    (PresheafedSpace.IsOpenImmersion.opensFunctor g.toHom).obj
      ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W)
  let hcomp_c : (f ≫ g).toHom.c.app (op V₁) =
      g.toHom.c.app (op V₁) ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁)) := rfl
  let hg_nat : Z.presheaf.map (α.hom.app W).op ≫ g.toHom.c.app (op V₁) =
      g.toHom.c.app (op V₂) ≫ Y.presheaf.map ((Opens.map g.base).map (α.hom.app W)).op :=
    g.toHom.c.naturality (α.hom.app W).op
  let hWim : (Opens.map g.base).obj V₁ =
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W := Opens.ext <| by
    ext y
    exact ⟨fun ⟨x', hx', h⟩ ↦ hg.base_open.injective h ▸ ⟨x', hx', rfl⟩,
      fun ⟨x', hx', h⟩ ↦ ⟨x', hx', h ▸ rfl⟩⟩
  let eY : (Opens.map g.base).obj V₁ ⟶
      (PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W :=
    eqToHom hWim
  let hYnat : Y.presheaf.map eY.op ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁)) =
      f.toHom.c.app (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W)) ≫
        X.presheaf.map ((Opens.map f.base).map eY).op :=
    f.toHom.c.naturality eY.op
  have heq : PresheafedSpace.IsOpenImmersion.invApp f.toHom W ≫
      PresheafedSpace.IsOpenImmersion.invApp g.toHom
        ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W) ≫
      Z.presheaf.map (α.hom.app W).op =
      PresheafedSpace.IsOpenImmersion.invApp (f ≫ g).toHom W := by
    rw [← cancel_mono ((f ≫ g).toHom.c.app (op V₁))]
    have h1 : (PresheafedSpace.IsOpenImmersion.invApp g.toHom
          ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W) ≫
        Z.presheaf.map (α.hom.app W).op) ≫ g.toHom.c.app (op V₁) =
        Y.presheaf.map eY.op := by
      rw [Category.assoc, hg_nat, ← Category.assoc, PresheafedSpace.IsOpenImmersion.invApp_app,
        ← Y.presheaf.map_comp]
      congr 1
    have h2 : PresheafedSpace.IsOpenImmersion.invApp f.toHom W ≫
        Y.presheaf.map eY.op ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁)) =
        X.presheaf.map (eqToHom (Opens.ext (by
          ext x
          exact ⟨fun ⟨x', hx', h'⟩ ↦ (hfg.base_open.injective h') ▸ hx',
            fun hx ↦ ⟨x, hx, rfl⟩⟩))).op := by
      rw [hYnat, ← Category.assoc, PresheafedSpace.IsOpenImmersion.invApp_app,
        ← X.presheaf.map_comp]
      congr 1
    have hsub : (PresheafedSpace.IsOpenImmersion.invApp g.toHom
          ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W) ≫
        Z.presheaf.map (α.hom.app W).op) ≫
        g.toHom.c.app (op V₁) ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁)) =
        Y.presheaf.map eY.op ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁)) := by
      rw [← Category.assoc, h1]
    have hmain : (PresheafedSpace.IsOpenImmersion.invApp f.toHom W ≫
          PresheafedSpace.IsOpenImmersion.invApp g.toHom
            ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj W) ≫
          Z.presheaf.map (α.hom.app W).op) ≫
        (g.toHom.c.app (op V₁) ≫ f.toHom.c.app (op ((Opens.map g.base).obj V₁))) =
        X.presheaf.map (eqToHom (Opens.ext (by
          ext x
          exact ⟨fun ⟨x', hx', h'⟩ ↦ (hfg.base_open.injective h') ▸ hx',
            fun hx ↦ ⟨x, hx, rfl⟩⟩))).op := by
      rw [Category.assoc, hsub]
      exact h2
    have h3 := PresheafedSpace.IsOpenImmersion.invApp_app (f ≫ g).toHom W
    exact (show _ = X.presheaf.map _ by rw [hcomp_c]; exact hmain).trans
      (by rw [h3]; congr 1; exact Subsingleton.elim _ _)
  have heq' := congrArg (forget₂ CommRingCat RingCat.{u}).map heq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at heq'
  exact heq'

/-- Restriction along an open immersion of locally ringed spaces is a right adjoint, hence preserves
limits and is additive. -/
instance restrictFunctorIsRightAdjoint {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] : (restrictFunctor j).IsRightAdjoint := by
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).functor_isContinuous
  have := PresheafOfModules.instIsRightAdjointPushforward
    (F := PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom)
    (isOpenImmersionRingCatIso j).hom.hom
  exact inferInstanceAs
    (SheafOfModules.pushforward (isOpenImmersionRingCatIso j).hom).IsRightAdjoint

/-- Restriction along an open immersion is additive. -/
instance restrictFunctorAdditive {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] : (restrictFunctor j).Additive :=
  (restrictFunctor j).additive_of_preserves_binary_products

/-- Restriction along an open immersion sends free `𝒪_Z`-modules to free `𝒪_Y`-modules. -/
def restrictFreeIso {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] (ι : Type u) :
    restrict (.free (R := Z.ringCatSheaf) ι) j ≅ .free (R := Y.ringCatSheaf) ι :=
  let G : SheafOfModules Z.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf := restrictFunctor j
  have : PreservesColimitsOfShape (Discrete ι) G :=
    (restrictAdjunction j).leftAdjoint_preservesColimits.preservesColimitsOfShape
  (SheafOfModules.mapFreeIso G ι (restrictUnitIso j).symm).symm

/-- Restriction along the identity morphism `𝟙 Z` is naturally isomorphic to `𝟭 Z.Modules`. -/
def restrictFunctorId (Z : LocallyRingedSpace.{u}) :
    restrictFunctor (𝟙 Z) ≅ 𝟭 Z.Modules := by
  have := (PresheafedSpace.IsOpenImmersion.base_open
    (f := (𝟙 Z : Z ⟶ Z).toHom)).functor_isContinuous
  let α : 𝟭 (Opens Z.carrier) ≅
      PresheafedSpace.IsOpenImmersion.opensFunctor (𝟙 Z : Z ⟶ Z).toHom :=
    NatIso.ofComponents (fun U ↦ eqToIso (Opens.ext <| by ext x; simp))
      fun _ ↦ Subsingleton.elim _ _
  refine SheafOfModules.pushforwardCongr₂ (φ := (isOpenImmersionRingCatIso (𝟙 Z)).hom) α ?_ ≪≫
    SheafOfModules.pushforwardId _
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ?_
  change (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp (𝟙 Z : Z ⟶ Z).toHom (unop U)) ≫
    (forget₂ CommRingCat RingCat.{u}).map (Z.presheaf.map (α.hom.app (unop U)).op) = 𝟙 _
  have heq : PresheafedSpace.IsOpenImmersion.invApp (𝟙 Z : Z ⟶ Z).toHom (unop U) ≫
      Z.presheaf.map (α.hom.app (unop U)).op = 𝟙 _ := by
    let W := (PresheafedSpace.IsOpenImmersion.opensFunctor (𝟙 Z : Z ⟶ Z).toHom).obj (unop U)
    have hcomp := PresheafedSpace.IsOpenImmersion.invApp_app (𝟙 Z : Z ⟶ Z).toHom (unop U)
    have hW : ((Opens.map (𝟙 Z : Z ⟶ Z).base).obj W) = W := Opens.ext <| by ext x; simp
    have hca := PresheafedSpace.congr_app (LocallyRingedSpace.id_toHom Z) (op W)
    rw [PresheafedSpace.id_c_app] at hca
    erw [← Z.presheaf.map_comp] at hca
    have hc : (𝟙 Z : Z ⟶ Z).toHom.c.app (op W) =
        Z.presheaf.map (eqToHom (congrArg op hW.symm)) := by
      rw [hca]; congr 1
    rw [hc] at hcomp
    have hinv := congrArg (· ≫ Z.presheaf.map (eqToHom (congrArg op hW))) hcomp
    rw [Category.assoc, ← Z.presheaf.map_comp, ← Z.presheaf.map_comp] at hinv
    have hid : (eqToHom (congrArg op hW.symm) ≫ eqToHom (congrArg op hW)) = 𝟙 (op W) :=
      Subsingleton.elim _ _
    rw [hid, Z.presheaf.map_id, Category.comp_id] at hinv
    rw [hinv, ← Z.presheaf.map_comp, ← Z.presheaf.map_id (op (unop U))]
    congr 1
  have heq' := congrArg (forget₂ CommRingCat RingCat.{u}).map heq
  rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at heq'

/-- Open-immersion restrictions along equal morphisms are naturally isomorphic. -/
def restrictFunctorCongr {Y Z : LocallyRingedSpace.{u}} {f g : Y ⟶ Z}
    [hf : LocallyRingedSpace.IsOpenImmersion f] [hg : LocallyRingedSpace.IsOpenImmersion g]
    (h : f = g) : restrictFunctor f ≅ restrictFunctor g := by
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := f.toHom)).functor_isContinuous
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := g.toHom)).functor_isContinuous
  let α : PresheafedSpace.IsOpenImmersion.opensFunctor g.toHom ≅
      PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom :=
    NatIso.ofComponents (fun U ↦ eqToIso (Opens.ext (by subst h; rfl)))
      fun _ ↦ Subsingleton.elim _ _
  refine SheafOfModules.pushforwardCongr₂ (φ := (isOpenImmersionRingCatIso f).hom)
    (ψ := (isOpenImmersionRingCatIso g).hom) α ?_
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ?_
  change (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp f.toHom (unop U)) ≫
    (forget₂ CommRingCat RingCat.{u}).map (Z.presheaf.map (α.hom.app (unop U)).op) =
    (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp g.toHom (unop U))
  have heq : PresheafedSpace.IsOpenImmersion.invApp f.toHom (unop U) ≫
      Z.presheaf.map (α.hom.app (unop U)).op =
      PresheafedSpace.IsOpenImmersion.invApp g.toHom (unop U) := by
    subst h
    have hα : α.hom.app (unop U) = 𝟙 _ := Subsingleton.elim _ _
    rw [hα, op_id, Z.presheaf.map_id, Category.comp_id]
  have heq' := congrArg (forget₂ CommRingCat RingCat.{u}).map heq
  rwa [CategoryTheory.Functor.map_comp] at heq'

/-- Restricting along `e.inv` and then along `e.hom` is naturally isomorphic to the identity. -/
def restrictFunctorInvCompHomIso {Y Z : LocallyRingedSpace.{u}} (e : Y ≅ Z) :
    restrictFunctor e.inv ⋙ restrictFunctor e.hom ≅ 𝟭 Y.Modules :=
  (restrictFunctorComp e.hom e.inv).symm ≪≫
    restrictFunctorCongr e.hom_inv_id ≪≫ restrictFunctorId Y

/-- Pushforward along an isomorphism `f : Y ⟶ X` is naturally isomorphic to restriction along
`inv f`. -/
def pushforwardIsoRestrictFunctorInv {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) [IsIso f] :
    f.pushforwardModule ≅ restrictFunctor (inv f) := by
  have := (PresheafedSpace.IsOpenImmersion.base_open (f := (inv f).toHom)).functor_isContinuous
  let α : Opens.map f.base ≅ PresheafedSpace.IsOpenImmersion.opensFunctor (inv f).toHom :=
    NatIso.ofComponents (fun U ↦ eqToIso (Opens.ext <| by
      ext y
      constructor
      · intro hy
        refine ⟨f.base y, hy, ?_⟩
        exact congrArg (fun k : Y ⟶ Y ↦ k.base y) (IsIso.hom_inv_id f)
      · rintro ⟨x, hx, rfl⟩
        have hx' : (inv f ≫ f).base x = x :=
          congrArg (fun k : X ⟶ X ↦ k.base x) (IsIso.inv_hom_id f)
        change (inv f ≫ f).base x ∈ U
        rw [hx']
        exact hx)) fun _ ↦ Subsingleton.elim _ _
  rw [Hom.pushforwardModule_def, restrictFunctor]
  refine (SheafOfModules.pushforwardCongr₂
    (φ := (isOpenImmersionRingCatIso (inv f)).hom) (ψ := f.toRingCatSheafHom) α ?_).symm
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ?_
  dsimp [isOpenImmersionRingCatIso]
  rw [LocallyRingedSpace.Hom.toRingCatSheafHom_hom]
  change (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp (inv f).toHom (unop U)) ≫
    (forget₂ CommRingCat RingCat.{u}).map (Y.presheaf.map (α.hom.app (unop U)).op) =
    (forget₂ CommRingCat RingCat.{u}).map (f.c.app U)
  have heq : PresheafedSpace.IsOpenImmersion.invApp (inv f).toHom (unop U) ≫
      Y.presheaf.map (α.hom.app (unop U)).op = f.c.app U := by
    have hcomp : PresheafedSpace.IsOpenImmersion.invApp (inv f).toHom (unop U) ≫
        (inv f).toHom.c.app
          (op ((PresheafedSpace.IsOpenImmersion.opensFunctor (inv f).toHom).obj (unop U))) = _ :=
      PresheafedSpace.IsOpenImmersion.invApp_app (inv f).toHom (unop U)
    have hm2 : Mono ((inv f).toHom.c.app (op ((Opens.map f.base).obj (unop U)))) := by
      have heq_obj : ((Opens.map f.base).obj (unop U)) =
          (PresheafedSpace.IsOpenImmersion.opensFunctor (inv f).toHom).obj (unop U) :=
        Opens.ext (by
          ext y
          constructor
          · intro hy
            refine ⟨f.base y, hy, ?_⟩
            exact congrArg (fun k : Y ⟶ Y ↦ k.base y) (IsIso.hom_inv_id f)
          · rintro ⟨x, hx, rfl⟩
            have hx' : (inv f ≫ f).base x = x :=
              congrArg (fun k : X ⟶ X ↦ k.base x) (IsIso.inv_hom_id f)
            change (inv f ≫ f).base x ∈ unop U
            rw [hx']
            exact hx)
      have := PresheafedSpace.IsOpenImmersion.c_iso (f := (inv f).toHom) (unop U)
      rw [heq_obj]
      infer_instance
    rw [← cancel_mono ((inv f).toHom.c.app (op ((Opens.map f.base).obj (unop U))))]
    have hfid : f.c.app U ≫ (inv f).toHom.c.app (op ((Opens.map f.base).obj (unop U))) =
        X.presheaf.map (eqToHom (Opens.ext <| by
          ext x
          have hx' : (inv f ≫ f).base x = x := by
            rw [IsIso.inv_hom_id]
            rfl
          change (inv f ≫ f).base x ∈ unop U ↔ x ∈ unop U
          rw [hx']) :
            (Opens.map (inv f).base).obj ((Opens.map f.base).obj (unop U)) ⟶ unop U).op := by
      have hcongr := PresheafedSpace.congr_app
        (congrArg LocallyRingedSpace.Hom.toHom (IsIso.inv_hom_id f)) U
      change (inv f ≫ f).c.app U = 𝟙 (X.presheaf.obj U) ≫ X.presheaf.map _ at hcongr
      rw [Category.id_comp] at hcongr
      rw [← LocallyRingedSpace.comp_c_app, hcongr]
      congr 1
      exact Subsingleton.elim _ _
    rw [hfid, Category.assoc]
    have hnat := (inv f).toHom.c.naturality (α.hom.app (unop U)).op
    change PresheafedSpace.IsOpenImmersion.invApp (inv f).toHom (unop U) ≫
        Y.presheaf.map (α.hom.app (unop U)).op ≫
        (inv f).toHom.c.app (op ((Opens.map f.base).obj (unop U))) = _
    rw [hnat, ← Category.assoc, hcomp]
    change X.presheaf.map _ ≫ X.presheaf.map _ = _
    rw [← X.presheaf.map_comp]
    congr 1
  have heq' := congrArg (forget₂ CommRingCat RingCat.{u}).map heq
  rwa [CategoryTheory.Functor.map_comp] at heq'

/-- Equivalence between `𝒪_Z|_U`-modules on the slice site `Over U` and `𝒪_{Z|_U}`-modules on
the restricted locally ringed space `Z.restrict U.isOpenEmbedding`. -/
def overEquiv (Z : LocallyRingedSpace.{u}) (U : Opens Z.carrier) :
    SheafOfModules.{u} (Z.ringCatSheaf.over U) ≌ (Z.restrict U.isOpenEmbedding).Modules :=
  U.sheafOfModulesEquivOver Z.ringCatSheaf

/-- `overEquiv Z U` sends free modules to free modules. -/
def overEquivFunctorObjFreeIso (Z : LocallyRingedSpace.{u}) (U : Opens Z.carrier)
    (I : Type u) :
    (overEquiv Z U).functor.obj (SheafOfModules.free (R := Z.ringCatSheaf.over U) I) ≅
      SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I :=
  have : PreservesColimitsOfShape (Discrete I) (overEquiv Z U).functor :=
    (overEquiv Z U).toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  (SheafOfModules.mapFreeIso (overEquiv Z U).functor I
    (U.sheafOfModulesEquivOverUnit Z.ringCatSheaf).symm).symm

/-- `(overEquiv Z U).inverse` sends free modules to free modules. -/
def overEquivInverseObjFreeIso (Z : LocallyRingedSpace.{u}) (U : Opens Z.carrier)
    (I : Type u) :
    (overEquiv Z U).inverse.obj
        (SheafOfModules.free (R := (Z.restrict U.isOpenEmbedding).ringCatSheaf) I) ≅
      SheafOfModules.free (R := Z.ringCatSheaf.over U) I :=
  have : PreservesColimitsOfShape (Discrete I) (overEquiv Z U).inverse :=
    (overEquiv Z U).symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  (SheafOfModules.mapFreeIso (overEquiv Z U).inverse I
    (U.sheafOfModulesEquivOverInverseUnit Z.ringCatSheaf).symm).symm

/-- Up to `overEquiv`, `SheafOfModules.overFunctor` is naturally isomorphic to
`restrictFunctor (Z.ofRestrict U.isOpenEmbedding)`. -/
def overFunctorEquiv (Z : LocallyRingedSpace.{u}) (U : Opens Z.carrier) :
    SheafOfModules.overFunctor.{u} Z.ringCatSheaf U ⋙ (overEquiv Z U).functor ≅
      restrictFunctor (Z.ofRestrict U.isOpenEmbedding) := by
  have : U.overEquivalence.inverse.IsContinuous (Opens.grothendieckTopology U)
      ((Opens.grothendieckTopology Z.carrier).over U) := inferInstance
  have := Functor.isContinuous_comp (Opens.overEquivalence U).symm.functor (Over.forget U)
    (Opens.grothendieckTopology U) ((Opens.grothendieckTopology Z.carrier).over U)
    (Opens.grothendieckTopology Z.carrier)
  have := (PresheafedSpace.IsOpenImmersion.base_open
    (f := (Z.ofRestrict U.isOpenEmbedding).toHom)).functor_isContinuous
  refine SheafOfModules.pushforwardComp _ _ ≪≫ SheafOfModules.pushforwardCongr ?_
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun V ↦ ?_
  have hInv : PresheafedSpace.IsOpenImmersion.invApp (Z.ofRestrict U.isOpenEmbedding).toHom
      (unop V) = 𝟙 _ :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict_invApp Z U.isOpenEmbedding (unop V)
  change 𝟙 _ ≫ ((U.overEquivalence.inverse.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology U) ((Opens.grothendieckTopology Z.carrier).over U)).map
      (𝟙 (Z.ringCatSheaf.over U))).hom.app V =
    (forget₂ CommRingCat RingCat.{u}).map
      (PresheafedSpace.IsOpenImmersion.invApp (Z.ofRestrict U.isOpenEmbedding).toHom (unop V))
  rw [CategoryTheory.Functor.map_id]
  simp only [hInv]
  erw [Category.id_comp]
  rfl

private lemma overPost_overEquivalence_functor_isContinuous
    {X : TopCat.{u}} (U : Opens X) (V : Over U) :
    (Over.post (X := V) U.overEquivalence.functor).IsContinuous
      (((Opens.grothendieckTopology X).over U).over V)
      ((Opens.grothendieckTopology {x : X // x ∈ U}).over
        (U.overEquivalence.functor.obj V)) := by
  let F := U.overEquivalence.functor
  have : F.IsContinuous ((Opens.grothendieckTopology X).over U)
      (Opens.grothendieckTopology {x : X // x ∈ U}) := inferInstance
  have : RepresentablyFlat (Over.post (X := V) F) := by
    refine ⟨fun Y ↦ @IsCofiltered.mk _ _ ?_ ?_⟩
    · refine ⟨fun s₁ s₂ ↦ ?_, fun {a b} f g ↦ ⟨a, 𝟙 a, ?_⟩⟩
      · have hle : s₁.right.left.left ⊓ s₂.right.left.left ≤ V.left :=
          le_trans inf_le_left s₁.right.hom.left.le
        let Wleft : Over U :=
          Over.mk (homOfLE (le_trans hle V.hom.le))
        let W : Over V := Over.mk (Over.homMk (U := Wleft) (V := V) (homOfLE hle))
        have hY : Y.left ≤ F.obj W.left := fun x hx ↦
          ⟨s₁.hom.left.le hx, s₂.hom.left.le hx⟩
        refine ⟨StructuredArrow.mk (Y := W) (Over.homMk (homOfLE hY)),
          StructuredArrow.homMk (Over.homMk (Over.homMk (homOfLE inf_le_left))),
          StructuredArrow.homMk (Over.homMk (Over.homMk (homOfLE inf_le_right))), trivial⟩
      · ext; exact Subsingleton.elim _ _
    · exact ⟨StructuredArrow.mk (Y := Over.mk (𝟙 V))
        (Over.homMk (homOfLE (by simpa using Y.hom.le)))⟩
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    ((CoverPreserving.of_isContinuous F _ _).overPost V)

/-- The forward equivalence `(overEquiv Z U).functor` preserves finite-type modules. -/
theorem isFiniteType_overEquiv_functor (Z : LocallyRingedSpace.{u})
    (U : Opens Z.carrier) (M : SheafOfModules.{u} (Z.ringCatSheaf.over U))
    [hM : M.IsFiniteType] :
    ((overEquiv Z U).functor.obj M).IsFiniteType := by
  let G := U.overEquivalence.inverse
  have hcont (V : Opens {x : Z.carrier // x ∈ U}) : (Over.post (X := V) G).IsContinuous
      ((Opens.grothendieckTopology {x : Z.carrier // x ∈ U}).over V)
      (((Opens.grothendieckTopology Z.carrier).over U).over (G.obj V)) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous G _ _).overPost V)
  let ψ := (U.overPullbackSheafEquivOver.app Z.ringCatSheaf).inv
  have hψ : IsIso ψ := by dsimp [ψ]; infer_instance
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (G := G) (φ := ψ)
    (U.sheafOfModulesEquivOverUnit Z.ringCatSheaf) (hφ := hψ) (hG := hcont) (M := M) (hM := hM)

/-- The inverse equivalence `(overEquiv Z U).inverse` preserves finite-type modules. -/
theorem isFiniteType_overEquiv_inverse (Z : LocallyRingedSpace.{u})
    (U : Opens Z.carrier) (M : (Z.restrict U.isOpenEmbedding).Modules)
    [hM : M.IsFiniteType] :
    ((overEquiv Z U).inverse.obj M).IsFiniteType := by
  let F := U.overEquivalence.functor
  have hcont (V : Over U) : (Over.post (X := V) F).IsContinuous
      (((Opens.grothendieckTopology Z.carrier).over U).over V)
      ((Opens.grothendieckTopology {x : Z.carrier // x ∈ U}).over (F.obj V)) :=
    overPost_overEquivalence_functor_isContinuous U V
  have : F.IsLeftAdjoint := U.overEquivalence.toAdjunction.isLeftAdjoint
  let ψ := (U.sheafRestrictSheafEquivOver.app Z.ringCatSheaf).inv
  have hψ : IsIso ψ := by dsimp [ψ]; infer_instance
  exact SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint (G := F) (φ := ψ)
    (U.sheafOfModulesEquivOverInverseUnit Z.ringCatSheaf) (hφ := hψ) (hG := hcont)
    (M := M) (hM := hM)

private lemma isFiniteType_of_isFiniteType_restrict {Z : LocallyRingedSpace.{u}}
    (M : Z.Modules) {ι : Sort*} (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, (M.restrict (Z.ofRestrict (U i).isOpenEmbedding)).IsFiniteType) :
    M.IsFiniteType := by
  let V : Set.range U → Opens Z.carrier := Subtype.val
  have hVtop : ⨆ v, V v = ⊤ := by rw [← hU]; exact iSup_range' (fun x : Opens Z.carrier ↦ x) U
  have hVcov : (Opens.grothendieckTopology Z.carrier).CoversTop V :=
    (SheafOfModules.coversTop_opens_iff_iSup_eq_top V).mpr hVtop
  have hVover (v : Set.range U) : (M.over (V v)).IsFiniteType := by
    rcases v with ⟨_, i, rfl⟩
    have _ := h i
    let e : (overEquiv Z (U i)).inverse.obj (M.restrict (Z.ofRestrict (U i).isOpenEmbedding)) ≅
        M.over (U i) :=
      (overEquiv Z (U i)).inverse.mapIso ((overFunctorEquiv Z (U i)).app M).symm ≪≫
        ((overEquiv Z (U i)).unitIso.app (M.over (U i))).symm
    have _ := isFiniteType_overEquiv_inverse Z (U i)
      (M.restrict (Z.ofRestrict (U i).isOpenEmbedding))
    exact SheafOfModules.IsFiniteType.of_iso (R := Z.ringCatSheaf.over (U i)) e
  exact SheafOfModules.IsFiniteType.of_coversTop (R := Z.ringCatSheaf) V hVcov

private lemma isOpenImmersion_lift_of_isOpenImmersion
    {X Y Z : LocallyRingedSpace.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion f] [LocallyRingedSpace.IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) :
    LocallyRingedSpace.IsOpenImmersion (LocallyRingedSpace.IsOpenImmersion.lift f g H) := by
  dsimp [LocallyRingedSpace.IsOpenImmersion.lift]
  infer_instance

private lemma isFiniteType_of_iso_explicit
    {C : Type u} [Category.{u, u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R} (e : M ≅ N) (hM : M.IsFiniteType) :
    N.IsFiniteType :=
  SheafOfModules.IsFiniteType.of_iso e

private lemma isFiniteType_of_equivalence_unit
    {C : Type u} {D : Type*} [Category.{u, u} C] [Category D]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E : SheafOfModules.{u} R ≌ D) (M : SheafOfModules.{u} R)
    (h : (E.inverse.obj (E.functor.obj M)).IsFiniteType) :
    M.IsFiniteType := by
  have _ : ((E.functor ⋙ E.inverse).obj M).IsFiniteType := h
  exact SheafOfModules.IsFiniteType.of_iso (E.unitIso.app M).symm

private lemma isFiniteType_kernel_of_functor_iso
    {C₁ C₂ : Type u} [Category.{u, u} C₁] [Category.{u, u} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {R₁ : Sheaf J₁ RingCat.{u}} {R₂ : Sheaf J₂ RingCat.{u}}
    [∀ X : C₂, HasWeakSheafify (J₂.over X) AddCommGrpCat.{u}]
    [∀ X : C₂, (J₂.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂)
    [PreservesLimitsOfShape WalkingParallelPair F] [F.PreservesZeroMorphisms]
    {F₁ : SheafOfModules.{u} R₁} {M₁ : SheafOfModules.{u} R₁} (φ₁ : F₁ ⟶ M₁)
    {F₂ : SheafOfModules.{u} R₂} {M₂ : SheafOfModules.{u} R₂} (φ₂ : F₂ ⟶ M₂)
    (eF : F.obj F₁ ≅ F₂) (eM : F.obj M₁ ≅ M₂) (hsq : φ₂ = eF.inv ≫ F.map φ₁ ≫ eM.hom)
    (hK₂ : (Limits.kernel φ₂).IsFiniteType) :
    (F.obj (Limits.kernel φ₁)).IsFiniteType := by
  have eK : F.obj (Limits.kernel φ₁) ≅ Limits.kernel φ₂ :=
    PreservesKernel.iso F φ₁ ≪≫
      kernel.mapIso (F.map φ₁) φ₂ eF eM (by rw [hsq, Iso.hom_inv_id_assoc])
  exact SheafOfModules.IsFiniteType.of_iso eK.symm

private lemma isFiniteType_of_overEquiv_restrict_iso
    {Y Z : LocallyRingedSpace.{u}} {W : Opens Y.carrier} {U₀ : Opens Z.carrier}
    (eWU : Y.restrict W.isOpenEmbedding ≅ Z.restrict U₀.isOpenEmbedding)
    [LocallyRingedSpace.IsOpenImmersion eWU.hom]
    [LocallyRingedSpace.IsOpenImmersion eWU.inv]
    (K : SheafOfModules.{u} (Y.ringCatSheaf.over W))
    (hΦK : (((overEquiv Y W).functor ⋙ restrictFunctor eWU.inv ⋙
      (overEquiv Z U₀).inverse).obj K).IsFiniteType) :
    K.IsFiniteType := by
  let EW := overEquiv Y W
  let EU := overEquiv Z U₀
  have hstep1 : (EU.functor.obj ((EW.functor ⋙ restrictFunctor eWU.inv ⋙
      EU.inverse).obj K)).IsFiniteType :=
    isFiniteType_overEquiv_functor Z U₀ _
  have eStep1 : EU.functor.obj ((EW.functor ⋙ restrictFunctor eWU.inv ⋙
      EU.inverse).obj K) ≅
      (restrictFunctor eWU.inv).obj (EW.functor.obj K) :=
    EU.counitIso.app ((restrictFunctor eWU.inv).obj (EW.functor.obj K))
  have hstep2 : ((restrictFunctor eWU.inv).obj (EW.functor.obj K)).IsFiniteType :=
    isFiniteType_of_iso_explicit.{u} eStep1 hstep1
  have hstep3 : ((restrictFunctor eWU.hom).obj
      ((restrictFunctor eWU.inv).obj (EW.functor.obj K))).IsFiniteType :=
    instIsFiniteTypeRestrict eWU.hom _
  have eStep3 : (restrictFunctor eWU.hom).obj
        ((restrictFunctor eWU.inv).obj (EW.functor.obj K)) ≅
      EW.functor.obj K :=
    (restrictFunctorInvCompHomIso eWU).app (EW.functor.obj K)
  have hstep4 : (EW.functor.obj K).IsFiniteType :=
    isFiniteType_of_iso_explicit.{u} eStep3 hstep3
  have hstep5 : (EW.inverse.obj (EW.functor.obj K)).IsFiniteType :=
    isFiniteType_overEquiv_inverse Y W _
  exact isFiniteType_of_equivalence_unit.{u} EW K hstep5

private lemma isFiniteType_kernel_restrict_of_iso
    {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z) [LocallyRingedSpace.IsOpenImmersion j]
    (M : Z.Modules) [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M]
    (W : Opens Y.carrier) (U₀ : Opens Z.carrier)
    (eWU : Y.restrict W.isOpenEmbedding ≅ Z.restrict U₀.isOpenEmbedding)
    [LocallyRingedSpace.IsOpenImmersion eWU.hom]
    [LocallyRingedSpace.IsOpenImmersion eWU.inv]
    (hfac : eWU.hom ≫ Z.ofRestrict U₀.isOpenEmbedding = Y.ofRestrict W.isOpenEmbedding ≫ j)
    (I : Type u) [Finite I]
    (φ : SheafOfModules.free (R := Y.ringCatSheaf.over W) I ⟶ (M.restrict j).over W) :
    (Limits.kernel φ).IsFiniteType := by
  let EW := overEquiv Y W
  let EU := overEquiv Z U₀
  let Φ := EW.functor ⋙ restrictFunctor eWU.inv ⋙ EU.inverse
  have eFree : Φ.obj (SheafOfModules.free (R := Y.ringCatSheaf.over W) I) ≅
      SheafOfModules.free (R := Z.ringCatSheaf.over U₀) I :=
    EU.inverse.mapIso ((restrictFunctor eWU.inv).mapIso (overEquivFunctorObjFreeIso Y W I) ≪≫
        restrictFreeIso eWU.inv I) ≪≫ overEquivInverseObjFreeIso Z U₀ I
  have eTgt2 : (restrictFunctor eWU.inv).obj (EW.functor.obj ((M.restrict j).over W)) ≅
      EU.functor.obj (M.over U₀) :=
    (restrictFunctor eWU.inv).mapIso ((overFunctorEquiv Y W).app (M.restrict j) ≪≫
        ((restrictFunctorComp (Y.ofRestrict W.isOpenEmbedding) j).app M).symm ≪≫
        (restrictFunctorCongr hfac.symm).app M ≪≫
        (restrictFunctorComp eWU.hom (Z.ofRestrict U₀.isOpenEmbedding)).app M) ≪≫
      (restrictFunctorInvCompHomIso eWU.symm).app
        (M.restrict (Z.ofRestrict U₀.isOpenEmbedding)) ≪≫
      ((overFunctorEquiv Z U₀).app M).symm
  have eTgt : Φ.obj ((M.restrict j).over W) ≅ M.over U₀ :=
    EU.inverse.mapIso eTgt2 ≪≫ (EU.unitIso.app (M.over U₀)).symm
  let ψ : SheafOfModules.free (R := Z.ringCatSheaf.over U₀) I ⟶ M.over U₀ :=
    eFree.inv ≫ Φ.map φ ≫ eTgt.hom
  have hψ : (Limits.kernel ψ).IsFiniteType := hM.isFiniteType_kernel U₀ I ψ
  have _ : PreservesLimits EW.functor := inferInstance
  have _ : PreservesLimits (restrictFunctor eWU.inv) := inferInstance
  have _ : PreservesLimits EU.inverse := inferInstance
  have hΦK : (Φ.obj (Limits.kernel φ)).IsFiniteType :=
    isFiniteType_kernel_of_functor_iso.{u} Φ φ ψ eFree eTgt rfl hψ
  exact isFiniteType_of_overEquiv_restrict_iso eWU (Limits.kernel φ) hΦK

/-- Restriction `M.restrict j` along an open immersion `j : Y ⟶ Z` preserves coherence. -/
instance instIsCoherentRestrict {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [hj : LocallyRingedSpace.IsOpenImmersion j] (M : Z.Modules)
    [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (M.restrict j) where
  toIsFiniteType := @instIsFiniteTypeRestrict Y Z j hj M hM.toIsFiniteType
  isFiniteType_kernel W I _ φ := by
    let U₀ : Opens Z.carrier :=
      (PresheafedSpace.IsOpenImmersion.opensFunctor j.toHom).obj W
    let k : Y.restrict W.isOpenEmbedding ⟶ Z := Y.ofRestrict W.isOpenEmbedding ≫ j
    have hk : LocallyRingedSpace.IsOpenImmersion k := inferInstance
    have hrange1 : Set.range k.base ⊆ Set.range (Z.ofRestrict U₀.isOpenEmbedding).base := by
      rintro z ⟨y, rfl⟩
      exact ⟨⟨j.base y.1, ⟨y.1, y.2, rfl⟩⟩, rfl⟩
    have hrange2 : Set.range (Z.ofRestrict U₀.isOpenEmbedding).base ⊆ Set.range k.base := by
      rintro z ⟨⟨_, ⟨y, hy, rfl⟩⟩, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    let eWU : Y.restrict W.isOpenEmbedding ≅ Z.restrict U₀.isOpenEmbedding :=
      { hom := LocallyRingedSpace.IsOpenImmersion.lift (Z.ofRestrict U₀.isOpenEmbedding) k hrange1
        inv := LocallyRingedSpace.IsOpenImmersion.lift k (Z.ofRestrict U₀.isOpenEmbedding) hrange2
        hom_inv_id := by
          rw [← cancel_mono k, Category.assoc,
            LocallyRingedSpace.IsOpenImmersion.lift_fac,
            LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono (Z.ofRestrict U₀.isOpenEmbedding), Category.assoc,
            LocallyRingedSpace.IsOpenImmersion.lift_fac,
            LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp] }
    have _ : LocallyRingedSpace.IsOpenImmersion eWU.hom :=
      isOpenImmersion_lift_of_isOpenImmersion _ _ hrange1
    have _ : LocallyRingedSpace.IsOpenImmersion eWU.inv :=
      isOpenImmersion_lift_of_isOpenImmersion _ _ hrange2
    have hfac : eWU.hom ≫ Z.ofRestrict U₀.isOpenEmbedding = k :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrange1
    exact isFiniteType_kernel_restrict_of_iso j M W U₀ eWU hfac I φ

/-- Coherence of `𝒪_Z`-modules is preserved under pullback/restriction along an isomorphism of
locally ringed spaces. -/
theorem IsCoherent.of_lrsIso {Y Z : LocallyRingedSpace.{u}} (e : Y ≅ Z) (M : Z.Modules)
    [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (M.restrict e.hom) :=
  inferInstance

/-- Restriction along an isomorphism of locally ringed spaces preserves and reflects
coherence. -/
@[simp]
theorem isCoherent_restrict_iff_of_isIso {Y Z : LocallyRingedSpace.{u}} (M : Z.Modules)
    (f : Y ⟶ Z) [IsIso f] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (M.restrict f) ↔
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let e : Z ≅ Y := (asIso f).symm
  have : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      ((restrictFunctor e.inv ⋙ restrictFunctor e.hom).obj M) :=
    inferInstanceAs
      (PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        ((M.restrict f).restrict (inv f)))
  exact PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
    ((restrictFunctorInvCompHomIso e).app M)

/-- Pushforward of a coherent module along an isomorphism of locally ringed spaces is coherent. -/
theorem IsCoherent.pushforward_of_isIso {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) [IsIso f]
    (M : Y.Modules) [hM : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (f.pushforwardModule.obj M) :=
  PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
    ((pushforwardIsoRestrictFunctorInv f).app M).symm

/-- Pushforward along an isomorphism of locally ringed spaces preserves and reflects coherence. -/
@[simp]
theorem isCoherent_pushforward_iff_of_isIso {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) [IsIso f]
    (M : Y.Modules) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        (f.pushforwardModule.obj M) ↔
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsCoherent.pushforward_of_isIso f M⟩
  have : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent (M.restrict (inv f)) :=
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
      ((pushforwardIsoRestrictFunctorInv f).app M)
  exact (isCoherent_restrict_iff_of_isIso M (inv f)).mp this

private lemma isFiniteType_kernel_of_isCoherent {A : LocallyRingedSpace.{u}}
    (N : A.Modules) [hN : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent N]
    (I : Type u) [Finite I]
    (ψ : SheafOfModules.free (R := A.ringCatSheaf) I ⟶ N) :
    (Limits.kernel ψ).IsFiniteType := by
  let j : A.restrict (⊤ : Opens A.carrier).isOpenEmbedding ⟶ A :=
    A.ofRestrict (⊤ : Opens A.carrier).isOpenEmbedding
  have hj_surj : Function.Surjective j.base := fun a ↦ ⟨⟨a, trivial⟩, rfl⟩
  have hj_epi : Epi j.base := (TopCat.epi_iff_surjective j.base).mpr hj_surj
  have hj_iso : IsIso j := LocallyRingedSpace.IsOpenImmersion.to_iso j
  let Rj := restrictFunctor j
  let EA := overEquiv A ⊤
  let Φ := Rj ⋙ EA.inverse
  have eFree : Φ.obj (SheafOfModules.free (R := A.ringCatSheaf) I) ≅
      SheafOfModules.free (R := A.ringCatSheaf.over ⊤) I :=
    EA.inverse.mapIso (restrictFreeIso j I) ≪≫ overEquivInverseObjFreeIso A ⊤ I
  have eTgt : Φ.obj N ≅ N.over ⊤ :=
    EA.inverse.mapIso ((overFunctorEquiv A ⊤).app N).symm ≪≫
      (EA.unitIso.app (N.over ⊤)).symm
  let ψ' : SheafOfModules.free (R := A.ringCatSheaf.over ⊤) I ⟶ N.over ⊤ :=
    eFree.inv ≫ Φ.map ψ ≫ eTgt.hom
  have hψ' : (Limits.kernel ψ').IsFiniteType := hN.isFiniteType_kernel ⊤ I ψ'
  have _ : PreservesLimits Rj := inferInstance
  have _ : PreservesLimits EA.inverse := inferInstance
  have hΦK : (Φ.obj (Limits.kernel ψ)).IsFiniteType :=
    isFiniteType_kernel_of_functor_iso Φ ψ ψ' eFree eTgt rfl hψ'
  have hE : (EA.functor.obj (Φ.obj (Limits.kernel ψ))).IsFiniteType :=
    isFiniteType_overEquiv_functor A ⊤ _
  let _ : ((EA.inverse ⋙ EA.functor).obj (Rj.obj (Limits.kernel ψ))).IsFiniteType := hE
  have hRj : (Rj.obj (Limits.kernel ψ)).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso
      (R := (A.restrict (⊤ : Opens A.carrier).isOpenEmbedding).ringCatSheaf)
      (EA.counitIso.app (Rj.obj (Limits.kernel ψ)))
  have hInv : ((restrictFunctor (inv j)).obj (Rj.obj (Limits.kernel ψ))).IsFiniteType :=
    instIsFiniteTypeRestrict (inv j) _
  let _ : ((restrictFunctor (asIso j).symm.inv ⋙
      restrictFunctor (asIso j).symm.hom).obj (Limits.kernel ψ)).IsFiniteType := hInv
  exact SheafOfModules.IsFiniteType.of_iso (R := A.ringCatSheaf)
    ((restrictFunctorInvCompHomIso (asIso j).symm).app (Limits.kernel ψ))

private lemma isFiniteType_kernel_of_cover_aux {Z ZW : LocallyRingedSpace.{u}}
    (M : Z.Modules) (jW : ZW ⟶ Z) [LocallyRingedSpace.IsOpenImmersion jW]
    {ι : Type u} (V : ι → Opens Z.carrier) (hVtop : ⨆ v, V v = ⊤)
    (hVcoh : ∀ v, PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (M.restrict (Z.ofRestrict (V v).isOpenEmbedding)))
    (I : Type u) [Finite I]
    (φW : SheafOfModules.free (R := ZW.ringCatSheaf) I ⟶ M.restrict jW) :
    (Limits.kernel φW).IsFiniteType := by
  let Wv (v : ι) : Opens ZW.carrier := (Opens.map jW.base).obj (V v)
  have hWvtop : ⨆ v, Wv v = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : jW.base x ∈ ⨆ v, V v := by simp [hVtop]
    obtain ⟨v, hv⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨v, hv⟩
  refine isFiniteType_of_isFiniteType_restrict (Limits.kernel φW) Wv hWvtop fun v ↦ ?_
  have hsub : Set.range (ZW.ofRestrict (Wv v).isOpenEmbedding ≫ jW).base ⊆
      Set.range (Z.ofRestrict (V v).isOpenEmbedding).base := by
    rintro z ⟨x, rfl⟩
    exact ⟨⟨jW.base x.1, x.2⟩, rfl⟩
  let fv : ZW.restrict (Wv v).isOpenEmbedding ⟶ Z.restrict (V v).isOpenEmbedding :=
    LocallyRingedSpace.IsOpenImmersion.lift (Z.ofRestrict (V v).isOpenEmbedding)
      (ZW.ofRestrict (Wv v).isOpenEmbedding ≫ jW) hsub
  have hfv : LocallyRingedSpace.IsOpenImmersion fv :=
    isOpenImmersion_lift_of_isOpenImmersion _ _ hsub
  have hfac : fv ≫ Z.ofRestrict (V v).isOpenEmbedding =
      ZW.ofRestrict (Wv v).isOpenEmbedding ≫ jW :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hsub
  let Rw := restrictFunctor (ZW.ofRestrict (Wv v).isOpenEmbedding)
  let FWI := SheafOfModules.free (R := (ZW.restrict (Wv v).isOpenEmbedding).ringCatSheaf) I
  have eFree : Rw.obj (SheafOfModules.free (R := ZW.ringCatSheaf) I) ≅ FWI :=
    restrictFreeIso (ZW.ofRestrict (Wv v).isOpenEmbedding) I
  have eTarget : Rw.obj (M.restrict jW) ≅
      (M.restrict (Z.ofRestrict (V v).isOpenEmbedding)).restrict fv :=
    ((restrictFunctorComp (ZW.ofRestrict (Wv v).isOpenEmbedding) jW).app M).symm ≪≫
      (restrictFunctorCongr hfac.symm).app M ≪≫
      (restrictFunctorComp fv (Z.ofRestrict (V v).isOpenEmbedding)).app M
  let ψ : FWI ⟶ (M.restrict (Z.ofRestrict (V v).isOpenEmbedding)).restrict fv :=
    eFree.inv ≫ Rw.map φW ≫ eTarget.hom
  have _ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      ((M.restrict (Z.ofRestrict (V v).isOpenEmbedding)).restrict fv) :=
    @instIsCoherentRestrict _ _ fv hfv _ (hVcoh v)
  have hψft : (Limits.kernel ψ).IsFiniteType :=
    isFiniteType_kernel_of_isCoherent _ I ψ
  exact isFiniteType_kernel_of_functor_iso Rw φW ψ eFree eTarget rfl hψft

private lemma isFiniteType_kernel_over_of_cover {Z ZW : LocallyRingedSpace.{u}}
    (M : Z.Modules) (W : Opens Z.carrier) (jW : ZW ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion jW]
    (EW : SheafOfModules.{u} (Z.ringCatSheaf.over W) ≌ ZW.Modules)
    (eFreeW : ∀ I : Type u,
      EW.functor.obj (SheafOfModules.free (R := Z.ringCatSheaf.over W) I) ≅
        SheafOfModules.free (R := ZW.ringCatSheaf) I)
    (eOverM : (SheafOfModules.overFunctor.{u} Z.ringCatSheaf W ⋙ EW.functor).obj M ≅
      M.restrict jW)
    (eFinInv : ∀ N : ZW.Modules, N.IsFiniteType → (EW.inverse.obj N).IsFiniteType)
    {ι : Type u} (V : ι → Opens Z.carrier) (hVtop : ⨆ v, V v = ⊤)
    (hVcoh : ∀ v, PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (M.restrict (Z.ofRestrict (V v).isOpenEmbedding)))
    (I : Type u) [Finite I]
    (φ : SheafOfModules.free (R := Z.ringCatSheaf.over W) I ⟶ M.over W) :
    (Limits.kernel φ).IsFiniteType := by
  let φW : SheafOfModules.free (R := ZW.ringCatSheaf) I ⟶ M.restrict jW :=
    (eFreeW I).inv ≫ EW.functor.map φ ≫ eOverM.hom
  have _ : PreservesLimits EW.functor := inferInstance
  have hKWft : (Limits.kernel φW).IsFiniteType :=
    isFiniteType_kernel_of_cover_aux M jW V hVtop hVcoh I φW
  have hEWft : (EW.functor.obj (Limits.kernel φ)).IsFiniteType :=
    isFiniteType_kernel_of_functor_iso EW.functor φ φW (eFreeW I) eOverM rfl hKWft
  exact isFiniteType_of_equivalence_unit EW (Limits.kernel φ) (eFinInv _ hEWft)

/-- Open-cover descent for coherence of `𝒪_Z`-modules on a locally ringed space `Z`. -/
theorem IsCoherent.of_iSup_eq_top {Z : LocallyRingedSpace.{u}} {ι : Sort*} (M : Z.Modules)
    (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (M.restrict (Z.ofRestrict (U i).isOpenEmbedding))) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M := by
  let V : Set.range U → Opens Z.carrier := Subtype.val
  have hVtop : ⨆ v, V v = ⊤ := by rw [← hU]; exact iSup_range' (fun x : Opens Z.carrier ↦ x) U
  have hVcoh (v : Set.range U) :
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        (M.restrict (Z.ofRestrict (V v).isOpenEmbedding)) := by
    obtain ⟨_, i, rfl⟩ := v
    exact h i
  have hMft : M.IsFiniteType :=
    isFiniteType_of_isFiniteType_restrict M V hVtop fun v ↦ (hVcoh v).toIsFiniteType
  refine { toIsFiniteType := hMft, isFiniteType_kernel := fun W I _ φ ↦ ?_ }
  exact isFiniteType_kernel_over_of_cover M W (Z.ofRestrict W.isOpenEmbedding) (overEquiv Z W)
    (overEquivFunctorObjFreeIso Z W) ((overFunctorEquiv Z W).app M)
    (fun _ _ ↦ isFiniteType_overEquiv_inverse Z W _) V hVtop hVcoh I φ

/-- Coherence of `𝒪_Z`-modules on a locally ringed space is equivalent to coherence on every
member of an open cover `⨆ i, U i = ⊤`. -/
theorem isCoherent_iff_of_iSup_eq_top {Z : LocallyRingedSpace.{u}} {ι : Sort*} (M : Z.Modules)
    (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent M ↔
      ∀ i, PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
        (M.restrict (Z.ofRestrict (U i).isOpenEmbedding)) :=
  ⟨fun _ _ ↦ inferInstance, IsCoherent.of_iSup_eq_top M U hU⟩

end LocallyRingedSpace.Modules

namespace LocallyRingedSpace.IsOkaCoherent

/-- Oka coherence is preserved under restriction along an open immersion of locally ringed
spaces. -/
theorem restrict {Y Z : LocallyRingedSpace.{u}} (j : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j]
    [hZ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Y := by
  have _ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (SheafOfModules.unit Z.ringCatSheaf) :=
    hZ.isCoherent_unit
  exact ⟨PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
    (LocallyRingedSpace.Modules.restrictUnitIso j)⟩

/-- Oka coherence is preserved under isomorphisms of locally ringed spaces. -/
theorem of_iso {Y Z : LocallyRingedSpace.{u}} (e : Y ≅ Z)
    [hZ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z] :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Y :=
  restrict e.hom

/-- Isomorphic locally ringed spaces are simultaneously Oka-coherent. -/
theorem iff_of_iso {Y Z : LocallyRingedSpace.{u}} (e : Y ≅ Z) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Y ↔
      PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z :=
  ⟨fun _ ↦ of_iso e.symm, fun _ ↦ of_iso e⟩

/-- Open-cover descent for Oka coherence on a locally ringed space `Z`. -/
theorem of_iSup_eq_top {Z : LocallyRingedSpace.{u}} {ι : Sort*}
    (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
      (Z.restrict (U i).isOpenEmbedding)) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z := by
  refine ⟨LocallyRingedSpace.Modules.IsCoherent.of_iSup_eq_top _ U hU fun i ↦ ?_⟩
  have _ : PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent
      (SheafOfModules.unit (Z.restrict (U i).isOpenEmbedding).ringCatSheaf) :=
    (h i).isCoherent_unit
  exact PaperLib.AlgebraicGeometry.LocallyRingedSpace.Modules.IsCoherent.of_iso
    (LocallyRingedSpace.Modules.restrictUnitIso (Z.ofRestrict (U i).isOpenEmbedding)).symm

/-- A locally ringed space is Oka-coherent if and only if every member of an open cover is
Oka-coherent. -/
theorem iff_of_iSup_eq_top {Z : LocallyRingedSpace.{u}} {ι : Sort*}
    (U : ι → Opens Z.carrier) (hU : ⨆ i, U i = ⊤) :
    PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent Z ↔
      ∀ i, PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsOkaCoherent
        (Z.restrict (U i).isOpenEmbedding) :=
  ⟨fun _ i ↦ restrict (Z.ofRestrict (U i).isOpenEmbedding), of_iSup_eq_top U hU⟩

end LocallyRingedSpace.IsOkaCoherent

end AlgebraicGeometry
