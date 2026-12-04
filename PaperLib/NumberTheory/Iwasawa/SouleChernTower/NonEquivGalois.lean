/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContCupComparison
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SitePullbackMonoidal
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge

/-!
# Non-Equivariant Continuous-to-Galois-Sheaf Comparison

Specializing `ContExtComparison` and `ContCupComparison` along the canonical site equivalence
`galoisSiteEquivPUnit G : ContAction FintypeCat G ≌ EquivGaloisSite PUnit G` (for a profinite
group `G`), this module establishes (ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`,
ZERO `import all`):

1. **All-Degree Abelian Comparison and Connecting Maps**
   (`punitContCohomEquiv`, `galoisSheafEquivPUnitCat`, `contToGaloisH`, `contToGaloisH_lcDelta`):
   constructs `H^n_cont(G, M) ≃+ Sheaf.H ((discreteToGaloisAbSheaf G).obj M) n` compatible with
   short-exact connecting homomorphisms.
2. **Strong-Monoidal Mod-`k` Ext Comparison and Even-Degree Cup Products**
   (`instMonoidalGaloisSheafEquivPUnitCatFunctor`, `instMonoidalGaloisSheafEquivPUnitCatInverse`,
   `contToGaloisModExt`, `contToGaloisModExt_cup_even`): constructs the mod-`k` `Ext` isomorphism
   and sign-free even-degree cup-product compatibility on `Sheaf (galoisTopology G) (ModuleCat Λ)`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open Opposite Topology
open TauCeti TauCeti.ContCohomology _root_.ContinuousCohomology FintypeCatDiscrete
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup hiding ZModULift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContExtComparison
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContCupComparison
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SitePullbackMonoidal

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.NonEquivGalois

universe u

/-! ### 1. Non-Equivariant Continuous-to-Galois-Sheaf Specialization (`H = PUnit`) -/

section NonEquivariantComparison

/-- Trivial left `H`-inflation of a `G`-action to `H × G` (`\label{def:sct-spm-nonequiv}`). -/
@[expose, instance_reducible]
def trivialLeftAction (H G M : Type u) [Group H] [Group G] [AddCommGroup M]
    [DistribMulAction G M] : DistribMulAction (H × G) M :=
  DistribMulAction.compHom M (MonoidHom.snd H G)

/-- Continuity of `trivialLeftAction H G M` whenever the `G`-action on `M` is continuous
(`\label{lem:sct-spm-nonequiv}`). -/
theorem continuousSMul_trivialLeftAction (H G M : Type u) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    let := trivialLeftAction H G M
    ContinuousSMul (H × G) M :=
  let := trivialLeftAction H G M
  ⟨(continuous_smul (M := G) (X := M)).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩

/-- Bundle a smooth discrete `G`-module as `DiscreteRep.{0, u, u} ℤ G`
(`\label{def:sct-spm-nonequiv}`). -/
@[expose] def mkGaloisAbRep (G : Type u) [Group G] [TopologicalSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] : DiscreteRep.{0, u, u} ℤ G where
  V := M
  addCommGroup := inferInstance
  module := AddCommGroup.toIntModule M
  topologicalSpace := inferInstance
  discreteTopology := inferInstance
  distribMulAction := inferInstance
  smulCommClass := ⟨fun g k x ↦ by
    change g • (k • x) = k • (g • x)
    exact smul_comm g k x⟩
  continuousSMulRing := ⟨continuous_of_discreteTopology⟩
  continuousSMul := inferInstance

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Continuous group isomorphism `G ≃ₜ* PUnit.{u + 1} × G` (`\label{def:sct-spm-nonequiv}`). -/
@[expose] def punitProdEquiv : G ≃ₜ* PUnit.{u + 1} × G where
  toFun g := (PUnit.unit, g)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_const.prodMk continuous_id
  continuous_invFun := continuous_snd

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
@[simp] theorem punitProdEquiv_apply (g : G) :
    punitProdEquiv G g = (PUnit.unit, g) :=
  rfl

/-- Exposed equivalence `Sheaf (galoisTopology G) A ≌ Sheaf (equivGaloisTopology PUnit G) A` for
any target category `A` (`\label{def:sct-spm-nonequiv}`). -/
@[expose] def galoisSheafEquivPUnitCat (A : Type*) [Category* A] :
    Sheaf (galoisTopology G) A ≌ Sheaf (equivGaloisTopology PUnit.{u + 1} G) A where
  functor :=
    { obj := fun F ↦
        ⟨(galoisSiteEquivPUnit G).inverse.op ⋙ F.obj,
          (isSheaf_equivGaloisTopology_iff_cat PUnit.{u + 1} G _).mpr F.2⟩
      map := fun α ↦ ⟨Functor.whiskerLeft (galoisSiteEquivPUnit G).inverse.op α.hom⟩
      map_id := fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
      map_comp := fun _ _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl)) }
  inverse := (forgetEquivGalois PUnit.{u + 1} G).sheafPushforwardContinuous A
    (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)
  unitIso := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Iso.refl F.obj)) fun _ ↦
    Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun F ↦
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {T₂ T₁} f ↦ by
      have hf : ofGaloisHom PUnit.{u + 1} G f.unop.hom = f.unop :=
        EquivGaloisHom.hom_ext PUnit.{u + 1} G rfl rfl
      exact (Category.comp_id _).trans
        ((congrArg (fun k : T₁.unop ⟶ T₂.unop ↦ F.obj.map k.op) hf).trans
          (Category.id_comp _).symm)))
    fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp F := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ Category.comp_id _))

instance additive_galoisSheafEquivPUnitCat_functor (A : Type*) [Category* A] [Preadditive A] :
    (galoisSheafEquivPUnitCat G A).functor.Additive where
  map_add := by
    intro _ _ _ _
    ext T
    rfl

instance additive_galoisSheafEquivPUnitCat_inverse (A : Type*) [Category* A] [Preadditive A] :
    (galoisSheafEquivPUnitCat G A).inverse.Additive where
  map_add := by
    intro _ _ _ _
    ext T
    rfl

instance linear_galoisSheafEquivPUnitCat_inverse (Λ : Type u) [CommRing Λ] :
    (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.Linear Λ where
  map_smul _ _ := by
    ext T
    rfl

private lemma continuousCohomology_map_eq_id {Γ : Type u}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {X : TopRep.{u} ℤ Γ} (φ : Γ →ₜ* Γ) (hφ : φ = ContinuousMonoidHom.id Γ)
    (f : TopRep.res (φ : Γ →* Γ) X ⟶ X) (hf : ∀ m : (TopRep.res (φ : Γ →* Γ) X).V, f.hom m = m)
    (n : ℕ) :
    _root_.ContinuousCohomology.map φ f n = 𝟙 (continuousCohomology n X) := by
  subst hφ
  refine (congrArg (fun g ↦ _root_.ContinuousCohomology.map (ContinuousMonoidHom.id Γ) g n)
    (TopRep.hom_ext (DFunLike.ext f.hom (TopRep.Hom.hom (𝟙 X)) hf))).trans ?_
  exact ContinuousCohomology.map_id X n

/-- Continuous projection homomorphism `PUnit × G →ₜ* G` (`\label{def:sct-spm-nonequiv}`). -/
private def punitProjHom : (PUnit.{u + 1} × G) →ₜ* G where
  toMonoidHom := (punitProdEquiv G).symm.toMonoidHom
  continuous_toFun := (punitProdEquiv G).symm.continuous

/-- Equivariant `TopRep` identity comparison morphism along `punitProjHom G`
(`\label{def:sct-spm-nonequiv}`). -/
private def punitRepMap (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] :
    let := trivialLeftAction PUnit.{u + 1} G M
    TopRep.res (punitProjHom G : PUnit.{u + 1} × G →* G) (ofDiscreteModule ℤ G M) ⟶
      ofDiscreteModule ℤ (PUnit.{u + 1} × G) M :=
  let := trivialLeftAction PUnit.{u + 1} G M
  ofDiscreteModulePair (R := ℤ) (φ := (punitProjHom G : PUnit.{u + 1} × G →* G))
    (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl)

/-- Continuous-cohomology equivalence induced by `punitProdEquiv G`
(`\label{lem:sct-spm-nonequiv}`). -/
def punitContCohomEquiv (n : ℕ) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] :
    let := trivialLeftAction PUnit.{u + 1} G M
    continuousCohomology n (ofDiscreteModule ℤ G M) ≃+
      continuousCohomology n (ofDiscreteModule ℤ (PUnit.{u + 1} × G) M) :=
  let := trivialLeftAction PUnit.{u + 1} G M
  let φ₁ := punitProjHom G
  let φ₂ : G →ₜ* (PUnit.{u + 1} × G) :=
    { toMonoidHom := (punitProdEquiv G).toMonoidHom
      continuous_toFun := (punitProdEquiv G).continuous }
  let f₁ := punitRepMap G M
  let f₂ := ofDiscreteModulePair (R := ℤ) (φ := (φ₂ : G →* PUnit.{u + 1} × G))
    (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl)
  { toFun := _root_.ContinuousCohomology.map φ₁ f₁ n
    invFun := _root_.ContinuousCohomology.map φ₂ f₂ n
    left_inv := fun x ↦ by
      have hcomp := ContinuousCohomology.map_comp φ₁ φ₂ f₁ f₂ n
      have h1 := ConcreteCategory.congr_hom hcomp x
      have hid : φ₁.comp φ₂ = ContinuousMonoidHom.id G := by ext g; rfl
      have hf₁ : ∀ m : M, f₁.hom m = m := fun m ↦ ofDiscreteModulePair_hom_apply _ _ _ m
      have hf₂ : ∀ m : M, f₂.hom m = m := fun m ↦ ofDiscreteModulePair_hom_apply _ _ _ m
      have hmap : _root_.ContinuousCohomology.map (φ₁.comp φ₂)
            ((TopRep.resFunctor (φ₂ : G →* PUnit.{u + 1} × G)).map f₁ ≫ f₂) n =
          𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
        continuousCohomology_map_eq_id (φ₁.comp φ₂) hid _ (fun m ↦
          (hf₂ (f₁.hom m)).trans (hf₁ m)) n
      exact h1.symm.trans (ConcreteCategory.congr_hom hmap x)
    right_inv := fun x ↦ by
      have hcomp := ContinuousCohomology.map_comp φ₂ φ₁ f₂ f₁ n
      have h1 := ConcreteCategory.congr_hom hcomp x
      have hid : φ₂.comp φ₁ = ContinuousMonoidHom.id (PUnit.{u + 1} × G) := by
        ext ⟨⟨⟩, g⟩; rfl
      have hf₁ : ∀ m : M, f₁.hom m = m := fun m ↦ ofDiscreteModulePair_hom_apply _ _ _ m
      have hf₂ : ∀ m : M, f₂.hom m = m := fun m ↦ ofDiscreteModulePair_hom_apply _ _ _ m
      have hmap : _root_.ContinuousCohomology.map (φ₂.comp φ₁)
            ((TopRep.resFunctor (φ₁ : PUnit.{u + 1} × G →* G)).map f₂ ≫ f₁) n =
          𝟙 (continuousCohomology n (ofDiscreteModule ℤ (PUnit.{u + 1} × G) M)) :=
        continuousCohomology_map_eq_id (φ₂.comp φ₁) hid _ (fun m ↦
          (hf₁ (f₂.hom m)).trans (hf₂ m)) n
      exact h1.symm.trans (ConcreteCategory.congr_hom hmap x)
    map_add' := map_add _ }

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem punitContCohomEquiv_apply (n : ℕ) (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    punitContCohomEquiv G n M x =
      _root_.ContinuousCohomology.map (punitProjHom G) (punitRepMap G M) n x :=
  rfl

/-- Constant-sheaf comparison isomorphism for `galoisSheafEquivPUnitCat`
(`\label{def:sct-spm-nonequiv}`). -/
def galoisPUnitConstIso :
    (constantSheaf (galoisTopology G) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
      (galoisSheafEquivPUnitCat G AddCommGrpCat.{u}).inverse.obj
        ((constantSheaf (equivGaloisTopology PUnit.{u + 1} G) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  let E := galoisSheafEquivPUnitCat G AddCommGrpCat.{u}
  have : ((forgetEquivGalois PUnit.{u + 1} G).sheafPushforwardContinuous AddCommGrpCat.{u}
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)).IsRightAdjoint :=
    E.toAdjunction.isRightAdjoint
  have : (forgetEquivGalois PUnit.{u + 1} G).IsEquivalence :=
    (galoisSiteEquivPUnit G).isEquivalence_functor
  have : (forgetEquivGalois PUnit.{u + 1} G).Final := inferInstance
  let iPb : (forgetEquivGalois PUnit.{u + 1} G).sheafPullback AddCommGrpCat.{u}
        (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G) ≅ E.functor :=
    ((forgetEquivGalois PUnit.{u + 1} G).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)).leftAdjointUniq E.toAdjunction
  let i1 : E.functor.obj ((constantSheaf (galoisTopology G) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ≅
      (constantSheaf (equivGaloisTopology PUnit.{u + 1} G) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    (iPb.symm.app _) ≪≫
      (forgetEquivGalois PUnit.{u + 1} G).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
        (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G) (AddCommGrpCat.of (ULift.{u} ℤ))
  exact (E.unitIso.app _) ≪≫ E.inverse.mapIso i1

private def mkDiscreteAbRepPUnitIso (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    let := trivialLeftAction PUnit.{u + 1} G M
    have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M
    mkDiscreteAbRep PUnit.{u + 1} G M ≅ (discreteAbRepToPUnit G).obj (mkGaloisAbRep G M) :=
  let := trivialLeftAction PUnit.{u + 1} G M
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M
  { hom := { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }
    inv := { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- **All-Degree Non-Equivariant Continuous-to-Galois-Sheaf Comparison**
(`\label{thm:sct-spm-nonequiv}`):
`H^n_cont(G, M) ≃+ Sheaf.H ((discreteToGaloisAbSheaf G).obj (mkGaloisAbRep G M)) n`. -/
def contToGaloisH (n : ℕ) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    continuousCohomology n (ofDiscreteModule ℤ G M) ≃+
      Sheaf.H ((discreteToGaloisAbSheaf G).obj (mkGaloisAbRep G M)) n := by
  let := trivialLeftAction PUnit.{u + 1} G M
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M
  let eCont := punitContCohomEquiv G n M
  let eEquiv := contToEquivGaloisH PUnit.{u + 1} G n M
  let E := galoisSheafEquivPUnitCat G AddCommGrpCat.{u}
  let X := (discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).obj (mkDiscreteAbRep PUnit.{u + 1} G M)
  let eSh : Sheaf.H X n ≃+ Sheaf.H (E.inverse.obj X) n :=
    AddEquiv.ofBijective
      (Sheaf.H.pullback E.inverse (galoisPUnitConstIso G).hom X n)
      (by
        have : E.symm.functor.Additive := inferInstanceAs E.inverse.Additive
        have hBi := Sheaf.H.lerayEdge_bijective E.symm.toAdjunction (galoisPUnitConstIso G).hom
          (E.inverse.obj X) n
        have hIso : Function.Bijective (Sheaf.H.map (E.counitIso.inv.app X) n) :=
          (Equiv.mk (Sheaf.H.map (E.counitIso.inv.app X) n)
            (Sheaf.H.map (E.counitIso.hom.app X) n)
            (fun x ↦ by rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id_app, Sheaf.H.map_id_apply])
            (fun x ↦ by rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id_app,
              Sheaf.H.map_id_apply])).bijective
        have hEq : ⇑(Sheaf.H.pullback E.inverse (galoisPUnitConstIso G).hom X n) =
            ⇑(Sheaf.H.lerayEdge E.symm.toAdjunction (galoisPUnitConstIso G).hom
                (E.inverse.obj X) n) ∘ ⇑(Sheaf.H.map (E.counitIso.inv.app X) n) := by
          funext x
          rw [Function.comp_apply, Sheaf.H.lerayEdge_apply, Sheaf.H.pullback_naturality,
            ← Sheaf.H.map_comp_apply]
          have htri : E.inverse.map (E.counitIso.inv.app X) ≫
              E.symm.toAdjunction.counit.app (E.inverse.obj X) = 𝟙 (E.inverse.obj X) := by
            change E.inverse.map (E.counitIso.inv.app X) ≫ E.unitIso.inv.app (E.inverse.obj X) = _
            rw [← cancel_mono (E.unitIso.hom.app (E.inverse.obj X)), Category.assoc,
              Iso.inv_hom_id_app]
            dsimp only [Functor.comp_obj, Functor.id_obj]
            rw [Category.comp_id, Category.id_comp,
              ← cancel_mono (E.inverse.map (E.counitIso.hom.app X)),
              ← E.inverse.map_comp, Iso.inv_hom_id_app]
            dsimp only [Functor.id_obj]
            rw [CategoryTheory.Functor.map_id]
            exact (E.toAdjunction.right_triangle_components X).symm
          exact ((Sheaf.H.map_id_apply _).symm).trans
            (congrArg (fun f ↦ Sheaf.H.map f n _) htri.symm)
        rw [hEq]
        exact hBi.comp hIso)
  let eRep : E.inverse.obj X ≅ (discreteToGaloisAbSheaf G).obj (mkGaloisAbRep G M) :=
    E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
      (mkDiscreteAbRepPUnitIso G M))
  let eRepH : Sheaf.H (E.inverse.obj X) n ≃+
      Sheaf.H ((discreteToGaloisAbSheaf G).obj (mkGaloisAbRep G M)) n :=
    { toFun := Sheaf.H.map eRep.hom n
      invFun := Sheaf.H.map eRep.inv n
      left_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, eRep.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv := fun x ↦ by
        rw [← Sheaf.H.map_comp_apply, eRep.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }
  exact ((eCont.trans eEquiv).trans eSh).trans eRepH

/-- Explicit evaluation formula for `contToGaloisH` (`\label{thm:sct-spm-nonequiv}`). -/
private theorem contToGaloisH_apply (n : ℕ) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    (c : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    let := trivialLeftAction PUnit.{u + 1} G M
    have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M
    let E := galoisSheafEquivPUnitCat G AddCommGrpCat.{u}
    contToGaloisH G n M c =
      Sheaf.H.map (E.inverse.map ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).map
        (mkDiscreteAbRepPUnitIso G M).hom)) n
        (Sheaf.H.pullback E.inverse (galoisPUnitConstIso G).hom _ n
          (contToEquivGaloisH PUnit.{u + 1} G n M (punitContCohomEquiv G n M c))) :=
  rfl

/-- Short complex of non-equivariant Galois abelian sheaves attached to a `DiscreteShortExact`
sequence of `G`-modules (`\label{def:sct-spm-nonequiv}`). -/
@[expose] def discreteShortExactToGaloisAbSheafShortComplex {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction G C] [ContinuousSMul G C]
    (S : DiscreteShortExact G A B C) :
    ShortComplex (Sheaf (galoisTopology G) AddCommGrpCat.{u}) :=
  let f₁ : mkGaloisAbRep G A ⟶ mkGaloisAbRep G B :=
    { toLinearMap := S.incl.toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun a ↦ S.incl_equivariant g a }
  let f₂ : mkGaloisAbRep G B ⟶ mkGaloisAbRep G C :=
    { toLinearMap := S.proj.toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun b ↦ S.proj_equivariant g b }
  ShortComplex.mk ((discreteToGaloisAbSheaf G).map f₁) ((discreteToGaloisAbSheaf G).map f₂) (by
    ext T φ
    apply Subtype.ext
    funext t
    exact (S.exact (S.incl (φ.1 t))).mpr ⟨φ.1 t, rfl⟩)

/-- Exactness of `discreteShortExactToGaloisAbSheafShortComplex`
(`\label{thm:sct-spm-nonequiv}`). -/
theorem shortExact_discreteToGaloisAbSheaf {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction G C] [ContinuousSMul G C]
    (S : DiscreteShortExact G A B C) :
    (discreteShortExactToGaloisAbSheafShortComplex G S).ShortExact := by
  let := trivialLeftAction PUnit.{u + 1} G A
  let := trivialLeftAction PUnit.{u + 1} G B
  let := trivialLeftAction PUnit.{u + 1} G C
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G A
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G B
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G C
  let SP : DiscreteShortExact (PUnit.{u + 1} × G) A B C :=
    { incl := S.incl, proj := S.proj
      incl_equivariant := fun p a ↦ S.incl_equivariant p.2 a
      proj_equivariant := fun p b ↦ S.proj_equivariant p.2 b
      incl_injective := S.incl_injective, proj_surjective := S.proj_surjective
      exact := S.exact }
  let E := galoisSheafEquivPUnitCat G AddCommGrpCat.{u}
  let eSC : (discreteShortExactToAbSheafShortComplex PUnit.{u + 1} G SP).map E.inverse ≅
      discreteShortExactToGaloisAbSheafShortComplex G S :=
    ShortComplex.isoMk
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G A)))
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G B)))
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G C)))
      (by ext T φ; apply Subtype.ext; funext t; rfl)
      (by ext T φ; apply Subtype.ext; funext t; rfl)
  exact ShortComplex.shortExact_of_iso eSC
    ((shortExact_discreteToEquivGaloisAbSheaf PUnit.{u + 1} G SP).map_of_exact E.inverse)

/-- Connecting-map compatibility of `contToGaloisH` (`\label{thm:sct-spm-nonequiv}`). -/
theorem contToGaloisH_lcDelta (n : ℕ) {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction G C] [ContinuousSMul G C]
    (S : DiscreteShortExact G A B C)
    (c : continuousCohomology n (ofDiscreteModule ℤ G C)) :
    have : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
    contToGaloisH G (n + 1) A (lcDelta S n c) =
      Sheaf.H.δ (shortExact_discreteToGaloisAbSheaf G S) n (n + 1) rfl
        (contToGaloisH G n C c) := by
  intro _
  let := trivialLeftAction PUnit.{u + 1} G A
  let := trivialLeftAction PUnit.{u + 1} G B
  let := trivialLeftAction PUnit.{u + 1} G C
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G A
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G B
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G C
  let SP : DiscreteShortExact (PUnit.{u + 1} × G) A B C :=
    { incl := S.incl, proj := S.proj
      incl_equivariant := fun p a ↦ S.incl_equivariant p.2 a
      proj_equivariant := fun p b ↦ S.proj_equivariant p.2 b
      incl_injective := S.incl_injective, proj_surjective := S.proj_surjective
      exact := S.exact }
  have : LocallyCompactSpace (PUnit.{u + 1} × G) :=
    locallyCompactSpace_discrete_prod PUnit.{u + 1} G
  let φ₁ : (PUnit.{u + 1} × G) →ₜ* G :=
    { toMonoidHom := (punitProdEquiv G).symm.toMonoidHom
      continuous_toFun := (punitProdEquiv G).symm.continuous }
  let E := galoisSheafEquivPUnitCat G AddCommGrpCat.{u}
  let eSC : (discreteShortExactToAbSheafShortComplex PUnit.{u + 1} G SP).map E.inverse ≅
      discreteShortExactToGaloisAbSheafShortComplex G S :=
    ShortComplex.isoMk
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G A)))
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G B)))
      (E.inverse.mapIso ((discreteToEquivGaloisAbSheaf PUnit.{u + 1} G).mapIso
        (mkDiscreteAbRepPUnitIso G C)))
      (by ext T φ; apply Subtype.ext; funext t; rfl)
      (by ext T φ; apply Subtype.ext; funext t; rfl)
  have h1 := lcDelta_map S SP φ₁ (AddMonoidHom.id A) (AddMonoidHom.id B) (AddMonoidHom.id C)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) n c
  have h2 := contToEquivGaloisH_lcDelta PUnit.{u + 1} G n SP (punitContCohomEquiv G n C c)
  have h3 := Sheaf.H.map_pullback_δ E.inverse (galoisPUnitConstIso G).hom
    (shortExact_discreteToEquivGaloisAbSheaf PUnit.{u + 1} G SP)
    (shortExact_discreteToGaloisAbSheaf G S) eSC.hom n (n + 1) rfl
    (contToEquivGaloisH PUnit.{u + 1} G n C (punitContCohomEquiv G n C c))
  rw [contToGaloisH_apply, contToGaloisH_apply]
  exact (congrArg (fun z ↦ Sheaf.H.map eSC.hom.τ₁ (n + 1)
      (Sheaf.H.pullback E.inverse (galoisPUnitConstIso G).hom _ (n + 1)
        (contToEquivGaloisH PUnit.{u + 1} G (n + 1) A z))) h1).trans <|
    (congrArg (fun z ↦ Sheaf.H.map eSC.hom.τ₁ (n + 1)
      (Sheaf.H.pullback E.inverse (galoisPUnitConstIso G).hom _ (n + 1) z)) h2).trans h3

/-- Strong monoidality of `(galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).functor`
(`\label{lem:sct-spm-punit-monoidal}`). -/
instance instMonoidalGaloisSheafEquivPUnitCatFunctor (Λ : Type u) [CommRing Λ] :
    (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).functor.Monoidal := by
  let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
  let v := forgetEquivGalois PUnit.{u + 1} G
  have : v.IsEquivalence := (galoisSiteEquivPUnit G).isEquivalence_functor
  have : v.IsRightAdjoint := (galoisSiteEquivPUnit G).symm.toAdjunction.isRightAdjoint
  have : RepresentablyFlat v := inferInstance
  have : (v.sheafPushforwardContinuous (ModuleCat.{u} Λ)
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)).IsRightAdjoint :=
    E.toAdjunction.isRightAdjoint
  have hvCov : CoverPreserving (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G) v := by
    refine ⟨fun {T S} hS ↦ ?_⟩
    rw [mem_equivGaloisTopology_iff]
    rw [mem_galoisTopology_iff] at hS
    intro t
    obtain ⟨W, f, w, hf, hw⟩ := hS t
    exact ⟨W, f, w, Sieve.image_mem_functorPushforward v S hf, hw⟩
  have : InitiallySmall.{u} (v ⋙ (equivGaloisPoint PUnit.{u + 1} G).fiber).Elements :=
    initiallySmall_elements_of_essentiallySmall _
  let : (v.sheafPullback (ModuleCat.{u} Λ)
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)).Monoidal :=
    monoidalSheafPullbackOfPoints (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G) Λ v
      hvCov (fun _ : Unit ↦ equivGaloisPoint PUnit.{u + 1} G)
      (fun f hf ↦ isIso_of_isIso_equivGaloisPoint PUnit.{u + 1} G Λ f (hf ()))
  let iPb : v.sheafPullback (ModuleCat.{u} Λ)
        (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G) ≅ E.functor :=
    (v.sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      (galoisTopology G) (equivGaloisTopology PUnit.{u + 1} G)).leftAdjointUniq E.toAdjunction
  exact Functor.Monoidal.transport iPb

/-- Strong monoidality of `(galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse`
(`\label{lem:sct-spm-punit-monoidal}`). -/
instance instMonoidalGaloisSheafEquivPUnitCatInverse (Λ : Type u) [CommRing Λ] :
    (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.Monoidal :=
  (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverseMonoidal

/-- **Mod-`k` Non-Equivariant Continuous-to-Galois `Ext` Isomorphism**
(`\label{thm:sct-spm-modext}`):
`H^n_cont(G, M) ≃+ Ext^n_{galoisTopology G}(𝟙_, discreteToGaloisSheaf M)`. -/
def contToGaloisModExt (k : ℕ) [NeZero k] (n : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) G) :
    continuousCohomology n (ofDiscreteModule ℤ G M.V) ≃+
      Ext.{u} (𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} (ZModULift.{u} k))))
        ((discreteToGaloisSheaf G (ZModULift.{u} k)).obj M) n := by
  let Λ := ZModULift.{u} k
  let eCont := punitContCohomEquiv G n M.V
  let MP := (discreteRepPUnitEquiv G Λ).functor.obj M
  let eEquiv := contToEquivGaloisModExt PUnit.{u + 1} G k n MP
  let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
  let eUnit : E.inverse.obj (𝟙_ (Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ))) ≅
      𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) :=
    (Functor.Monoidal.εIso E.inverse).symm
  let eExt : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ)))
        ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP) n ≃+
      Ext.{u} (𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)))
        (E.inverse.obj ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP)) n :=
    { toFun := fun α ↦ (Ext.mk₀ eUnit.inv).comp (α.mapExactFunctor E.inverse) (zero_add n)
      invFun := fun β ↦
        (Ext.mk₀ (E.counitIso.inv.app (𝟙_ _))).comp
          (((Ext.mk₀ (E.functor.map eUnit.hom)).comp
              (β.mapExactFunctor E.functor) (zero_add n)).comp
            (Ext.mk₀ (E.counitIso.hom.app _)) (add_zero n)) (zero_add n)
      left_inv := fun α ↦ by
        dsimp only
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
          ← Ext.comp_assoc (Ext.mk₀ (E.functor.map eUnit.hom)) (Ext.mk₀ (E.functor.map eUnit.inv))
            ((α.mapExactFunctor E.inverse).mapExactFunctor E.functor) (zero_add 0) (zero_add n)
            (zero_add n),
          Ext.mk₀_comp_mk₀, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Ext.mk₀_id_comp, ← Ext.comp_mapExactFunctor,
          Ext.mapExactFunctor_comp_mk₀_natTransApp α E.counitIso.hom, Ext.id_mapExactFunctor,
          ← Ext.comp_assoc (Ext.mk₀ (E.counitIso.inv.app (𝟙_ _)))
            (Ext.mk₀ (E.counitIso.hom.app (𝟙_ _))) α (zero_add 0) (zero_add n) (zero_add n),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Ext.mk₀_id_comp]
      right_inv := fun β ↦ by
        dsimp only
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
          Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
          ← Ext.comp_mapExactFunctor β E.functor E.inverse]
        have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β E.unitIso.inv
        rw [Ext.id_mapExactFunctor] at hnat
        have htri1 : E.inverse.map (E.counitIso.hom.app
              ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP)) =
            E.unitIso.inv.app
              (E.inverse.obj ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP)) := by
          rw [← cancel_epi (E.unitIso.hom.app _), Iso.hom_inv_id_app]
          exact E.toAdjunction.right_triangle_components _
        rw [htri1, Ext.comp_assoc_of_third_deg_zero, hnat]
        rw [← Ext.comp_assoc (Ext.mk₀ _) (Ext.mk₀ _) β (zero_add 0) (zero_add n) (zero_add n),
          ← Ext.comp_assoc (Ext.mk₀ _) (Ext.mk₀ _) _ (zero_add 0) (zero_add n) (zero_add n),
          ← Ext.comp_assoc _ _ β (zero_add 0) (zero_add n) (zero_add n),
          Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
        have htri0 : (eUnit.inv ≫ E.inverse.map (E.counitIso.inv.app (𝟙_ _))) ≫
            (E.inverse.map (E.functor.map eUnit.hom) ≫ E.unitIso.inv.app (𝟙_ _)) = 𝟙 _ := by
          have hnatUnit : E.inverse.map (E.functor.map eUnit.hom) ≫ E.unitIso.inv.app (𝟙_ _) =
              E.unitIso.inv.app (E.inverse.obj (𝟙_ _)) ≫ eUnit.hom :=
            E.unitIso.inv.naturality eUnit.hom
          have htriU : E.inverse.map (E.counitIso.inv.app (𝟙_ _)) ≫
              E.unitIso.inv.app (E.inverse.obj (𝟙_ _)) = 𝟙 (E.inverse.obj (𝟙_ _)) := by
            rw [← cancel_mono (E.unitIso.hom.app (E.inverse.obj (𝟙_ _))), Category.assoc,
              Iso.inv_hom_id_app]
            dsimp only [Functor.comp_obj, Functor.id_obj]
            rw [Category.comp_id, Category.id_comp,
              ← cancel_mono (E.inverse.map (E.counitIso.hom.app (𝟙_ _))),
              ← E.inverse.map_comp, Iso.inv_hom_id_app]
            dsimp only [Functor.id_obj]
            rw [CategoryTheory.Functor.map_id]
            exact (E.toAdjunction.right_triangle_components (𝟙_ _)).symm
          rw [hnatUnit, Category.assoc, ← Category.assoc (E.inverse.map (E.counitIso.inv.app _)),
            htriU]
          dsimp only [Functor.id_obj]
          rw [Category.id_comp, Iso.inv_hom_id]
        rw [htri0, Ext.mk₀_id_comp]
      map_add' := fun α₁ α₂ ↦
        (congrArg ((Ext.mk₀ eUnit.inv).comp · (zero_add n))
          (map_add (E.inverse.mapExtAddHom _ _ n) α₁ α₂)).trans (Ext.comp_add _ _ _ _) }
  exact (eCont.trans eEquiv).trans eExt

/-- Explicit evaluation formula for `contToGaloisModExt` (`\label{thm:sct-spm-modext}`). -/
theorem contToGaloisModExt_apply (k : ℕ) [NeZero k] (n : ℕ)
    (M : DiscreteRep.{u, u, u} (ZModULift.{u} k) G)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M.V)) :
    let Λ := ZModULift.{u} k
    let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
    let MP := (discreteRepPUnitEquiv G Λ).functor.obj M
    contToGaloisModExt G k n M x =
      (Ext.mk₀ (Functor.LaxMonoidal.ε E.inverse)).comp
        ((contToEquivGaloisModExt PUnit.{u + 1} G k n MP
          (punitContCohomEquiv G n M.V x)).mapExactFunctor E.inverse) (zero_add n) := by
  intro Λ E MP
  change (Ext.mk₀ ((Functor.Monoidal.εIso E.inverse).symm.inv)).comp
      ((contToEquivGaloisModExt PUnit.{u + 1} G k n MP
        (punitContCohomEquiv G n M.V x)).mapExactFunctor E.inverse) (zero_add n) = _
  rw [Iso.symm_inv, Functor.Monoidal.εIso_hom]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma hom_ext_of_galoisPoint (Λ : Type u) [CommRing Λ]
    {F₁ F₂ : Sheaf (galoisTopology G) (ModuleCat.{u} Λ)} {f g : F₁ ⟶ F₂}
    (h : ((galoisPoint G).sheafFiber (A := ModuleCat.{u} Λ)).map f =
      ((galoisPoint G).sheafFiber (A := ModuleCat.{u} Λ)).map g) : f = g := by
  have : (galoisTopology G).HasSheafCompose (forget (ModuleCat.{u} Λ)) :=
    hasSheafCompose_of_preservesMulticospan _ _
  have hF := (isConservativeFamilyOfPoints_galoisPoint G).jointlyFaithful (ModuleCat.{u} Λ)
  exact hF.map_injective fun Φ ↦ by
    have hΦ : galoisPoint G = Φ.obj := (ObjectProperty.singleton_iff _ _).mp Φ.property
    rw [← hΦ]
    exact h

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma additive_galoisPoint_sheafFiber (Λ : Type u) [CommRing Λ] :
    ((galoisPoint G).sheafFiber (A := ModuleCat.{u} Λ)).Additive where
  map_add {F₁ F₂} f g := by
    apply (galoisPoint G).presheafFiber_hom_ext
    intro T x
    change (galoisPoint G).toPresheafFiber T x F₁.obj ≫
        (galoisPoint G).presheafFiber.map (f.hom + g.hom) =
      (galoisPoint G).toPresheafFiber T x F₁.obj ≫
        ((galoisPoint G).presheafFiber.map f.hom + (galoisPoint G).presheafFiber.map g.hom)
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add,
      GrothendieckTopology.Point.toPresheafFiber_naturality,
      GrothendieckTopology.Point.toPresheafFiber_naturality]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma linear_galoisPoint_sheafFiber (Λ : Type u) [CommRing Λ] :
    have := additive_galoisPoint_sheafFiber G Λ
    ((galoisPoint G).sheafFiber (A := ModuleCat.{u} Λ)).Linear Λ := by
  have := additive_galoisPoint_sheafFiber G Λ
  refine ⟨fun {F₁ F₂} f r ↦ ?_⟩
  apply (galoisPoint G).presheafFiber_hom_ext
  intro T x
  change (galoisPoint G).toPresheafFiber T x F₁.obj ≫
      (galoisPoint G).presheafFiber.map (r • f.hom) =
    (galoisPoint G).toPresheafFiber T x F₁.obj ≫
      (r • (galoisPoint G).presheafFiber.map f.hom)
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_smul,
    Linear.smul_comp, Linear.comp_smul, GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- `MonoidalPreadditive` structure on `Sheaf (galoisTopology G) (ModuleCat.{u} Λ)` via
the conservative topos point `galoisPoint G` (`\label{lem:sct-spm-punit-monoidal}`). -/
instance monoidalPreadditive_sheaf_galoisTopology (Λ : Type u) [CommRing Λ] :
    MonoidalPreadditive (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) := by
  have := additive_galoisPoint_sheafFiber G Λ
  exact
    { whiskerLeft_zero := fun {F G₁ G₂} ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerLeft, Functor.map_zero, Functor.map_zero,
          MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero])
      zero_whiskerRight := fun {F₁ F₂ G₁} ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerRight, Functor.map_zero, Functor.map_zero,
          MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero])
      whiskerLeft_add := fun {F G₁ G₂} f g ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerLeft, Functor.map_add, Functor.map_add,
          MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
          Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft])
      add_whiskerRight := fun {F₁ F₂ G₁} f g ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerRight, Functor.map_add, Functor.map_add,
          MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
          Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]) }

/-- `MonoidalLinear Λ` structure on `Sheaf (galoisTopology G) (ModuleCat.{u} Λ)` via
`galoisPoint G` (`\label{lem:sct-spm-punit-monoidal}`). -/
instance monoidalLinear_sheaf_galoisTopology (Λ : Type u) [CommRing Λ] :
    MonoidalLinear Λ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ)) := by
  have := additive_galoisPoint_sheafFiber G Λ
  have := linear_galoisPoint_sheafFiber G Λ
  exact
    { whiskerLeft_smul := fun F {G₁ G₂} r f ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerLeft, Functor.map_smul, Functor.map_smul,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          Functor.Monoidal.map_whiskerLeft])
      smul_whiskerRight := fun r {F₁ F₂} f G₁ ↦ hom_ext_of_galoisPoint G Λ (by
        rw [Functor.Monoidal.map_whiskerRight, Functor.map_smul, Functor.map_smul,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
          Functor.Monoidal.map_whiskerRight]) }

/-- Natural isomorphism comparing `tensorLeft` on `Sheaf (galoisTopology G) (ModuleCat Λ)` with
`tensorLeft` on `Sheaf (equivGaloisTopology PUnit G) (ModuleCat Λ)` via `galoisSheafEquivPUnitCat`
(`\label{lem:sct-spm-punit-monoidal}`). -/
private def tensorLeftGaloisPUnitIso (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    (M₁ : DiscreteRep.{u, u, u} Λ G) :
    let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
    let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
    tensorLeft ((discreteToGaloisSheaf G Λ).obj M₁) ≅
      E.functor ⋙ tensorLeft ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP₁) ⋙
        E.inverse := by
  let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
  let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
  exact NatIso.ofComponents
    (fun X ↦ tensorIso (Iso.refl _) (E.unitIso.app X) ≪≫ Functor.Monoidal.μIso E.inverse _ _)
    (fun f ↦ by
      change (E.inverse.obj ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP₁) ◁ f) ≫
          (𝟙 _ ⊗ₘ E.unitIso.hom.app _) ≫ Functor.LaxMonoidal.μ E.inverse _ _ =
        ((𝟙 _ ⊗ₘ E.unitIso.hom.app _) ≫ Functor.LaxMonoidal.μ E.inverse _ _) ≫
          E.inverse.map (_ ◁ E.functor.map f)
      rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right,
        ← Category.assoc, ← Category.assoc, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      exact congrArg (fun g ↦ (𝟙 _ ⊗ₘ g) ≫ _) (E.unitIso.hom.naturality f))

/-- Flat discrete `G`-modules have finite-limit-preserving `tensorLeft` on
`Sheaf (galoisTopology G) (ModuleCat Λ)` (`\label{lem:sct-spm-punit-monoidal}`). -/
instance preservesFiniteLimits_tensorLeft_galois (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    (M₁ : DiscreteRep.{u, u, u} Λ G)
    [hFlat : Module.Flat Λ M₁.V] :
    PreservesFiniteLimits (tensorLeft ((discreteToGaloisSheaf G Λ).obj M₁)) := by
  let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
  have : Module.Flat Λ MP₁.V := hFlat
  have : PreservesFiniteLimits (tensorLeft ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj
      MP₁)) := preservesFiniteLimits_tensorLeft_discrete PUnit.{u + 1} G Λ MP₁
  exact preservesFiniteLimits_of_natIso (tensorLeftGaloisPUnitIso G Λ M₁).symm

/-- Flat discrete `G`-modules have finite-colimit-preserving `tensorLeft` on
`Sheaf (galoisTopology G) (ModuleCat Λ)` (`\label{lem:sct-spm-punit-monoidal}`). -/
instance preservesFiniteColimits_tensorLeft_galois (Λ : Type u) [CommRing Λ] [TopologicalSpace Λ]
    (M₁ : DiscreteRep.{u, u, u} Λ G)
    [hFlat : Module.Flat Λ M₁.V] :
    PreservesFiniteColimits (tensorLeft ((discreteToGaloisSheaf G Λ).obj M₁)) := by
  let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
  have : Module.Flat Λ MP₁.V := hFlat
  have : PreservesFiniteColimits (tensorLeft ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj
      MP₁)) := preservesFiniteColimits_tensorLeft_discrete PUnit.{u + 1} G Λ MP₁
  exact preservesFiniteColimits_of_natIso (tensorLeftGaloisPUnitIso G Λ M₁).symm

/-- Continuous `TopPairing` attached to an equivariant `ZModULift.{u} k`-bilinear pairing of
discrete `G`-representations (`\label{thm:sct-spm-cup-even}`). -/
@[expose] def linearPairingToTopPairing (k : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) G}
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : G) (u : M₁.V) (v : M₂.V), μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v)) :
    TopPairing (ofDiscreteModule ℤ G M₁.V) (ofDiscreteModule ℤ G M₂.V)
      (ofDiscreteModule ℤ G M₃.V) :=
  ofDiscreteModulePairing
    (AddMonoidHom.mk' (fun u : M₁.V ↦ (μ u).toAddMonoidHom)
      fun u₁ u₂ ↦ AddMonoidHom.ext fun v ↦
        congrArg (fun f : M₂.V →ₗ[ZModULift.{u} k] M₃.V ↦ f v) (μ.map_add u₁ u₂))
    (fun g u v ↦ hμ g u v)

/-- Sheaf morphism on `Sheaf (galoisTopology G) (ModuleCat (ZModULift k))` induced by an
equivariant `ZModULift.{u} k`-bilinear pairing (`\label{thm:sct-spm-cup-even}`). -/
@[expose] def galoisPairingSheafHom (k : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) G}
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : G) (u : M₁.V) (v : M₂.V), μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v)) :
    (discreteToGaloisSheaf G (ZModULift.{u} k)).obj M₁ ⊗
        (discreteToGaloisSheaf G (ZModULift.{u} k)).obj M₂ ⟶
      (discreteToGaloisSheaf G (ZModULift.{u} k)).obj M₃ :=
  let Λ := ZModULift.{u} k
  let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
  let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
  let MP₂ := (discreteRepPUnitEquiv G Λ).functor.obj M₂
  let MP₃ := (discreteRepPUnitEquiv G Λ).functor.obj M₃
  let μRep : discreteTensor PUnit.{u + 1} G Λ MP₁ MP₂ ⟶ MP₃ :=
    { toLinearMap := TensorProduct.lift μ
      isIntertwining' := fun p ↦ TensorProduct.ext' fun u v ↦ hμ p.2 u v }
  Functor.LaxMonoidal.μ E.inverse _ _ ≫
    E.inverse.map ((discreteToEquivGaloisSheafTensorIso PUnit.{u + 1} G Λ MP₁ MP₂).hom ≫
      (discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).map μRep)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma punitContCohomEquiv_cup (k : ℕ) (p q : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) G}
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : G) (u : M₁.V) (v : M₂.V), μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v))
    (x : continuousCohomology p (ofDiscreteModule ℤ G M₁.V))
    (y : continuousCohomology q (ofDiscreteModule ℤ G M₂.V)) :
    let Λ := ZModULift.{u} k
    let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
    let MP₂ := (discreteRepPUnitEquiv G Λ).functor.obj M₂
    let MP₃ := (discreteRepPUnitEquiv G Λ).functor.obj M₃
    let PμP : TopPairing (ofDiscreteModule ℤ (PUnit.{u + 1} × G) MP₁.V)
        (ofDiscreteModule ℤ (PUnit.{u + 1} × G) MP₂.V)
        (ofDiscreteModule ℤ (PUnit.{u + 1} × G) MP₃.V) :=
      ofDiscreteModulePairing
        (AddMonoidHom.mk' (fun u : MP₁.V ↦ (μ u).toAddMonoidHom)
          fun u₁ u₂ ↦ AddMonoidHom.ext fun v ↦
            congrArg (fun f : M₂.V →ₗ[Λ] M₃.V ↦ f v) (μ.map_add u₁ u₂))
        (fun pt u v ↦ hμ pt.2 u v)
    punitContCohomEquiv G (p + q) M₃.V
        ((linearPairingToTopPairing G k μ hμ).cup p q x y) =
      PμP.cup p q (punitContCohomEquiv G p M₁.V x) (punitContCohomEquiv G q M₂.V y) := by
  intro Λ MP₁ MP₂ MP₃ PμP
  let := trivialLeftAction PUnit.{u + 1} G M₁.V
  let := trivialLeftAction PUnit.{u + 1} G M₂.V
  let := trivialLeftAction PUnit.{u + 1} G M₃.V
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M₁.V
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M₂.V
  have := continuousSMul_trivialLeftAction PUnit.{u + 1} G M₃.V
  rw [punitContCohomEquiv_apply, punitContCohomEquiv_apply, punitContCohomEquiv_apply]
  refine (linearPairingToTopPairing G k μ hμ).cup_map PμP (punitProjHom G)
    (punitRepMap G M₁.V) (punitRepMap G M₂.V) (punitRepMap G M₃.V) (fun u v ↦ ?_) p q x y
  let u' : M₁.V := u
  let v' : M₂.V := v
  let bμ : M₁.V →+ M₂.V →+ M₃.V :=
    AddMonoidHom.mk' (fun a : M₁.V ↦ (μ a).toAddMonoidHom)
      fun u₁ u₂ ↦ AddMonoidHom.ext fun b ↦
        congrArg (fun f : M₂.V →ₗ[Λ] M₃.V ↦ f b) (μ.map_add u₁ u₂)
  have hb1 : (linearPairingToTopPairing G k μ hμ).bil u' v' = bμ u' v' :=
    ofDiscreteModulePairing_bil_apply bμ (fun g a b ↦ hμ g a b) u' v'
  have hf3 : (punitRepMap G M₃.V).hom (bμ u' v') = bμ u' v' :=
    ofDiscreteModulePair_hom_apply _ _ _ (bμ u' v')
  have hf1 : (punitRepMap G M₁.V).hom u' = u' := ofDiscreteModulePair_hom_apply _ _ _ u'
  have hf2 : (punitRepMap G M₂.V).hom v' = v' := ofDiscreteModulePair_hom_apply _ _ _ v'
  have hb2 : PμP.bil u' v' = bμ u' v' :=
    ofDiscreteModulePairing_bil_apply bμ (fun pt a b ↦ hμ pt.2 a b) u' v'
  change (punitRepMap G M₃.V).hom ((linearPairingToTopPairing G k μ hμ).bil u' v') =
    PμP.bil ((punitRepMap G M₁.V).hom u') ((punitRepMap G M₂.V).hom v')
  exact (congrArg (punitRepMap G M₃.V).hom hb1).trans
    (hf3.trans (hb2.symm.trans (congrArg₂ (fun a b ↦ PμP.bil a b) hf1.symm hf2.symm)))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma yonedaExtCup_galoisPUnit_push (Λ : Type u) [CommRing Λ]
    {F₁ F₂ F₃ : Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ)}
    {G₁ G₂ G₃ : Sheaf (galoisTopology G) (ModuleCat.{u} Λ)}
    (hG₁ : G₁ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₁)
    (hG₂ : G₂ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₂)
    (hG₃ : G₃ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₃)
    (ψ : F₁ ⊗ F₂ ⟶ F₃)
    (ψ' : G₁ ⊗ G₂ ⟶ G₃)
    (hψ : ∀ (e₁ : G₁ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₁)
        (e₂ : G₂ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₂)
        (e₃ : G₃ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₃),
      e₁ ▸ e₂ ▸ e₃ ▸ ψ' =
        Functor.LaxMonoidal.μ (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse F₁ F₂ ≫
          (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.map ψ)
    [PreservesFiniteLimits (tensorLeft F₁)] [PreservesFiniteColimits (tensorLeft F₁)]
    [PreservesFiniteLimits (tensorLeft G₁)] [PreservesFiniteColimits (tensorLeft G₁)]
    {p q r : ℕ} (h : p + q = r)
    (α₁ : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ))) F₁ p)
    (α₂ : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ))) F₂ q)
    (β₁ : Ext.{u} (𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ))) G₁ p)
    (β₂ : Ext.{u} (𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ))) G₂ q)
    (hβ₁ : ∀ (e₁ : G₁ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₁),
      e₁ ▸ β₁ =
        (Ext.mk₀ (Functor.LaxMonoidal.ε
            (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse)).comp
          (α₁.mapExactFunctor (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse) (zero_add p))
    (hβ₂ : ∀ (e₂ : G₂ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₂),
      e₂ ▸ β₂ =
        (Ext.mk₀ (Functor.LaxMonoidal.ε
            (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse)).comp
          (α₂.mapExactFunctor (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse) (zero_add q))
    (γ : Ext.{u} (𝟙_ (Sheaf (equivGaloisTopology PUnit.{u + 1} G) (ModuleCat.{u} Λ))) F₃ r)
    (hγ : γ = (yonedaExtCup Λ F₁ F₂ h α₁ α₂).comp (Ext.mk₀ ψ) (add_zero r))
    (δ : Ext.{u} (𝟙_ (Sheaf (galoisTopology G) (ModuleCat.{u} Λ))) G₃ r)
    (hδ : ∀ (e₃ : G₃ = (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse.obj F₃),
      e₃ ▸ δ =
        (Ext.mk₀ (Functor.LaxMonoidal.ε
            (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse)).comp
          (γ.mapExactFunctor (galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)).inverse) (zero_add r)) :
    δ = (yonedaExtCup Λ G₁ G₂ h β₁ β₂).comp (Ext.mk₀ ψ') (add_zero r) := by
  subst hG₁ hG₂ hG₃ hγ
  have hψ' := hψ rfl rfl rfl
  have hβ₁' := hβ₁ rfl
  have hβ₂' := hβ₂ rfl
  have hδ' := hδ rfl
  subst hψ' hβ₁' hβ₂' hδ'
  let E := galoisSheafEquivPUnitCat G (ModuleCat.{u} Λ)
  have hMon := yonedaExtCup_mapExactFunctor Λ E.inverse F₁ F₂ h α₁ α₂
  have hFactor : E.inverse.map ψ =
      Functor.OplaxMonoidal.δ E.inverse F₁ F₂ ≫
        (Functor.LaxMonoidal.μ E.inverse F₁ F₂ ≫ E.inverse.map ψ) := by
    rw [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp]
  conv_lhs =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hFactor, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc ((yonedaExtCup Λ F₁ F₂ h α₁ α₂).mapExactFunctor E.inverse)
        (Ext.mk₀ (Functor.OplaxMonoidal.δ E.inverse F₁ F₂))
        (Ext.mk₀ (Functor.LaxMonoidal.μ E.inverse F₁ F₂ ≫ E.inverse.map ψ))
        (add_zero r) (add_zero 0) (add_zero r),
      ← Ext.comp_assoc (Ext.mk₀ (Functor.LaxMonoidal.ε E.inverse))
        (((yonedaExtCup Λ F₁ F₂ h α₁ α₂).mapExactFunctor E.inverse).comp
          (Ext.mk₀ (Functor.OplaxMonoidal.δ E.inverse F₁ F₂)) (add_zero r))
        (Ext.mk₀ (Functor.LaxMonoidal.μ E.inverse F₁ F₂ ≫ E.inverse.map ψ))
        (zero_add r) (add_zero r) (by lia),
      hMon]

private lemma contToGaloisModExt_cup_equivStep (k : ℕ) [NeZero k] (a b : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) G}
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : G) (u : M₁.V) (v : M₂.V), μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v))
    (x : continuousCohomology (2 * a) (ofDiscreteModule ℤ G M₁.V))
    (y : continuousCohomology (2 * b) (ofDiscreteModule ℤ G M₂.V)) :
    let Λ := ZModULift.{u} k
    let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
    let MP₂ := (discreteRepPUnitEquiv G Λ).functor.obj M₂
    let MP₃ := (discreteRepPUnitEquiv G Λ).functor.obj M₃
    let : Module.Flat Λ MP₁.V := hFlat
    let μRep : discreteTensor PUnit.{u + 1} G Λ MP₁ MP₂ ⟶ MP₃ :=
      { toLinearMap := TensorProduct.lift μ
        isIntertwining' := fun p ↦ TensorProduct.ext' fun u v ↦ hμ p.2 u v }
    contToEquivGaloisModExt PUnit.{u + 1} G k (2 * a + 2 * b) MP₃
        (punitContCohomEquiv G (2 * a + 2 * b) M₃.V
          ((linearPairingToTopPairing G k μ hμ).cup (2 * a) (2 * b) x y)) =
      (yonedaExtCup Λ ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP₁)
          ((discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).obj MP₂) rfl
          (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * a) MP₁
            (punitContCohomEquiv G (2 * a) M₁.V x))
          (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * b) MP₂
            (punitContCohomEquiv G (2 * b) M₂.V y))).comp
        (Ext.mk₀ ((discreteToEquivGaloisSheafTensorIso PUnit.{u + 1} G Λ MP₁ MP₂).hom ≫
          (discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).map μRep))
        (add_zero (2 * a + 2 * b)) := by
  intro Λ MP₁ MP₂ MP₃ μRep
  have h1 := punitContCohomEquiv_cup G k (2 * a) (2 * b) μ hμ x y
  have h2 := contToEquivGaloisModExt_cup_even PUnit.{u + 1} G k a b (M₁ := MP₁) (M₂ := MP₂)
    (M₃ := MP₃) hFlat μ (fun p u v ↦ hμ p.2 u v)
    (punitContCohomEquiv G (2 * a) M₁.V x) (punitContCohomEquiv G (2 * b) M₂.V y)
  exact (congrArg (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * a + 2 * b) MP₃) h1).trans h2

/-- **Sign-Free Even-Degree Non-Equivariant Yoneda Cup-Product Compatibility**
(`\label{thm:sct-spm-cup-even}`): for any equivariant `ZModULift.{u} k`-bilinear pairing
`μ : M₁ →ₗ M₂ →ₗ M₃` with `M₁` flat and any even degrees `(2a, 2b)`, `contToGaloisModExt` sends
the continuous cup product to the Yoneda `Ext` cup product on `Sheaf (galoisTopology G) _`. -/
theorem contToGaloisModExt_cup_even (k : ℕ) [NeZero k] (a b : ℕ)
    {M₁ M₂ M₃ : DiscreteRep.{u, u, u} (ZModULift.{u} k) G}
    (hFlat : @Module.Flat (ZModULift.{u} k) M₁.V _ M₁.addCommGroup.toAddCommMonoid M₁.module)
    (μ : M₁.V →ₗ[ZModULift.{u} k] M₂.V →ₗ[ZModULift.{u} k] M₃.V)
    (hμ : ∀ (g : G) (u : M₁.V) (v : M₂.V), μ (M₁.ρ g u) (M₂.ρ g v) = M₃.ρ g (μ u v))
    (x : continuousCohomology (2 * a) (ofDiscreteModule ℤ G M₁.V))
    (y : continuousCohomology (2 * b) (ofDiscreteModule ℤ G M₂.V)) :
    let : Module.Flat (ZModULift.{u} k) M₁.V := hFlat
    contToGaloisModExt G k (2 * a + 2 * b) M₃
        ((linearPairingToTopPairing G k μ hμ).cup (2 * a) (2 * b) x y) =
      (yonedaExtCup (ZModULift.{u} k)
          ((discreteToGaloisSheaf G (ZModULift.{u} k)).obj M₁)
          ((discreteToGaloisSheaf G (ZModULift.{u} k)).obj M₂)
          rfl (contToGaloisModExt G k (2 * a) M₁ x)
          (contToGaloisModExt G k (2 * b) M₂ y)).comp
        (Ext.mk₀ (galoisPairingSheafHom G k μ hμ))
        (add_zero (2 * a + 2 * b)) := by
  let Λ := ZModULift.{u} k
  have : Module.Flat Λ M₁.V := hFlat
  let MP₁ := (discreteRepPUnitEquiv G Λ).functor.obj M₁
  let MP₂ := (discreteRepPUnitEquiv G Λ).functor.obj M₂
  let MP₃ := (discreteRepPUnitEquiv G Λ).functor.obj M₃
  have : Module.Flat Λ MP₁.V := hFlat
  let μRep : discreteTensor PUnit.{u + 1} G Λ MP₁ MP₂ ⟶ MP₃ :=
    { toLinearMap := TensorProduct.lift μ
      isIntertwining' := fun p ↦ TensorProduct.ext' fun u v ↦ hμ p.2 u v }
  let ψ := (discreteToEquivGaloisSheafTensorIso PUnit.{u + 1} G Λ MP₁ MP₂).hom ≫
    (discreteToEquivGaloisSheaf PUnit.{u + 1} G Λ).map μRep
  exact yonedaExtCup_galoisPUnit_push G Λ
    (G₁ := (discreteToGaloisSheaf G Λ).obj M₁)
    (G₂ := (discreteToGaloisSheaf G Λ).obj M₂)
    (G₃ := (discreteToGaloisSheaf G Λ).obj M₃)
    rfl rfl rfl ψ (galoisPairingSheafHom G k μ hμ)
    (fun _ _ _ ↦ rfl) rfl
    (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * a) MP₁ (punitContCohomEquiv G (2 * a) M₁.V x))
    (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * b) MP₂ (punitContCohomEquiv G (2 * b) M₂.V y))
    (contToGaloisModExt G k (2 * a) M₁ x) (contToGaloisModExt G k (2 * b) M₂ y)
    (fun _ ↦ contToGaloisModExt_apply G k (2 * a) M₁ x)
    (fun _ ↦ contToGaloisModExt_apply G k (2 * b) M₂ y)
    (contToEquivGaloisModExt PUnit.{u + 1} G k (2 * a + 2 * b) MP₃
      (punitContCohomEquiv G (2 * a + 2 * b) M₃.V
        ((linearPairingToTopPairing G k μ hμ).cup (2 * a) (2 * b) x y)))
    (contToGaloisModExt_cup_equivStep G k a b hFlat μ hμ x y)
    (contToGaloisModExt G k (2 * a + 2 * b) M₃
      ((linearPairingToTopPairing G k μ hμ).cup (2 * a) (2 * b) x y))
    (fun _ ↦ contToGaloisModExt_apply G k (2 * a + 2 * b) M₃ _)

end NonEquivariantComparison

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.NonEquivGalois
