/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.HigherDirectImage
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Unconditional Étale Derived Base Change and Étale Locality of Proper Base Change

For any étale morphism $j : V \to X$, we show that small étale pullback $j^*_{\mathrm{ét}}$ on
abelian étale sheaves preserves injective objects by identifying the restriction of a skyscraper
sheaf at a geometric point $s : \mathrm{Spec}(\Omega) \to X$ with the product of skyscraper sheaves
indexed by lifts $t : \mathrm{Spec}(\Omega) \to V$ over $s$. Combined with `AcyclicDerivedComp`,
every cartesian square with étale horizontal arrows induces unconditional derived and higher
direct image base-change isomorphisms
$$j^*_{\mathrm{ét}} \circ R\pi_* \cong R\pi_{V,*} \circ (j')^*_{\mathrm{ét}}, \qquad
j^*_{\mathrm{ét}}(R^q \pi_* F) \cong R^q \pi_{V,*}((j')^*_{\mathrm{ét}} F)$$
compatible with cup-product splitting morphisms, whence `HasProjProperBaseChange` is étale-local
(and in particular Zariski-local) on the base scheme. All proofs use standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `etaleRestrictFiberEquiv`, `injective_smallEtalePullback_of_etale`: preservation of injectives
  under small étale pullback along an étale morphism.
* `etaleBaseChangeSiteIso`, `etaleRestrictSiteAdj`, `etaleRestrictAdj`,
  `etaleRestrictIsoPullback`, `smallEtalePushforwardPullbackBaseChangeIso`,
  `smallEtaleDerivedBaseChangeIso`, `smallEtaleHigherDirectImageBaseChangeIso`,
  `smallEtaleHigherDirectImageBaseChangeIso_cup_comm`, `smallEtalePullbackStalkIsoAb`:
  unconditional étale derived, higher direct image, and geometric-stalk base change.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Exposé VII & VIII, LNM **270**, 1972.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. II & Ch. III.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Abelian Opposite AlgebraicGeometry Scheme
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.DerivedPlusAdj
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AcyclicDerivedComp
  PaperLib
open scoped PaperLib

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange

universe u

private abbrev Ab := AddCommGrpCat.{u}

private abbrev S2P := @sheafToPresheaf

/-! ### 1. Étale Pullback Preserves Injective Abelian Étale Sheaves -/

section EtalePullbackInjective

/-- Natural fiber bijection for restricting the geometric point `s : Spec Ω ⟶ X` along an étale
morphism `j : V ⟶ X`: lifts of `s` to `W ⟶ V ⟶ X` correspond bijectively to pairs `(t, u)`
where `t : Spec Ω ⟶ V` lifts `s` and `u` lifts `t` to `W`. -/
@[expose] def etaleRestrictFiberEquiv {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (W : V.Etale) :
    (Scheme.pointSmallEtale s).fiber.obj
        ((Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)).obj
          W) ≃
      Σ (t : { t : Spec (.of Ω) ⟶ V // t ≫ j = s }),
        (Scheme.pointSmallEtale t.1).fiber.obj W where
  toFun f := ⟨⟨f.left ≫ W.hom, (assoc _ _ _).trans (Over.w f)⟩, Over.homMk f.left rfl⟩
  invFun p := Over.homMk p.2.left
    ((assoc _ _ _).symm.trans ((congrArg (· ≫ j) (Over.w p.2)).trans p.1.2))
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv p := by
    rcases p with ⟨⟨t, ht⟩, g⟩
    have hrec : ∀ {t₁ t₂ : { q : Spec (.of Ω) ⟶ V // q ≫ j = s }} (he : t₁ = t₂)
        (a : (Scheme.pointSmallEtale t₁.1).fiber.obj W)
        (b : (Scheme.pointSmallEtale t₂.1).fiber.obj W),
        a.left = b.left →
        (⟨t₁, a⟩ : Σ q : { q : Spec (.of Ω) ⟶ V // q ≫ j = s },
          (Scheme.pointSmallEtale q.1).fiber.obj W) = ⟨t₂, b⟩ := by
      rintro t₁ _ rfl a b hab; exact congrArg (Sigma.mk t₁) (Over.OverMorphism.ext hab)
    exact hrec (Subtype.ext (Over.w g)) _ _ rfl

/-- Underlying morphism of `(etaleRestrictFiberEquiv j s W).symm p`. -/
@[simp] lemma etaleRestrictFiberEquiv_symm_left {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (W : V.Etale)
    (p : Σ (t : { t : Spec (.of Ω) ⟶ V // t ≫ j = s }),
      (Scheme.pointSmallEtale t.1).fiber.obj W) :
    ((etaleRestrictFiberEquiv j s W).symm p).left = p.2.left := rfl

lemma etaleRestrictFiberEquiv_symm_naturality {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {W₁ W₂ : V.Etale} (ψ : W₁ ⟶ W₂) (t : { t : Spec (.of Ω) ⟶ V // t ≫ j = s })
    (u : (Scheme.pointSmallEtale t.1).fiber.obj W₁) :
    (Scheme.pointSmallEtale s).fiber.map
        ((Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)).map ψ)
        ((etaleRestrictFiberEquiv j s W₁).symm ⟨t, u⟩) =
      (etaleRestrictFiberEquiv j s W₂).symm
        ⟨t, (Scheme.pointSmallEtale t.1).fiber.map ψ u⟩ :=
  Over.OverMorphism.ext rfl

private lemma etaleRestrictFiberEquiv_naturality {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {W₁ W₂ : V.Etale} (ψ : W₁ ⟶ W₂)
    (v : (Scheme.pointSmallEtale s).fiber.obj
      ((Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)).obj
        W₁)) :
    etaleRestrictFiberEquiv j s W₂
        ((Scheme.pointSmallEtale s).fiber.map
          ((Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)).map
            ψ) v) =
      ⟨(etaleRestrictFiberEquiv j s W₁ v).1,
        (Scheme.pointSmallEtale (etaleRestrictFiberEquiv j s W₁ v).1.1).fiber.map ψ
          (etaleRestrictFiberEquiv j s W₁ v).2⟩ := by
  apply (etaleRestrictFiberEquiv j s W₂).symm.injective
  rw [Equiv.symm_apply_apply, ← etaleRestrictFiberEquiv_symm_naturality, Equiv.symm_apply_apply]

private lemma injective_sheafRestrict_skyscraperSheaf {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (A : Ab.{u}) [Injective A] :
    Injective ((Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}).obj
      ((Scheme.pointSmallEtale s).skyscraperSheaf A)) := by
  let Φ := Scheme.pointSmallEtale s
  let uF : V.Etale ⥤ X.Etale :=
    Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)
  let R := Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
  let Idx := { t : Spec (.of Ω) ⟶ V // t ≫ j = s }
  let pt (t : Idx) := Scheme.pointSmallEtale t.1
  let proj (t : Idx) : R.obj (Φ.skyscraperSheaf A) ⟶ (pt t).skyscraperSheaf A :=
    let pApp (W : V.Etaleᵒᵖ) :=
      Pi.lift fun u : (pt t).fiber.obj W.unop ↦
        Pi.π (fun _ ↦ A) ((etaleRestrictFiberEquiv j s W.unop).symm ⟨t, u⟩)
    { hom :=
        { app := pApp
          naturality {W₁ W₂} ψ := Pi.hom_ext _ _ fun u ↦ by
            have hL : (R.obj (Φ.skyscraperSheaf A)).obj.map ψ ≫
                Pi.π (fun _ ↦ A) ((etaleRestrictFiberEquiv j s W₂.unop).symm ⟨t, u⟩) =
                Pi.π (fun _ ↦ A) ((etaleRestrictFiberEquiv j s W₁.unop).symm
                  ⟨t, (pt t).fiber.map ψ.unop u⟩) :=
              ((Limits.Pi.map'_comp_π (f := fun _ ↦ A) (g := fun _ ↦ A)
                (Φ.fiber.map (uF.map ψ.unop))
                (fun _ ↦ 𝟙 A) _).trans (comp_id _)).trans <|
                congrArg (Pi.π (fun _ ↦ A)) (etaleRestrictFiberEquiv_symm_naturality j s ψ.unop t u)
            have hR : ((pt t).skyscraperSheaf A).obj.map ψ ≫ Pi.π (fun _ ↦ A) u =
                Pi.π (fun _ ↦ A) ((pt t).fiber.map ψ.unop u) :=
              (Limits.Pi.map'_comp_π (f := fun _ ↦ A) (g := fun _ ↦ A)
                ((pt t).fiber.map ψ.unop) (fun _ ↦ 𝟙 A) u).trans (comp_id _)
            have hP2 : pApp W₂ ≫ Pi.π (fun _ ↦ A) u =
                Pi.π (fun _ ↦ A) ((etaleRestrictFiberEquiv j s W₂.unop).symm ⟨t, u⟩) :=
              Pi.lift_comp_π _ u
            have hP1 : pApp W₁ ≫ Pi.π (fun _ ↦ A) ((pt t).fiber.map ψ.unop u) =
                Pi.π (fun _ ↦ A) ((etaleRestrictFiberEquiv j s W₁.unop).symm
                  ⟨t, (pt t).fiber.map ψ.unop u⟩) :=
              Pi.lift_comp_π _ ((pt t).fiber.map ψ.unop u)
            exact (assoc _ _ _).trans <|
              (congrArg ((R.obj (Φ.skyscraperSheaf A)).obj.map ψ ≫ ·) hP2).trans <|
              hL.trans <| hP1.symm.trans <|
              (congrArg (pApp W₁ ≫ ·) hR.symm).trans (assoc _ _ _).symm } }
  refine ⟨fun {F G} f m hm ↦ ?_⟩
  have _ : Mono m := hm
  have hInjT (t : Idx) : Injective ((pt t).skyscraperSheaf A) :=
    (pt t).skyscraperSheafAdjunction.map_injective A inferInstance
  have hFac (t : Idx) : ∃ g : G ⟶ (pt t).skyscraperSheaf A, m ≫ g = f ≫ proj t :=
    @Injective.factors _ _ _ (hInjT t) F G (f ≫ proj t) m hm
  let h (t : Idx) : G ⟶ (pt t).skyscraperSheaf A := (hFac t).choose
  have hm (t : Idx) : m ≫ h t = f ≫ proj t := (hFac t).choose_spec
  let lApp (W : V.Etaleᵒᵖ) :
      G.obj.obj W ⟶ (R.obj (Φ.skyscraperSheaf A)).obj.obj W :=
    Pi.lift fun v ↦
      (h (etaleRestrictFiberEquiv j s W.unop v).1).hom.app W ≫
        Pi.π (fun _ ↦ A) (etaleRestrictFiberEquiv j s W.unop v).2
  let lift : G ⟶ R.obj (Φ.skyscraperSheaf A) :=
    { hom :=
        { app := lApp
          naturality {W₁ W₂} ψ := Pi.hom_ext _ _ fun v ↦ by
            let p := etaleRestrictFiberEquiv j s W₂.unop v
            let v₁ := Φ.fiber.map (uF.map ψ.unop) v
            have hNat := (h p.1).hom.naturality ψ
            have hSky : ((pt p.1).skyscraperSheaf A).obj.map ψ ≫ Pi.π (fun _ ↦ A) p.2 =
                Pi.π (fun _ ↦ A) ((pt p.1).fiber.map ψ.unop p.2) :=
              (Limits.Pi.map'_comp_π (f := fun _ ↦ A) (g := fun _ ↦ A)
                ((pt p.1).fiber.map ψ.unop) (fun _ ↦ 𝟙 A) p.2).trans (comp_id _)
            have hRestr : (R.obj (Φ.skyscraperSheaf A)).obj.map ψ ≫ Pi.π (fun _ ↦ A) v =
                Pi.π (fun _ ↦ A) v₁ :=
              (Limits.Pi.map'_comp_π (f := fun _ ↦ A) (g := fun _ ↦ A)
                (Φ.fiber.map (uF.map ψ.unop)) (fun _ ↦ 𝟙 A) v).trans (comp_id _)
            have hL2 : lApp W₂ ≫ Pi.π (fun _ ↦ A) v =
                (h p.1).hom.app W₂ ≫ Pi.π (fun _ ↦ A) p.2 := Pi.lift_comp_π _ v
            have hL1 : lApp W₁ ≫ Pi.π (fun _ ↦ A) v₁ =
                (h (etaleRestrictFiberEquiv j s W₁.unop v₁).1).hom.app W₁ ≫
                  Pi.π (fun _ ↦ A) (etaleRestrictFiberEquiv j s W₁.unop v₁).2 :=
              Pi.lift_comp_π _ v₁
            have hEq : ∀ {q₁ q₂ : Σ t : Idx, (pt t).fiber.obj W₁.unop}, q₁ = q₂ →
                (h q₁.1).hom.app W₁ ≫ Pi.π (fun _ ↦ A) q₁.2 =
                  (h q₂.1).hom.app W₁ ≫ Pi.π (fun _ ↦ A) q₂.2 := by
              rintro _ _ rfl; rfl
            exact (assoc _ _ _).trans <| (congrArg (G.obj.map ψ ≫ ·) hL2).trans <|
              (assoc _ _ _).symm.trans <|
              (congrArg (· ≫ Pi.π (fun _ ↦ A) p.2) hNat).trans <|
              (assoc _ _ _).trans <|
              (congrArg ((h p.1).hom.app W₁ ≫ ·) hSky).trans <|
              (hEq (etaleRestrictFiberEquiv_naturality j s ψ.unop v).symm).trans <|
              hL1.symm.trans <| (congrArg (lApp W₁ ≫ ·) hRestr.symm).trans (assoc _ _ _).symm } }
  refine ⟨lift, ObjectProperty.hom_ext _ <|
    NatTrans.ext <| funext fun W ↦ Pi.hom_ext _ _ fun v ↦ ?_⟩
  let p := etaleRestrictFiberEquiv j s W.unop v
  have hmW : m.hom.app W ≫ (h p.1).hom.app W = f.hom.app W ≫ (proj p.1).hom.app W :=
    congrArg (fun φ : F ⟶ (pt p.1).skyscraperSheaf A ↦ φ.hom.app W) (hm p.1)
  exact (assoc _ _ _).trans <| (congrArg (m.hom.app W ≫ ·) (Pi.lift_comp_π _ v)).trans <|
    (assoc _ _ _).symm.trans <| (congrArg (· ≫ Pi.π (fun _ ↦ A) p.2) hmW).trans <|
    (assoc _ _ _).trans <| (congrArg (f.hom.app W ≫ ·) <|
      (Pi.lift_comp_π _ p.2).trans <| congrArg (Pi.π (fun _ ↦ A)) (Equiv.symm_apply_apply _ v))

private lemma injective_of_retract {C : Type*} [Category* C] {A J : C} [Injective J]
    (i : A ⟶ J) (r : J ⟶ A) (hir : i ≫ r = 𝟙 A) : Injective A where
  factors {X Y} f g _ :=
    ⟨Injective.factorThru (f ≫ i) g ≫ r, by
      rw [← assoc, Injective.comp_factorThru, assoc, hir, comp_id]⟩

private lemma injective_pi {C : Type*} [Category* C] {ι : Type u} (F : ι → C) [HasProduct F]
    [∀ i, Injective (F i)] : Injective (∏ᶜ F) :=
  ⟨fun {_ _} f g _ ↦
    ⟨Pi.lift fun i ↦ Injective.factorThru (f ≫ Pi.π F i) g,
      Pi.hom_ext _ _ fun _ ↦ by simp⟩⟩

private lemma preservesLimitsOfShape_sheafRestrict {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    (α : Type u) [HasLimitsOfShape (Discrete α) Ab.{u}]
    [HasLimitsOfShape (Discrete α) (Sheaf V.smallEtaleTopology Ab.{u})] :
    PreservesLimitsOfShape (Discrete α)
      (Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}) := by
  let R : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf V.smallEtaleTopology Ab.{u} :=
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
  let u : V.Etale ⥤ X.Etale :=
    Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget _
  have h1 : PreservesLimitsOfShape (Discrete α) (R ⋙ S2P V.smallEtaleTopology Ab.{u}) := by
    have _ : PreservesLimitsOfShape (Discrete α) (S2P X.smallEtaleTopology Ab.{u}) :=
      ((sheafificationAdjunction X.smallEtaleTopology Ab.{u}).rightAdjoint_preservesLimits
        ).preservesLimitsOfShape
    exact preservesLimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm :
        S2P X.smallEtaleTopology Ab.{u} ⋙
            (Functor.whiskeringLeft V.Etaleᵒᵖ X.Etaleᵒᵖ Ab.{u}).obj u.op ≅
          R ⋙ S2P V.smallEtaleTopology Ab.{u})
  have _ : ReflectsLimitsOfShape (Discrete α) (S2P V.smallEtaleTopology Ab.{u}) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves R (S2P V.smallEtaleTopology Ab.{u})

/-- **Étale Pullback Preserves Injectives**: for any étale morphism `j : V ⟶ X` and injective
abelian étale sheaf `I` on `X`, the pullback `j^* I` is injective on `V`. -/
theorem injective_smallEtalePullback_of_etale {X V : Scheme.{u}} (j : V ⟶ X) [Etale j]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] :
    Injective ((j.smallEtalePullback AddCommGrpCat.{u}).obj I) := by
  let R : Sheaf X.smallEtaleTopology Ab.{u} ⥤ Sheaf V.smallEtaleTopology Ab.{u} :=
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) Ab.{u}
  suffices hR : Injective (R.obj I) from
    Injective.of_iso ((etaleSheafRestrictIsoPullback j Ab.{u}).app I) hR
  let ptX (x : X) := Scheme.pointSmallEtale
    ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).2
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩)
  let D (x : X) : Ab.{u} := Injective.under ((ptX x).sheafFiber.obj I)
  have _ : HasLimitsOfShape (Discrete X) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
  have _ : HasLimitsOfShape (Discrete X) (X.Etaleᵒᵖ ⥤ Ab.{u}) :=
    Limits.functorCategoryHasLimitsOfShape
  have _ : HasLimitsOfShape (Discrete X) (V.Etaleᵒᵖ ⥤ Ab.{u}) :=
    Limits.functorCategoryHasLimitsOfShape
  have _ : HasLimitsOfShape (Discrete X) (Sheaf X.smallEtaleTopology Ab.{u}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (S2P X.smallEtaleTopology Ab.{u})
  have _ : HasLimitsOfShape (Discrete X) (Sheaf V.smallEtaleTopology Ab.{u}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (S2P V.smallEtaleTopology Ab.{u})
  have _ : PreservesLimitsOfShape (Discrete X) R := preservesLimitsOfShape_sheafRestrict j X
  let Sky (x : X) : Sheaf X.smallEtaleTopology Ab.{u} := (ptX x).skyscraperSheaf (D x)
  let PM : Sheaf X.smallEtaleTopology Ab.{u} := ∏ᶜ Sky
  let ι : I ⟶ PM := Pi.lift fun x ↦
    ((ptX x).skyscraperSheafAdjunction.homEquiv I (D x)) (Injective.ι ((ptX x).sheafFiber.obj I))
  have hMono : Mono ι :=
    (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
      Ab.{u}).mono_iff ι).mpr fun ⟨_, ⟨x⟩⟩ ↦ by
        let adj := (ptX x).skyscraperSheafAdjunction (A := Ab.{u})
        let S := (ptX x).sheafFiber (A := Ab.{u})
        have hcomp : S.map ι ≫ (S.map (Pi.π Sky x) ≫ adj.counit.app (D x)) =
            Injective.ι (S.obj I) := by
          rw [← assoc, ← S.map_comp,
            show ι ≫ Pi.π Sky x = adj.homEquiv I (D x) (Injective.ι (S.obj I)) from
              Pi.lift_comp_π _ x]
          exact (adj.homEquiv_counit I (D x) _).symm.trans
            ((adj.homEquiv I (D x)).symm_apply_apply _)
        exact mono_of_mono_fac hcomp
  let r : PM ⟶ I := Injective.factorThru (𝟙 I) ι
  have hιr : ι ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) ι
  have hInjComp (x : X) : Injective (R.obj (Sky x)) :=
    injective_sheafRestrict_skyscraperSheaf j _ (D x)
  have hLimVX : HasLimitsOfShape (Discrete X) (Sheaf V.smallEtaleTopology Ab.{u}) :=
    inferInstance
  have _ : HasProduct fun x : X ↦ R.obj (Sky x) := hLimVX.has_limit _
  have hInjRPM : Injective (R.obj PM) :=
    Injective.of_iso (PreservesProduct.iso R Sky).symm (injective_pi fun x ↦ R.obj (Sky x))
  exact injective_of_retract (R.map ι) (R.map r) (by rw [← R.map_comp, hιr, R.map_id])

end EtalePullbackInjective

/-! ### 2. Unconditional Étale Derived and Higher Direct Image Base Change -/

section EtaleDerivedBaseChange

/-- Site-level base-change isomorphism for any cartesian square `hPB : IsPullback ι' π_U π ι`
with étale horizontal morphisms `ι` and `ι'`. -/
@[expose] def etaleBaseChangeSiteIso {P B P_U U : Scheme.{u}} {π : P ⟶ B} {ι : U ⟶ B}
    {π_U : P_U ⟶ U} {ι' : P_U ⟶ P} (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι'] :
    (Scheme.Etale.overBackward (Scheme.Etale.mk ι) ⋙ Over.forget (Scheme.Etale.mk ι)) ⋙
        π.smallEtaleBaseChange ≅
      π_U.smallEtaleBaseChange ⋙
        (Scheme.Etale.overBackward (Scheme.Etale.mk ι') ⋙ Over.forget (Scheme.Etale.mk ι')) := by
  let Fι := Scheme.Etale.overBackward (Scheme.Etale.mk ι) ⋙ Over.forget (Scheme.Etale.mk ι)
  let L := Fι ⋙ π.smallEtaleBaseChange
  let R := π_U.smallEtaleBaseChange ⋙
    (Scheme.Etale.overBackward (Scheme.Etale.mk ι') ⋙ Over.forget (Scheme.Etale.mk ι'))
  let eL (W : U.Etale) : (L.obj W).left ≅ pullback (W.hom ≫ ι) π :=
    Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app (Fι.obj W))
  let eR (W : U.Etale) : (R.obj W).left ≅ pullback W.hom π_U :=
    Comma.leftIso (π_U.smallEtaleBaseChangeCompForgetIso.app W)
  let eMid (W : U.Etale) : pullback (W.hom ≫ ι) π ≅ pullback W.hom π_U :=
    { hom := pullback.lift (pullback.fst (W.hom ≫ ι) π)
        (hPB.lift (pullback.snd (W.hom ≫ ι) π) (pullback.fst (W.hom ≫ ι) π ≫ W.hom)
          (pullback.condition.symm.trans (assoc _ _ _).symm))
        (by simp)
      inv := pullback.lift (pullback.fst W.hom π_U) (pullback.snd W.hom π_U ≫ ι')
        ((assoc _ _ _).symm.trans <| (congrArg (· ≫ ι) pullback.condition).trans <|
          (assoc _ _ _).trans <| (congrArg (pullback.snd W.hom π_U ≫ ·) hPB.w.symm).trans
            (assoc _ _ _).symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply hPB.hom_ext <;> simp [pullback.condition] }
  refine NatIso.ofComponents (fun W ↦
    MorphismProperty.Over.isoMk (eL W ≪≫ eMid W ≪≫ (eR W).symm) ?_) fun {W₁ W₂} f ↦ ?_
  · change ((eL W).hom ≫ (eMid W).hom ≫ (eR W).inv) ≫
        ((π_U.smallEtaleBaseChange.obj W).hom ≫ ι') = (L.obj W).hom
    have hwR : (eR W).inv ≫ (π_U.smallEtaleBaseChange.obj W).hom = pullback.snd W.hom π_U :=
      (Iso.inv_comp_eq _).mpr
        (Over.w (π_U.smallEtaleBaseChangeCompForgetIso.hom.app W)).symm
    have hwL : (eL W).hom ≫ pullback.snd (W.hom ≫ ι) π = (L.obj W).hom :=
      Over.w (π.smallEtaleBaseChangeCompForgetIso.hom.app (Fι.obj W))
    exact ((assoc _ _ _).trans <| congrArg ((eL W).hom ≫ ·) <|
      (assoc _ _ _).trans <| (congrArg ((eMid W).hom ≫ ·) <|
        (assoc _ _ _).symm.trans (congrArg (· ≫ ι') hwR)).trans <|
      (assoc _ _ _).symm.trans <| (congrArg (· ≫ ι') (pullback.lift_snd _ _ _)).trans
        (IsPullback.lift_fst _ _ _ _)).trans hwL
  · refine MorphismProperty.Over.Hom.ext <| (cancel_mono (eR W₂).hom).mp ?_
    change ((L.map f).left ≫ (eL W₂).hom ≫ (eMid W₂).hom ≫ (eR W₂).inv) ≫
        (eR W₂).hom =
      (((eL W₁).hom ≫ (eMid W₁).hom ≫ (eR W₁).inv) ≫ (R.map f).left) ≫ (eR W₂).hom
    have hnatL : (L.map f).left ≫ (eL W₂).hom = (eL W₁).hom ≫
        pullback.lift (pullback.fst (W₁.hom ≫ ι) π ≫ f.left)
          (pullback.snd (W₁.hom ≫ ι) π)
          ((assoc _ _ _).trans <|
            (congrArg (pullback.fst (W₁.hom ≫ ι) π ≫ ·)
              (MorphismProperty.Over.w_assoc f ι)).trans pullback.condition) :=
      congrArg Over.Hom.left (π.smallEtaleBaseChangeCompForgetIso.hom.naturality (Fι.map f))
    have hnatR : (R.map f).left ≫ (eR W₂).hom = (eR W₁).hom ≫
        pullback.lift (pullback.fst W₁.hom π_U ≫ f.left) (pullback.snd W₁.hom π_U)
          ((assoc _ _ _).trans <|
            (congrArg (pullback.fst W₁.hom π_U ≫ ·) (MorphismProperty.Over.w f)).trans
              pullback.condition) :=
      congrArg Over.Hom.left (π_U.smallEtaleBaseChangeCompForgetIso.hom.naturality f)
    have hL : ((L.map f).left ≫ (eL W₂).hom ≫ (eMid W₂).hom ≫ (eR W₂).inv) ≫ (eR W₂).hom =
        (eL W₁).hom ≫ pullback.lift (pullback.fst (W₁.hom ≫ ι) π ≫ f.left)
          (pullback.snd (W₁.hom ≫ ι) π)
          ((assoc _ _ _).trans <|
            (congrArg (pullback.fst (W₁.hom ≫ ι) π ≫ ·)
              (MorphismProperty.Over.w_assoc f ι)).trans pullback.condition) ≫
        (eMid W₂).hom :=
      (assoc _ _ _).trans <| (congrArg ((L.map f).left ≫ ·) <|
        (assoc _ _ _).trans <| congrArg ((eL W₂).hom ≫ ·) <|
          (assoc _ _ _).trans <| (congrArg ((eMid W₂).hom ≫ ·) (eR W₂).inv_hom_id).trans
            (comp_id _)).trans <| (assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (eMid W₂).hom) hnatL).trans (assoc _ _ _)
    have hR : (((eL W₁).hom ≫ (eMid W₁).hom ≫ (eR W₁).inv) ≫ (R.map f).left) ≫ (eR W₂).hom =
        (eL W₁).hom ≫ (eMid W₁).hom ≫
        pullback.lift (pullback.fst W₁.hom π_U ≫ f.left) (pullback.snd W₁.hom π_U)
          ((assoc _ _ _).trans <|
            (congrArg (pullback.fst W₁.hom π_U ≫ ·) (MorphismProperty.Over.w f)).trans
              pullback.condition) :=
      (assoc _ _ _).trans <| (congrArg (_ ≫ ·) hnatR).trans <|
        (assoc _ _ _).trans <| congrArg ((eL W₁).hom ≫ ·) <|
          (assoc _ _ _).trans <| congrArg ((eMid W₁).hom ≫ ·) <|
            (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (eR W₁).inv_hom_id).trans (id_comp _)
    refine hL.trans ((congrArg ((eL W₁).hom ≫ ·) ?_).trans hR.symm)
    refine pullback.hom_ext ?_ ?_
    · exact ((assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)).trans <|
        ((assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
          (assoc _ _ _).symm.trans (congrArg (· ≫ f.left) (pullback.lift_fst _ _ _))).symm
    · refine hPB.hom_ext ?_ ?_
      · exact ((assoc _ _ _).trans <| (assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) <| (assoc _ _ _).symm.trans <|
            (congrArg (· ≫ ι') (pullback.lift_snd _ _ _)).trans
              (IsPullback.lift_fst _ _ _ _)).trans (pullback.lift_snd _ _ _)).trans <|
          ((assoc _ _ _).trans <| (assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) <| (assoc _ _ _).symm.trans <|
              congrArg (· ≫ ι') (pullback.lift_snd _ _ _)).trans <|
            (assoc _ _ _).symm.trans <|
            (congrArg (· ≫ ι') (pullback.lift_snd _ _ _)).trans
              (IsPullback.lift_fst _ _ _ _)).symm
      · exact ((assoc _ _ _).trans <| (assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) <| (assoc _ _ _).symm.trans <|
            (congrArg (· ≫ π_U) (pullback.lift_snd _ _ _)).trans
              (IsPullback.lift_snd _ _ _ _)).trans <|
          (assoc _ _ _).symm.trans <|
          (congrArg (· ≫ W₂.hom) (pullback.lift_fst _ _ _)).trans <|
          (assoc _ _ _).trans (congrArg (pullback.fst (W₁.hom ≫ ι) π ≫ ·)
            (MorphismProperty.Over.w f))).trans <|
          ((assoc _ _ _).trans <| (assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) <| (assoc _ _ _).symm.trans <|
              congrArg (· ≫ π_U) (pullback.lift_snd _ _ _)).trans <|
            (assoc _ _ _).symm.trans <|
            (congrArg (· ≫ π_U) (pullback.lift_snd _ _ _)).trans
              (IsPullback.lift_snd _ _ _ _)).symm

scoped instance instAdditiveSmallEtalePullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f.smallEtalePullback AddCommGrpCat.{u}).Additive :=
  (f.smallEtaleAdjunction AddCommGrpCat.{u}).left_adjoint_additive

scoped instance instPreservesFiniteColimitsSmallEtalePullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (f.smallEtalePullback AddCommGrpCat.{u}) :=
  let _ := (f.smallEtaleAdjunction AddCommGrpCat.{u}).leftAdjoint_preservesColimits.{0, 0}
  inferInstance

/-- Site-level adjunction between slice forgetfulness and small étale base change along an étale
morphism `j : U ⟶ X`. -/
@[expose] def etaleRestrictSiteAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    (Scheme.Etale.overBackward (Scheme.Etale.mk j) ⋙ Over.forget (Scheme.Etale.mk j)) ⊣
      j.smallEtaleBaseChange :=
  Adjunction.mkOfHomEquiv
    { homEquiv W V :=
        let eV := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V)
        { toFun f := MorphismProperty.Over.homMk
            (pullback.lift f.left W.hom (MorphismProperty.Over.w f) ≫ eV.inv) <|
              (assoc _ _ _).trans <|
                (congrArg (pullback.lift f.left W.hom (MorphismProperty.Over.w f) ≫ ·)
                  (Over.w (j.smallEtaleBaseChangeCompForgetIso.inv.app V))).trans
                (pullback.lift_snd _ _ _)
          invFun g := MorphismProperty.Over.homMk (g.left ≫ eV.hom ≫ pullback.fst V.hom j) <|
            (assoc _ _ _).trans <| (congrArg (g.left ≫ ·) <|
              (assoc _ _ _).trans <|
                (congrArg (eV.hom ≫ ·) pullback.condition).trans <|
                  (assoc _ _ _).symm.trans <|
                    congrArg (· ≫ j)
                      (Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app V))).trans <|
              (assoc _ _ _).symm.trans (congrArg (· ≫ j) (MorphismProperty.Over.w g))
          left_inv f := MorphismProperty.Over.Hom.ext <|
            (assoc _ _ _).trans <|
              (congrArg (pullback.lift f.left W.hom (MorphismProperty.Over.w f) ≫ ·)
                ((assoc _ _ _).symm.trans <|
                  (congrArg (· ≫ pullback.fst V.hom j) eV.inv_hom_id).trans (id_comp _))).trans
              (pullback.lift_fst _ _ _)
          right_inv g := MorphismProperty.Over.Hom.ext <| (cancel_mono eV.hom).mp <|
            (assoc _ _ _).trans <| (congrArg (_ ≫ ·) eV.inv_hom_id).trans <| (comp_id _).trans <|
              pullback.hom_ext
                ((pullback.lift_fst _ _ _).trans (assoc _ _ _).symm)
                ((pullback.lift_snd _ _ _).trans <|
                  ((assoc _ _ _).trans <|
                    (congrArg (g.left ≫ ·)
                      (Over.w (j.smallEtaleBaseChangeCompForgetIso.hom.app V))).trans
                    (MorphismProperty.Over.w g)).symm) }
      homEquiv_naturality_left_symm {W' W V} h g := MorphismProperty.Over.Hom.ext (assoc _ _ _)
      homEquiv_naturality_right {W V V'} f k := MorphismProperty.Over.Hom.ext <|
        let eV := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V)
        let eV' := Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app V')
        have hnat : ((j.smallEtaleBaseChange.map k).left) ≫ eV'.hom =
            eV.hom ≫ pullback.lift (pullback.fst V.hom j ≫ k.left)
              (pullback.snd V.hom j)
              ((assoc _ _ _).trans <|
                (congrArg (pullback.fst V.hom j ≫ ·) (MorphismProperty.Over.w k)).trans
                  pullback.condition) :=
          congrArg Over.Hom.left (j.smallEtaleBaseChangeCompForgetIso.hom.naturality k)
        (cancel_mono eV'.hom).mp <|
          ((assoc _ _ _).trans <| (congrArg (_ ≫ ·) eV'.inv_hom_id).trans (comp_id _)).trans <|
            ((assoc _ _ _).trans <| (assoc _ _ _).trans <|
              (congrArg (pullback.lift f.left W.hom (MorphismProperty.Over.w f) ≫ ·) <|
                (congrArg (eV.inv ≫ ·) hnat).trans <| (assoc _ _ _).symm.trans <|
                  (congrArg (· ≫ _) eV.inv_hom_id).trans (id_comp _)).trans <|
              pullback.hom_ext
                ((assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
                  (assoc _ _ _).symm.trans <|
                  (congrArg (· ≫ k.left) (pullback.lift_fst _ _ _)).trans
                  (pullback.lift_fst _ _ _).symm)
                ((assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans <|
                  (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)).symm }

/-- Sheaf-level adjunction between étale slice restriction and small étale pushforward along an
étale morphism `j : U ⟶ X`. -/
@[expose] def etaleRestrictAdj {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (A : Type*) [Category.{u} A] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ⊣ j.smallEtalePushforward A :=
  (Adjunction.whiskerLeft A (etaleRestrictSiteAdj j).op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology A)
    (fullyFaithfulSheafToPresheaf U.smallEtaleTopology A)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm)

/-- Canonical natural isomorphism identifying étale slice restriction with small étale pullback
along an étale morphism `j : U ⟶ X`. -/
@[expose] def etaleRestrictIsoPullback {X U : Scheme.{u}} (j : U ⟶ X) [Etale j] (A : Type*)
    [Category.{u} A] [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify U.smallEtaleTopology A] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) A ≅ j.smallEtalePullback A :=
  (etaleRestrictAdj j A).leftAdjointUniq (j.smallEtaleAdjunction A)

/-- Sheaf-level étale base-change isomorphism `π_* ⋙ ι^* ≅ (ι')^* ⋙ π_{U,*}` for any
cartesian square `hPB : IsPullback ι' π_U π ι` with étale horizontal arrows. -/
@[expose] def smallEtalePushforwardPullbackBaseChangeIso {P B P_U U : Scheme.{u}} {π : P ⟶ B}
    {ι : U ⟶ B} {π_U : P_U ⟶ U} {ι' : P_U ⟶ P} (hPB : IsPullback ι' π_U π ι)
    [Etale ι] [Etale ι'] (A : Type*) [Category.{u} A]
    [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify U.smallEtaleTopology A] [HasWeakSheafify P_U.smallEtaleTopology A] :
    π.smallEtalePushforward A ⋙ ι.smallEtalePullback A ≅
      ι'.smallEtalePullback A ⋙ π_U.smallEtalePushforward A :=
  let eSite := etaleBaseChangeSiteIso hPB
  let eRes : π.smallEtalePushforward A ⋙ Scheme.Etale.sheafRestrict (Scheme.Etale.mk ι) A ≅
      Scheme.Etale.sheafRestrict (Scheme.Etale.mk ι') A ⋙ π_U.smallEtalePushforward A :=
    NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk (Presheaf.IsSheaf U.smallEtaleTopology) <|
        NatIso.ofComponents (fun W ↦ F.obj.mapIso (eSite.symm.app W.unop).op)
          fun {W₁ W₂} ψ ↦ by
            change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            exact congrArg (fun g ↦ F.obj.map g.op) (eSite.inv.naturality ψ.unop).symm)
      fun {F₁ F₂} φ ↦ ObjectProperty.hom_ext (Presheaf.IsSheaf U.smallEtaleTopology) <|
        NatTrans.ext <| funext fun W ↦ (φ.hom.naturality (eSite.inv.app W.unop).op).symm
  Functor.isoWhiskerLeft _ (etaleRestrictIsoPullback ι A).symm ≪≫ eRes ≪≫
    Functor.isoWhiskerRight (etaleRestrictIsoPullback ι' A) _

private lemma mapDerivedCategoryPlus_singleHomology_inv {C₁ C₂ : Type*}
    [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (p : ℤ) (X : C₁) :
    let eH₁ := (Functor.associator (DerivedCategory.Plus.singleFunctor C₁ p)
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor C₁ p)).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₁ p) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso C₁ p
    let eH₂ := (Functor.associator (DerivedCategory.Plus.singleFunctor C₂ p)
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor C₂ p)).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C₂ p) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso C₂ p
    G.map (eH₁.app X).inv ≫
        (mapDerivedCategoryPlusHomologyIso G p).inv.app
          ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
      (eH₂.app (G.obj X)).inv ≫
        (DerivedCategory.Plus.homologyFunctor C₂ p).map
          ((mapDerivedCategoryPlusSingleIso G p).inv.app X) := by
  intro eH₁ eH₂
  have _ : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 4 3 rfl rfl).mp ⟨inferInstance, inferInstance⟩
  let K := (HomologicalComplex.single C₁ (.up ℤ) p).obj X
  have hCochain : (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K ≫
      G.map ((HomologicalComplex.homologyFunctorSingleIso C₁ (.up ℤ) p).hom.app X) =
      (HomologicalComplex.homologyFunctor C₂ (.up ℤ) p).map
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).hom.app X) ≫
      (HomologicalComplex.homologyFunctorSingleIso C₂ (.up ℤ) p).hom.app (G.obj X) := by
    let φ := (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).hom.app X
    have hf : (K.sc p).f = 0 := by
      dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor, K]
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) p X _ (by simp)).eq_of_src _ _
    have hg : (K.sc p).g = 0 := by
      dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor, K]
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) p X _ (by simp)).eq_of_tgt _ _
    let hl := ShortComplex.LeftHomologyData.ofZeros (K.sc p) hf hg
    have hπ : (K.sc p).homologyπ ≫ hl.homologyIso.hom = (K.sc p).iCycles :=
      (hl.homologyπ_comp_homologyIso_hom).trans <| (comp_id _).trans <|
        (comp_id _).symm.trans hl.cyclesIso_hom_comp_i
    have hhl : hl.homologyIso.hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) p X).hom =
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p X).hom := by
      rw [← cancel_epi (K.sc p).homologyπ, reassoc_of% hπ]
      exact ((HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (.up ℤ) p X).trans
        (HomologicalComplex.singleObjCyclesSelfIso_hom (.up ℤ) p X)).symm
    rw [G.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    change ((K.sc p).mapHomologyIso G).hom ≫
        G.map (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p X).hom =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) p).map φ) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p (G.obj X)).hom
    rw [hl.mapHomologyIso_eq G, Iso.trans_hom, assoc, Functor.mapIso_hom, Iso.symm_hom,
      ← G.map_comp, ← hhl, ← assoc, Iso.inv_hom_id, id_comp]
    rw [← cancel_epi ((K.sc p).map G).homologyπ]
    have hπG : ((K.sc p).map G).homologyπ ≫ (hl.map G).homologyIso.hom =
        ((K.sc p).map G).iCycles :=
      ((hl.map G).homologyπ_comp_homologyIso_hom).trans <|
        (congrArg ((hl.map G).cyclesIso.hom ≫ ·) (G.map_id _)).trans <|
        (comp_id _).trans <| (comp_id _).symm.trans <|
        (congrArg ((hl.map G).cyclesIso.hom ≫ ·) (G.map_id _).symm).trans
          (hl.map G).cyclesIso_hom_comp_i
    rw [reassoc_of% hπG, ShortComplex.homologyπ_naturality_assoc]
    have hRHS2 :=
      (HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (.up ℤ) p (G.obj X)).trans
        (HomologicalComplex.singleObjCyclesSelfIso_hom (.up ℤ) p (G.obj X))
    change _ = ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) p).map φ)
      ≫ (((HomologicalComplex.single C₂ (.up ℤ) p).obj (G.obj X)).homologyπ p ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) p (G.obj X)).hom)
    rw [hRHS2]
    change ((K.sc p).map G).iCycles ≫ G.map (HomologicalComplex.singleObjXSelf (.up ℤ) p X).hom =
      ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) p).map φ) ≫
        (((HomologicalComplex.single C₂ (.up ℤ) p).obj (G.obj X)).sc p).iCycles ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) p (G.obj X)).hom
    have hφp : φ.f p ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) p (G.obj X)).hom =
        G.map (HomologicalComplex.singleObjXSelf (.up ℤ) p X).hom := by
      dsimp only [φ]
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, assoc, Iso.inv_hom_id,
        comp_id]
    have hCyc : ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) p).map φ) ≫
        (((HomologicalComplex.single C₂ (.up ℤ) p).obj (G.obj X)).sc p).iCycles =
        ((K.sc p).map G).iCycles ≫ φ.f p :=
      ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor C₂ (.up ℤ) p).map φ)
    exact (congrArg (((K.sc p).map G).iCycles ≫ ·) hφp.symm).trans <|
      (assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) p (G.obj X)).hom) hCyc.symm).trans
          (assoc _ _ _)
  let _ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C₂ p)⟩
  let _ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C₁ p) G⟩
  let eD : G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p ≅
      DerivedCategory.homologyFunctor C₁ p ⋙ G :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G)
      (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p)
  have hQ : (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategoryFactors.hom.app K) ≫
      (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
        ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
      (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K =
      eD.hom.app (DerivedCategory.Q.obj K) ≫
        G.map ((DerivedCategory.homologyFunctorFactors C₁ p).hom.app K) := by
    let l1Iso := Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
      (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
    let l2Iso := Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (.up ℤ))
      (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
      (DerivedCategory.homologyFunctor C₁ p ⋙ G)
    have hL := congrArg (· ≫ l2Iso.hom.app K)
      (Localization.liftNatTrans_app DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
        (G.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor C₂ (.up ℤ) p)
        (HomologicalComplex.homologyFunctor C₁ (.up ℤ) p ⋙ G)
        (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ p)
        (DerivedCategory.homologyFunctor C₁ p ⋙ G)
        (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom K)
    change _ = (l1Iso.hom.app K ≫
      (G.mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) p).hom.app K ≫
      l2Iso.inv.app K) ≫ l2Iso.hom.app K at hL
    rw [assoc, assoc, Iso.inv_hom_id_app, comp_id] at hL
    have hl1 : l1Iso.hom.app K =
        (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategoryFactors.hom.app K) ≫
          (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
            ((G.mapHomologicalComplex (.up ℤ)).obj K) := by
      change 𝟙 _ ≫ (DerivedCategory.homologyFunctor C₂ p).map
          (G.mapDerivedCategoryFactors.hom.app K) ≫ 𝟙 _ ≫
          (DerivedCategory.homologyFunctorFactors C₂ p).hom.app _ = _
      simp only [id_comp]
    have hl2 : l2Iso.hom.app K =
        G.map ((DerivedCategory.homologyFunctorFactors C₁ p).hom.app K) := by
      change 𝟙 _ ≫ G.map ((DerivedCategory.homologyFunctorFactors C₁ p).hom.app K) = _
      exact id_comp _
    rw [hl1, hl2, assoc] at hL
    exact hL.symm
  have hev : (mapDerivedCategoryPlusHomologyIso G p).hom.app
        ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) ≫ G.map (eH₁.app X).hom =
      (DerivedCategory.Plus.homologyFunctor C₂ p).map
        ((mapDerivedCategoryPlusSingleIso G p).hom.app X) ≫ (eH₂.app (G.obj X)).hom := by
    have hSF : ((mapDerivedCategoryPlusSingleIso G p).hom.app X).hom =
        (G.mapDerivedCategorySingleFunctor p).hom.app X := by
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ G.mapDerivedCategory.map (𝟙 _) ≫
        (G.mapDerivedCategorySingleFunctor p).hom.app X ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp only [G.mapDerivedCategory.map_id, id_comp, comp_id]
    have hM1 : (mapDerivedCategoryPlusHomologyIso G p).hom.app
        ((DerivedCategory.Plus.singleFunctor C₁ p).obj X) =
        eD.hom.app ((DerivedCategory.singleFunctor C₁ p).obj X) := by
      change (𝟙 _ ≫ (DerivedCategory.homologyFunctor C₂ p).map (𝟙 _) ≫ 𝟙 _ ≫
        eD.hom.app ((DerivedCategory.singleFunctor C₁ p).obj X) ≫ 𝟙 _) = _
      simp only [(DerivedCategory.homologyFunctor C₂ p).map_id, id_comp, comp_id]
    have hE1 : (eH₁.app X).hom =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C₁ p).hom.app X := by
      change 𝟙 _ ≫ (DerivedCategory.homologyFunctor C₁ p).map (𝟙 _) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C₁ p).hom.app X = _
      simp only [(DerivedCategory.homologyFunctor C₁ p).map_id, id_comp]
    have hE2 : (eH₂.app (G.obj X)).hom =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C₂ p).hom.app (G.obj X) := by
      change 𝟙 _ ≫ (DerivedCategory.homologyFunctor C₂ p).map (𝟙 _) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C₂ p).hom.app (G.obj X) = _
      simp only [(DerivedCategory.homologyFunctor C₂ p).map_id, id_comp]
    have hD : eD.hom.app ((DerivedCategory.singleFunctor C₁ p).obj X) ≫
        G.map ((DerivedCategory.singleFunctorCompHomologyFunctorIso C₁ p).hom.app X) =
        (DerivedCategory.homologyFunctor C₂ p).map
          ((G.mapDerivedCategorySingleFunctor p).hom.app X) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C₂ p).hom.app (G.obj X) := by
      have hLHS : G.map ((DerivedCategory.singleFunctorCompHomologyFunctorIso C₁ p).hom.app X) =
          G.map ((DerivedCategory.homologyFunctor C₁ p).map
            ((DerivedCategory.singleFunctorIsoCompQ C₁ p).hom.app X)) ≫
          G.map ((DerivedCategory.homologyFunctorFactors C₁ p).hom.app K) ≫
          G.map ((HomologicalComplex.homologyFunctorSingleIso C₁ (.up ℤ) p).hom.app X) := by
        change G.map ((DerivedCategory.homologyFunctor C₁ p).map
            ((DerivedCategory.singleFunctorIsoCompQ C₁ p).hom.app X) ≫
            𝟙 _ ≫ (DerivedCategory.homologyFunctorFactors C₁ p).hom.app K ≫
            (HomologicalComplex.homologyFunctorSingleIso C₁ (.up ℤ) p).hom.app X) = _
        simp only [id_comp, G.map_comp]
      have hRHS : (DerivedCategory.homologyFunctor C₂ p).map
            ((G.mapDerivedCategorySingleFunctor p).hom.app X) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso C₂ p).hom.app (G.obj X) =
          (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategory.map
            ((DerivedCategory.singleFunctorIsoCompQ C₁ p).hom.app X)) ≫
          (DerivedCategory.homologyFunctor C₂ p).map (G.mapDerivedCategoryFactors.hom.app K) ≫
          (DerivedCategory.homologyFunctor C₂ p).map (DerivedCategory.Q.map
            ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).hom.app X)) ≫
          (DerivedCategory.homologyFunctorFactors C₂ p).hom.app
            ((HomologicalComplex.single C₂ (.up ℤ) p).obj (G.obj X)) ≫
          (HomologicalComplex.homologyFunctorSingleIso C₂ (.up ℤ) p).hom.app (G.obj X) := by
        have hInv : (DerivedCategory.homologyFunctor C₂ p).map
              ((DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X)) ≫
            (DerivedCategory.homologyFunctor C₂ p).map
              ((DerivedCategory.singleFunctorIsoCompQ C₂ p).hom.app (G.obj X)) = 𝟙 _ := by
          rw [← (DerivedCategory.homologyFunctor C₂ p).map_comp, Iso.inv_hom_id_app,
            (DerivedCategory.homologyFunctor C₂ p).map_id]
        change (DerivedCategory.homologyFunctor C₂ p).map
              (G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₁ p).hom.app X) ≫
                𝟙 _ ≫ G.mapDerivedCategoryFactors.hom.app K ≫ 𝟙 _ ≫
                DerivedCategory.Q.map
                  ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).hom.app X) ≫
                𝟙 _ ≫ (DerivedCategory.singleFunctorIsoCompQ C₂ p).inv.app (G.obj X)) ≫
            ((DerivedCategory.homologyFunctor C₂ p).map
                ((DerivedCategory.singleFunctorIsoCompQ C₂ p).hom.app (G.obj X)) ≫
              𝟙 _ ≫ (DerivedCategory.homologyFunctorFactors C₂ p).hom.app _ ≫
              (HomologicalComplex.homologyFunctorSingleIso C₂ (.up ℤ) p).hom.app (G.obj X)) = _
        simp only [id_comp, (DerivedCategory.homologyFunctor C₂ p).map_comp, assoc,
          reassoc_of% hInv]
      rw [hLHS, hRHS]
      have hNatE := eD.hom.naturality ((DerivedCategory.singleFunctorIsoCompQ C₁ p).hom.app X)
      dsimp only [Functor.comp_map] at hNatE
      have hNatF := (DerivedCategory.homologyFunctorFactors C₂ p).hom.naturality
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) p).hom.app X)
      dsimp only [Functor.comp_map] at hNatF
      rw [← reassoc_of% hNatE, reassoc_of% hNatF, ← hCochain, reassoc_of% hQ]
    exact (congrArg₂ (· ≫ ·) hM1 (congrArg G.map hE1)).trans <|
      hD.trans (congrArg₂ (· ≫ ·) (congrArg (DerivedCategory.homologyFunctor C₂ p).map hSF.symm)
        hE2.symm)
  let f1 : G.obj X ⟶ _ := G.map (eH₁.app X).inv ≫
      (mapDerivedCategoryPlusHomologyIso G p).inv.app
        ((DerivedCategory.Plus.singleFunctor C₁ p).obj X)
  let f2 : G.obj X ⟶ _ := (eH₂.app (G.obj X)).inv ≫
      (DerivedCategory.Plus.homologyFunctor C₂ p).map
        ((mapDerivedCategoryPlusSingleIso G p).inv.app X)
  let m := (DerivedCategory.Plus.homologyFunctor C₂ p).map
      ((mapDerivedCategoryPlusSingleIso G p).hom.app X) ≫ (eH₂.app (G.obj X)).hom
  have _ : IsIso m :=
    @IsIso.comp_isIso _ _ _ _ _ _ _
      ((DerivedCategory.Plus.homologyFunctor C₂ p).map_isIso _) (Iso.isIso_hom _)
  refine (cancel_mono m).mp ?_
  have hR : f2 ≫ m = 𝟙 (G.obj X) :=
    (assoc _ _ _).trans <| (congrArg ((eH₂.app (G.obj X)).inv ≫ ·) <|
      (assoc _ _ _).symm.trans <| (congrArg (· ≫ (eH₂.app (G.obj X)).hom) <|
        ((DerivedCategory.Plus.homologyFunctor C₂ p).map_comp _ _).symm.trans <|
        (congrArg (DerivedCategory.Plus.homologyFunctor C₂ p).map
          (Iso.inv_hom_id_app (mapDerivedCategoryPlusSingleIso G p) X)).trans
        ((DerivedCategory.Plus.homologyFunctor C₂ p).map_id _)).trans (id_comp _)).trans
      (eH₂.app (G.obj X)).inv_hom_id
  have hL : f1 ≫ m = 𝟙 (G.obj X) :=
    (assoc _ _ _).trans <| (congrArg (G.map (eH₁.app X).inv ≫ ·) <|
      (congrArg (_ ≫ ·) hev.symm).trans <| (assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (Iso.inv_hom_id_app (mapDerivedCategoryPlusHomologyIso G p) _)).trans
      (id_comp _)).trans <| (G.map_comp _ _).symm.trans <|
      (congrArg G.map (eH₁.app X).inv_hom_id).trans (G.map_id _)
  exact hL.trans hR.symm

private def derivedBaseChangeHomologyIso {CB CP CU CPU : Type*}
    [Category* CB] [Category* CP] [Category* CU] [Category* CPU]
    [Abelian CB] [Abelian CP] [Abelian CU] [Abelian CPU]
    [EnoughInjectives CP] [EnoughInjectives CPU]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CU] [HasDerivedCategory CPU]
    (pf : CP ⥤ CB) (pfU : CPU ⥤ CU) (ιs : CB ⥤ CU) (ιs' : CP ⥤ CPU)
    [pf.Additive] [pfU.Additive]
    [ιs.Additive] [PreservesFiniteLimits ιs] [PreservesFiniteColimits ιs]
    [ιs'.Additive] [PreservesFiniteLimits ιs'] [PreservesFiniteColimits ιs']
    (eD : pf.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus ιs ≅
      mapDerivedCategoryPlus ιs' ⋙ pfU.rightDerivedFunctorPlus)
    (q : ℕ) (HB : CP ⥤ CB) (HU : CPU ⥤ CU)
    (eB : DerivedCategory.Plus.singleFunctor CP 0 ⋙ pf.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CB (q : ℤ) ≅ HB)
    (eU : DerivedCategory.Plus.singleFunctor CPU 0 ⋙ pfU.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CU (q : ℤ) ≅ HU) :
    HB ⋙ ιs ≅ ιs' ⋙ HU :=
  NatIso.ofComponents (fun F ↦
    ιs.mapIso (eB.symm.app F) ≪≫
    (mapDerivedCategoryPlusHomologyIso ιs (q : ℤ)).symm.app _ ≪≫
    (DerivedCategory.Plus.homologyFunctor CU (q : ℤ)).mapIso
      (eD.app _ ≪≫ pfU.rightDerivedFunctorPlus.mapIso
        ((mapDerivedCategoryPlusSingleIso ιs' 0).app F)) ≪≫
    eU.app (ιs'.obj F)) fun {F₁ F₂} f ↦ by
      let HQ := DerivedCategory.Plus.homologyFunctor CU (q : ℤ)
      let s0 := (DerivedCategory.Plus.singleFunctor CP 0).map f
      have h1 : ιs.map (HB.map f) ≫ ιs.map (eB.inv.app F₂) =
          ιs.map (eB.inv.app F₁) ≫ ιs.map ((DerivedCategory.Plus.homologyFunctor CB (q : ℤ)).map
            (pf.rightDerivedFunctorPlus.map s0)) :=
        (ιs.map_comp _ _).symm.trans <| (congrArg ιs.map (eB.inv.naturality f)).trans
          (ιs.map_comp _ _)
      have h2 := (mapDerivedCategoryPlusHomologyIso ιs (q : ℤ)).inv.naturality
        (pf.rightDerivedFunctorPlus.map s0)
      have h3 : HQ.map ((mapDerivedCategoryPlus ιs).map (pf.rightDerivedFunctorPlus.map s0)) ≫
          HQ.map (eD.hom.app _ ≫
            pfU.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso ιs' 0).hom.app F₂)) =
          HQ.map (eD.hom.app _ ≫
            pfU.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso ιs' 0).hom.app F₁)) ≫
          HQ.map (pfU.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor CPU 0).map (ιs'.map f))) := by
        rw [← HQ.map_comp, ← HQ.map_comp]; congr 1
        have hD := eD.hom.naturality s0
        have hSingle := (mapDerivedCategoryPlusSingleIso ιs' 0).hom.naturality f
        dsimp only [Functor.comp_map] at hD hSingle
        rw [← assoc, hD, assoc, ← pfU.rightDerivedFunctorPlus.map_comp, hSingle,
          pfU.rightDerivedFunctorPlus.map_comp, assoc]
      have h4 := eU.hom.naturality (ιs'.map f)
      dsimp only [Functor.comp_map] at h2 h4
      exact (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1).trans <|
        (assoc _ _ _).trans <| (congrArg (ιs.map (eB.inv.app F₁) ≫ ·) <|
          (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h2).trans <|
          (assoc _ _ _).trans <| (congrArg (_ ≫ ·) <|
            (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h3).trans <|
            (assoc _ _ _).trans <| (congrArg (_ ≫ ·) h4).trans (assoc _ _ _).symm).trans
          (assoc _ _ _).symm).trans (assoc _ _ _).symm

private lemma derivedBaseChangeHomologyIso_cup_comm {CB CP CU CPU : Type*}
    [Category* CB] [Category* CP] [Category* CU] [Category* CPU]
    [Abelian CB] [Abelian CP] [Abelian CU] [Abelian CPU]
    [EnoughInjectives CP] [EnoughInjectives CPU]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CU] [HasDerivedCategory CPU]
    [HasExt.{u} CP] [HasExt.{u} CPU]
    (pf : CP ⥤ CB) (pfU : CPU ⥤ CU) (ιs : CB ⥤ CU) (ιs' : CP ⥤ CPU)
    [pf.Additive] [pfU.Additive]
    [ιs.Additive] [PreservesFiniteLimits ιs] [PreservesFiniteColimits ιs]
    [ιs'.Additive] [PreservesFiniteLimits ιs'] [PreservesFiniteColimits ιs']
    (ePF : pf ⋙ ιs ≅ ιs' ⋙ pfU)
    (eD : pf.rightDerivedFunctorPlus ⋙ mapDerivedCategoryPlus ιs ≅
      mapDerivedCategoryPlus ιs' ⋙ pfU.rightDerivedFunctorPlus)
    (hComp : ∀ (p : ℤ) (X : CP),
      (mapDerivedCategoryPlusSingleIso ιs p).inv.app (pf.obj X) ≫
        (mapDerivedCategoryPlus ιs).map (singlePlusRightDerivedComparison pf p X) ≫
        eD.hom.app ((DerivedCategory.Plus.singleFunctor CP p).obj X) =
      (DerivedCategory.Plus.singleFunctor CU p).map (ePF.hom.app X) ≫
        singlePlusRightDerivedComparison pfU p (ιs'.obj X) ≫
        pfU.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso ιs' p).inv.app X))
    {m : ℕ} (HB : CP ⥤ CB) (HU : CPU ⥤ CU)
    (eB : DerivedCategory.Plus.singleFunctor CP 0 ⋙ pf.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CB (m : ℤ) ≅ HB)
    (eU : DerivedCategory.Plus.singleFunctor CPU 0 ⋙ pfU.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CU (m : ℤ) ≅ HU)
    {F_B : CB} {F_P G_P : CP} (pushHom : F_B ⟶ pf.obj F_P) (γ : Ext.{u} F_P G_P m) :
    let eHB := (Functor.associator (DerivedCategory.Plus.singleFunctor CB (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor CB (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso CB (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso CB (m : ℤ)
    let eHU := (Functor.associator (DerivedCategory.Plus.singleFunctor CU (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor CU (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso CU (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso CU (m : ℤ)
    let cupB : F_B ⟶ HB.obj G_P :=
      (eHB.app F_B).inv ≫
      (DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor CB (m : ℤ)).map pushHom ≫
          singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
          pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)) ≫
      (eB.app G_P).hom
    let pushU : ιs.obj F_B ⟶ pfU.obj (ιs'.obj F_P) := ιs.map pushHom ≫ ePF.hom.app F_P
    let cupU : ιs.obj F_B ⟶ HU.obj (ιs'.obj G_P) :=
      (eHU.app (ιs.obj F_B)).inv ≫
      (DerivedCategory.Plus.homologyFunctor CU (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor CU (m : ℤ)).map pushU ≫
          singlePlusRightDerivedComparison pfU (m : ℤ) (ιs'.obj F_P) ≫
          pfU.rightDerivedFunctorPlus.map (extToSinglePlusHom (γ.mapExactFunctor ιs'))) ≫
      (eU.app (ιs'.obj G_P)).hom
    ιs.map cupB ≫ (derivedBaseChangeHomologyIso pf pfU ιs ιs' eD m HB HU eB eU).hom.app G_P =
      cupU := by
  intro eHB eHU cupB pushU cupU
  let H_U := DerivedCategory.Plus.homologyFunctor CU (m : ℤ)
  let eHom := mapDerivedCategoryPlusHomologyIso ιs (m : ℤ)
  let sB := (DerivedCategory.Plus.singleFunctor CB (m : ℤ)).map pushHom ≫
    singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
    pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)
  let sU := (DerivedCategory.Plus.singleFunctor CU (m : ℤ)).map pushU ≫
    singlePlusRightDerivedComparison pfU (m : ℤ) (ιs'.obj F_P) ≫
    pfU.rightDerivedFunctorPlus.map (extToSinglePlusHom (γ.mapExactFunctor ιs'))
  have hS : (mapDerivedCategoryPlusSingleIso ιs (m : ℤ)).inv.app F_B ≫
      (mapDerivedCategoryPlus ιs).map sB ≫
      eD.hom.app _ ≫
      pfU.rightDerivedFunctorPlus.map ((mapDerivedCategoryPlusSingleIso ιs' 0).hom.app G_P) =
      sU := by
    dsimp only [sB, sU, pushU]
    simp only [(mapDerivedCategoryPlus ιs).map_comp, assoc]
    have hnat1 := (mapDerivedCategoryPlusSingleIso ιs (m : ℤ)).inv.naturality pushHom
    dsimp only [Functor.comp_map] at hnat1
    have hnatD := eD.hom.naturality (extToSinglePlusHom γ)
    dsimp only [Functor.comp_map] at hnatD
    rw [← reassoc_of% hnat1, reassoc_of% hnatD]
    change _ ≫ (mapDerivedCategoryPlusSingleIso ιs (m : ℤ)).inv.app _ ≫
        (mapDerivedCategoryPlus ιs).map (singlePlusRightDerivedComparison pf _ F_P) ≫
        eD.hom.app ((DerivedCategory.Plus.singleFunctor CP (m : ℤ)).obj F_P) ≫ _ = _
    rw [reassoc_of% (hComp (m : ℤ) F_P),
      ← pfU.rightDerivedFunctorPlus.map_comp, ← pfU.rightDerivedFunctorPlus.map_comp]
    have hExt : (mapDerivedCategoryPlusSingleIso ιs' (m : ℤ)).inv.app F_P ≫
        (mapDerivedCategoryPlus ιs').map (extToSinglePlusHom γ) ≫
        (mapDerivedCategoryPlusSingleIso ιs' 0).hom.app G_P =
        extToSinglePlusHom (γ.mapExactFunctor ιs') := by
      have h0 := mapDerivedCategoryPlus_extToSinglePlusShiftHom ιs' γ 0 (m : ℤ) (add_zero _)
      rw [extToSinglePlusHom_eq_shift_zero, extToSinglePlusHom_eq_shift_zero] at h0
      rw [← assoc, h0, assoc, Iso.inv_hom_id_app]; exact comp_id _
    rw [hExt, Functor.map_comp, assoc]
  have hSingle : ιs.map (eHB.app F_B).inv ≫
      (eHom.inv.app ((DerivedCategory.Plus.singleFunctor CB (m : ℤ)).obj F_B)) =
      (eHU.app (ιs.obj F_B)).inv ≫
        H_U.map ((mapDerivedCategoryPlusSingleIso ιs (m : ℤ)).inv.app F_B) :=
    mapDerivedCategoryPlus_singleHomology_inv ιs (m : ℤ) F_B
  have hCupB : ιs.map cupB = ιs.map (eHB.app F_B).inv ≫
      ιs.map ((DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).map sB) ≫
      ιs.map (eB.app G_P).hom :=
    (ιs.map_comp _ _).trans (congrArg (ιs.map (eHB.app F_B).inv ≫ ·) (ιs.map_comp _ _))
  have hIsoApp :
      (derivedBaseChangeHomologyIso pf pfU ιs ιs' eD m HB HU eB eU).hom.app G_P =
      ιs.map (eB.app G_P).inv ≫
        eHom.inv.app
          (pf.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor CP 0).obj G_P)) ≫
        H_U.map (eD.hom.app _ ≫ pfU.rightDerivedFunctorPlus.map
          ((mapDerivedCategoryPlusSingleIso ιs' 0).hom.app G_P)) ≫
        (eU.app (ιs'.obj G_P)).hom := rfl
  rw [hCupB, hIsoApp, assoc, assoc, ← ιs.map_comp_assoc, Iso.hom_inv_id, ιs.map_id, id_comp]
  have hnat := eHom.inv.naturality sB
  dsimp only [Functor.comp_map] at hnat
  have hM : H_U.map ((mapDerivedCategoryPlusSingleIso ιs (m : ℤ)).inv.app F_B) ≫
      H_U.map ((mapDerivedCategoryPlus ιs).map sB) ≫
      H_U.map (eD.hom.app _ ≫ pfU.rightDerivedFunctorPlus.map
        ((mapDerivedCategoryPlusSingleIso ιs' 0).hom.app G_P)) ≫ (eU.app (ιs'.obj G_P)).hom =
      H_U.map sU ≫ (eU.app (ιs'.obj G_P)).hom := by
    rw [← H_U.map_comp_assoc, ← H_U.map_comp_assoc, assoc, hS]
  exact (congrArg (ιs.map (eHB.app F_B).inv ≫ ·) <|
    (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hnat).trans (assoc _ _ _)).trans <|
    (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hSingle).trans <|
    (assoc _ _ _).trans (congrArg ((eHU.app (ιs.obj F_B)).inv ≫ ·) hM)

private lemma isZero_rightDerived_smallEtalePullback_injective {P_U P U : Scheme.{u}}
    (π_U : P_U ⟶ U) (ι' : P_U ⟶ P) [Etale ι']
    (I : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] (q : ℕ) :
    IsZero (((π_U.smallEtalePushforward AddCommGrpCat.{u}).rightDerived (q + 1)).obj
      ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj I)) := by
  have _ : Injective ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj I) :=
    injective_smallEtalePullback_of_etale ι' I
  exact (π_U.smallEtalePushforward AddCommGrpCat.{u}).isZero_rightDerived_obj_injective_succ
    q ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj I)

private def derivedBaseChangeHomologyIsoOfAcyc {CB CP CU CPU : Type*}
    [Category* CB] [Category* CP] [Category* CU] [Category* CPU]
    [Abelian CB] [Abelian CP] [Abelian CU] [Abelian CPU]
    [EnoughInjectives CP] [EnoughInjectives CPU]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CU] [HasDerivedCategory CPU]
    (pf : CP ⥤ CB) (pfU : CPU ⥤ CU) (ιs : CB ⥤ CU) (ιs' : CP ⥤ CPU)
    [pf.Additive]
    [pfU.Additive] [PreservesFiniteLimits pfU]
    [ιs.Additive] [PreservesFiniteLimits ιs] [PreservesFiniteColimits ιs]
    [ιs'.Additive] [PreservesFiniteLimits ιs'] [PreservesFiniteColimits ιs']
    (ePF : pf ⋙ ιs ≅ ιs' ⋙ pfU)
    (hAcyc : ∀ (I : CP) [Injective I] (q : ℕ), IsZero ((pfU.rightDerived (q + 1)).obj (ιs'.obj I)))
    (q : ℕ) (HB : CP ⥤ CB) (HU : CPU ⥤ CU)
    (eB : DerivedCategory.Plus.singleFunctor CP 0 ⋙ pf.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CB (q : ℤ) ≅ HB)
    (eU : DerivedCategory.Plus.singleFunctor CPU 0 ⋙ pfU.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CU (q : ℤ) ≅ HU) :
    HB ⋙ ιs ≅ ιs' ⋙ HU :=
  derivedBaseChangeHomologyIso pf pfU ιs ιs' (derivedPushforwardCommIso pf pfU ιs ιs' ePF hAcyc)
    q HB HU eB eU

private lemma derivedBaseChangeHomologyIsoOfAcyc_cup_comm {CB CP CU CPU : Type*}
    [Category* CB] [Category* CP] [Category* CU] [Category* CPU]
    [Abelian CB] [Abelian CP] [Abelian CU] [Abelian CPU]
    [EnoughInjectives CP] [EnoughInjectives CPU]
    [HasDerivedCategory CB] [HasDerivedCategory CP]
    [HasDerivedCategory CU] [HasDerivedCategory CPU]
    [HasExt.{u} CP] [HasExt.{u} CPU]
    (pf : CP ⥤ CB) (pfU : CPU ⥤ CU) (ιs : CB ⥤ CU) (ιs' : CP ⥤ CPU)
    [pf.Additive]
    [pfU.Additive] [PreservesFiniteLimits pfU]
    [ιs.Additive] [PreservesFiniteLimits ιs] [PreservesFiniteColimits ιs]
    [ιs'.Additive] [PreservesFiniteLimits ιs'] [PreservesFiniteColimits ιs']
    (ePF : pf ⋙ ιs ≅ ιs' ⋙ pfU)
    (hAcyc : ∀ (I : CP) [Injective I] (q : ℕ), IsZero ((pfU.rightDerived (q + 1)).obj (ιs'.obj I)))
    {m : ℕ} (HB : CP ⥤ CB) (HU : CPU ⥤ CU)
    (eB : DerivedCategory.Plus.singleFunctor CP 0 ⋙ pf.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CB (m : ℤ) ≅ HB)
    (eU : DerivedCategory.Plus.singleFunctor CPU 0 ⋙ pfU.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor CU (m : ℤ) ≅ HU)
    {F_B : CB} {F_P G_P : CP} (pushHom : F_B ⟶ pf.obj F_P) (γ : Ext.{u} F_P G_P m) :
    let eHB := (Functor.associator (DerivedCategory.Plus.singleFunctor CB (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor CB (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso CB (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso CB (m : ℤ)
    let eHU := (Functor.associator (DerivedCategory.Plus.singleFunctor CU (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor CU (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso CU (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso CU (m : ℤ)
    let cupB : F_B ⟶ HB.obj G_P :=
      (eHB.app F_B).inv ≫
      (DerivedCategory.Plus.homologyFunctor CB (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor CB (m : ℤ)).map pushHom ≫
          singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
          pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)) ≫
      (eB.app G_P).hom
    let pushU : ιs.obj F_B ⟶ pfU.obj (ιs'.obj F_P) := ιs.map pushHom ≫ ePF.hom.app F_P
    let cupU : ιs.obj F_B ⟶ HU.obj (ιs'.obj G_P) :=
      (eHU.app (ιs.obj F_B)).inv ≫
      (DerivedCategory.Plus.homologyFunctor CU (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor CU (m : ℤ)).map pushU ≫
          singlePlusRightDerivedComparison pfU (m : ℤ) (ιs'.obj F_P) ≫
          pfU.rightDerivedFunctorPlus.map (extToSinglePlusHom (γ.mapExactFunctor ιs'))) ≫
      (eU.app (ιs'.obj G_P)).hom
    ιs.map cupB ≫
        (derivedBaseChangeHomologyIsoOfAcyc pf pfU ιs ιs' ePF hAcyc m HB HU eB eU).hom.app G_P =
      cupU :=
  derivedBaseChangeHomologyIso_cup_comm pf pfU ιs ιs' ePF
    (derivedPushforwardCommIso pf pfU ιs ιs' ePF hAcyc)
    (singlePlusRightDerivedComparison_derivedPushforwardCommIso pf pfU ιs ιs' ePF hAcyc)
    HB HU eB eU pushHom γ

/-- Cached `HasExt` witness for abelian small-étale sheaves on any scheme `X`. -/
theorem hasExt_smallEtaleAb (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance

attribute [local instance high] hasExt_smallEtaleAb

/-- **Unconditional Étale Derived Base Change on $D^+$**:
`Rπ_* ⋙ mapD(ι^*) ≅ mapD((ι')^*) ⋙ Rπ_{U,*}` for cartesian squares with étale arrows. -/
def smallEtaleDerivedBaseChangeIso {P B P_U U : Scheme.{u}} {π : P ⟶ B} {ι : U ⟶ B}
    {π_U : P_U ⟶ U} {ι' : P_U ⟶ P} (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι']
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P_U.smallEtaleTopology AddCommGrpCat.{u})] :
    (π.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        mapDerivedCategoryPlus (ι.smallEtalePullback AddCommGrpCat.{u}) ≅
      mapDerivedCategoryPlus (ι'.smallEtalePullback AddCommGrpCat.{u}) ⋙
        (π_U.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus :=
  derivedPushforwardCommIso
    (π.smallEtalePushforward AddCommGrpCat.{u}) (π_U.smallEtalePushforward AddCommGrpCat.{u})
    (ι.smallEtalePullback AddCommGrpCat.{u}) (ι'.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u})
    (fun I _ q ↦ isZero_rightDerived_smallEtalePullback_injective π_U ι' I q)

/-- **Unconditional Étale Higher Direct Image Base Change**:
`ι^*(R^q π_* F) ≅ R^q π_{U,*}((ι')^* F)` for every `q : ℕ` and abelian étale sheaf `F`. -/
def smallEtaleHigherDirectImageBaseChangeIso {P B P_U U : Scheme.{u}}
    {π : P ⟶ B} {ι : U ⟶ B} {π_U : P_U ⟶ U} {ι' : P_U ⟶ P}
    (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι']
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P_U.smallEtaleTopology AddCommGrpCat.{u})] (q : ℕ) :
    π.smallEtaleHigherDirectImage q ⋙ ι.smallEtalePullback AddCommGrpCat.{u} ≅
      ι'.smallEtalePullback AddCommGrpCat.{u} ⋙ π_U.smallEtaleHigherDirectImage q :=
  let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  let pfU := π_U.smallEtalePushforward AddCommGrpCat.{u}
  derivedBaseChangeHomologyIsoOfAcyc pf pfU
    (ι.smallEtalePullback AddCommGrpCat.{u}) (ι'.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u})
    (fun I _ q' ↦ isZero_rightDerived_smallEtalePullback_injective π_U ι' I q') q
    (π.smallEtaleHigherDirectImage q) (π_U.smallEtaleHigherDirectImage q)
    (pf.singleZeroCompRightDerivedPlusCohomologyIso q)
    (pfU.singleZeroCompRightDerivedPlusCohomologyIso q)

/-- Derived-homology-level étale base-change isomorphism before applying `R^q π_*` recovery. -/
def smallEtaleDerivedBaseChangeHomologyIso {P B P_U U : Scheme.{u}}
    {π : P ⟶ B} {ι : U ⟶ B} {π_U : P_U ⟶ U} {ι' : P_U ⟶ P}
    (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι']
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P_U.smallEtaleTopology AddCommGrpCat.{u})] (q : ℕ) :
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙
        (π.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor _ (q : ℤ)) ⋙
        ι.smallEtalePullback AddCommGrpCat.{u} ≅
      ι'.smallEtalePullback AddCommGrpCat.{u} ⋙
        (DerivedCategory.Plus.singleFunctor _ 0 ⋙
          (π_U.smallEtalePushforward AddCommGrpCat.{u}).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor _ (q : ℤ)) :=
  let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  let pfU := π_U.smallEtalePushforward AddCommGrpCat.{u}
  derivedBaseChangeHomologyIsoOfAcyc pf pfU
    (ι.smallEtalePullback AddCommGrpCat.{u}) (ι'.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u})
    (fun I _ q' ↦ isZero_rightDerived_smallEtalePullback_injective π_U ι' I q') q
    _ _ (Iso.refl _) (Iso.refl _)

/-- Helper commuting any `D^+` cup-product map with `smallEtaleDerivedBaseChangeHomologyIso`. -/
lemma smallEtaleDerivedBaseChangeHomologyIso_cup_comm {P B P_U U : Scheme.{u}}
    {π : P ⟶ B} {ι : U ⟶ B} {π_U : P_U ⟶ U} {ι' : P_U ⟶ P}
    (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι']
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P_U.smallEtaleTopology AddCommGrpCat.{u})]
    {F_B : Sheaf B.smallEtaleTopology AddCommGrpCat.{u}}
    {F_P G_P : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}}
    (pushHom : F_B ⟶ (π.smallEtalePushforward AddCommGrpCat.{u}).obj F_P)
    {m : ℕ} (γ : Ext.{u} F_P G_P m) :
    let pf := π.smallEtalePushforward AddCommGrpCat.{u}
    let pfU := π_U.smallEtalePushforward AddCommGrpCat.{u}
    let eHB := (Functor.associator
        (DerivedCategory.Plus.singleFunctor
          (Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor _ (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso _ (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso _ (m : ℤ)
    let eHU := (Functor.associator
        (DerivedCategory.Plus.singleFunctor
          (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor _ (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso _ (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso _ (m : ℤ)
    let cupB : F_B ⟶ (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).obj
        (pf.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G_P)) :=
      (eHB.app F_B).inv ≫
      (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushHom ≫
          singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
          pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ))
    let pushU : (ι.smallEtalePullback AddCommGrpCat.{u}).obj F_B ⟶
        pfU.obj ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj F_P) :=
      (ι.smallEtalePullback AddCommGrpCat.{u}).map pushHom ≫
        (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u}).hom.app F_P
    let cupU : (ι.smallEtalePullback AddCommGrpCat.{u}).obj F_B ⟶
        (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).obj
          (pfU.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj G_P))) :=
      (eHU.app _).inv ≫
      (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushU ≫
          singlePlusRightDerivedComparison pfU (m : ℤ) _ ≫
          pfU.rightDerivedFunctorPlus.map
            (extToSinglePlusHom
              (γ.mapExactFunctor (ι'.smallEtalePullback AddCommGrpCat.{u}))))
    (ι.smallEtalePullback AddCommGrpCat.{u}).map cupB ≫
        (smallEtaleDerivedBaseChangeHomologyIso hPB m).hom.app G_P =
      cupU := by
  intro pf pfU eHB eHU cupB pushU cupU
  have h := derivedBaseChangeHomologyIsoOfAcyc_cup_comm pf pfU
    (ι.smallEtalePullback AddCommGrpCat.{u}) (ι'.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u})
    (fun I _ q' ↦ isZero_rightDerived_smallEtalePullback_injective π_U ι' I q')
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ pf.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ (m : ℤ))
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ pfU.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ (m : ℤ))
    (Iso.refl _) (Iso.refl _) pushHom γ
  have hL : (eHB.app F_B).inv ≫
      ((DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushHom ≫
          singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
          pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)) ≫ 𝟙 _) = cupB :=
    congrArg ((eHB.app F_B).inv ≫ ·) (comp_id _)
  have hR : (eHU.app _).inv ≫
      ((DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushU ≫
          singlePlusRightDerivedComparison pfU (m : ℤ) _ ≫
          pfU.rightDerivedFunctorPlus.map
            (extToSinglePlusHom (γ.mapExactFunctor (ι'.smallEtalePullback AddCommGrpCat.{u})))) ≫
        𝟙 _) = cupU :=
    congrArg ((eHU.app _).inv ≫ ·) (comp_id _)
  exact (congrArg (fun f ↦ (ι.smallEtalePullback AddCommGrpCat.{u}).map f ≫
      (smallEtaleDerivedBaseChangeHomologyIso hPB m).hom.app G_P) hL.symm).trans (h.trans hR)

/-- Helper commuting any `D^+` cup-product map with `smallEtaleHigherDirectImageBaseChangeIso`. -/
lemma smallEtaleHigherDirectImageBaseChangeIso_cup_comm {P B P_U U : Scheme.{u}}
    {π : P ⟶ B} {ι : U ⟶ B} {π_U : P_U ⟶ U} {ι' : P_U ⟶ P}
    (hPB : IsPullback ι' π_U π ι) [Etale ι] [Etale ι']
    [HasDerivedCategory (Sheaf B.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory (Sheaf P_U.smallEtaleTopology AddCommGrpCat.{u})]
    {F_B : Sheaf B.smallEtaleTopology AddCommGrpCat.{u}}
    {F_P G_P : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}}
    (pushHom : F_B ⟶ (π.smallEtalePushforward AddCommGrpCat.{u}).obj F_P)
    {m : ℕ} (γ : Ext.{u} F_P G_P m) :
    let pf := π.smallEtalePushforward AddCommGrpCat.{u}
    let pfU := π_U.smallEtalePushforward AddCommGrpCat.{u}
    let eHB := (Functor.associator
        (DerivedCategory.Plus.singleFunctor
          (Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor _ (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso _ (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso _ (m : ℤ)
    let eHU := (Functor.associator
        (DerivedCategory.Plus.singleFunctor
          (Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (m : ℤ))
        DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor _ (m : ℤ))).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso _ (m : ℤ)) _ ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso _ (m : ℤ)
    let cupB : F_B ⟶ (π.smallEtaleHigherDirectImage m).obj G_P :=
      (eHB.app F_B).inv ≫
      (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushHom ≫
          singlePlusRightDerivedComparison pf (m : ℤ) F_P ≫
          pf.rightDerivedFunctorPlus.map (extToSinglePlusHom γ)) ≫
      ((pf.singleZeroCompRightDerivedPlusCohomologyIso m).app G_P).hom
    let pushU : (ι.smallEtalePullback AddCommGrpCat.{u}).obj F_B ⟶
        pfU.obj ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj F_P) :=
      (ι.smallEtalePullback AddCommGrpCat.{u}).map pushHom ≫
        (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u}).hom.app F_P
    let cupU : (ι.smallEtalePullback AddCommGrpCat.{u}).obj F_B ⟶
        (π_U.smallEtaleHigherDirectImage m).obj
          ((ι'.smallEtalePullback AddCommGrpCat.{u}).obj G_P) :=
      (eHU.app _).inv ≫
      (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((DerivedCategory.Plus.singleFunctor _ (m : ℤ)).map pushU ≫
          singlePlusRightDerivedComparison pfU (m : ℤ) _ ≫
          pfU.rightDerivedFunctorPlus.map
            (extToSinglePlusHom
              (γ.mapExactFunctor (ι'.smallEtalePullback AddCommGrpCat.{u})))) ≫
      ((pfU.singleZeroCompRightDerivedPlusCohomologyIso m).app _).hom
    (ι.smallEtalePullback AddCommGrpCat.{u}).map cupB ≫
        (smallEtaleHigherDirectImageBaseChangeIso hPB m).hom.app G_P =
      cupU :=
  let pf := π.smallEtalePushforward AddCommGrpCat.{u}
  let pfU := π_U.smallEtalePushforward AddCommGrpCat.{u}
  derivedBaseChangeHomologyIsoOfAcyc_cup_comm pf pfU
    (ι.smallEtalePullback AddCommGrpCat.{u}) (ι'.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePushforwardPullbackBaseChangeIso hPB AddCommGrpCat.{u})
    (fun I _ q' ↦ isZero_rightDerived_smallEtalePullback_injective π_U ι' I q')
    (π.smallEtaleHigherDirectImage m) (π_U.smallEtaleHigherDirectImage m)
    (pf.singleZeroCompRightDerivedPlusCohomologyIso m)
    (pfU.singleZeroCompRightDerivedPlusCohomologyIso m)
    pushHom γ

end EtaleDerivedBaseChange

/-! ### 3. Geometric Stalk Pullback Isomorphism -/

section StalkPullback

private def elementsEquivOfFiberIso {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
  counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp))

/-- For any morphism `f : U ⟶ S` and geometric points `t : Spec Ω ⟶ U`, `s : Spec Ω ⟶ S`
with `t ≫ f = s`, taking abelian étale stalks at `s` agrees with pulling back along `f` and
taking stalks at `t`. -/
def smallEtalePullbackStalkIsoAb {S U : Scheme.{u}} (f : U ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U) (s : Spec (.of Ω) ⟶ S)
    (ht : t ≫ f = s) :
    (Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u}) ≅
      f.smallEtalePullback AddCommGrpCat.{u} ⋙
        (Scheme.pointSmallEtale t).sheafFiber (A := AddCommGrpCat.{u}) := by
  subst ht
  let eqv := elementsEquivOfFiberIso (smallEtaleBaseChangeFiberIso f t).symm
  have : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
  have : InitiallySmall.{u}
      (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale t).fiber).Elements :=
    initiallySmall_of_initial_of_initiallySmall eqv.functor
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous Ab.{u}
      S.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward Ab.{u}
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let pIso := smallEtaleBaseChangeFiberIso f t
  let ptIso : Scheme.pointSmallEtale (t ≫ f) ≅
      (Scheme.pointSmallEtale t).comap f.smallEtaleBaseChange hcp :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  let eBack : f.smallEtalePullback Ab.{u} ⋙
      (Scheme.pointSmallEtale t).sheafFiber (A := Ab.{u}) ≅
      (Scheme.pointSmallEtale (t ≫ f)).sheafFiber (A := Ab.{u}) :=
    ((Scheme.pointSmallEtale t).sheafFiberComapIso f.smallEtaleBaseChange hcp Ab.{u}).symm ≪≫
      ⟨ptIso.hom.sheafFiber, ptIso.inv.sheafFiber,
        by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id]; simp,
        by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id]; simp⟩
  exact eBack.symm


end StalkPullback

end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleBaseChange
