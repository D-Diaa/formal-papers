/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjPurityBase

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.RingTheory.Flat.CategoryTheory
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.AffineComplement

/-!
# Closed-Support Adjunction, Projection Formula, and Derived Local Cohomology

Unconditional small-étale closed-support purity engine under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Closed-support adjunction $i_* \dashv i^!$**: exactness of closed pushforward $i_*$ on
   $\mathbf{Sh}(\cdot_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$, compatibility of `forgetModSheaf`
   with small-étale pullback, construction of the closed-support right adjoint
   $i^!(F) = \ker(\pi_* F \to (\pi \circ j)_* j^* F)$ along any retracted closed immersion
   $\pi \circ i = \mathrm{id}_Z$, and the canonical identification $i_* \mathbb{1}_Z \cong
   \Lambda_{X, U}$.
2. **Projection formula, derived $R^q i^!$, and right-cup compatibility**: stalkwise-flat exactness
   of `tensorRight`, the projection formula $\pi^* G \otimes i_* \mathbb{1}_Z \cong i_* G$,
   concentration of $R^q i^!$ in degree $2$ with
   $U(R^2 i^! F) \cong R^1 (\pi \circ j)_*^{\mathrm{Ab}} (U(j^* F))$, and forget-support
   compatibility for right relative cups.

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. VI §5.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped Polynomial LaurentPolynomial TensorProduct PaperLib ZeroObject
universe u v w
namespace PaperLib

/-! ### 1. Closed-Support Adjunction, Projection Formula, and Derived $R^q i^!$ -/
section ClosedSupportPurity

/-- Canonical isomorphism $\mathbb{1}_S \cong \Lambda_{\mathrm{id}_S}$ in
$\mathbf{Sh}(S_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$. -/
@[expose] def etaleUnitIsoFreeTop (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅
      (freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).obj (Scheme.Etale.mk (𝟙 S)) := by
  let T := Scheme.Etale.mk (𝟙 S); let hT := Scheme.Etale.mkIdTerminal S
  let s := S.smallEtaleTopology; let M := ModuleCat.{u} Λ
  let L := presheafToSheaf s M; let adj := sheafificationAdjunction s M
  let F₀ := (freeModuleYonedaSheafFunctor s Λ).obj T
  let s₀ := freeModuleYonedaSheafSectionsEquiv s Λ T F₀ (𝟙 _)
  let unitPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (𝟙_ (Sheaf s (ModuleCat.{u} Λ))).obj :=
    toSheafify s (𝟙_ _) ≫ (Functor.Monoidal.εIso L).inv.hom
  let η₀ : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ F₀.obj :=
    { app U := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ (F₀.obj.map (hT.from U.unop).op s₀))
      naturality {U V} g := ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ by
        change r • F₀.obj.map (hT.from V.unop).op s₀ =
          F₀.obj.map g (r • F₀.obj.map (hT.from U.unop).op s₀)
        rw [map_smul, ← ConcreteCategory.comp_apply, ← F₀.obj.map_comp, ← Quiver.Hom.op_unop g,
          ← op_comp, hT.hom_ext (g.unop ≫ hT.from U.unop) (hT.from V.unop)] }
  let hom := (Functor.Monoidal.εIso L).hom ≫ (adj.homEquiv _ F₀).symm η₀
  let inv := (freeModuleYonedaSheafSectionsEquiv s Λ T _).symm (unitPre.app (op T) (1 : Λ))
  refine ⟨hom, inv, ?_, ?_⟩
  · rw [← cancel_epi (Functor.Monoidal.εIso L).inv, Category.comp_id]
    apply (adj.homEquiv _ _).injective; rw [Adjunction.homEquiv_naturality_right]
    refine NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : Λ) ↦ ?_)
    have h1 : (adj.homEquiv _ _ ((Functor.Monoidal.εIso L).inv ≫ hom)).app U r =
        r • F₀.obj.map (hT.from U.unop).op s₀ := by
      dsimp only [hom]; rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]; rfl
    have h2 : (adj.homEquiv _ _ (Functor.Monoidal.εIso L).inv).app U r = unitPre.app U r := by
      rw [Adjunction.homEquiv_unit]; rfl
    change inv.hom.app U ((adj.homEquiv _ _ ((Functor.Monoidal.εIso L).inv ≫ hom)).app U r) =
      (adj.homEquiv _ _ (Functor.Monoidal.εIso L).inv).app U r
    rw [h1, h2, map_smul, ← ConcreteCategory.comp_apply, inv.hom.naturality,
      ConcreteCategory.comp_apply, show inv.hom.app (op T) s₀ = unitPre.app (op T) (1 : Λ) from by
        rw [← freeModuleYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
        exact LinearEquiv.apply_symm_apply _ _,
      ← ConcreteCategory.comp_apply, ← unitPre.naturality (hT.from U.unop).op]
    change r • (unitPre.app U (1 : Λ)) = unitPre.app U r
    rw [← map_smul]; exact congrArg (unitPre.app U) (smul_eq_mul r 1 |>.trans (mul_one r))
  · apply (freeModuleYonedaSheafSectionsEquiv s Λ T F₀).injective
    rw [freeModuleYonedaSheafSectionsEquiv_naturality_right,
      show freeModuleYonedaSheafSectionsEquiv s Λ T _ inv =
        unitPre.app (op T) (1 : Λ) from LinearEquiv.apply_symm_apply _ _]
    have h := congrArg (fun τ : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ F₀.obj ↦
      τ.app (op T) (1 : Λ)) (Equiv.apply_symm_apply (adj.homEquiv (𝟙_ _) F₀) η₀)
    change hom.hom.app (op T) (unitPre.app (op T) (1 : Λ)) =
      (1 : Λ) • F₀.obj.map (hT.from T).op s₀ at h
    rw [h, one_smul, hT.hom_ext (hT.from T) (𝟙 T), op_id, F₀.obj.map_id, ConcreteCategory.id_apply]
/-- Compatibility of `forgetRelativeModuleExtAddEquiv` with forgetting support `toH'` and
`forgetModuleExtAddEquiv`. -/
theorem forgetRelativeModuleExtAddEquiv_toH' (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    {U : S.Etale} (i : U ⟶ Scheme.Etale.mk (𝟙 S)) [Mono i]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
    (x : Ext.{u} (relativeFreeModuleYonedaSheaf S.smallEtaleTopology Λ i) F q) :
    let hT := Scheme.Etale.mkIdTerminal S
    (((forgetModSheaf S Λ).obj F).cohomologyPresheafObjIsoH q hT).hom
        (Sheaf.relativeH'.toH' ((forgetModSheaf S Λ).obj F) i q
          (forgetRelativeModuleExtAddEquiv S Λ i F q x)) =
      forgetModuleExtAddEquiv S Λ F q
        ((Ext.mk₀ ((etaleUnitIsoFreeTop S Λ).hom ≫
          cokernel.π ((freeModuleYonedaSheafFunctor S.smallEtaleTopology Λ).map i))).comp x
          (zero_add q)) := by
  dsimp only; let T := Scheme.Etale.mk (𝟙 S); let hT := Scheme.Etale.mkIdTerminal S
  let s := S.smallEtaleTopology; let cU := constantIntToForgetUnit S Λ
  let F₀ := (freeModuleYonedaSheafFunctor s Λ).obj T
  have hcomp_iso : hT.freeYonedaSheafIsoConstant.inv ≫ freeYonedaToForgetFreeModule S Λ T =
      cU ≫ (forgetModSheaf S Λ).map (etaleUnitIsoFreeTop S Λ).hom := by
    apply ((constantSheafAdj s AddCommGrpCat.{u} hT).homEquiv _ _).injective
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    rw [hT.freeYonedaSheafSectionsEquiv_inv_comp,
      show freeYonedaSheafSectionsEquiv s T _ (freeYonedaToForgetFreeModule S Λ T) =
        freeModuleYonedaSheafSectionsEquiv s Λ T F₀ (𝟙 F₀) from AddEquiv.apply_symm_apply _ _]
    let L := presheafToSheaf s (ModuleCat.{u} Λ)
    let unitPre : 𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (𝟙_ (Sheaf s (ModuleCat.{u} Λ))).obj :=
      toSheafify s (𝟙_ _) ≫ (Functor.Monoidal.εIso L).inv.hom
    have htri := (sheafificationAdjunction s AddCommGrpCat.{u}).homEquiv_unit _ _ cU
    have happ : (((toSheafify s _).app (op T) ≫ cU.hom.app (op T)) (ULift.up 1)) =
        unitPre.app (op T) (1 : Λ) :=
      (ConcreteCategory.congr_hom (congrArg (fun τ : (Functor.const S.Etaleᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ ((forgetModSheaf S Λ).obj (𝟙_ _)).obj ↦ τ.app (op T))
        (htri.symm.trans (Equiv.apply_symm_apply
          ((sheafificationAdjunction s AddCommGrpCat.{u}).homEquiv _ _) _))) (ULift.up 1)).trans
          (congrArg (unitPre.app (op T)) (Int.cast_one (R := Λ)))
    have hR_val : (etaleUnitIsoFreeTop S Λ).hom.hom.app (op T) (unitPre.app (op T) (1 : Λ)) =
        freeModuleYonedaSheafSectionsEquiv s Λ T F₀ (𝟙 F₀) := by
      have hinv := congrArg (freeModuleYonedaSheafSectionsEquiv s Λ T F₀)
        (etaleUnitIsoFreeTop S Λ).inv_hom_id
      rw [freeModuleYonedaSheafSectionsEquiv_naturality_right] at hinv
      exact (congrArg ((etaleUnitIsoFreeTop S Λ).hom.hom.app (op T))
        (LinearEquiv.apply_symm_apply (freeModuleYonedaSheafSectionsEquiv s Λ T _)
          (unitPre.app (op T) (1 : Λ))).symm).trans hinv
    change _ = (etaleUnitIsoFreeTop S Λ).hom.hom.app (op T)
      (((toSheafify s _).app (op T) ≫ cU.hom.app (op T)) (ULift.up 1))
    rw [happ, hR_val]
  have hL_eq : (((forgetModSheaf S Λ).obj F).cohomologyPresheafObjIsoH q hT).hom
        (Sheaf.relativeH'.toH' ((forgetModSheaf S Λ).obj F) i q
          (forgetRelativeModuleExtAddEquiv S Λ i F q x)) =
      (Ext.mk₀ (hT.freeYonedaSheafIsoConstant.inv ≫
        cokernel.π ((freeYonedaSheafFunctor s).map i) ≫
        relativeFreeYonedaToForgetRelativeFreeModule S Λ i)).comp
        (x.mapExactFunctor (forgetModSheaf S Λ)) (zero_add q) := by
    rw [Sheaf.cohomologyPresheafObjIsoH_hom_apply]
    have hto := Sheaf.relativeH'.H'AddEquivExt_toH' ((forgetModSheaf S Λ).obj F) i
      (forgetRelativeModuleExtAddEquiv S Λ i F q x)
    change (Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp
      (((forgetModSheaf S Λ).obj F).H'AddEquivExt q T (Sheaf.relativeH'.toH'
        ((forgetModSheaf S Λ).obj F) i q (forgetRelativeModuleExtAddEquiv S Λ i F q x)))
        (zero_add q) = _
    rw [hto, forgetRelativeModuleExtAddEquiv_apply, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
      Category.assoc]
  rw [hL_eq, forgetModuleExtAddEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc]
  congr 2
  rw [cokernel_π_relativeFreeYonedaToForgetRelativeFreeModule, ← Category.assoc, hcomp_iso,
    Category.assoc, ← (forgetModSheaf S Λ).map_comp]
/-- Closed pushforward $i_*$ on $\mathbf{Sh}(\cdot_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$ has zero
stalks outside $\mathrm{range}(i)$. -/
theorem isZero_closedPushforwardModStalk_of_notMem_range {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xbar : Spec (.of Ω) ⟶ X) (hx : xbar default ∉ Set.range i) :
    IsZero ((etaleStalk Λ xbar).obj ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) := by
  let Uf := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  have hF0 : IsZero (Uf.obj ((etaleStalk Λ xbar).obj
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G))) :=
    (isZero_closedPushforwardStalk_of_notMem i ((forgetModSheaf Z Λ).obj G) xbar hx).of_iso
      (((Scheme.pointSmallEtale xbar).sheafFiberCompIso Uf).symm.app _ ≪≫
        (Scheme.pointSmallEtale xbar).sheafFiber.mapIso ((forgetModSheafPushforwardIso i Λ).app G))
  rw [IsZero.iff_id_eq_zero] at hF0 ⊢
  exact Uf.map_injective (by rw [CategoryTheory.Functor.map_id, Functor.map_zero]; exact hF0)
/-- Closed pushforward $i_*$ on $\mathbf{Sh}(\cdot_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$ is
exact (preserves finite limits and finite colimits). -/
lemma exact_closedPushforwardMod {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (Λ : Type u) [CommRing Λ] :
    (i.smallEtalePushforward (ModuleCat.{u} Λ)).Additive ∧
      PreservesFiniteLimits (i.smallEtalePushforward (ModuleCat.{u} Λ)) ∧
      PreservesFiniteColimits (i.smallEtalePushforward (ModuleCat.{u} Λ)) := by
  have hLim : PreservesFiniteLimits (i.smallEtalePushforward (ModuleCat.{u} Λ)) :=
    let _ := (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  have hAdd : (i.smallEtalePushforward (ModuleCat.{u} Λ)).Additive :=
    (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).right_adjoint_additive
  have hEpi : (i.smallEtalePushforward (ModuleCat.{u} Λ)).PreservesEpimorphisms :=
    ⟨fun {F G} f _ ↦ by
      let pfI := i.smallEtalePushforward (ModuleCat.{u} Λ)
      let ePF := forgetModSheafPushforwardIso i Λ
      have : Epi ((i.smallEtalePushforward AddCommGrpCat.{u}).map ((forgetModSheaf Z Λ).map f)) :=
        Functor.map_epi _ _
      have hNat := ePF.hom.naturality f; dsimp only [Functor.comp_map] at hNat
      have : Epi ((forgetModSheaf X Λ).map (pfI.map f) ≫ ePF.hom.app G) := by
        rw [hNat]; exact epi_comp _ _
      have hU : Epi ((forgetModSheaf X Λ).map (pfI.map f)) := by
        have hcomp : ((forgetModSheaf X Λ).map (pfI.map f) ≫ ePF.hom.app G) ≫ ePF.inv.app G =
            (forgetModSheaf X Λ).map (pfI.map f) := by
          rw [Category.assoc, Iso.hom_inv_id_app]; dsimp only [Functor.comp_obj]
          rw [Category.comp_id]
        exact hcomp ▸ epi_comp _ _
      exact ⟨fun {H} g₁ g₂ hg ↦ (forgetModSheaf X Λ).map_injective <| (cancel_epi _).mp
        (by rw [← (forgetModSheaf X Λ).map_comp, ← (forgetModSheaf X Λ).map_comp, hg])⟩⟩
  have hHom : (i.smallEtalePushforward (ModuleCat.{u} Λ)).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact ⟨hAdd, hLim, Functor.preservesFiniteColimits_of_preservesHomology _⟩
private def retractBaseChangeIso {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    (hret : i ≫ π = 𝟙 Z) :
    π.smallEtaleBaseChange ⋙ i.smallEtaleBaseChange ≅ 𝟭 Z.Etale :=
  (Scheme.Hom.smallEtaleBaseChangeComp i π).symm ≪≫
    eqToIso (congrArg Scheme.Hom.smallEtaleBaseChange hret) ≪≫ Scheme.Hom.smallEtaleBaseChangeId Z
private def closedRetractIso {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z) (hret : i ≫ π = 𝟙 Z)
    (A : Type (u + 1)) [Category.{u} A] :
    𝟭 (Sheaf Z.smallEtaleTopology A) ≅
      i.smallEtalePushforward A ⋙ π.smallEtalePushforward A :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso ((retractBaseChangeIso i π hret).app U.unop).op)
        (fun {_ _} h ↦ ((F.obj.map_comp _ _).symm.trans
          (congrArg (fun k ↦ F.obj.map k.op)
            ((retractBaseChangeIso i π hret).hom.naturality h.unop).symm)).trans
            (F.obj.map_comp _ _)))
    (fun {_ _} α ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (α.hom.naturality ((retractBaseChangeIso i π hret).hom.app U.unop).op).symm)
private lemma homEquiv_leftAdjointUniq_ofNatIsoRight {C : Type*} [Category* C] {L R : C ⥤ C}
    (adj : L ⊣ R) (e : 𝟭 C ≅ R) (X : C) :
    adj.homEquiv X X (((adj.ofNatIsoRight e.symm).leftAdjointUniq Adjunction.id).hom.app X) =
      e.hom.app X := by
  let eL := (adj.ofNatIsoRight e.symm).leftAdjointUniq Adjunction.id
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (adj.ofNatIsoRight e.symm) Adjunction.id X
  rw [Adjunction.homEquiv_unit] at h
  have hnat := e.inv.naturality (eL.hom.app X)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  change (adj.unit.app X ≫ e.inv.app (L.obj X)) ≫ eL.hom.app X = 𝟙 X at h
  rw [Category.assoc, ← hnat, ← Category.assoc] at h
  have h' := congrArg (· ≫ e.hom.app X) h
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp,
    Functor.comp_obj, Functor.id_obj, Adjunction.homEquiv_unit] using h'
private lemma closedRetractIso_hom_unit {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    (closedRetractIso i π hret (ModuleCat.{u} Λ)).hom.app (𝟙_ _) =
      (π.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (𝟙_ _) ≫
        (π.smallEtalePushforward (ModuleCat.{u} Λ)).map
          ((Functor.Monoidal.εIso (π.smallEtalePullback (ModuleCat.{u} Λ))).inv ≫
            (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (𝟙_ _) ≫
            (i.smallEtalePushforward (ModuleCat.{u} Λ)).map
              (Functor.Monoidal.εIso (i.smallEtalePullback (ModuleCat.{u} Λ))).inv) := by
  let M := ModuleCat.{u} Λ; let sZ := Z.smallEtaleTopology
  let adjZ := sheafificationAdjunction sZ M; let _ := adjZ.rightAdjointLaxMonoidal
  let _ := (sheafificationAdjunction X.smallEtaleTopology M).rightAdjointLaxMonoidal
  have hε {A B : Scheme.{u}} (f : A ⟶ B) : (f.smallEtaleAdjunction M).unit.app (𝟙_ _) ≫
      (f.smallEtalePushforward M).map (Functor.Monoidal.εIso (f.smallEtalePullback M)).inv =
      Functor.LaxMonoidal.ε (f.smallEtalePushforward M) :=
    ((f.smallEtaleAdjunction M).homEquiv_unit (𝟙_ _) (𝟙_ _) _).symm.trans
      (Equiv.apply_symm_apply _ _)
  rw [Functor.map_comp, ← Category.assoc, hε π, hε i]
  refine (cancel_epi (Functor.Monoidal.εIso (presheafToSheaf sZ M)).inv).mp ?_
  apply (adjZ.homEquiv (𝟙_ _) _).injective
  rw [adjZ.homEquiv_naturality_right, adjZ.homEquiv_naturality_right]
  refine NatTrans.ext (funext fun U ↦ ?_)
  exact (((Functor.LaxMonoidal.ε (sheafToPresheaf sZ M)).naturality
    ((retractBaseChangeIso i π hret).hom.app U.unop).op).symm.trans (Category.id_comp _)).trans
    ((ε_sheafToPresheaf_comp_pushforward i Λ (π.smallEtaleBaseChange.obj U.unop)).symm.trans
      ((congrArg (· ≫ _) (ε_sheafToPresheaf_comp_pushforward π Λ U.unop).symm).trans
        (Category.assoc _ _ _)))
/-- Restriction natural transformation $\rho : \pi_* \to (\pi \circ j)_* \circ j^*$ on small-étale
module sheaves. -/
@[expose] def smallEtaleOpenRestrictNatTrans {U X Z : Scheme.{u}} (j : U ⟶ X) (π : X ⟶ Z)
    (Λ : Type u) [CommRing Λ] :
    π.smallEtalePushforward (ModuleCat.{u} Λ) ⟶
      j.smallEtalePullback (ModuleCat.{u} Λ) ⋙ (j ≫ π).smallEtalePushforward (ModuleCat.{u} Λ) where
  app F := (π.smallEtalePushforward (ModuleCat.{u} Λ)).map
      ((j.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
    (smallEtalePushforwardCompIso j π (ModuleCat.{u} Λ)).hom.app
      ((j.smallEtalePullback (ModuleCat.{u} Λ)).obj F)
  naturality {F G} f := by
    have hnat := (j.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.naturality f
    have hcomp := (smallEtalePushforwardCompIso j π (ModuleCat.{u} Λ)).hom.naturality
      ((j.smallEtalePullback (ModuleCat.{u} Λ)).map f)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat hcomp
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hnat,
      CategoryTheory.Functor.map_comp, Category.assoc, hcomp, Category.assoc]; rfl
/-- Closed-support right adjoint functor $R(F) = \ker(\pi_* F \to (\pi \circ j)_* j^* F)$ on
$\mathbf{Sh}(\cdot_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$. -/
@[expose] def smallEtaleClosedSupportRightAdjoint {U X Z : Scheme.{u}} (j : U ⟶ X) (π : X ⟶ Z)
    (Λ : Type u) [CommRing Λ] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ) where
  obj F := kernel ((smallEtaleOpenRestrictNatTrans j π Λ).app F)
  map {F G} f := kernel.map ((smallEtaleOpenRestrictNatTrans j π Λ).app F)
    ((smallEtaleOpenRestrictNatTrans j π Λ).app G)
    ((π.smallEtalePushforward (ModuleCat.{u} Λ)).map f)
    (((j ≫ π).smallEtalePushforward (ModuleCat.{u} Λ)).map
      ((j.smallEtalePullback (ModuleCat.{u} Λ)).map f))
    ((smallEtaleOpenRestrictNatTrans j π Λ).naturality f).symm
  map_id F := by apply equalizer.hom_ext; simp
  map_comp f g := by apply equalizer.hom_ext; simp
@[simp] lemma smallEtaleClosedSupportRightAdjoint_obj {U X Z : Scheme.{u}} (j : U ⟶ X)
    (π : X ⟶ Z) (Λ : Type u) [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtaleClosedSupportRightAdjoint j π Λ).obj F =
      kernel ((smallEtaleOpenRestrictNatTrans j π Λ).app F) := rfl
private def smallEtalePullbackForgetNatTrans {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ f.smallEtalePullback AddCommGrpCat.{u} ⟶
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ where
  app F :=
    ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))).symm
        ((forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
          (forgetModSheafPushforwardIso f Λ).hom.app _)
  naturality {F G} g := by
    let adjAb := f.smallEtaleAdjunction AddCommGrpCat.{u}
    let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
    let ePF := forgetModSheafPushforwardIso f Λ
    apply (adjAb.homEquiv ((forgetModSheaf Y Λ).obj F)
      ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj G))).injective
    have hn := ePF.hom.naturality ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g)
    have hnu := adjMod.unit.naturality g; dsimp only [Functor.comp_map, Functor.id_map] at hn hnu
    change adjAb.homEquiv _ _ ((f.smallEtalePullback AddCommGrpCat.{u}).map
      ((forgetModSheaf Y Λ).map g) ≫ (adjAb.homEquiv _ _).symm ((forgetModSheaf Y Λ).map
        (adjMod.unit.app G) ≫ ePF.hom.app _)) =
      adjAb.homEquiv _ _ ((adjAb.homEquiv _ _).symm ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
        ePF.hom.app _) ≫ (forgetModSheaf X Λ).map ((f.smallEtalePullback (ModuleCat.{u} Λ)).map g))
    rw [← adjAb.homEquiv_naturality_left_symm, ← adjAb.homEquiv_naturality_right_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ← hn, ← Category.assoc,
      ← Category.assoc, ← (forgetModSheaf Y Λ).map_comp, ← (forgetModSheaf Y Λ).map_comp, hnu]
private def elementsEquivOfFiberIso' {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom; inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun a ↦ Functor.Elements.isoMk (.refl a.1) (by simp))
  counitIso := NatIso.ofComponents (fun b ↦ Functor.Elements.isoMk (.refl b.1) (by simp))
private lemma initiallySmall_baseChangeFiber' {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{u} (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
  let eqv := elementsEquivOfFiberIso' (smallEtaleBaseChangeFiberIso f s).symm
  have : eqv.functor.IsLeftAdjoint := eqv.toAdjunction.isLeftAdjoint
  initiallySmall_of_initial_of_initiallySmall eqv.functor
private def smallEtalePullbackStalkIsoAb {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    f.smallEtalePullback AddCommGrpCat.{u} ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  have := initiallySmall_baseChangeFiber' f s
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let pIso := smallEtaleBaseChangeFiberIso f s
  let ptIso : Scheme.pointSmallEtale (s ≫ f) ≅
      (Scheme.pointSmallEtale s).comap f.smallEtaleBaseChange hcp :=
    ⟨⟨pIso.hom⟩, ⟨pIso.inv⟩, GrothendieckTopology.Point.hom_ext pIso.inv_hom_id,
      GrothendieckTopology.Point.hom_ext pIso.hom_inv_id⟩
  ((Scheme.pointSmallEtale s).sheafFiberComapIso f.smallEtaleBaseChange hcp
      AddCommGrpCat.{u}).symm ≪≫
    ⟨ptIso.hom.sheafFiber, ptIso.inv.sheafFiber,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.inv_hom_id]; simp,
      by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptIso.hom_inv_id]; simp⟩
private lemma isIso_etaleStalk_iff_ab {X : Scheme.{u}} (Λ : Type u) [CommRing Λ] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (φ : F ⟶ G) :
    IsIso ((etaleStalk Λ s).map φ) ↔
      IsIso ((Scheme.pointSmallEtale s).sheafFiber.map ((forgetModSheaf X Λ).map φ)) := by
  let Uf := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  let eS := (Scheme.pointSmallEtale s).sheafFiberCompIso Uf
  have hN := eS.inv.naturality φ; dsimp only [Functor.comp_map] at hN
  constructor <;> intro _
  · have : IsIso (eS.inv.app F ≫ (Scheme.pointSmallEtale s).sheafFiber.map
        ((forgetModSheaf X Λ).map φ)) := hN ▸ inferInstance
    exact IsIso.of_isIso_comp_left (eS.inv.app F) _
  · have : IsIso (Uf.map ((etaleStalk Λ s).map φ) ≫ eS.inv.app G) := hN.symm ▸ inferInstance
    have : IsIso (Uf.map ((etaleStalk Λ s).map φ)) := IsIso.of_isIso_comp_right _ (eS.inv.app G)
    exact isIso_of_reflects_iso _ Uf
private lemma toPresheafFiber_smallEtalePullbackStalkIsoAb_inv_comp_map {X Y : Scheme.{u}}
    (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (α : G ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj H) (U : Y.Etale)
    (u : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj U) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber U u G.obj ≫
      (smallEtalePullbackStalkIsoAb f s).inv.app G ≫
      (Scheme.pointSmallEtale s).sheafFiber.map
        (((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv G H).symm α) =
    α.hom.app (op U) ≫ (Scheme.pointSmallEtale s).toPresheafFiber (f.smallEtaleBaseChange.obj U)
        ((smallEtaleBaseChangeFiberIso f s).inv.app U u) H.obj := by
  let Ab := AddCommGrpCat.{u}; let bc := f.smallEtaleBaseChange
  have := initiallySmall_baseChangeFiber' f s
  have : (bc.sheafPushforwardContinuous Ab Y.smallEtaleTopology X.smallEtaleTopology
      ).IsRightAdjoint := f.instIsRightAdjointSmallEtalePushforward Ab
  let hcp := f.coverPreserving_smallEtaleBaseChange_etale
  let ΦX := Scheme.pointSmallEtale s; let ΦY := Scheme.pointSmallEtale (s ≫ f)
  let ΦC := ΦX.comap bc hcp; rw [f.smallEtaleAdjunction_def Ab]
  let pf := bc.sheafPushforwardContinuous Ab Y.smallEtaleTopology X.smallEtaleTopology
  let adjF := bc.sheafAdjunctionContinuous Ab Y.smallEtaleTopology X.smallEtaleTopology
  let adjX := ΦX.skyscraperSheafAdjunction (A := Ab)
  let adjC := ΦC.skyscraperSheafAdjunction (A := Ab)
  let v := (smallEtaleBaseChangeFiberIso f s).inv.app U u; let αb := (adjF.homEquiv G H).symm α
  let θ := (ΦX.sheafFiberComapIso bc hcp Ab).hom.app G ≫ ΦX.sheafFiber.map αb
  have h1 : ΦY.toPresheafFiber U u G.obj ≫ (smallEtalePullbackStalkIsoAb f s).inv.app G ≫
      ΦX.sheafFiber.map αb = ΦC.toPresheafFiber U v G.obj ≫ θ := by
    have hdesc : ΦY.toPresheafFiber U u G.obj ≫
        (⟨(smallEtaleBaseChangeFiberIso f s).inv⟩ : ΦC ⟶ ΦY).sheafFiber.app G =
        ΦC.toPresheafFiber U v G.obj :=
      ΦY.toPresheafFiber_presheafFiberDesc (P := G.obj)
        (fun X x ↦ ΦC.toPresheafFiber X ((smallEtaleBaseChangeFiberIso f s).inv.app X x) G.obj)
        (fun _ _ g x ↦ (ΦC.toPresheafFiber_w g _ G.obj).trans (congrArg
          (fun z ↦ ΦC.toPresheafFiber _ z G.obj)
          (congrArg (fun k : (ΦY.fiber.obj _ ⟶ ΦC.fiber.obj _) ↦ ConcreteCategory.hom k x)
            ((smallEtaleBaseChangeFiberIso f s).inv.naturality g)).symm)) U u
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ ΦX.sheafFiber.map αb)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hdesc))).trans (Category.assoc _ _ _)
  have hπ : ΦC.toPresheafFiber U v G.obj ≫ θ =
      (adjC.homEquiv G _ θ).hom.app (op U) ≫ Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v := by
    change ΦC.toPresheafFiber U v ((sheafToPresheaf Y.smallEtaleTopology _).obj G) ≫ θ = _
    rw [← ΦC.skyscraperPresheafHomEquiv_app_π θ U v]; congr 1
    exact (congrArg (fun τ ↦ τ.app (op U)) (ΦC.skyscraperSheafAdjunction_homEquiv_apply_hom θ)).symm
  have hmate : adjC.homEquiv G _ θ = α ≫ pf.map (adjX.unit.app H) := by
    have hu' : adjF.unit.app G ≫ pf.map (adjX.unit.app _) =
        adjC.unit.app G ≫ ΦC.skyscraperSheafFunctor.map
          ((ΦX.sheafFiberComapIso bc hcp Ab).hom.app G) :=
      (Category.comp_id _).symm.trans (unit_conjugateEquiv_symm (adjF.comp adjX) adjC
        (ΦX.skyscraperSheafFunctorCompSheafPushforwardContinuous bc hcp Ab).hom G)
    rw [Adjunction.homEquiv_unit, ΦC.skyscraperSheafFunctor.map_comp, ← Category.assoc, ← hu']
    have hnatX : αb ≫ adjX.unit.app H =
        adjX.unit.app _ ≫ ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb) :=
      adjX.unit.naturality αb
    change (adjF.unit.app G ≫ pf.map (adjX.unit.app _)) ≫
        pf.map (ΦX.skyscraperSheafFunctor.map (ΦX.sheafFiber.map αb)) = _
    rw [Category.assoc, ← pf.map_comp, ← hnatX, pf.map_comp, ← Category.assoc]
    exact congrArg (· ≫ pf.map (adjX.unit.app H))
      ((adjF.homEquiv_unit G H αb).symm.trans (Equiv.apply_symm_apply _ α))
  have hX : (adjX.unit.app H).hom.app (op (bc.obj U)) ≫ Pi.π (fun _ ↦ ΦX.sheafFiber.obj H) v =
      ΦX.toPresheafFiber (bc.obj U) v H.obj := by
    have hunitX : (adjX.unit.app H).hom =
        ΦX.skyscraperPresheafHomEquiv (𝟙 (ΦX.sheafFiber.obj H)) := by
      rw [← Adjunction.homEquiv_id]; exact ΦX.skyscraperSheafAdjunction_homEquiv_apply_hom _
    exact (congrArg (· ≫ Pi.π _ v) (congrArg (fun τ ↦ τ.app (op (bc.obj U))) hunitX)).trans
      ((ΦX.skyscraperPresheafHomEquiv_app_π (𝟙 _) (bc.obj U) v).trans (Category.comp_id _))
  exact h1.trans (hπ.trans ((congrArg (fun m : G ⟶ _ ↦ m.hom.app (op U) ≫ Pi.π _ v) hmate).trans
    ((Category.assoc (α.hom.app (op U)) _ _).trans (congrArg (α.hom.app (op U) ≫ ·) hX))))
private lemma isIso_smallEtalePullbackForgetNatTrans_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso ((smallEtalePullbackForgetNatTrans f Λ).app F) := by
  refine isIso_of_stalks_isIso _ fun Ω _ _ s ↦ ?_
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}; let ΦX := Scheme.pointSmallEtale s
  let ΦY := Scheme.pointSmallEtale (s ≫ f); let pbMod := f.smallEtalePullback (ModuleCat.{u} Λ)
  let adjMod := f.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let eStAb := (smallEtalePullbackStalkIsoAb f s).app ((forgetModSheaf Y Λ).obj F)
  let eStMod : ΦX.sheafFiber.obj ((forgetModSheaf X Λ).obj (pbMod.obj F)) ≅
      ΦY.sheafFiber.obj ((forgetModSheaf Y Λ).obj F) :=
    (ΦX.sheafFiberCompIso U).app (pbMod.obj F) ≪≫
      U.mapIso ((smallEtalePullbackStalkIsoMod f Λ s).app F) ≪≫ (ΦY.sheafFiberCompIso U).symm.app F
  have hcomp : eStAb.inv ≫ ΦX.sheafFiber.map ((smallEtalePullbackForgetNatTrans f Λ).app F) ≫
      eStMod.hom = 𝟙 (ΦY.sheafFiber.obj ((forgetModSheaf Y Λ).obj F)) := by
    apply ΦY.presheafFiber_hom_ext; intro V v
    change ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj ≫
        eStAb.inv ≫ ΦX.sheafFiber.map ((smallEtalePullbackForgetNatTrans f Λ).app F) ≫ eStMod.hom =
      ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj ≫ 𝟙 _; rw [Category.comp_id]
    have hAb := toPresheafFiber_smallEtalePullbackStalkIsoAb_inv_comp_map f s
      ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
        (forgetModSheafPushforwardIso f Λ).hom.app (pbMod.obj F)) V v
    have hMod := congrArg U.map (toPresheafFiber_smallEtalePullbackStalkIsoMod_inv_comp_map f Λ s
      (adjMod.unit.app F) V v)
    dsimp only [Functor.id_obj] at hAb hMod
    have hEqUnit : (adjMod.homEquiv F (pbMod.obj F)).symm (adjMod.unit.app F) = 𝟙 (pbMod.obj F) :=
      (Equiv.symm_apply_eq _).mpr <| by
        rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm
    let Vbc := f.smallEtaleBaseChange.obj V
    let vbc := (smallEtaleBaseChangeFiberIso f s).inv.app V v
    let stMod := smallEtalePullbackStalkIsoMod f Λ s; let eΦY := (ΦY.sheafFiberCompIso U).inv.app F
    let a := (adjMod.unit.app F).hom.app (op V)
    let b := ΦX.toPresheafFiber Vbc vbc (pbMod.obj F).obj; let c := stMod.hom.app F
    have hMod' : U.map (ΦY.toPresheafFiber V v F.obj ≫ stMod.inv.app F) = U.map (a ≫ b) := by
      rw [hEqUnit, CategoryTheory.Functor.map_id] at hMod
      exact (congrArg (fun k ↦ U.map (ΦY.toPresheafFiber V v F.obj ≫ k))
        (Category.comp_id (stMod.inv.app F))).symm.trans hMod
    have hA : ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj ≫
          eStAb.inv ≫ ΦX.sheafFiber.map ((smallEtalePullbackForgetNatTrans f Λ).app F) ≫
            eStMod.hom =
        ((forgetModSheaf Y Λ).map (adjMod.unit.app F) ≫
          (forgetModSheafPushforwardIso f Λ).hom.app (pbMod.obj F)).hom.app (op V) ≫
          ΦX.toPresheafFiber Vbc vbc ((forgetModSheaf X Λ).obj (pbMod.obj F)).obj ≫ eStMod.hom :=
      (congrArg (ΦY.toPresheafFiber V v _ ≫ ·)
        (Category.assoc eStAb.inv _ eStMod.hom).symm).trans <|
          (Category.assoc (ΦY.toPresheafFiber V v _) _ eStMod.hom).symm.trans <|
            (congrArg (· ≫ eStMod.hom) hAb).trans (Category.assoc _ _ eStMod.hom)
    rw [hA]
    have hB : ΦX.toPresheafFiber Vbc vbc ((forgetModSheaf X Λ).obj (pbMod.obj F)).obj ≫ eStMod.hom =
        U.map b ≫ U.map c ≫ eΦY := (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ U.map c ≫ eΦY)
      (ΦX.toPresheafFiber_presheafFiberCompIso_hom_app U _ _ (pbMod.obj F).obj)
    have h1 : U.map a ≫ U.map b ≫ U.map c ≫ eΦY = (U.map (a ≫ b) ≫ U.map c) ≫ eΦY :=
      (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ eΦY)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.map c) (U.map_comp a b).symm))
    have h2 : U.map (a ≫ b) ≫ U.map c = U.map (ΦY.toPresheafFiber V v F.obj) :=
      (congrArg (· ≫ U.map c) hMod'.symm).trans <| (U.map_comp _ c).symm.trans <| congrArg U.map <|
        (Category.assoc _ _ c).trans <| (congrArg (_ ≫ ·) (stMod.inv_hom_id_app F)).trans
          (Category.comp_id _)
    have h3 : U.map (ΦY.toPresheafFiber V v F.obj) ≫ eΦY =
        ΦY.toPresheafFiber V v ((forgetModSheaf Y Λ).obj F).obj :=
      (cancel_mono ((ΦY.sheafFiberCompIso U).hom.app F)).mp <| (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((ΦY.sheafFiberCompIso U).inv_hom_id_app F)).trans <|
          (Category.comp_id _).trans
            (ΦY.toPresheafFiber_presheafFiberCompIso_hom_app U V v F.obj).symm
    exact (congrArg (U.map a ≫ ·) hB).trans <| h1.trans <| (congrArg (· ≫ eΦY) h2).trans h3
  have : IsIso (eStAb.inv ≫ ΦX.sheafFiber.map ((smallEtalePullbackForgetNatTrans f Λ).app F) ≫
      eStMod.hom) := hcomp ▸ inferInstance
  have : IsIso (ΦX.sheafFiber.map ((smallEtalePullbackForgetNatTrans f Λ).app F) ≫ eStMod.hom) :=
    IsIso.of_isIso_comp_left eStAb.inv _
  exact IsIso.of_isIso_comp_right _ eStMod.hom
/-- Natural isomorphism commuting small étale pullback with forgetting module structure:
`forgetModSheaf Y Λ ⋙ f^*_Ab ≅ f^*_Mod ⋙ forgetModSheaf X Λ`. -/
def forgetModSheafPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ] :
    forgetModSheaf Y Λ ⋙ f.smallEtalePullback AddCommGrpCat.{u} ≅
      f.smallEtalePullback (ModuleCat.{u} Λ) ⋙ forgetModSheaf X Λ :=
  have _ : ∀ F, IsIso ((smallEtalePullbackForgetNatTrans f Λ).app F) :=
    isIso_smallEtalePullbackForgetNatTrans_app f Λ
  have _ : IsIso (smallEtalePullbackForgetNatTrans f Λ) := NatIso.isIso_of_isIso_app _
  asIso (smallEtalePullbackForgetNatTrans f Λ)
/-- Adjunction characterization of `forgetModSheafPullbackIso`: its mate under
$f^*_{\mathrm{Ab}} \dashv f_*^{\mathrm{Ab}}$ is the image of the module pullback unit composed
with `forgetModSheafPushforwardIso`. -/
theorem forgetModSheafPullbackIso_hom_app_adj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Λ : Type u) [CommRing Λ] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv ((forgetModSheaf Y Λ).obj F)
        ((forgetModSheaf X Λ).obj ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F))
        ((forgetModSheafPullbackIso f Λ).hom.app F) =
      (forgetModSheaf Y Λ).map ((f.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app F) ≫
        (forgetModSheafPushforwardIso f Λ).hom.app _ :=
  Equiv.apply_symm_apply _ _
private lemma exists_lift_closedImmersion_of_field' {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X)
    (hx : xbar default ∈ Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ by
    by_cases hmU : xbar default ∈ U.1
    · have hi0 : i.stalkMap z (X.presheaf.germ U.1 (i z) (hz ▸ hmU) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by
          simpa [Scheme.Hom.ker_apply] using hs, map_zero]
      have hmem' : X.presheaf.germ U.1 (xbar default) hmU s ∈ IsLocalRing.maximalIdeal _ := by
        have hm : X.presheaf.germ U.1 (i z) (hz ▸ hmU) s ∈ IsLocalRing.maximalIdeal _ := by
          by_contra hu; exact not_isUnit_zero (hi0 ▸
            (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom)
        exact (fun (y : X) (hy : y ∈ U.1) (heq : y = xbar default)
          (h : X.presheaf.germ U.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
          (i z) (hz ▸ hmU) hz hm
      have hU_top : xbar ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a default ▸ hmU
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso hU_top.symm).op ≪≫
          Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem' (isUnit_of_map_unit (xbar.stalkMap _).hom
        _ (by rw [Scheme.Hom.germ_stalkMap_apply]; exact (isUnit_iff_exists_inv.mpr
          (hF.mul_inv_cancel hne)).map ((Spec (.of Ω)).presheaf.germ _ default hmU).hom))
    · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ :=
        eq_bot_iff.mpr fun a ha ↦ hmU (Subsingleton.elim a default ▸ ha)
      rw [Scheme.Hom.ker_apply]
      exact (show Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) by
        rw [hU_bot]; infer_instance).elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩
private def closedRetractNatTrans {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z) (hret : i ≫ π = 𝟙 Z)
    (Λ : Type u) [CommRing Λ] :
    π.smallEtalePullback (ModuleCat.{u} Λ) ⟶ i.smallEtalePushforward (ModuleCat.{u} Λ) where
  app G := ((π.smallEtaleAdjunction (ModuleCat.{u} Λ)).homEquiv G _).symm
    ((closedRetractIso i π hret (ModuleCat.{u} Λ)).hom.app G)
  naturality {G H} f := by
    let adjπ := π.smallEtaleAdjunction (ModuleCat.{u} Λ)
    apply (adjπ.homEquiv G _).injective
    rw [adjπ.homEquiv_naturality_left, adjπ.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (closedRetractIso i π hret (ModuleCat.{u} Λ)).hom.naturality f
private lemma closedRetractNatTrans_stalk_and_epi {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    [IsClosedImmersion i] (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (zbar : Spec (.of Ω) ⟶ Z),
        IsIso ((etaleStalk Λ (zbar ≫ i)).map ((closedRetractNatTrans i π hret Λ).app G))) ∧
      Epi ((closedRetractNatTrans i π hret Λ).app G) := by
  let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let pfI := i.smallEtalePushforward M; let pfπ := π.smallEtalePushforward M
  let pbπ := π.smallEtalePullback M; let adjπ := π.smallEtaleAdjunction M
  let pfIAb := i.smallEtalePushforward Ab; let pfπAb := π.smallEtalePushforward Ab
  let pbπAb := π.smallEtalePullback Ab; let pbIAb := i.smallEtalePullback Ab
  let adjπAb := π.smallEtaleAdjunction Ab; let adjIAb := i.smallEtaleAdjunction Ab
  let U_Z := forgetModSheaf Z Λ; let U_X := forgetModSheaf X Λ
  let ePFπ := forgetModSheafPushforwardIso π Λ; let ePFi := forgetModSheafPushforwardIso i Λ
  let eRetAb := closedRetractIso i π hret Ab; let ηG := (closedRetractNatTrans i π hret Λ).app G
  let eRetLAb : pbπAb ⋙ pbIAb ≅ 𝟭 (Sheaf Z.smallEtaleTopology Ab) :=
    ((adjπAb.comp adjIAb).ofNatIsoRight eRetAb.symm).leftAdjointUniq Adjunction.id
  have hη_Ab : (forgetModSheafPullbackIso π Λ).hom.app G ≫ U_X.map ηG ≫ ePFi.hom.app G =
      adjIAb.unit.app (pbπAb.obj (U_Z.obj G)) ≫ pfIAb.map (eRetLAb.hom.app (U_Z.obj G)) := by
    apply (adjπAb.homEquiv (U_Z.obj G) (pfIAb.obj (U_Z.obj G))).injective
    have hRHS : adjπAb.homEquiv (U_Z.obj G) (pfIAb.obj (U_Z.obj G))
        (adjIAb.unit.app (pbπAb.obj (U_Z.obj G)) ≫ pfIAb.map (eRetLAb.hom.app (U_Z.obj G))) =
        eRetAb.hom.app (U_Z.obj G) := by
      rw [adjπAb.homEquiv_unit, pfπAb.map_comp, ← Category.assoc, ← Adjunction.comp_unit_app]
      exact (Adjunction.homEquiv_unit (adjπAb.comp adjIAb) _ _ _).symm.trans
        (homEquiv_leftAdjointUniq_ofNatIsoRight (adjπAb.comp adjIAb) eRetAb (U_Z.obj G))
    rw [hRHS]
    have h1 : adjπAb.homEquiv (U_Z.obj G) (pfIAb.obj (U_Z.obj G))
        ((forgetModSheafPullbackIso π Λ).hom.app G ≫ (U_X.map ηG ≫ ePFi.hom.app G)) =
        U_Z.map (adjπ.unit.app G) ≫ ePFπ.hom.app (pbπ.obj G) ≫
          pfπAb.map (U_X.map ηG ≫ ePFi.hom.app G) := by
      rw [adjπAb.homEquiv_naturality_right]
      dsimp only [adjπAb, U_Z, U_X, ePFπ, ePFi, Functor.comp_obj]
      rw [forgetModSheafPullbackIso_hom_app_adj, Category.assoc]
    have hnatπ := ePFπ.hom.naturality ηG; dsimp only [Functor.comp_map] at hnatπ
    rw [h1, pfπAb.map_comp, ← Category.assoc (ePFπ.hom.app _), ← hnatπ, Category.assoc,
      ← Category.assoc (U_Z.map _), ← U_Z.map_comp,
      show adjπ.unit.app G ≫ pfπ.map ηG = (closedRetractIso i π hret M).hom.app G from
        (adjπ.homEquiv_unit G (pfI.obj G) ηG).symm.trans (Equiv.apply_symm_apply _ _)]
    ext V s; rfl
  have hst {Ω : Type u} [Field Ω] [IsSepClosed Ω] (zbar : Spec (.of Ω) ⟶ Z) :
      IsIso ((etaleStalk Λ (zbar ≫ i)).map ηG) := by
    let Φ := (Scheme.pointSmallEtale (zbar ≫ i)).sheafFiber (A := Ab)
    have hAb : IsIso (Φ.map ((forgetModSheafPullbackIso π Λ).hom.app G ≫
        U_X.map ηG ≫ ePFi.hom.app G)) := by
      rw [hη_Ab, Functor.map_comp]
      have := isIso_stalk_closedPushforward_unit i (pbπAb.obj (U_Z.obj G)) zbar; infer_instance
    rw [Functor.map_comp, Functor.map_comp] at hAb
    have : IsIso (Φ.map (U_X.map ηG) ≫ Φ.map (ePFi.hom.app G)) :=
      IsIso.of_isIso_comp_left (Φ.map ((forgetModSheafPullbackIso π Λ).hom.app G)) _
    have := IsIso.of_isIso_comp_right (Φ.map (U_X.map ηG)) (Φ.map (ePFi.hom.app G))
    exact (isIso_etaleStalk_iff_ab Λ (zbar ≫ i) ηG).mpr this
  refine ⟨hst, ?_⟩
  have hU : Epi (U_X.map ηG) := by
    have hstEpi (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ X) :
        Epi ((Scheme.pointSmallEtale xbar).sheafFiber.map (U_X.map ηG)) := by
      by_cases hmem : xbar default ∈ Set.range i
      · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_of_field' i xbar hmem
        have := (isIso_etaleStalk_iff_ab Λ (zbar ≫ i) ηG).mp (hst zbar); infer_instance
      · exact ((isZero_closedPushforwardStalk_of_notMem i _ xbar hmem).of_iso
          ((Scheme.pointSmallEtale xbar).sheafFiber.mapIso (ePFi.app G))).epi _
    exact (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectEpimorphisms
      Ab).epi_iff _).mpr fun ⟨_, ⟨_⟩⟩ ↦ hstEpi _ _
  exact ⟨fun {H} g₁ g₂ hg ↦ U_X.map_injective <| (cancel_epi (U_X.map ηG)).mp
    (by rw [← U_X.map_comp, ← U_X.map_comp, hg])⟩
/-- **Closed-support adjunction $i_* \dashv i^!$** on small-étale sheaves of $\Lambda$-modules for
any closed immersion $i : Z \hookrightarrow X$ with complementary open $j : U \hookrightarrow X$
and retraction $\pi : X \to Z$ ($\pi \circ i = \mathrm{id}_Z$). -/
def smallEtaleClosedPushforwardAdj {U Z X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X)
    (π : X ⟶ Z) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    i.smallEtalePushforward (ModuleCat.{u} Λ) ⊣ smallEtaleClosedSupportRightAdjoint j π Λ := by
  let M := ModuleCat.{u} Λ; let pfI := i.smallEtalePushforward M
  let pfπ := π.smallEtalePushforward M; let pbπ := π.smallEtalePullback M
  let pbJ := j.smallEtalePullback M; let pfπJ := (j ≫ π).smallEtalePushforward M
  let adjπ := π.smallEtaleAdjunction M; let adjJ := j.smallEtaleAdjunction M
  let ρ := smallEtaleOpenRestrictNatTrans j π Λ
  let eRet := closedRetractIso i π hret M; let η := closedRetractNatTrans i π hret Λ
  have hjI0 (G : Sheaf Z.smallEtaleTopology M) : IsZero (pbJ.obj (pfI.obj G)) := by
    rw [IsZero.iff_id_eq_zero]
    have hIso : IsIso (0 : pbJ.obj (pfI.obj G) ⟶ 0) :=
      isIso_of_forall_isIso_etaleStalk _ fun Ω _ _ ubar ↦ by
        have h0 : IsZero ((etaleStalk Λ ubar).obj (pbJ.obj (pfI.obj G))) :=
          (isZero_closedPushforwardModStalk_of_notMem_range i Λ G (ubar ≫ j) (by
            have hmem : (ubar ≫ j) default ∈ Set.range j := ⟨ubar default, rfl⟩
            rwa [hcompl] at hmem)).of_iso ((smallEtalePullbackStalkIsoMod j Λ ubar).app (pfI.obj G))
        exact ⟨0, h0.eq_of_src _ _, ((etaleStalk Λ ubar).map_isZero (isZero_zero _)).eq_of_src _ _⟩
    exact (IsZero.of_iso (isZero_zero _) (asIso (0 : pbJ.obj (pfI.obj G) ⟶ 0))).eq_of_src _ _
  let toF (G : Sheaf Z.smallEtaleTopology M) (F : Sheaf X.smallEtaleTopology M)
      (φ : pfI.obj G ⟶ F) : G ⟶ (smallEtaleClosedSupportRightAdjoint j π Λ).obj F :=
    kernel.lift (ρ.app F) (eRet.hom.app G ≫ pfπ.map φ) <| by
      rw [Category.assoc, ρ.naturality φ, ← Category.assoc]; dsimp only [Functor.comp_map]
      rw [(hjI0 G).eq_of_src (pbJ.map φ) 0, pfπJ.map_zero, Limits.comp_zero]
  let invF (G : Sheaf Z.smallEtaleTopology M) (F : Sheaf X.smallEtaleTopology M)
      (ψ : G ⟶ (smallEtaleClosedSupportRightAdjoint j π Λ).obj F) : pfI.obj G ⟶ F :=
    let ψ₁ : G ⟶ pfπ.obj F := ψ ≫ kernel.ι (ρ.app F)
    let ψt : pbπ.obj G ⟶ F := (adjπ.homEquiv G F).symm ψ₁
    have hJ0 : pbJ.map ψt = 0 := by
      have hcomp : ((adjπ.comp adjJ).homEquiv G (pbJ.obj F)) (pbJ.map ψt) =
          ψ₁ ≫ pfπ.map (adjJ.unit.app F) := by
        rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
        have h1 : adjJ.homEquiv (pbπ.obj G) (pbJ.obj F) (pbJ.map ψt) = ψt ≫ adjJ.unit.app F :=
          (Adjunction.homEquiv_unit _ _ _ _).trans (adjJ.unit.naturality ψt).symm
        rw [h1, adjπ.homEquiv_naturality_right, Equiv.apply_symm_apply]
      apply ((adjπ.comp adjJ).homEquiv G (pbJ.obj F)).injective
      rw [hcomp, show ((adjπ.comp adjJ).homEquiv G (pbJ.obj F)) 0 = 0 from by
          rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero],
        ← cancel_mono ((smallEtalePushforwardCompIso j π M).hom.app (pbJ.obj F)),
        Limits.zero_comp, Category.assoc]
      exact (Category.assoc ψ (kernel.ι (ρ.app F)) (ρ.app F)).trans <|
        (congrArg (ψ ≫ ·) (kernel.condition (ρ.app F))).trans Limits.comp_zero
    have hker0 : kernel.ι (η.app G) ≫ ψt = 0 := by
      apply (forgetModSheaf X Λ).map_injective; rw [Functor.map_zero]
      let f := (forgetModSheaf X Λ).map (kernel.ι (η.app G) ≫ ψt)
      have hst (Ω : Type u) [Field Ω] [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ X) :
          (etaleStalk Λ xbar).map (kernel.ι (η.app G) ≫ ψt) = 0 := by
        by_cases hmem : xbar default ∈ Set.range j
        · have hsub : Set.range xbar ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦
            hz ▸ Subsingleton.elim z default ▸ hmem
          let ubar := IsOpenImmersion.lift j xbar hsub
          have hubar : ubar ≫ j = xbar := IsOpenImmersion.lift_fac j xbar hsub
          rw [← hubar, Functor.map_comp]
          have hnat := (smallEtalePullbackStalkIsoMod j Λ ubar).hom.naturality ψt
          dsimp only [Functor.comp_map] at hnat
          rw [hJ0, Functor.map_zero, Limits.zero_comp] at hnat
          rw [(cancel_epi ((smallEtalePullbackStalkIsoMod j Λ ubar).hom.app (pbπ.obj G))).mp
            (hnat.symm.trans Limits.comp_zero.symm), Limits.comp_zero]
        · have hmemI : xbar default ∈ Set.range i := by
            by_contra hni; exact hmem (hcompl.symm ▸ hni)
          obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_of_field' i xbar hmemI
          rw [Functor.map_comp]
          have := (closedRetractNatTrans_stalk_and_epi i π hret Λ G).1 zbar
          have hki0 : (etaleStalk Λ (zbar ≫ i)).map (kernel.ι (η.app G)) = 0 :=
            (cancel_mono ((etaleStalk Λ (zbar ≫ i)).map (η.app G))).mp (by
              rw [← Functor.map_comp, kernel.condition, Functor.map_zero, Limits.zero_comp])
          rw [hki0, Limits.zero_comp]
      have : IsIso (kernel.ι f) := isIso_of_stalks_isIso _ fun Ω _ _ s ↦ by
        have hf0 : (Scheme.pointSmallEtale s).sheafFiber.map f = 0 := by
          have eS := (Scheme.pointSmallEtale s).sheafFiberCompIso (forget₂ M AddCommGrpCat.{u})
          have hN := eS.inv.naturality (kernel.ι (η.app G) ≫ ψt)
          dsimp only [Functor.comp_map] at hN
          rw [← cancel_epi (eS.inv.app _), ← hN, hst _ s, Functor.map_zero,
            Limits.zero_comp, Limits.comp_zero]
        have hLim := isLimitOfPreserves (Scheme.pointSmallEtale s).sheafFiber (kernelIsKernel f)
        let A := (Scheme.pointSmallEtale s).sheafFiber.obj
          ((forgetModSheaf X Λ).obj (kernel (η.app G)))
        let c : Cone (parallelPair f 0 ⋙ (Scheme.pointSmallEtale s).sheafFiber) :=
          { pt := A
            π := { app := fun | .zero => 𝟙 A | .one => 0
                   naturality := fun _ _ φ ↦ by
                     cases φ with | id _ => simp | left => simp [hf0] | right => simp } }
        have h1 : hLim.lift c ≫ (Scheme.pointSmallEtale s).sheafFiber.map (kernel.ι f) = 𝟙 A :=
          hLim.fac c WalkingParallelPair.zero
        have : Mono ((Scheme.pointSmallEtale s).sheafFiber.map (kernel.ι f)) :=
          Functor.map_mono _ (kernel.ι f)
        exact ⟨hLim.lift c,
          (cancel_mono ((Scheme.pointSmallEtale s).sheafFiber.map (kernel.ι f))).mp
            (by rw [Category.assoc, h1, Category.comp_id, Category.id_comp]), h1⟩
      exact (cancel_epi (kernel.ι f)).mp ((kernel.condition f).trans Limits.comp_zero.symm)
    have := (closedRetractNatTrans_stalk_and_epi i π hret Λ G).2
    Abelian.epiDesc (η.app G) ψt hker0
  have hinv (G F) (ψ : G ⟶ (smallEtaleClosedSupportRightAdjoint j π Λ).obj F) :
      η.app G ≫ invF G F ψ = (adjπ.homEquiv G F).symm (ψ ≫ kernel.ι (ρ.app F)) := by
    have := (closedRetractNatTrans_stalk_and_epi i π hret Λ G).2
    exact Abelian.comp_epiDesc (η.app G) _ _
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := toF G F, invFun := invF G F
          left_inv := fun φ ↦ by
            have := (closedRetractNatTrans_stalk_and_epi i π hret Λ G).2
            refine (cancel_epi (η.app G)).mp <| (hinv G F (toF G F φ)).trans ?_
            have hli : toF G F φ ≫ kernel.ι (ρ.app F) = eRet.hom.app G ≫ pfπ.map φ :=
              kernel.lift_ι _ _ _
            rw [hli]; exact ((adjπ.homEquiv G F).symm_apply_eq).mpr (by
              rw [adjπ.homEquiv_naturality_right]
              exact congrArg (· ≫ pfπ.map φ) (Equiv.apply_symm_apply _ _).symm)
          right_inv := fun ψ ↦ by
            apply equalizer.hom_ext
            change kernel.lift (ρ.app F) (eRet.hom.app G ≫ pfπ.map (invF G F ψ)) _ ≫
              kernel.ι (ρ.app F) = ψ ≫ kernel.ι (ρ.app F)
            rw [kernel.lift_ι]
            have h1 := congrArg (adjπ.homEquiv G F) (hinv G F ψ)
            rw [adjπ.homEquiv_naturality_right, Equiv.apply_symm_apply] at h1
            exact (congrArg (· ≫ pfπ.map (invF G F ψ)) (Equiv.apply_symm_apply _ _).symm).trans h1 }
      homEquiv_naturality_left_symm := fun {G' G F} f ψ ↦ by
        have := (closedRetractNatTrans_stalk_and_epi i π hret Λ G').2
        refine (cancel_epi (η.app G')).mp <| (hinv G' F (f ≫ ψ)).trans ?_
        change (adjπ.homEquiv G' F).symm ((f ≫ ψ) ≫ kernel.ι (ρ.app F)) =
          η.app G' ≫ pfI.map f ≫ invF G F ψ
        rw [← Category.assoc, ← η.naturality f, Category.assoc, hinv G F ψ,
          ← adjπ.homEquiv_naturality_left_symm]
        exact congrArg (adjπ.homEquiv G' F).symm (Category.assoc f ψ (kernel.ι (ρ.app F)))
      homEquiv_naturality_right := fun {G F F'} φ g ↦ by
        apply equalizer.hom_ext
        change kernel.lift (ρ.app F') (eRet.hom.app G ≫ pfπ.map (φ ≫ g)) _ ≫ kernel.ι (ρ.app F') =
          (kernel.lift (ρ.app F) (eRet.hom.app G ≫ pfπ.map φ) _ ≫
            kernel.map (ρ.app F) (ρ.app F') (pfπ.map g) ((pbJ ⋙ pfπJ).map g)
              (ρ.naturality g).symm) ≫ kernel.ι (ρ.app F')
        exact (kernel.lift_ι (ρ.app F') _ _).trans <|
          (congrArg (eRet.hom.app G ≫ ·) (pfπ.map_comp φ g)).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ pfπ.map g) (kernel.lift_ι (ρ.app F) _ _).symm).trans <|
                (Category.assoc _ _ _).trans <|
                  (congrArg (_ ≫ ·) (kernel.lift_ι (ρ.app F') _ _).symm).trans
                    (Category.assoc _ _ _).symm }
private lemma smallEtaleClosedPushforwardAdj_unit_comp_ι {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) (π : X ⟶ Z) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).unit.app G ≫
        kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app
          ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) =
      (closedRetractIso i π hret (ModuleCat.{u} Λ)).hom.app G :=
  (kernel.lift_ι ((smallEtaleOpenRestrictNatTrans j π Λ).app
      ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G)) _ _).trans <|
    (congrArg (_ ≫ ·) ((π.smallEtalePushforward _).map_id _)).trans (Category.comp_id _)
/-- Compatibility of `smallEtaleClosedPushforwardAdj` with $\ker(\rho) \hookrightarrow \pi_*$:
the mate of $\varphi : i_* G \to F$ composed with $\ker(\rho_F) \hookrightarrow \pi_* F$ factors
as the invertible retraction unit $G \xrightarrow{\sim} \pi_* i_* G$ followed by $\pi_* \varphi$. -/
theorem smallEtaleClosedPushforwardAdj_homEquiv_comp_ι {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) (π : X ⟶ Z) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (φ : (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G ⟶ F) :
    (smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).homEquiv G F φ ≫
        kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app F) =
      ((smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).unit.app G ≫
        kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app
          ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G))) ≫
        (π.smallEtalePushforward (ModuleCat.{u} Λ)).map φ ∧
      IsIso ((smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).unit.app G ≫
        kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app
          ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj G))) :=
  ⟨(congrArg (· ≫ kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app F))
      ((smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).homEquiv_unit G F φ)).trans
    ((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·)
      (kernel.lift_ι ((smallEtaleOpenRestrictNatTrans j π Λ).app F) _ _)),
    (smallEtaleClosedPushforwardAdj_unit_comp_ι i j π hcompl hret Λ G) ▸ inferInstance⟩
/-- Unit-sheaf action of `smallEtaleClosedPushforwardAdj`: composing its unit on $\mathbb{1}_Z$
with $\ker(\rho) \hookrightarrow \pi_*$ equals the lax monoidal unit of $\pi_* \circ i_*$. -/
theorem smallEtaleClosedPushforwardAdj_unit_one_comp_ι {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) (π : X ⟶ Z) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    (smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).unit.app (𝟙_ _) ≫
        kernel.ι ((smallEtaleOpenRestrictNatTrans j π Λ).app
          ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj (𝟙_ _))) =
      (π.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (𝟙_ _) ≫
        (π.smallEtalePushforward (ModuleCat.{u} Λ)).map
          ((Functor.Monoidal.εIso (π.smallEtalePullback (ModuleCat.{u} Λ))).inv ≫
            (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (𝟙_ _) ≫
            (i.smallEtalePushforward (ModuleCat.{u} Λ)).map
              (Functor.Monoidal.εIso (i.smallEtalePullback (ModuleCat.{u} Λ))).inv) :=
  (smallEtaleClosedPushforwardAdj_unit_comp_ι i j π hcompl hret Λ (𝟙_ _)).trans
    (closedRetractIso_hom_unit i π hret Λ)
/-- For complementary closed $i : Z \hookrightarrow X$ and open $j : U \hookrightarrow X$,
$i_* \mathbb{1}_Z \cong \Lambda_{X, U}$ canonically. -/
def closedPushforwardUnitIsoRelativeFreeModule {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (Λ : Type u) [CommRing Λ] :
    (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))) ≅
      relativeFreeModuleYonedaSheaf X.smallEtaleTopology Λ
        (MorphismProperty.Over.homMk j (Category.comp_id j) :
          Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X)) := by
  let M := ModuleCat.{u} Λ; let sX := X.smallEtaleTopology
  let FY := freeModuleYonedaSheafFunctor sX Λ
  let jEt : Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk j (Category.comp_id j)
  let TX := Scheme.Etale.mk (𝟙 X); let pfI := i.smallEtalePushforward M
  let pbI := i.smallEtalePullback M; let adjI := i.smallEtaleAdjunction M
  let uTop : 𝟙_ (Sheaf sX M) ⟶ pfI.obj (𝟙_ _) :=
    adjI.unit.app (𝟙_ _) ≫ pfI.map (Functor.Monoidal.εIso pbI).inv
  have hj0 : FY.map jEt ≫ (etaleUnitIsoFreeTop X Λ).inv ≫ uTop = 0 := by
    apply (freeModuleYonedaSheafSectionsEquiv sX Λ (Scheme.Etale.mk j) (pfI.obj (𝟙_ _))).injective
    rw [map_zero]
    have : IsEmpty (i.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).left := ⟨fun y ↦ by
      let e := Comma.leftIso (i.smallEtaleBaseChangeCompForgetIso.app (Scheme.Etale.mk j))
      have hcomp : smallEtaleBaseChangeProj i (Scheme.Etale.mk j) ≫ j =
          (i.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).hom ≫ i :=
        (congrArg (· ≫ j) (smallEtaleBaseChangeProj_eq i (Scheme.Etale.mk j))).trans <|
          (Category.assoc e.hom (pullback.fst (Scheme.Etale.mk j).hom i) j).trans <|
          (congrArg (e.hom ≫ ·) (pullback.condition (f := (Scheme.Etale.mk j).hom) (g := i))).trans
            ((Category.assoc e.hom (pullback.snd (Scheme.Etale.mk j).hom i) i).symm.trans <|
              congrArg (· ≫ i) (Over.w (i.smallEtaleBaseChangeCompForgetIso.hom.app _)))
      have hjr : j (smallEtaleBaseChangeProj i (Scheme.Etale.mk j) y) ∈ Set.range j := ⟨_, rfl⟩
      rw [hcompl] at hjr; exact hjr ⟨(i.smallEtaleBaseChange.obj (Scheme.Etale.mk j)).hom y,
        (congrArg (fun φ : _ ⟶ X ↦ φ y) hcomp).symm⟩⟩
    exact (subsingleton_obj_of_isEmpty_smallEtale ((forgetModSheaf Z Λ).obj (𝟙_ _))
      (i.smallEtaleBaseChange.obj (Scheme.Etale.mk j))).elim _ _
  let α : relativeFreeModuleYonedaSheaf sX Λ jEt ⟶ pfI.obj (𝟙_ _) :=
    cokernel.desc _ ((etaleUnitIsoFreeTop X Λ).inv ≫ uTop) hj0
  have hIso : IsIso α := isIso_of_forall_isIso_etaleStalk α fun Ω _ _ xbar ↦ by
    let Φ := Scheme.pointSmallEtale xbar
    let Λ_U := FY.obj (Scheme.Etale.mk j); let Λ_X := FY.obj TX
    have : Mono jEt := ⟨fun {A} f₁ f₂ hf ↦ MorphismProperty.Over.Hom.ext <|
      (cancel_mono j).mp (congrArg (fun k : A ⟶ TX ↦ k.left) hf)⟩
    have hSE := (relativeFreeModuleYonedaSequence_shortExact sX Λ jEt).map (etaleStalk Λ xbar)
    by_cases hmem : xbar default ∈ Set.range i
    · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_of_field' i xbar hmem
      let st := etaleStalk Λ (zbar ≫ i); let Φz := Scheme.pointSmallEtale (zbar ≫ i)
      have hU0 : IsZero (st.obj Λ_U) := by
        let N := st.obj Λ_U
        have hFibEmpty : IsEmpty (Φz.fiber.obj (Scheme.Etale.mk j)) := ⟨fun v ↦ by
          let pt : Spec (.of Ω) := default
          have hjr : j (v.left pt) ∈ Set.range j := ⟨v.left pt, rfl⟩
          rw [hcompl] at hjr
          exact hjr ⟨zbar pt, (congrArg (fun φ : Spec (.of Ω) ⟶ X ↦ φ pt) (Over.w v)).symm⟩⟩
        rw [IsZero.iff_id_eq_zero]; apply (Φz.skyscraperSheafAdjunction.homEquiv Λ_U N).injective
        apply (freeModuleYonedaSheafSectionsEquiv sX Λ (Scheme.Etale.mk j) _).injective
        let x₁ := freeModuleYonedaSheafSectionsEquiv sX Λ (Scheme.Etale.mk j) (Φz.skyscraperSheaf N)
          (Φz.skyscraperSheafAdjunction.homEquiv Λ_U N (𝟙 N))
        let x₂ := freeModuleYonedaSheafSectionsEquiv sX Λ (Scheme.Etale.mk j) (Φz.skyscraperSheaf N)
          (Φz.skyscraperSheafAdjunction.homEquiv Λ_U N 0)
        have h1 := ConcreteCategory.congr_hom (Limits.Pi.hom_ext
          (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ x₁))
          (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ x₂)) fun a ↦ hFibEmpty.elim a) (1 : Λ)
        change (1 : Λ) • x₁ = (1 : Λ) • x₂ at h1; rwa [one_smul, one_smul] at h1
      have hπIso : IsIso (st.map (cokernel.π (FY.map jEt))) := by
        have : Mono (st.map (cokernel.π (FY.map jEt))) := hSE.exact.mono_g (hU0.eq_of_src _ _)
        have := hSE.epi_g; exact isIso_of_mono_of_epi _
      have huIso : IsIso (st.map uTop) := by
        have : IsIso (st.map (adjI.unit.app (𝟙_ (Sheaf sX M)))) := by
          have := isIso_stalk_closedPushforward_unit i ((forgetModSheaf X Λ).obj (𝟙_ _)) zbar
          have hNat : ((forgetModSheaf X Λ).map (adjI.unit.app (𝟙_ _)) ≫
                (forgetModSheafPushforwardIso i Λ).hom.app _) =
              (i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
                  ((forgetModSheaf X Λ).obj (𝟙_ _)) ≫
                (i.smallEtalePushforward AddCommGrpCat.{u}).map
                  ((forgetModSheafPullbackIso i Λ).hom.app (𝟙_ _)) :=
            (forgetModSheafPullbackIso_hom_app_adj i Λ (𝟙_ _)).symm.trans
              ((i.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv_unit _ _ _)
          have : IsIso (Φz.sheafFiber.map ((forgetModSheaf X Λ).map (adjI.unit.app (𝟙_ _)) ≫
              (forgetModSheafPushforwardIso i Λ).hom.app _)) := by
            rw [hNat, Functor.map_comp]; infer_instance
          rw [Functor.map_comp] at this
          exact (isIso_etaleStalk_iff_ab Λ (zbar ≫ i) _).mpr (IsIso.of_isIso_comp_right _
            (Φz.sheafFiber.map ((forgetModSheafPushforwardIso i Λ).hom.app _)))
        dsimp only [uTop]; rw [Functor.map_comp]; infer_instance
      have : IsIso (st.map (cokernel.π (FY.map jEt)) ≫ st.map α) := by
        rw [← Functor.map_comp, cokernel.π_desc, Functor.map_comp]; infer_instance
      exact IsIso.of_isIso_comp_left (st.map (cokernel.π (FY.map jEt))) _
    · have hTgt0 := isZero_closedPushforwardModStalk_of_notMem_range i Λ (𝟙_ _) xbar hmem
      have hSrc0 : IsZero ((etaleStalk Λ xbar).obj (relativeFreeModuleYonedaSheaf sX Λ jEt)) := by
        have hmemJ : xbar default ∈ Set.range j := by
          by_contra hnj; exact hmem (by rw [← compl_compl (Set.range i), ← hcompl]; exact hnj)
        have hsub : Set.range xbar ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦
          hz ▸ Subsingleton.elim z default ▸ hmemJ
        let ubar := IsOpenImmersion.lift j xbar hsub
        have hubar : ubar ≫ j = xbar := IsOpenImmersion.lift_fac j xbar hsub
        have hEpi : Epi ((etaleStalk Λ xbar).map (FY.map jEt)) := by
          refine ⟨fun {N} g₁ g₂ hg ↦ ?_⟩
          let vJ : Φ.fiber.obj (Scheme.Etale.mk j) := Over.homMk ubar hubar
          let adjS := Φ.skyscraperSheafAdjunction (A := M); apply (adjS.homEquiv Λ_X N).injective
          apply (freeModuleYonedaSheafSectionsEquiv sX Λ TX (Φ.skyscraperSheaf N)).injective
          let x₁ := freeModuleYonedaSheafSectionsEquiv sX Λ TX (Φ.skyscraperSheaf N)
            (adjS.homEquiv Λ_X N g₁)
          let x₂ := freeModuleYonedaSheafSectionsEquiv sX Λ TX (Φ.skyscraperSheaf N)
            (adjS.homEquiv Λ_X N g₂)
          have hRestr : (Φ.skyscraperSheaf N).obj.map jEt.op x₁ =
              (Φ.skyscraperSheaf N).obj.map jEt.op x₂ := by
            rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left,
              ← freeModuleYonedaSheafSectionsEquiv_naturality_left,
              ← adjS.homEquiv_naturality_left, ← adjS.homEquiv_naturality_left, hg]
          have hEq : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ x₁) =
              ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ x₂) := by
            refine Limits.Pi.hom_ext _ _ fun w ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
            have hw : w = Φ.fiber.map jEt vJ := Over.OverMorphism.ext <|
              (Category.comp_id w.left).symm.trans ((Over.w w).trans hubar.symm); subst hw
            have hπ := ConcreteCategory.congr_hom (Limits.Pi.lift_comp_π
              (fun v : Φ.fiber.obj (Scheme.Etale.mk j) ↦
                Limits.Pi.π (fun _ : Φ.fiber.obj TX ↦ N) (Φ.fiber.map jEt v)) vJ)
            let pW := Limits.Pi.π (fun _ : Φ.fiber.obj TX ↦ N) (Φ.fiber.map jEt vJ)
            have h1 : pW x₁ = pW x₂ := (hπ x₁).symm.trans ((congrArg
              (Limits.Pi.π (fun _ : Φ.fiber.obj (Scheme.Etale.mk j) ↦ N) vJ) hRestr).trans (hπ x₂))
            exact (pW.hom.map_smul r x₁).trans
              ((congrArg (r • ·) h1).trans (pW.hom.map_smul r x₂).symm)
          have h1 := ConcreteCategory.congr_hom hEq (1 : Λ)
          change (1 : Λ) • x₁ = (1 : Λ) • x₂ at h1; rwa [one_smul, one_smul] at h1
        have h0g : (etaleStalk Λ xbar).map (cokernel.π (FY.map jEt)) = 0 := by
          rw [← cancel_epi ((etaleStalk Λ xbar).map (FY.map jEt)),
            ← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero]
        have := hSE.epi_g; rw [IsZero.iff_id_eq_zero]
        exact (cancel_epi ((etaleStalk Λ xbar).map (cokernel.π _))).mp
          (by rw [Category.comp_id, Limits.comp_zero, h0g])
      exact ⟨0, hSrc0.eq_of_src _ _, hTgt0.eq_of_src _ _⟩
  exact (@asIso _ _ _ _ α hIso).symm
/-- Characterization of `(closedPushforwardUnitIsoRelativeFreeModule i j hcompl Λ).inv` via the
cokernel projection $\Lambda_X \twoheadrightarrow \Lambda_{X, U}$ and the unit morphism
$\mathbb{1}_X \to i_* \mathbb{1}_Z$. -/
theorem closedPushforwardUnitIsoRelativeFreeModule_inv_comp {U Z X : Scheme.{u}} (i : Z ⟶ X)
    (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (Λ : Type u) [CommRing Λ] :
    cokernel.π ((freeModuleYonedaSheafFunctor X.smallEtaleTopology Λ).map
        (MorphismProperty.Over.homMk j (Category.comp_id j) :
          Scheme.Etale.mk j ⟶ Scheme.Etale.mk (𝟙 X))) ≫
      (closedPushforwardUnitIsoRelativeFreeModule i j hcompl Λ).inv =
    (etaleUnitIsoFreeTop X Λ).inv ≫ (i.smallEtaleAdjunction (ModuleCat.{u} Λ)).unit.app (𝟙_ _) ≫
      (i.smallEtalePushforward (ModuleCat.{u} Λ)).map
        (Functor.Monoidal.εIso (i.smallEtalePullback (ModuleCat.{u} Λ))).inv :=
  cokernel.π_desc _ _ _
/-- Stalkwise-flatness implies exactness of `tensorRight F` on small-étale module sheaves. -/
theorem exact_tensorRight_of_stalks_flat {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      Module.Flat Λ ((etaleStalk Λ s).obj F)) :
    (tensorRight F).Additive ∧ PreservesFiniteLimits (tensorRight F) ∧
      PreservesFiniteColimits (tensorRight F) := by
  have hEx : PreservesFiniteLimits (tensorRight F) ∧ PreservesFiniteColimits (tensorRight F) :=
    ((Functor.exact_tfae (tensorRight F)).out 2 4).mp fun K hK ↦
      (ShortComplex.exact_iff_forall_exact_map_etaleStalk _).mpr fun Ω _ _ s ↦ by
        have _ := hF Ω s; let Fs := etaleStalk Λ s
        exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
          (Functor.Monoidal.μIso Fs K.X₁ F) (Functor.Monoidal.μIso Fs K.X₂ F)
          (Functor.Monoidal.μIso Fs K.X₃ F)
          (Functor.LaxMonoidal.μ_natural_left Fs K.f F).symm
          (Functor.LaxMonoidal.μ_natural_left Fs K.g F).symm)).mp
          (Module.Flat.rTensor_shortComplex_exact (Fs.obj F) _ (hK.map Fs))
  exact ⟨preservesFiniteLimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteLimits_iff _).mpr hEx.1), hEx.1, hEx.2⟩
private lemma isIso_closedPushforwardMod_counit_app {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso ((i.smallEtaleAdjunction (ModuleCat.{u} Λ)).counit.app G) := by
  let pfI := i.smallEtalePushforward (ModuleCat.{u} Λ)
  let adjI := i.smallEtaleAdjunction (ModuleCat.{u} Λ)
  refine isIso_of_forall_isIso_etaleStalk _ fun Ω' _ _ w ↦ ?_
  have hNat : (forgetModSheafPullbackIso i Λ).hom.app (pfI.obj G) ≫
        (forgetModSheaf Z Λ).map (adjI.counit.app G) =
      (i.smallEtalePullback AddCommGrpCat.{u}).map ((forgetModSheafPushforwardIso i Λ).hom.app G) ≫
        (i.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app ((forgetModSheaf Z Λ).obj G) := by
    let adjAb := i.smallEtaleAdjunction AddCommGrpCat.{u}
    apply (adjAb.homEquiv ((forgetModSheaf X Λ).obj (pfI.obj G))
      ((forgetModSheaf Z Λ).obj G)).injective
    have hnatI := (forgetModSheafPushforwardIso i Λ).hom.naturality (adjI.counit.app G)
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hnatI
    rw [adjAb.homEquiv_naturality_right]; dsimp only [adjAb, Functor.comp_obj]
    rw [forgetModSheafPullbackIso_hom_app_adj, Category.assoc, ← hnatI, ← Category.assoc,
      ← (forgetModSheaf X Λ).map_comp, adjI.right_triangle_components]
    have hL : (forgetModSheaf X Λ).map (𝟙 (pfI.obj G)) ≫
        (forgetModSheafPushforwardIso i Λ).hom.app G =
        (forgetModSheafPushforwardIso i Λ).hom.app G := by
      rw [(forgetModSheaf X Λ).map_id, Category.id_comp]
    have hR : adjAb.homEquiv ((forgetModSheaf X Λ).obj (pfI.obj G)) ((forgetModSheaf Z Λ).obj G)
        ((i.smallEtalePullback AddCommGrpCat.{u}).map
            ((forgetModSheafPushforwardIso i Λ).hom.app G) ≫
          adjAb.counit.app ((forgetModSheaf Z Λ).obj G)) =
        (forgetModSheafPushforwardIso i Λ).hom.app G := by
      rw [adjAb.homEquiv_naturality_left, adjAb.homEquiv_unit]; dsimp only [Functor.comp_obj]
      rw [adjAb.right_triangle_components, Category.comp_id]
    exact hL.trans hR.symm
  have : IsIso ((Scheme.pointSmallEtale w).sheafFiber.map
      ((forgetModSheafPullbackIso i Λ).hom.app (pfI.obj G) ≫
        (forgetModSheaf Z Λ).map (adjI.counit.app G))) := by
    rw [hNat, Functor.map_comp]; infer_instance
  rw [Functor.map_comp] at this
  exact (isIso_etaleStalk_iff_ab Λ w _).mpr (IsIso.of_isIso_comp_left
    ((Scheme.pointSmallEtale w).sheafFiber.map ((forgetModSheafPullbackIso i Λ).hom.app _)) _)
/-- Projection formula along a retracted closed immersion $i : Z \hookrightarrow X$ with
retraction $\pi : X \to Z$ ($\pi \circ i = \mathrm{id}_Z$):
$\pi^* G \otimes i_* \mathbb{1}_Z \cong i_* G$, naturally in
$G \in \mathbf{Sh}(Z_{\mathrm{ét}}, \mathrm{Mod}_\Lambda)$. -/
def pullbackTensorClosedPushforwardUnitIso {Z X : Scheme.{u}} (i : Z ⟶ X) (π : X ⟶ Z)
    [IsClosedImmersion i] (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    π.smallEtalePullback (ModuleCat.{u} Λ) ⋙
        tensorRight ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
          (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))) ≅
      i.smallEtalePushforward (ModuleCat.{u} Λ) := by
  let M := ModuleCat.{u} Λ
  let pfI := i.smallEtalePushforward M; let pfπ := π.smallEtalePushforward M
  let pbπ := π.smallEtalePullback M; let adjπ := π.smallEtaleAdjunction M
  let adjI := i.smallEtaleAdjunction M; let pbI := i.smallEtalePullback M
  let eRet := closedRetractIso i π hret M
  let eRetL : pbπ ⋙ pbI ≅ 𝟭 (Sheaf Z.smallEtaleTopology M) :=
    ((adjπ.comp adjI).ofNatIsoRight eRet.symm).leftAdjointUniq Adjunction.id
  let τ : pbπ ⋙ tensorRight (pfI.obj (𝟙_ _)) ⟶ pfI :=
    { app G := adjI.homEquiv (pbπ.obj G ⊗ pfI.obj (𝟙_ _)) G <|
        (Functor.Monoidal.μIso pbI (pbπ.obj G) (pfI.obj (𝟙_ _))).inv ≫
          (eRetL.hom.app G ⊗ₘ adjI.counit.app (𝟙_ _)) ≫ (ρ_ G).hom
      naturality {G H} f := by
        apply (adjI.homEquiv _ H).symm.injective
        rw [adjI.homEquiv_naturality_right_symm, adjI.homEquiv_naturality_left_symm]
        dsimp only [Functor.comp_obj, tensorRight, Functor.flip_obj_obj, curriedTensor_obj_obj]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        change pbI.map (pbπ.map f ▷ pfI.obj (𝟙_ _)) ≫ _ = _
        rw [← cancel_epi (Functor.Monoidal.μIso pbI (pbπ.obj G) (pfI.obj (𝟙_ _))).hom,
          Category.assoc (Functor.Monoidal.μIso pbI (pbπ.obj G) _).inv _ f, Iso.hom_inv_id_assoc,
          ← Category.assoc, Functor.Monoidal.μIso_hom, ← Functor.LaxMonoidal.μ_natural_left,
          ← Functor.Monoidal.μIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
        have hnat := eRetL.hom.naturality f; dsimp only [Functor.comp_map, Functor.id_map] at hnat
        rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          hnat, Category.id_comp]
        conv_lhs => rw [← Category.comp_id (adjI.counit.app (𝟙_ _)),
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc (eRetL.hom.app G)
            (adjI.counit.app (𝟙_ _)) f (𝟙 _)]
        dsimp only [Functor.id_obj]
        rw [MonoidalCategory.tensorHom_id, rightUnitor_naturality, Category.assoc] }
  have hIso : ∀ G, IsIso (τ.app G) := fun G ↦ isIso_of_forall_isIso_etaleStalk _ fun Ω _ _ xbar ↦ by
    by_cases hmem : xbar default ∈ Set.range i
    · obtain ⟨zbar, rfl⟩ := exists_lift_closedImmersion_of_field' i xbar hmem
      have : IsIso (adjI.counit.app (𝟙_ (Sheaf Z.smallEtaleTopology M))) :=
        isIso_closedPushforwardMod_counit_app i Λ (𝟙_ _)
      have : IsIso (pbI.map (τ.app G)) := by
        have := isIso_closedPushforwardMod_counit_app i Λ G
        have hcomp : pbI.map (τ.app G) ≫ adjI.counit.app G =
            (Functor.Monoidal.μIso pbI (pbπ.obj G) (pfI.obj (𝟙_ _))).inv ≫
              (eRetL.hom.app G ⊗ₘ adjI.counit.app (𝟙_ _)) ≫ (ρ_ G).hom :=
          (adjI.homEquiv_counit (pbπ.obj G ⊗ pfI.obj (𝟙_ _)) G (τ.app G)).symm.trans
            (Equiv.symm_apply_apply _ _)
        have : IsIso (pbI.map (τ.app G) ≫ adjI.counit.app G) := by rw [hcomp]; infer_instance
        exact IsIso.of_isIso_comp_right (pbI.map (τ.app G)) (adjI.counit.app G)
      have hNat := (smallEtalePullbackStalkIsoMod i Λ zbar).hom.naturality (τ.app G)
      dsimp only [Functor.comp_map] at hNat
      have : IsIso ((smallEtalePullbackStalkIsoMod i Λ zbar).hom.app _ ≫
          (etaleStalk Λ (zbar ≫ i)).map (τ.app G)) := hNat ▸ inferInstance
      exact IsIso.of_isIso_comp_left ((smallEtalePullbackStalkIsoMod i Λ zbar).hom.app _) _
    · have h0R := isZero_closedPushforwardModStalk_of_notMem_range i Λ G xbar hmem
      have h0U := isZero_closedPushforwardModStalk_of_notMem_range i Λ (𝟙_ _) xbar hmem
      have h0T : IsZero (MonoidalCategory.tensorObj ((etaleStalk Λ xbar).obj (pbπ.obj G))
          ((etaleStalk Λ xbar).obj (pfI.obj (𝟙_ _)))) := by
        rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h0U.eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.whiskerLeft_zero]
      have h0L : IsZero ((etaleStalk Λ xbar).obj (pbπ.obj G ⊗ pfI.obj (𝟙_ _))) :=
        h0T.of_iso ((Functor.Monoidal.μIso (etaleStalk Λ xbar) (pbπ.obj G) (pfI.obj (𝟙_ _))).symm)
      exact ⟨0, h0L.eq_of_src _ _, h0R.eq_of_src _ _⟩
  have : IsIso τ := NatIso.isIso_of_isIso_app τ; exact asIso τ
/-- Unit-sheaf coherence for `pullbackTensorClosedPushforwardUnitIso`: on $G = \mathbb{1}_Z$,
precomposing with $\lambda_K^{-1}$ and $\varepsilon_{\pi^*} \triangleright K$ yields
$\mathrm{id}_K$ for $K = i_* \mathbb{1}_Z$. -/
theorem pullbackTensorClosedPushforwardUnitIso_hom_unit {Z X : Scheme.{u}} (i : Z ⟶ X)
    (π : X ⟶ Z) [IsClosedImmersion i] (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ] :
    (λ_ ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))))).inv ≫
      ((Functor.Monoidal.εIso (π.smallEtalePullback (ModuleCat.{u} Λ))).hom ▷
        (i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
          (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))) ≫
      (pullbackTensorClosedPushforwardUnitIso i π hret Λ).hom.app (𝟙_ _) =
    𝟙 ((i.smallEtalePushforward (ModuleCat.{u} Λ)).obj
      (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)))) := by
  let M := ModuleCat.{u} Λ; let pbπ := π.smallEtalePullback M; let pbI := i.smallEtalePullback M
  let pfπ := π.smallEtalePushforward M; let pfI := i.smallEtalePushforward M
  let adjπ := π.smallEtaleAdjunction M; let adjI := i.smallEtaleAdjunction M
  let K := pfI.obj (𝟙_ (Sheaf Z.smallEtaleTopology M)); let eRet := closedRetractIso i π hret M
  let eRetL := ((adjπ.comp adjI).ofNatIsoRight eRet.symm).leftAdjointUniq Adjunction.id
  have heRetL : eRetL.hom.app (𝟙_ _) =
      pbI.map (Functor.Monoidal.εIso pbπ).inv ≫ (Functor.Monoidal.εIso pbI).inv := by
    apply ((adjπ.comp adjI).homEquiv (𝟙_ _) (𝟙_ _)).injective
    rw [homEquiv_leftAdjointUniq_ofNatIsoRight (adjπ.comp adjI) eRet (𝟙_ _),
      closedRetractIso_hom_unit i π hret Λ, Adjunction.homEquiv_unit, Adjunction.comp_unit_app,
      Category.assoc, Functor.comp_map, ← pfπ.map_comp, pfI.map_comp]
    have hnat := adjI.unit.naturality (Functor.Monoidal.εIso pbπ).inv
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    congr 2; rw [← Category.assoc, hnat, Category.assoc]
  apply (adjI.homEquiv K (𝟙_ _)).symm.injective
  rw [adjI.homEquiv_naturality_left_symm, adjI.homEquiv_naturality_left_symm,
    show (adjI.homEquiv K (𝟙_ _)).symm (𝟙 K) = adjI.counit.app (𝟙_ _) from
      (adjI.homEquiv_counit _ _ _).trans (by rw [pbI.map_id, Category.id_comp])]
  have hτ : (adjI.homEquiv (pbπ.obj (𝟙_ _) ⊗ K) (𝟙_ _)).symm
      ((pullbackTensorClosedPushforwardUnitIso i π hret Λ).hom.app (𝟙_ _)) =
      (Functor.Monoidal.μIso pbI (pbπ.obj (𝟙_ _)) K).inv ≫
        (eRetL.hom.app (𝟙_ _) ⊗ₘ adjI.counit.app (𝟙_ _)) ≫ (ρ_ (𝟙_ _)).hom :=
    Equiv.symm_apply_apply _ _
  change pbI.map (λ_ K).inv ≫ pbI.map ((Functor.Monoidal.εIso pbπ).hom ▷ K) ≫ _ = _
  rw [hτ, ← Category.assoc (pbI.map ((Functor.Monoidal.εIso pbπ).hom ▷ K)),
    Functor.Monoidal.μIso_inv, ← Functor.OplaxMonoidal.δ_natural_left, Category.assoc,
    ← Category.assoc _ (eRetL.hom.app (𝟙_ _) ⊗ₘ _), ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, heRetL, ← pbI.map_comp_assoc,
    Iso.hom_inv_id, pbI.map_id, Category.id_comp, Functor.Monoidal.εIso_inv,
    MonoidalCategory.tensorHom_def]; dsimp only [Functor.id_obj]
  rw [Category.assoc, reassoc_of% (Functor.OplaxMonoidal.left_unitality pbI K).symm,
    ← leftUnitor_inv_naturality_assoc, ← MonoidalCategory.unitors_equal, Iso.inv_hom_id,
    Category.comp_id]
/-- **Derived calculation of closed-support right adjoint $R^q i^!$**: for complementary closed
$i : Z \hookrightarrow X$ and open $j : U \hookrightarrow X$ with retraction $\pi : X \to Z$, if
$\pi_* F \xrightarrow{\sim} (\pi \circ j)_* j^* F$, $R^{q+1} \pi_* F = 0$, and
$R^{q+2} (\pi \circ j)_* j^* F = 0$ for all $q \ge 0$, then $R^q i^!(F) = 0$ for all $q \ne 2$ and
$U(R^2 i^!(F)) \cong R^1 (\pi \circ j)_*^{\mathrm{Ab}} (U(j^* F))$. -/
theorem closedSupportRightDerived_concentrated {U Z X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X)
    (π : X ⟶ Z) [IsClosedImmersion i] [IsOpenImmersion j]
    (hcompl : Set.range j = (Set.range i)ᶜ) (hret : i ≫ π = 𝟙 Z) (Λ : Type u) [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (h0 : IsIso ((smallEtaleOpenRestrictNatTrans j π Λ).app F))
    (hπ : ∀ q : ℕ, IsZero ((π.smallEtaleHigherDirectImage (q + 1)).obj
      ((forgetModSheaf X Λ).obj F)))
    (hπU : ∀ q : ℕ, IsZero (((j ≫ π).smallEtaleHigherDirectImage (q + 2)).obj
      ((forgetModSheaf U Λ).obj ((j.smallEtalePullback (ModuleCat.{u} Λ)).obj F)))) :
    let R := smallEtaleClosedSupportRightAdjoint j π Λ
    let _ : R.Additive :=
      (smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).right_adjoint_additive
    (∀ q : ℕ, q ≠ 2 → IsZero ((R.rightDerived q).obj F)) ∧
      Nonempty ((forgetModSheaf Z Λ).obj ((R.rightDerived 2).obj F) ≅
        ((j ≫ π).smallEtaleHigherDirectImage 1).obj
          ((forgetModSheaf U Λ).obj ((j.smallEtalePullback (ModuleCat.{u} Λ)).obj F))) := by
  let M := ModuleCat.{u} Λ; let Ab := AddCommGrpCat.{u}
  let R := smallEtaleClosedSupportRightAdjoint j π Λ
  have : R.Additive := (smallEtaleClosedPushforwardAdj i j π hcompl hret Λ).right_adjoint_additive
  let pfπ := π.smallEtalePushforward M; let pbJ := j.smallEtalePullback M
  let pfπJ := (j ≫ π).smallEtalePushforward M; let ρ := smallEtaleOpenRestrictNatTrans j π Λ
  have hρ_epi (I : Sheaf X.smallEtaleTopology M) [Injective I] : Epi (ρ.app I) := by
    let U₀ := Scheme.Etale.mk j; let adjJ := j.smallEtaleAdjunction M
    let ov := Scheme.Etale.overEquivalence U₀; let sX := X.smallEtaleTopology
    let sU := U.smallEtaleTopology; let sZ := Z.smallEtaleTopology
    let comm1 : sheafToPresheaf sX M ⋙
        (Functor.whiskeringLeft U₀.left.Etaleᵒᵖ X.Etaleᵒᵖ M).obj (ov.inverse ⋙ Over.forget U₀).op ≅
        Scheme.Etale.sheafRestrict U₀ M ⋙ sheafToPresheaf sU M :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
    let comm2 : sheafToPresheaf sU M ⋙
        (Functor.whiskeringLeft X.Etaleᵒᵖ U₀.left.Etaleᵒᵖ M).obj j.smallEtaleBaseChange.op ≅
        j.smallEtalePushforward M ⋙ sheafToPresheaf sX M :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm
    let adjS : Scheme.Etale.sheafRestrict U₀ M ⊣ j.smallEtalePushforward M :=
      (Adjunction.whiskerLeft M (etaleSheafRestrictSiteAdj j).op).restrictFullyFaithful
        (fullyFaithfulSheafToPresheaf sX M) (fullyFaithfulSheafToPresheaf sU M) comm1 comm2
    let eR : Scheme.Etale.sheafRestrict U₀ M ≅ pbJ := adjS.leftAdjointUniq adjJ
    have hfac : adjJ.unit.app I =
        adjS.unit.app I ≫ (j.smallEtalePushforward M).map (eR.hom.app I) :=
      ((adjS.homEquiv_unit I _ (eR.hom.app I)).symm.trans
        (Adjunction.homEquiv_leftAdjointUniq_hom_app adjS adjJ I)).symm
    have hsec_surj (V : Z.Etale) : Function.Surjective ((ρ.app I).hom.app (op V)) := by
      let VX := π.smallEtaleBaseChange.obj V
      let c : (ov.inverse ⋙ Over.forget U₀).obj (j.smallEtaleBaseChange.obj VX) ⟶ VX :=
        (etaleSheafRestrictSiteAdj j).counit.app VX
      have hunit_eq : (adjS.unit.app I).hom.app (op VX) = I.obj.map c.op := by
        have h : (adjS.unit.app I).hom.app (op VX) = I.obj.map c.op ≫ 𝟙 _ ≫ 𝟙 _ :=
          congrArg (fun τ ↦ τ.app (op VX)) (Adjunction.map_restrictFullyFaithful_unit_app
            (Adjunction.whiskerLeft M (etaleSheafRestrictSiteAdj j).op)
            (fullyFaithfulSheafToPresheaf sX M) (fullyFaithfulSheafToPresheaf sU M) comm1 comm2 I)
        simpa only [Category.comp_id] using h
      have hMono : Mono c := ⟨fun {A} f₁ f₂ hf ↦ by
        have hSub (W : X.Etale) (p q : W ⟶ U₀) : p = q :=
          MorphismProperty.Over.Hom.ext ((cancel_mono j).mp (p.w.trans q.w.symm))
        let Y := ov.inverse.obj (j.smallEtaleBaseChange.obj VX)
        let Aover : Over U₀ := Over.mk (f₁ ≫ Y.hom); let A' : U.Etale := ov.functor.obj Aover
        let eA : (ov.inverse ⋙ Over.forget U₀).obj A' ≅ A :=
          (Over.forget U₀).mapIso (ov.unitIso.symm.app Aover)
        let mkG (f : A ⟶ Y.left) : A' ⟶ j.smallEtaleBaseChange.obj VX :=
          ov.inverse.preimage (Over.homMk (eA.hom ≫ f) (hSub _ _ _))
        have hG (f : A ⟶ Y.left) : (ov.inverse ⋙ Over.forget U₀).map (mkG f) = eA.hom ≫ f :=
          congrArg Over.Hom.left (ov.inverse.map_preimage _)
        have hEqG : mkG f₁ = mkG f₂ :=
          ((etaleSheafRestrictSiteAdj j).homEquiv A' VX).symm.injective <|
          ((etaleSheafRestrictSiteAdj j).homEquiv_counit A' VX (mkG f₁)).trans <|
            (by rw [hG f₁, hG f₂, Category.assoc, Category.assoc, hf] :
              (ov.inverse ⋙ Over.forget U₀).map (mkG f₁) ≫ c = _).trans
              ((etaleSheafRestrictSiteAdj j).homEquiv_counit A' VX (mkG f₂)).symm
        have hEq := congrArg (ov.inverse ⋙ Over.forget U₀).map hEqG
        rw [hG f₁, hG f₂] at hEq; exact (cancel_epi eA.hom).mp hEq⟩
      have hMapSurj : Function.Surjective (I.obj.map c.op) := fun s ↦ by
        let fExt := Injective.factorThru ((freeModuleYonedaSheafSectionsEquiv sX Λ _ I).symm s)
          ((freeModuleYonedaSheafFunctor _ Λ).map c)
        refine ⟨freeModuleYonedaSheafSectionsEquiv sX Λ VX I fExt, ?_⟩
        rw [← freeModuleYonedaSheafSectionsEquiv_naturality_left sX Λ c I fExt,
          Injective.comp_factorThru, LinearEquiv.apply_symm_apply]
      have hρ_fac : (ρ.app I).hom.app (op V) = (adjS.unit.app I).hom.app (op VX) ≫
          ((pfπ.map ((j.smallEtalePushforward M).map (eR.hom.app I)) ≫
            (smallEtalePushforwardCompIso j π M).hom.app (pbJ.obj I)).hom.app (op V)) := by
        dsimp only [ρ, smallEtaleOpenRestrictNatTrans]; rw [hfac, pfπ.map_comp, Category.assoc]; rfl
      have hIsoTail : IsIso (((pfπ.map ((j.smallEtalePushforward M).map (eR.hom.app I)) ≫
          (smallEtalePushforwardCompIso j π M).hom.app (pbJ.obj I)).hom.app (op V))) :=
        (((sheafToPresheaf sZ M).mapIso (pfπ.mapIso ((j.smallEtalePushforward M).mapIso
          (eR.app I)) ≪≫ (smallEtalePushforwardCompIso j π M).app (pbJ.obj I))).app (op V)
          ).isIso_hom
      rw [hρ_fac, hunit_eq]
      exact ((ConcreteCategory.isIso_iff_bijective _).mp hIsoTail).2.comp hMapSurj
    have : ∀ V, Epi (((sheafToPresheaf sZ M).map (ρ.app I)).app V) :=
      fun V ↦ (ModuleCat.epi_iff_surjective _).mpr (hsec_surj V.unop)
    have : Epi ((sheafToPresheaf sZ M).map (ρ.app I)) := NatTrans.epi_of_epi_app _
    have hNat := (sheafificationAdjunction sZ M).counit.naturality (ρ.app I)
    dsimp only [Functor.id_map, Functor.comp_map] at hNat
    have : Epi (((sheafificationAdjunction sZ M).counit.app (pfπ.obj I)) ≫ ρ.app I) :=
      hNat ▸ epi_comp _ _
    exact epi_of_epi ((sheafificationAdjunction sZ M).counit.app (pfπ.obj I)) _
  let I := injectiveResolution F; let cR := (R.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let cπ := (pfπ.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let cπJ := ((pbJ ⋙ pfπJ).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let fK : cR ⟶ cπ :=
    { f q := kernel.ι (ρ.app (I.cocomplex.X q)), comm' p q _ := (kernel.lift_ι _ _ _).symm }
  let gρ : cπ ⟶ cπJ := (ρ.mapHomologicalComplex (.up ℕ)).app I.cocomplex
  let S : ShortComplex (CochainComplex (Sheaf Z.smallEtaleTopology M) ℕ) :=
    ShortComplex.mk fK gρ (HomologicalComplex.hom_ext _ _ fun q ↦ kernel.condition _)
  have hS : S.ShortExact := by
    have hdeg (q : ℕ) : (S.map (HomologicalComplex.eval (Sheaf Z.smallEtaleTopology M) (.up ℕ) q)
        ).ShortExact :=
      have := hρ_epi (I.cocomplex.X q)
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (ρ.app (I.cocomplex.X q)))
        (inferInstanceAs (Mono (kernel.ι _))) (inferInstanceAs (Epi (ρ.app (I.cocomplex.X q))))
    refine ShortComplex.ShortExact.mk' ?_
      ⟨fun {A} u v h ↦ HomologicalComplex.hom_ext _ _ fun q ↦
        have : Mono (fK.f q) := inferInstanceAs (Mono (kernel.ι _))
        (cancel_mono (fK.f q)).mp (congrArg (fun k ↦ k.f q) h)⟩
      ⟨fun {A} u v h ↦ HomologicalComplex.hom_ext _ _ fun q ↦
        have : Epi (gρ.f q) := hρ_epi (I.cocomplex.X q)
        (cancel_epi (gρ.f q)).mp (congrArg (fun k ↦ k.f q) h)⟩
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
    have hq : IsZero (S.map (HomologicalComplex.eval _ (.up ℕ) q)).homology :=
      (ShortComplex.exact_iff_isZero_homology _).mp (hdeg q).exact
    exact (hq.of_iso (S.mapHomologyIso (HomologicalComplex.eval _ (.up ℕ) q)).symm).eq_of_src _ _
  let U_Z := forgetModSheaf Z Λ; let U_X := forgetModSheaf X Λ; let U_U := forgetModSheaf U Λ
  let S_Ab := S.map (U_Z.mapHomologicalComplex (.up ℕ))
  have hS_Ab : S_Ab.ShortExact := hS.map_of_exact (U_Z.mapHomologicalComplex (.up ℕ))
  let hH1 (q : ℕ) : S_Ab.X₁.homology q ≅ U_Z.obj ((R.rightDerived q).obj F) :=
    (U_Z.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) q).app cR ≪≫
      U_Z.mapIso (I.isoRightDerivedObj R q).symm
  let hH2 (q : ℕ) : S_Ab.X₂.homology q ≅ (π.smallEtaleHigherDirectImage q).obj (U_X.obj F) :=
    (U_Z.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) q).app cπ ≪≫
      U_Z.mapIso (I.isoRightDerivedObj pfπ q).symm ≪≫ forgetModSheafHigherDirectImageIso π Λ F q
  have hH3_acyc (m : ℕ) (W : U.Etale) (k : ℕ) :
      Subsingleton ((U_U.obj (pbJ.obj (I.cocomplex.X m))).H' (k + 1) W) := by
    let sU := U.smallEtaleTopology; let sX := X.smallEtaleTopology
    let eJ : U_U.obj (pbJ.obj (I.cocomplex.X m)) ≅
        (j.smallEtalePullback Ab).obj (U_X.obj (I.cocomplex.X m)) :=
      ((forgetModSheafPullbackIso j Λ).app (I.cocomplex.X m)).symm
    let W_X : X.Etale := Scheme.Etale.mk (W.hom ≫ j); let adj0 := smallEtaleExtendByZeroAdjunction j
    have hFreeIso : (smallEtaleExtendByZero j).obj ((freeYonedaSheafFunctor sU).obj W) ≅
        (freeYonedaSheafFunctor sX).obj W_X := by
      let eR := etaleSheafRestrictIsoPullback j Ab
      let homEquiv (G : Sheaf sX Ab) :
          ((smallEtaleExtendByZero j).obj ((freeYonedaSheafFunctor sU).obj W) ⟶ G) ≃
            ((freeYonedaSheafFunctor sX).obj W_X ⟶ G) :=
        (adj0.homEquiv _ G).trans <| (Iso.homCongr (Iso.refl _) ((eR.app G).symm)).trans <|
          (freeYonedaSheafSectionsEquiv sU W _).toEquiv.trans
            (freeYonedaSheafSectionsEquiv sX W_X G).toEquiv.symm
      have hNat {G₁ G₂ : Sheaf sX Ab} (f : G₁ ⟶ G₂) (g) :
          homEquiv G₂ (g ≫ f) = homEquiv G₁ g ≫ f := by
        apply (freeYonedaSheafSectionsEquiv sX W_X G₂).injective
        let u := adj0.homEquiv ((freeYonedaSheafFunctor sU).obj W) G₁ g
        have h1 : adj0.homEquiv _ G₂ (g ≫ f) ≫ eR.inv.app G₂ =
            (u ≫ eR.inv.app G₁) ≫ ((Scheme.Etale.mk j).sheafRestrict Ab).map f :=
          (congrArg (· ≫ eR.inv.app G₂) (adj0.homEquiv_naturality_right g f)).trans <|
            (Category.assoc u _ (eR.inv.app G₂)).trans <|
              (congrArg (u ≫ ·) (eR.inv.naturality f)).trans
                (Category.assoc u (eR.inv.app G₁) _).symm
        have hL := (freeYonedaSheafSectionsEquiv sX W_X G₂).apply_symm_apply
          ((freeYonedaSheafSectionsEquiv sU W _) (adj0.homEquiv _ G₂ (g ≫ f) ≫ eR.inv.app G₂))
        have hR : (freeYonedaSheafSectionsEquiv sX W_X G₂) (homEquiv G₁ g ≫ f) =
            f.hom.app (op W_X) ((freeYonedaSheafSectionsEquiv sU W _) (u ≫ eR.inv.app G₁)) := by
          rw [freeYonedaSheafSectionsEquiv_naturality_right]
          exact congrArg (f.hom.app (op W_X))
            ((freeYonedaSheafSectionsEquiv sX W_X G₁).apply_symm_apply _)
        exact hL.trans ((congrArg (freeYonedaSheafSectionsEquiv sU W _) h1).trans
          ((freeYonedaSheafSectionsEquiv_naturality_right sU (u ≫ eR.inv.app G₁)
            (((Scheme.Etale.mk j).sheafRestrict Ab).map f)).trans hR.symm))
      exact (Coyoneda.fullyFaithful.preimageIso (NatIso.ofComponents
        (fun G ↦ Equiv.toIso (homEquiv G)) fun f ↦ by ext g; exact hNat f g)).unop.symm
    let eExt := (adj0.extEquiv (X := (freeYonedaSheafFunctor sU).obj W)
      (Y := U_X.obj (I.cocomplex.X m)) (n := k + 1)).symm.trans <|
        TauCeti.extAddEquivOfIso hFreeIso (Iso.refl _) (k + 1)
    have : Subsingleton ((U_X.obj (I.cocomplex.X m)).H' (k + 1) W_X) :=
      subsingleton_H'_succ_forgetMod_of_injective X Λ (I.cocomplex.X m) W_X k
    have hSubPb : Subsingleton ((Sheaf.cohomologyPresheafFunctor sU (k + 1) ⋙
        (evaluation U.Etaleᵒᵖ Ab).obj (op W)).obj
          ((j.smallEtalePullback Ab).obj (U_X.obj (I.cocomplex.X m)))) :=
      (((Sheaf.H'AddEquivExt _ (k + 1) W).trans eExt).trans
        ((U_X.obj (I.cocomplex.X m)).H'AddEquivExt (k + 1) W_X).symm).injective.subsingleton
    exact (((Sheaf.cohomologyPresheafFunctor sU (k + 1) ⋙
      (evaluation U.Etaleᵒᵖ Ab).obj (op W)).mapIso eJ).addCommGroupIsoToAddEquiv.injective
      ).subsingleton
  let L_U : CochainComplex (Sheaf U.smallEtaleTopology Ab) ℕ :=
    ((pbJ ⋙ U_U).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  have : Mono (I.ι.f 0) := mono_of_isLimit_fork I.isLimitKernelFork
  let ιU : U_U.obj (pbJ.obj F) ⟶ L_U.X 0 := (pbJ ⋙ U_U).map (I.ι.f 0)
  have hMonoU : Mono ιU := (pbJ ⋙ U_U).map_mono (I.ι.f 0)
  have hιU : ιU ≫ L_U.d 0 1 = 0 := by
    change (pbJ ⋙ U_U).map (I.ι.f 0) ≫ (pbJ ⋙ U_U).map (I.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hιU' : (ShortComplex.mk ιU (L_U.d 0 1) hιU).Exact := I.exact₀.map (pbJ ⋙ U_U)
  have hLU : ∀ m, L_U.ExactAt (m + 1) := fun m ↦ (I.cocomplex_exactAt_succ m).map (pbJ ⋙ U_U)
  let hH3 (q : ℕ) : S_Ab.X₃.homology q ≅
      ((j ≫ π).smallEtaleHigherDirectImage q).obj (U_U.obj (pbJ.obj F)) :=
    (HomologicalComplex.homologyFunctor _ _ q).mapIso (
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex ≪≫
      (NatIso.mapHomologicalComplex (Functor.associator pbJ pfπJ U_Z ≪≫
        Functor.isoWhiskerLeft pbJ (forgetModSheafPushforwardIso (j ≫ π) Λ) ≪≫
        (Functor.associator pbJ U_U ((j ≫ π).smallEtalePushforward Ab)).symm) _).app I.cocomplex ≪≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app I.cocomplex).symm) ≪≫
    (j ≫ π).smallEtaleBaseChange.sheafPushforwardContinuousHomologyIsoSheafify
      Z.smallEtaleTopology U.smallEtaleTopology ιU hιU hιU' hLU (fun W m k ↦ hH3_acyc m W k) q ≪≫
    ((j ≫ π).smallEtaleBaseChange.sheafHigherDirectImageObjIsoSheafify
      Z.smallEtaleTopology U.smallEtaleTopology (U_U.obj (pbJ.obj F)) q).symm
  have h2Zero (q : ℕ) : IsZero (S_Ab.X₂.homology (q + 1)) := (hπ q).of_iso (hH2 (q + 1))
  have h3Zero (q : ℕ) : IsZero (S_Ab.X₃.homology (q + 2)) := (hπU q).of_iso (hH3 (q + 2))
  have hg0_iso : IsIso (HomologicalComplex.homologyMap S_Ab.g 0) := by
    have hK2 : IsIso (HomologicalComplex.homologyMap S.g 0) := by
      have hLiftIso {K : CochainComplex (Sheaf Z.smallEtaleTopology M) ℕ}
          {A : Sheaf Z.smallEtaleTopology M} (k : A ⟶ K.X 0) [Mono k]
          (hk : k ≫ K.d 0 1 = 0) (hex : (ShortComplex.mk k (K.d 0 1) hk).Exact) :
          IsIso (K.liftCycles k 1 (by simp) hk) := by
        let SC := ShortComplex.mk k (K.d 0 1) hk
        have : Mono SC.toCycles := mono_of_mono_fac SC.toCycles_i
        have : Epi SC.toCycles := hex.epi_toCycles; have := isIso_of_mono_of_epi SC.toCycles
        let eCyc := IsLimit.conePointUniqueUpToIso SC.cyclesIsKernel
          (K.cyclesIsKernel 0 1 (by simp))
        have he : eCyc.hom ≫ K.iCycles 0 = SC.iCycles := IsLimit.conePointUniqueUpToIso_hom_comp
          SC.cyclesIsKernel (K.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
        rw [show K.liftCycles k 1 (by simp) hk = SC.toCycles ≫ eCyc.hom from
          (cancel_mono (K.iCycles 0)).mp (by
            rw [HomologicalComplex.liftCycles_i, Category.assoc, he, SC.toCycles_i])]
        infer_instance
      let ι0 : F ⟶ I.cocomplex.X 0 := I.ι.f 0
      have hι0_d : ι0 ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
      have : Mono ι0 := mono_of_isLimit_fork I.isLimitKernelFork
      have hk2 : pfπ.map ι0 ≫ cπ.d 0 1 = 0 := by
        change pfπ.map ι0 ≫ pfπ.map (I.cocomplex.d 0 1) = 0
        rw [← pfπ.map_comp, hι0_d, pfπ.map_zero]
      have hk3 : (pbJ ⋙ pfπJ).map ι0 ≫ cπJ.d 0 1 = 0 := by
        change (pbJ ⋙ pfπJ).map ι0 ≫ (pbJ ⋙ pfπJ).map (I.cocomplex.d 0 1) = 0
        rw [← Functor.map_comp, hι0_d, Functor.map_zero]
      have : Mono (pfπ.map ι0) := pfπ.map_mono ι0
      have : Mono ((pbJ ⋙ pfπJ).map ι0) := (pbJ ⋙ pfπJ).map_mono ι0
      have hL2 := hLiftIso (K := cπ) (pfπ.map ι0) hk2
        (I.exact₀.map_of_mono_of_preservesKernel pfπ inferInstance inferInstance)
      have hL3 := hLiftIso (K := cπJ) ((pbJ ⋙ pfπJ).map ι0) hk3
        (I.exact₀.map_of_mono_of_preservesKernel (pbJ ⋙ pfπJ) inferInstance inferInstance)
      let e2 : pfπ.obj F ≅ cπ.homology 0 :=
        @asIso _ _ _ _ (cπ.liftCycles (pfπ.map ι0) 1 (by simp) hk2 ≫ cπ.homologyπ 0)
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hL2 inferInstance)
      let e3 : pfπJ.obj (pbJ.obj F) ≅ cπJ.homology 0 :=
        @asIso _ _ _ _ (cπJ.liftCycles ((pbJ ⋙ pfπJ).map ι0) 1 (by simp) hk3 ≫ cπJ.homologyπ 0)
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hL3 inferInstance)
      have hcomm : e2.hom ≫ HomologicalComplex.homologyMap S.g 0 = ρ.app F ≫ e3.hom := by
        dsimp only [e2, e3, asIso_hom]
        rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
          ← Category.assoc]
        congr 1; refine (cancel_mono (cπJ.iCycles 0)).mp ?_
        rw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
          Category.assoc, HomologicalComplex.liftCycles_i]; exact ρ.naturality ι0
      have : IsIso (e2.hom ≫ HomologicalComplex.homologyMap S.g 0) := hcomm ▸ inferInstance
      exact IsIso.of_isIso_comp_left e2.hom _
    have := hK2; let eH0 := U_Z.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) 0
    have hNat := eH0.hom.naturality S.g
    change HomologicalComplex.homologyMap S_Ab.g 0 ≫ eH0.hom.app cπJ =
      eH0.hom.app cπ ≫ U_Z.map (HomologicalComplex.homologyMap S.g 0) at hNat
    have : IsIso (HomologicalComplex.homologyMap S_Ab.g 0 ≫ eH0.hom.app cπJ) := hNat ▸ inferInstance
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap S_Ab.g 0) (eH0.hom.app cπJ)
  have hReflZero : ∀ (G : Sheaf Z.smallEtaleTopology M), IsZero (U_Z.obj G) → IsZero G := by
    intro G hG; rw [IsZero.iff_id_eq_zero] at hG ⊢
    exact U_Z.map_injective (by rw [U_Z.map_id, U_Z.map_zero]; exact hG)
  refine ⟨fun q hq ↦ ?_,
    ⟨(hH1 2).symm ≪≫ (hS_Ab.δIso 1 2 rfl (h2Zero 0) (h2Zero 1)).symm ≪≫ hH3 1⟩⟩
  refine hReflZero _ (IsZero.of_iso ?_ (hH1 q).symm)
  match q with
  | 0 =>
    have hMono : Mono (HomologicalComplex.homologyMap S_Ab.f 0) := by
      have : Mono (S_Ab.f.f 0) :=
        have := hS_Ab.mono_f; Functor.map_mono (HomologicalComplex.eval _ (.up ℕ) 0) S_Ab.f
      have : Mono (HomologicalComplex.cyclesMap S_Ab.f 0) :=
        mono_of_mono_fac (HomologicalComplex.cyclesMap_i S_Ab.f 0)
      have h1 : Mono (S_Ab.X₁.homologyπ 0 ≫ HomologicalComplex.homologyMap S_Ab.f 0) := by
        rw [HomologicalComplex.homologyπ_naturality]; exact mono_comp _ _
      have h2 : Mono (inv (S_Ab.X₁.homologyπ 0) ≫
          (S_Ab.X₁.homologyπ 0 ≫ HomologicalComplex.homologyMap S_Ab.f 0)) := mono_comp _ _
      rwa [IsIso.inv_hom_id_assoc] at h2
    have hf0 : HomologicalComplex.homologyMap S_Ab.f 0 = 0 := by
      rw [← cancel_mono (HomologicalComplex.homologyMap S_Ab.g 0),
        ← HomologicalComplex.homologyMap_comp, S_Ab.zero, HomologicalComplex.homologyMap_zero,
        Limits.zero_comp]
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (HomologicalComplex.homologyMap S_Ab.f 0)).mp
      (by rw [Category.id_comp, Limits.zero_comp, hf0])
  | 1 =>
    have hRel01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
    have hδ0 : hS_Ab.δ 0 1 hRel01 = 0 := by
      rw [← cancel_epi (HomologicalComplex.homologyMap S_Ab.g 0), hS_Ab.comp_δ, Limits.comp_zero]
    have : Mono (HomologicalComplex.homologyMap S_Ab.f 1) :=
      (hS_Ab.homology_exact₁ 0 1 hRel01).mono_g hδ0
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (HomologicalComplex.homologyMap S_Ab.f 1)).mp ((h2Zero 0).eq_of_tgt _ _)
  | 2 => exact absurd rfl hq
  | m + 3 =>
    exact (h3Zero m).of_iso (hS_Ab.δIso (m + 2) (m + 3) rfl (h2Zero (m + 1)) (h2Zero (m + 2))).symm
/-- **Forget-support compatibility for right relative cups**: precomposing
$m \circ (M \triangleleft \tau) \circ (\gamma \triangleright K) \circ \lambda_K^{-1}$ with
$u : \mathbb{1} \to K$ recovers the absolute cup
$m \circ (M \triangleleft (\tau \circ u)) \circ \rho_M^{-1} \circ \gamma$. -/
theorem relativeCupRight_forget_eq {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [HasExt.{w} C] {K M N P : C}
    [(tensorLeft M).Additive] [PreservesFiniteLimits (tensorLeft M)]
    [PreservesFiniteColimits (tensorLeft M)] [(tensorRight K).Additive]
    [PreservesFiniteLimits (tensorRight K)] [PreservesFiniteColimits (tensorRight K)]
    (u : 𝟙_ C ⟶ K) (m : M ⊗ N ⟶ P) {p q r : ℕ} (h : p + q = r)
    (γ : Ext.{w} (𝟙_ C) M p) (τ : Ext.{w} K N q) :
    (Ext.mk₀ u).comp
        (((Ext.mk₀ (λ_ K).inv).comp (γ.mapExactFunctor (tensorRight K)) (zero_add p)).comp
          ((τ.mapExactFunctor (tensorLeft M)).comp (Ext.mk₀ m) (add_zero q)) h) (zero_add r) =
      γ.comp (((Ext.mk₀ (ρ_ M).inv).comp
        (((Ext.mk₀ u).comp τ (zero_add q)).mapExactFunctor (tensorLeft M)) (zero_add q)).comp
        (Ext.mk₀ m) (add_zero q)) h := by
  let σ : 𝟭 C ⟶ tensorRight K :=
    { app X := (ρ_ X).inv ≫ (X ◁ u)
      naturality {X Y} f := by
        dsimp only [Functor.id_obj, Functor.id_map, curriedTensor_obj_obj, curriedTensor_map_app]
        rw [rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
        rfl }
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp γ σ; rw [Ext.id_mapExactFunctor] at hnat
  have hunit : u ≫ (λ_ K).inv = σ.app (𝟙_ C) := by
    dsimp only [σ]; rw [← cancel_mono (λ_ K).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, leftUnitor_naturality, MonoidalCategory.unitors_equal, Iso.inv_hom_id_assoc]
  rw [← Ext.comp_assoc (Ext.mk₀ u) _ _ (zero_add p) h (by omega : 0 + p + q = r),
    ← Ext.comp_assoc (Ext.mk₀ u) (Ext.mk₀ (λ_ K).inv) _ (zero_add 0) (zero_add p) (zero_add p),
    Ext.mk₀_comp_mk₀, hunit, ← hnat,
    Ext.comp_assoc γ (Ext.mk₀ (σ.app M)) _ (add_zero p) (zero_add q) h]
  congr 1; dsimp only [σ]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.mk₀_comp_mk₀ (ρ_ M).inv (M ◁ u),
    Ext.comp_assoc (Ext.mk₀ (ρ_ M).inv) (Ext.mk₀ (M ◁ u)) _ (zero_add 0) (zero_add q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ (M ◁ u)) _ (Ext.mk₀ m) (zero_add q) (add_zero q) (zero_add q),
    ← Ext.comp_assoc (Ext.mk₀ (ρ_ M).inv) _ (Ext.mk₀ m) (zero_add q) (add_zero q) (zero_add q)]; rfl
end ClosedSupportPurity
-- ### Concrete Unconditional Ground Witness
section GroundWitness
private theorem closedPushforward_rat_witness :
    ((projSpaceHyperplaneToPunctured ℚ 1).smallEtalePushforward
      (ModuleCat.{0} (ZModLift.{0} 2))).Additive :=
  (exact_closedPushforwardMod (projSpaceHyperplaneToPunctured ℚ 1) (ZModLift.{0} 2)).1
end GroundWitness
end PaperLib
