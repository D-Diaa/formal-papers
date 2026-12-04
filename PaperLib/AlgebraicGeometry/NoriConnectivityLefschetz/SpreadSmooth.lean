/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SpreadBase
public import PaperLib.AlgebraicGeometry.Picard.Cech
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Spreading Out Homogeneous Ideals, Smoothness, and Glued Invertible Sheaf Pullbacks

This module provides three spreading-out components over finite-type `ℤ`-subalgebras `R ↪ K`:

1. **Pullback of glued invertible sheaves** (`pullbackGluedInvertibleSheafIso`): pulling back
   `gluedInvertibleSheaf U hU g` along any morphism `f : Y ⟶ X` is canonically isomorphic to
   `gluedInvertibleSheaf (f ⁻¹ᵁ U) (isOpenCover_preimage f hU) (mapUnitOneCocycle f g)`.
2. **Homogeneous ideal spreading** (`exists_finiteType_homogeneousIdeal`): spreading `I_K` to a
   homogeneous ideal `I_R` over a finite-type `ℤ`-algebra `R ↪ K`.
3. **Smoothness spreading** (`exists_spread_smoothOfRelativeDimension`): spreading
   `SmoothOfRelativeDimension d` from `X_K / Spec K` to `X_{R'} / Spec R'` via Noetherian descent
   of standard smooth algebras.
-/

public section

open CategoryTheory Opposite TopologicalSpace TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open scoped TensorProduct BigOperators MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry.NoriConnectivityLefschetz

/-! ### 1. Pullback of Cocycle-Glued Invertible Sheaves -/

section GluedPullback

variable {X Y : Scheme.{u}}

lemma resUnits_map_appLE (f : Y ⟶ X) {U₁ U₂ : X.Opens} (hU : U₁ ≤ U₂)
    {V₁ V₂ : Y.Opens} (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂)
    (u : Γ(X, U₂)ˣ) :
    Scheme.resUnits hV (Units.map (f.appLE U₂ V₂ h₂).hom.toMonoidHom u) =
      Units.map (f.appLE U₁ V₁ h₁).hom.toMonoidHom (Scheme.resUnits hU u) := by
  apply Units.ext
  have hcomm : f.appLE U₂ V₂ h₂ ≫ Y.presheaf.map (homOfLE hV).op =
      X.presheaf.map (homOfLE hU).op ≫ f.appLE U₁ V₁ h₁ := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have h := ConcreteCategory.congr_hom hcomm u.val
  simp only [ConcreteCategory.comp_apply] at h
  simp only [Scheme.resUnits_coe, Units.coe_map]
  exact h

private lemma preimage_inf_le (f : Y ⟶ X) (U V : X.Opens) :
    (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ (U ⊓ V) := by
  rw [Scheme.Hom.preimage_inf]

/-- Pushforward of a multiplicative Čech `1`-cocycle along a scheme morphism `f : Y ⟶ X`. -/
noncomputable def mapUnitOneCocycle (f : Y ⟶ X) {ι : Type u} {U : ι → X.Opens} :
    UnitOneCocycle U →* UnitOneCocycle (fun i ↦ f ⁻¹ᵁ U i) where
  toFun g :=
    ⟨fun i j ↦ Units.map (f.appLE (U i ⊓ U j) (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j)
        (preimage_inf_le f (U i) (U j))).hom.toMonoidHom (g.1 i j),
      (mem_unitOneCocycleSubgroup_iff _).mpr fun i j k ↦ by
        have hle : ((f ⁻¹ᵁ U i) ⊓ (f ⁻¹ᵁ U j)) ⊓ (f ⁻¹ᵁ U k) ≤ f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k) := by
          rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
        rw [resUnits_map_appLE f (inf_le_inf_right (U k) inf_le_left)
              (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_left) hle (preimage_inf_le f (U i) (U k)),
            resUnits_map_appLE f inf_le_left inf_le_left hle (preimage_inf_le f (U i) (U j)),
            resUnits_map_appLE f (inf_le_inf_right (U k) inf_le_right)
              (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_right) hle (preimage_inf_le f (U j) (U k)),
            ← map_mul, (mem_unitOneCocycleSubgroup_iff U).mp g.2 i j k]⟩
  map_one' := Subtype.ext <| funext₂ fun _ _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext₂ fun _ _ ↦ map_mul _ _ _

@[simp]
lemma mapUnitOneCocycle_apply_coe (f : Y ⟶ X) {ι : Type u} {U : ι → X.Opens}
    (g : UnitOneCocycle U) (i j : ι) :
    (mapUnitOneCocycle f g).1 i j =
      Units.map (f.appLE (U i ⊓ U j) (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j)
        (Scheme.Hom.preimage_inf f).ge).hom.toMonoidHom (g.1 i j) := by rfl

private lemma module_map_map_eq_local (M : Y.Modules) {W₁ W₂ W₃ : Y.Opens}
    (h₁ : W₁ ⟶ W₂) (h₂ : W₂ ⟶ W₃) (h₃ : W₁ ⟶ W₃) (s : Γ(M, W₃)) :
    M.presheaf.map h₁.op (M.presheaf.map h₂.op s) = M.presheaf.map h₃.op s := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← op_comp]
  congr 2

private lemma pullback_gluedBasisSection_triv (f : Y ⟶ X) {ι : Type u} {U : ι → X.Opens}
    (g : UnitOneCocycle U) (k : ι) :
    let L := gluedModuleOfCocycle U g
    let M := (Scheme.Modules.pullback f).obj L
    let V := f ⁻¹ᵁ U k
    ∃ (t₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ M.over V)
      (u : Γ(Y, V)ˣ),
      f.pullbackSections L (U k) (gluedBasisSection U g k) =
        u.val • Scheme.Modules.trivializationGenerator M t₀ := by
  intro L M V
  let f_k : (V : Scheme) ⟶ (U k : Scheme) := f.resLE (U k) V le_rfl
  have hsq : V.ι ≫ f = f_k ≫ (U k).ι := (Scheme.Hom.resLE_comp_ι f (le_rfl : V ≤ f ⁻¹ᵁ U k)).symm
  let eU_over : _root_.SheafOfModules.free (R := X.ringCatSheaf.over (U k)) PUnit ≅
      L.over (U k) :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (U k)) ≪≫
      gluedOverTrivialization U g k
  let eU : 𝟙_ (U k : Scheme).Modules ≅ (Scheme.Modules.pullback (U k).ι).obj L :=
    TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eU_over ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (U k).ι).app L
  let eV : 𝟙_ (V : Scheme).Modules ≅ (Scheme.Modules.pullback V.ι).obj M :=
    (Scheme.Modules.pullbackObjUnitIso f_k).symm ≪≫
      (Scheme.Modules.pullback f_k).mapIso eU ≪≫
      (Scheme.Modules.pullbackComp f_k (U k).ι).app L ≪≫
      (Scheme.Modules.pullbackCongr hsq.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp V.ι f).app L).symm
  let eV_rest : M.restrict V.ι ≅ _root_.SheafOfModules.free PUnit :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app M ≪≫
      eV.symm ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit (V : Scheme).ringCatSheaf).symm
  let t₀ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ M.over V :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree M V eV_rest).symm
  let b : Γ(M, V) := f.pullbackSections L (U k) (gluedBasisSection U g k)
  let e₀ : Γ(M, V) := Scheme.Modules.trivializationGenerator M t₀
  let c : Γ(Y, V) := Scheme.Modules.trivializationCoordinate M t₀ (𝟙 V) b
  have hb_eq : b = c • e₀ := by
    have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      M t₀ (𝟙 V) b
    simpa only [op_id, M.presheaf.map_id, ConcreteCategory.id_apply] using h
  -- Express `eU.hom.app ⊤ 1` as a scalar multiple of the pulled-back `gluedBasisSection`.
  have hbijU := Scheme.Modules.bijective_pullbackSectionsLE_ι L (U k) ⊤ rfl
  obtain ⟨sX, hsX⟩ := hbijU.2 (eU.hom.app ⊤ (1 : Γ(U k, ⊤)))
  obtain ⟨aX, haX⟩ := (bijective_smul_gluedBasisSection U g k (U k) (𝟙 (U k))).2 sX
  dsimp only at haX
  rw [op_id, (gluedModuleOfCocycle U g).presheaf.map_id, ConcreteCategory.id_apply] at haX
  have hUk_eq : (⊤ : (U k : Scheme).Opens) = (U k).ι ⁻¹ᵁ U k := by simp
  have hUk_top : (⊤ : (U k : Scheme).Opens) ≤ (U k).ι ⁻¹ᵁ U k := hUk_eq.le
  have hVi_eq : (⊤ : (V : Scheme).Opens) = V.ι ⁻¹ᵁ V := by simp
  have hVi_top : (⊤ : (V : Scheme).Opens) ≤ V.ι ⁻¹ᵁ V := hVi_eq.le
  have hfk_top : (⊤ : (V : Scheme).Opens) ≤ f_k ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top f_k).symm.le
  have heU_1 : ((U k).ι.appLE (U k) ⊤ hUk_top).hom aX •
      (U k).ι.pullbackSectionsLE L (U k) ⊤ hUk_top (gluedBasisSection U g k) =
      eU.hom.app ⊤ (1 : Γ(U k, ⊤)) := by
    rw [← map_smulₛₗ, haX, hsX]
  -- Pull back along `f_k` to express `eV.hom.app ⊤ 1` as a scalar multiple of `V.ι^* b`.
  have heV_1 : (f_k.appLE ⊤ ⊤ hfk_top).hom (((U k).ι.appLE (U k) ⊤ hUk_top).hom aX) •
      V.ι.pullbackSectionsLE M V ⊤ hVi_top b = eV.hom.app ⊤ (1 : Γ(V, ⊤)) := by
    have h1 := congrArg
      (f_k.pullbackSectionsLE ((Scheme.Modules.pullback (U k).ι).obj L) ⊤ ⊤ hfk_top) heU_1
    rw [map_smulₛₗ] at h1
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality f_k (𝟙_ (U k : Scheme).Modules) ⊤ ⊤
      hfk_top eU.hom (1 : Γ(U k, ⊤))
    have hunit1 : f_k.pullbackSectionsLE (𝟙_ (U k : Scheme).Modules) ⊤ ⊤ hfk_top
        (1 : Γ(U k, ⊤)) = (Scheme.Modules.pullbackObjUnitIso f_k).inv.app ⊤ (1 : Γ(V, ⊤)) := by
      rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one]
      exact Scheme.Hom.pullbackSectionsLE_self f_k (𝟙_ (U k : Scheme).Modules) ⊤ (1 : Γ(U k, ⊤))
    rw [hunit1] at hnat
    have hcomp1' := Scheme.Hom.pullbackSectionsLE_comp_hom (U k).ι L (U k) f_k ⊤ hUk_top hfk_top
      (gluedBasisSection U g k)
    have hfkUk_top : (⊤ : (V : Scheme).Opens) ≤ (f_k ≫ (U k).ι) ⁻¹ᵁ U k :=
      hfk_top.trans (f_k.preimage_mono hUk_top)
    have hcongr := Scheme.Hom.pullbackSectionsLE_congr (f_k ≫ (U k).ι) L (U k) ⊤ hfkUk_top
      hsq.symm (gluedBasisSection U g k)
    have hcomp2 := Scheme.Hom.pullbackSectionsLE_comp f L (U k) V.ι V le_rfl hVi_top
      (gluedBasisSection U g k)
    rw [Scheme.Hom.pullbackSectionsLE_self] at hcomp2
    have h2 := congrArg (fun x ↦
      (((Scheme.Modules.pullbackComp V.ι f).inv.app L).app ⊤
        (((Scheme.Modules.pullbackCongr hsq.symm).hom.app L).app ⊤
          (((Scheme.Modules.pullbackComp f_k (U k).ι).hom.app L).app ⊤ x)))) h1
    simp only [Scheme.Modules.Hom.app_smul, ← hnat] at h2
    rw [hcomp1', hcongr, hcomp2] at h2
    exact h2
  -- Express `V.ι^* e₀` as `rV • eV.hom.app ⊤ 1`, hence as `(rV * ...) • V.ι^* b`.
  let rV : Γ(V, ⊤) := eV.inv.app ⊤ (V.ι.pullbackSectionsLE M V ⊤ hVi_top e₀)
  have hrV : rV • eV.hom.app ⊤ (1 : Γ(V, ⊤)) = V.ι.pullbackSectionsLE M V ⊤ hVi_top e₀ := by
    have hsm : eV.hom.app ⊤ (rV • (1 : Γ(V, ⊤))) = rV • eV.hom.app ⊤ (1 : Γ(V, ⊤)) :=
      Scheme.Modules.Hom.app_smul eV.hom rV (1 : Γ(V, ⊤))
    rw [← hsm, smul_eq_mul, mul_one]
    have hi := congrArg (fun α : (Scheme.Modules.pullback V.ι).obj M ⟶
        (Scheme.Modules.pullback V.ι).obj M ↦ α.app ⊤
          (V.ι.pullbackSectionsLE M V ⊤ hVi_top e₀)) eV.inv_hom_id
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hi
  have hIsoApp : IsIso (V.ι.appLE V ⊤ hVi_top) := by
    rw [Scheme.Hom.appLE]
    have : homOfLE hVi_top = eqToHom hVi_eq := Subsingleton.elim _ _
    rw [this]
    have _ : IsIso (V.ι.app V) := Scheme.Hom.isIso_app V.ι V (by simp)
    infer_instance
  obtain ⟨d, hd⟩ := (ConcreteCategory.bijective_of_isIso (V.ι.appLE V ⊤ hVi_top)).2
    (rV * (f_k.appLE ⊤ ⊤ hfk_top).hom (((U k).ι.appLE (U k) ⊤ hUk_top).hom aX))
  have hdb : d • b = e₀ := by
    apply (Scheme.Modules.bijective_pullbackSectionsLE_ι M V ⊤ rfl).1
    rw [map_smulₛₗ, hd, mul_smul, heV_1, hrV]
  have hdc : c * d = 1 := by
    have h1 : (d * c) • e₀ = e₀ := by rw [mul_smul, ← hb_eq, hdb]
    have h2 := congrArg (Scheme.Modules.trivializationCoordinate M t₀ (𝟙 V)) h1
    rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_trivializationGenerator,
      smul_eq_mul, mul_one] at h2
    rwa [mul_comm] at h2
  exact ⟨t₀, Units.mkOfMulEqOne c d hdc, hb_eq⟩

/-- Pulling back a cocycle-glued invertible sheaf along `f : Y ⟶ X` is canonically isomorphic to
gluing the pulled-back cocycle `mapUnitOneCocycle f g` on the preimage cover `f ⁻¹ᵁ U`. -/
noncomputable def pullbackGluedInvertibleSheafIso (f : Y ⟶ X) {ι : Type u} {U : ι → X.Opens}
    (hU : IsOpenCover U) (g : UnitOneCocycle U) :
    ((InvertibleSheaf.pullback f).obj (gluedInvertibleSheaf U hU g)).obj ≅
      (gluedInvertibleSheaf (fun i ↦ f ⁻¹ᵁ U i)
        (IsOpenCover.mk <| by
          rw [← Scheme.Hom.preimage_iSup, hU.iSup_eq_top, Scheme.Hom.preimage_top])
        (mapUnitOneCocycle f g)).obj := by
  let L := gluedModuleOfCocycle U g
  let M := (Scheme.Modules.pullback f).obj L
  let V' : ι → Y.Opens := fun i ↦ f ⁻¹ᵁ U i
  let g' : UnitOneCocycle V' := mapUnitOneCocycle f g
  let b (k : ι) : Γ(M, V' k) := f.pullbackSections L (U k) (gluedBasisSection U g k)
  choose t₀ u hu using fun k ↦ pullback_gluedBasisSection_triv f g k
  have hb_overlap (i j : ι) :
      M.presheaf.map (homOfLE (inf_le_right : V' i ⊓ V' j ≤ V' j)).op (b j) =
        (g'.1 i j : Γ(Y, V' i ⊓ V' j)) •
          M.presheaf.map (homOfLE (inf_le_left : V' i ⊓ V' j ≤ V' i)).op (b i) := by
    have hmap := map_gluedBasisSection_eq_smul U g i j
    have h1 := congrArg (f.pullbackSectionsLE L (U i ⊓ U j) (V' i ⊓ V' j)
      (preimage_inf_le f (U i) (U j))) hmap
    rw [Scheme.Hom.pullbackSectionsLE_map f L (U j) (V' i ⊓ V' j)
        (inf_le_right : V' i ⊓ V' j ≤ V' j) (homOfLE inf_le_right) (preimage_inf_le f (U i) (U j)),
      map_smulₛₗ,
      Scheme.Hom.pullbackSectionsLE_map f L (U i) (V' i ⊓ V' j)
        (inf_le_left : V' i ⊓ V' j ≤ V' i) (homOfLE inf_le_left)
        (preimage_inf_le f (U i) (U j))] at h1
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply] at h1
    have hscal : (g'.1 i j : Γ(Y, V' i ⊓ V' j)) =
        (f.appLE (U i ⊓ U j) (V' i ⊓ V' j) (preimage_inf_le f (U i) (U j))).hom (g.1 i j).val := by
      simp only [g', mapUnitOneCocycle_apply_coe, Units.coe_map]
      rfl
    rw [hscal]
    exact h1
  let F (W : Y.Opens) (s : Γ(M, W)) (i : ι) : Γ(Y, W ⊓ V' i) :=
    (Scheme.resUnits (inf_le_right : W ⊓ V' i ≤ V' i) (u i)⁻¹).val *
      Scheme.Modules.trivializationCoordinate M (t₀ i) (homOfLE inf_le_right)
        (M.presheaf.map (homOfLE inf_le_left).op s)
  have hF_rep (W : Y.Opens) (s : Γ(M, W)) (i : ι) :
      M.presheaf.map (homOfLE (inf_le_left : W ⊓ V' i ≤ W)).op s =
        F W s i • M.presheaf.map (homOfLE (inf_le_right : W ⊓ V' i ≤ V' i)).op (b i) := by
    have h1 := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M (t₀ i)
      (homOfLE (inf_le_right : W ⊓ V' i ≤ V' i))
      (M.presheaf.map (homOfLE (inf_le_left : W ⊓ V' i ≤ W)).op s)
    dsimp only [F, b]
    rw [hu i, Scheme.Modules.map_smul, smul_smul, mul_assoc, mul_comm _ (Y.presheaf.map _ _),
      ← mul_assoc, ← Scheme.resUnits_coe (inf_le_right : W ⊓ V' i ≤ V' i) (u i),
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
    exact h1
  have hF_unique (W : Y.Opens) (i : ι) (r₁ r₂ : Γ(Y, W ⊓ V' i))
      (h : r₁ • M.presheaf.map (homOfLE (inf_le_right : W ⊓ V' i ≤ V' i)).op (b i) =
        r₂ • M.presheaf.map (homOfLE (inf_le_right : W ⊓ V' i ≤ V' i)).op (b i)) : r₁ = r₂ := by
    dsimp only [b] at h
    rw [hu i, Scheme.Modules.map_smul, smul_smul, smul_smul] at h
    have h2 := congrArg (Scheme.Modules.trivializationCoordinate M (t₀ i) (homOfLE inf_le_right)) h
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul,
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Scheme.resUnits_coe (inf_le_right : W ⊓ V' i ≤ V' i) (u i)] at h2
    exact (Units.mul_left_inj (Scheme.resUnits (inf_le_right : W ⊓ V' i ≤ V' i) (u i))).mp h2
  let φ : M ⟶ gluedModuleOfCocycle V' g' :=
    liftToGluedModule V' g' F
      (fun W s t i ↦ by dsimp only [F]; rw [map_add, map_add, mul_add])
      (fun W r s i ↦ by
        dsimp only [F]
        rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul, mul_left_comm])
      (fun {W₁ W₂} incl s i ↦ by
        dsimp only [F]
        rw [map_mul, ← Scheme.Modules.trivializationCoordinate_map M (t₀ i)
          (homOfLE inf_le_right : W₁ ⊓ V' i ⟶ V' i)
          (homOfLE (inf_le_inf_right (V' i) incl.le) : W₂ ⊓ V' i ⟶ W₁ ⊓ V' i)
          (M.presheaf.map (homOfLE inf_le_left : W₁ ⊓ V' i ⟶ W₁).op s),
          show (homOfLE (inf_le_inf_right (V' i) incl.le) : W₂ ⊓ V' i ⟶ W₁ ⊓ V' i) ≫
            (homOfLE inf_le_right : W₁ ⊓ V' i ⟶ V' i) =
            (homOfLE inf_le_right : W₂ ⊓ V' i ⟶ V' i) from Subsingleton.elim _ _,
          module_map_map_eq_local M _ _ (homOfLE (inf_le_left.trans incl.le)),
          module_map_map_eq_local M _ _ (homOfLE (inf_le_left.trans incl.le)),
          ← Scheme.resUnits_coe, Scheme.resUnits_resUnits])
      (fun W s ↦ (isCocycleSectionTuple_iff V' g').mpr fun i j ↦ by
        let T : Y.Opens := (W ⊓ V' i) ⊓ V' j
        have hT : T ⊓ V' i = T := inf_eq_left.mpr (inf_le_left.trans inf_le_right)
        have h1 := congrArg (M.presheaf.map (homOfLE (inf_le_left : T ≤ W ⊓ V' i)).op)
          (hF_rep W s i)
        have h2 := congrArg
          (M.presheaf.map (homOfLE (inf_le_inf_right (V' j) inf_le_left : T ≤ W ⊓ V' j)).op)
          (hF_rep W s j)
        have hov := congrArg
          (M.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl : T ≤ V' i ⊓ V' j)).op)
          (hb_overlap i j)
        rw [Scheme.Modules.map_smul, module_map_map_eq_local M _ _
            (homOfLE (inf_le_left.trans inf_le_left)),
          module_map_map_eq_local M _ _ (homOfLE (inf_le_left.trans inf_le_right))] at h1
        rw [Scheme.Modules.map_smul, module_map_map_eq_local M _ _
            (homOfLE (inf_le_left.trans inf_le_left)),
          module_map_map_eq_local M _ _ (homOfLE inf_le_right)] at h2
        rw [Scheme.Modules.map_smul, module_map_map_eq_local M _ _ (homOfLE inf_le_right),
          module_map_map_eq_local M _ _ (homOfLE (inf_le_left.trans inf_le_right))] at hov
        have heq : Y.presheaf.map (homOfLE (inf_le_left : T ≤ W ⊓ V' i)).op (F W s i) •
            M.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : T ≤ V' i)).op (b i) =
            (Y.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl : T ≤ V' i ⊓ V' j)).op
              (g'.1 i j : Γ(Y, V' i ⊓ V' j)) *
              Y.presheaf.map (homOfLE (inf_le_inf_right (V' j) inf_le_left : T ≤ W ⊓ V' j)).op
                (F W s j)) •
              M.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : T ≤ V' i)).op (b i) := by
          rw [← h1, h2, hov, smul_smul, mul_comm]
        dsimp only [b] at heq
        rw [hu i, Scheme.Modules.map_smul, smul_smul, smul_smul] at heq
        have hcoord := congrArg (Scheme.Modules.trivializationCoordinate M (t₀ i)
          (homOfLE (inf_le_left.trans inf_le_right : T ≤ V' i))) heq
        rw [LinearEquiv.map_smul, LinearEquiv.map_smul,
          Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          ← Scheme.resUnits_coe (inf_le_left.trans inf_le_right : T ≤ V' i) (u i)] at hcoord
        exact (Units.mul_left_inj
          (Scheme.resUnits (inf_le_left.trans inf_le_right : T ≤ V' i) (u i))).mp hcoord)
  have _ : SheafOfModules.isInvertible Y M := by
    have hinv := ((InvertibleSheaf.pullback f).obj (gluedInvertibleSheaf U hU g)).property
    rwa [InvertibleSheaf.pullback_obj_obj] at hinv
  have hIso : IsIso φ := Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun y ↦ by
    obtain ⟨k, hfk⟩ := hU.exists_mem (f.base y)
    refine ⟨V' k, hfk, b k, fun W incl ↦ ?_⟩
    have hφk : φ.app (V' k) (b k) = gluedBasisSection V' g' k := by
      refine gluedSection_ext V' fun i ↦
        (gluedSectionVal_liftToGluedModule_app V' g' F _ _ _ _ (V' k) (b k) i).trans ?_
      rw [gluedSectionVal_gluedBasisSection]
      refine hF_unique (V' k) i _ _ ?_
      rw [← hF_rep (V' k) (b k) i]
      have hik := congrArg
        (M.presheaf.map (homOfLE (le_of_eq (inf_comm (V' k) (V' i)))).op) (hb_overlap i k)
      rw [Scheme.Modules.map_smul, module_map_map_eq_local M _ _ (homOfLE inf_le_left),
        module_map_map_eq_local M _ _ (homOfLE inf_le_right), ← Scheme.resUnits_coe] at hik
      exact hik
    rw [hφk]
    exact bijective_smul_gluedBasisSection V' g' k W incl
  exact eqToIso (InvertibleSheaf.pullback_obj_obj f (gluedInvertibleSheaf U hU g)) ≪≫
    @asIso _ _ _ _ φ hIso

end GluedPullback

/-! ### 2. Spreading Out a Homogeneous Ideal over a Field -/

section HomogeneousIdealSpreading

variable {K : Type u} [Field K] {m : ℕ}

/-- Every homogeneous ideal `I_K` of `K[X₀, …, X_m]` is the base change of a homogeneous ideal
`I_R` over a finite-type `ℤ`-algebra `R` injecting into `K`. -/
theorem exists_finiteType_homogeneousIdeal
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra R K)
      (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)),
      Function.Injective (algebraMap R K) ∧ Algebra.FiniteType ℤ R ∧
        baseChangeHomIdeal I_R K = I_K := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I_K.toIdeal
  let T : Finset (MvPolynomial (Fin (m + 1)) K) :=
    S.biUnion fun p ↦ (Finset.range (p.totalDegree + 1)).image
      fun d ↦ MvPolynomial.homogeneousComponent d p
  have hT_sub : (T : Set (MvPolynomial (Fin (m + 1)) K)) ⊆ I_K.toIdeal := by
    intro q hq
    simp only [T, Finset.coe_biUnion, Finset.coe_image, Finset.coe_range, Set.mem_iUnion,
      Finset.mem_coe, Set.mem_image, Set.mem_Iio] at hq
    obtain ⟨p, hpS, d, _, rfl⟩ := hq
    exact MvPolynomial.homogeneousComponent_mem_of_mem I_K.isHomogeneous
      (hS ▸ Ideal.subset_span hpS) d
  have hT_span : Ideal.span (T : Set (MvPolynomial (Fin (m + 1)) K)) = I_K.toIdeal := by
    refine le_antisymm (Ideal.span_le.mpr hT_sub) ?_
    rw [← hS, Ideal.span_le]
    intro p hpS
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun d hd ↦ Ideal.subset_span ?_
    simp only [T, Finset.coe_biUnion, Finset.coe_image, Finset.coe_range, Set.mem_iUnion,
      Finset.mem_coe, Set.mem_image, Set.mem_Iio]
    exact ⟨p, hpS, d, Finset.mem_range.mp hd, rfl⟩
  have hT_hom : ∀ q ∈ T, ∃ d : ℕ, q.IsHomogeneous d := by
    intro q hq
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hq
    obtain ⟨p, _, d, _, rfl⟩ := hq
    exact ⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d p⟩
  let coeffs : Finset K := T.biUnion fun q ↦ q.support.image fun e ↦ q.coeff e
  let R : Subalgebra ℤ K := Algebra.adjoin ℤ (coeffs : Set K)
  have hR_inj : Function.Injective (algebraMap R K) := Subtype.val_injective
  have hR_ft : Algebra.FiniteType ℤ R := ⟨R.fg_top.mpr ⟨coeffs, rfl⟩⟩
  have hlift_coeff : ∀ (q : T) (e : Fin (m + 1) →₀ ℕ),
      ∃ r : R, algebraMap R K r = q.1.coeff e := by
    intro q e
    by_cases he : e ∈ q.1.support
    · refine ⟨⟨q.1.coeff e, Algebra.subset_adjoin ?_⟩, rfl⟩
      simp only [coeffs, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Finset.mem_coe,
        Set.mem_image]
      exact ⟨q.1, q.2, e, he, rfl⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, MvPolynomial.notMem_support_iff.mp he]
  choose cR hcR using hlift_coeff
  let qR (q : T) : MvPolynomial (Fin (m + 1)) R :=
    ∑ e ∈ q.1.support, MvPolynomial.monomial e (cR q e)
  have hqR_map (q : T) : MvPolynomial.map (algebraMap R K) (qR q) = q.1 := by
    simp only [qR, map_sum, MvPolynomial.map_monomial, hcR]
    exact (MvPolynomial.as_sum q.1).symm
  have hqR_hom (q : T) :
      SetLike.IsHomogeneousElem (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (qR q) := by
    obtain ⟨d, hd⟩ := hT_hom q.1 q.2
    refine ⟨d, ?_⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro e he
    have he_supp : e ∈ q.1.support := by
      by_contra hne
      have h0 : (qR q).coeff e = 0 := by
        simp only [qR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun e' he' ↦ ?_
        rw [ite_eq_right_iff]
        intro h
        exact (hne (h ▸ he')).elim
      exact he h0
    exact hd (MvPolynomial.mem_support_iff.mp he_supp)
  let I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) :=
    ⟨Ideal.span (Set.range qR),
      Ideal.homogeneous_span _ _ (by rintro _ ⟨q, rfl⟩; exact hqR_hom q)⟩
  refine ⟨R, inferInstance, inferInstance, I_R, hR_inj, hR_ft, ?_⟩
  apply HomogeneousIdeal.toIdeal_injective
  change Ideal.map (MvPolynomial.map (algebraMap R K)) (Ideal.span (Set.range qR)) = I_K.toIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  have hrange : (MvPolynomial.map (algebraMap R K) ∘ qR) = Subtype.val :=
    funext hqR_map
  rw [hrange, Subtype.range_coe_subtype]
  exact hT_span

end HomogeneousIdealSpreading

/-! ### 3. Spreading Out Smoothness of Relative Dimension `d` -/

section SmoothSpreading

variable {K : Type u} [Field K]

private lemma isScalarTower_comp_toAlgebra {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁]
    [CommRing R₂] [Algebra R R₁] [Algebra R₁ R₂] [Algebra R K] [Algebra R₁ K] [Algebra R₂ K]
    [IsScalarTower R R₁ K] [IsScalarTower R₁ R₂ K] :
    let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
    IsScalarTower R R₁ R₂ ∧ IsScalarTower R R₂ K := by
  let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  refine ⟨IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, IsScalarTower.of_algebraMap_eq fun r ↦ ?_⟩
  change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
  rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]

/-- Spread out `Algebra.IsStandardSmoothOfRelativeDimension d` from `K ⊗[R] B` to `R' ⊗[R] B`
for a finitely presented `R`-algebra `B`. -/
lemma exists_finiteType_isStandardSmoothOfRelativeDimension {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R K] (_hR_inj : Function.Injective (algebraMap R K))
    [Algebra.FiniteType ℤ R] [Algebra.FinitePresentation R B] {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d K (K ⊗[R] B)] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        Algebra.IsStandardSmoothOfRelativeDimension d R' (R' ⊗[R] B) := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀, hB₀_sm, ⟨e₀⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg (R := ℤ) (A := K)
      (B := K ⊗[R] B) d
  let Rimg : Subalgebra ℤ K := (IsScalarTower.toAlgHom ℤ R K).range
  have hRimg_fg : Rimg.FG := by
    obtain ⟨s, hs⟩ := ‹Algebra.FiniteType ℤ R›.out
    refine ⟨s.image (IsScalarTower.toAlgHom ℤ R K), ?_⟩
    rw [Finset.coe_image, ← AlgHom.map_adjoin, hs, Algebra.map_top]
  let R₁ : Subalgebra ℤ K := Rimg ⊔ A₀
  have hR₁_fg : R₁.FG := Subalgebra.FG.sup hRimg_fg hA₀
  have hR₁_ft : Algebra.FiniteType ℤ R₁ := ⟨R₁.fg_top.mpr hR₁_fg⟩
  let _ : Algebra R R₁ :=
    ((IsScalarTower.toAlgHom ℤ R K).codRestrict R₁
      fun r ↦ (le_sup_left : Rimg ≤ R₁) ⟨r, rfl⟩).toRingHom.toAlgebra
  let _ : Algebra A₀ R₁ := (Subalgebra.inclusion (le_sup_right : A₀ ≤ R₁)).toRingHom.toAlgebra
  have _ : IsScalarTower R R₁ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A₀ R₁ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B₁ : Type u := R₁ ⊗[A₀] B₀
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d R₁ B₁ := inferInstance
  have _ : Algebra.FinitePresentation R₁ B₁ :=
    (Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d).finitePresentation
  have _ : Algebra.FinitePresentation R₁ (R₁ ⊗[R] B) := inferInstance
  let eK₁ : (K ⊗[R₁] B₁) ≃ₐ[K] (K ⊗[A₀] B₀) :=
    Algebra.TensorProduct.cancelBaseChange A₀ R₁ K K B₀
  let eK₂ : (K ⊗[R₁] (R₁ ⊗[R] B)) ≃ₐ[K] (K ⊗[R] B) :=
    Algebra.TensorProduct.cancelBaseChange R R₁ K K B
  let eK : (K ⊗[R₁] B₁) ≃ₐ[K] (K ⊗[R₁] (R₁ ⊗[R] B)) :=
    (eK₁.trans e₀.symm).trans eK₂.symm
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, ⟨e₂⟩⟩ :=
    exists_finiteType_algEquiv (K := K) (R := R₁) eK
  let instRR₂ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  obtain ⟨hT12, hT2K⟩ := isScalarTower_comp_toAlgebra (K := K) (R := R) (R₁ := R₁) (R₂ := R₂)
  let eCancel : (R₂ ⊗[R₁] (R₁ ⊗[R] B)) ≃ₐ[R₂] (R₂ ⊗[R] B) :=
    Algebra.TensorProduct.cancelBaseChange R R₁ R₂ R₂ B
  have hsm₂ : Algebra.IsStandardSmoothOfRelativeDimension d R₂ (R₂ ⊗[R₁] B₁) := inferInstance
  exact ⟨R₂, inferInstance, instRR₂, inferInstance, hT2K, hR₂_inj, hR₂_ft,
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (e₂.trans eCancel)⟩

private lemma exists_finiteType_span_eq_top_tmul {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R K] (_hR_inj : Function.Injective (algebraMap R K))
    [Algebra.FiniteType ℤ R] {ι : Type*} [Finite ι] (t : ι → K ⊗[R] B)
    (hspan : Ideal.span (Set.range t) = ⊤) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ t' : ι → R' ⊗[R] B,
          Ideal.span (Set.range t') = ⊤ ∧
          ∀ i, Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R' K) (AlgHom.id R B) (t' i) =
            t i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1mem : (1 : K ⊗[R] B) ∈ Ideal.span (Set.range t) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hsum_c⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1mem
  let both : ι × Bool → K ⊗[R] B := fun p ↦ if p.2 then t p.1 else c p.1
  obtain ⟨R₁, _, _, _, _, hR₁_inj, hR₁_ft, hlift⟩ :=
    exists_finiteType_lift_tmul_finite (K := K) (R := R) (M := fun _ : ι × Bool ↦ B) both
  choose t₁ ht₁ using fun i : ι ↦ hlift (i, true)
  choose c₁ hc₁ using fun i : ι ↦ hlift (i, false)
  let φ₁K : (R₁ ⊗[R] B) →ₐ[R] (K ⊗[R] B) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R₁ K) (AlgHom.id R B)
  have hφ₁K_eq (z : R₁ ⊗[R] B) :
      φ₁K z = LinearMap.rTensor B (IsScalarTower.toAlgHom R R₁ K).toLinearMap z := rfl
  have hdiffK : (1 : K) ⊗ₜ[R₁] ((∑ i : ι, c₁ i * t₁ i) - (1 : R₁ ⊗[R] B)) = 0 := by
    let eCancel : (K ⊗[R₁] (R₁ ⊗[R] B)) ≃ₐ[K] (K ⊗[R] B) :=
      Algebra.TensorProduct.cancelBaseChange R R₁ K K B
    apply eCancel.injective
    rw [map_zero]
    have he (z : R₁ ⊗[R] B) : eCancel ((1 : K) ⊗ₜ[R₁] z) = φ₁K z := by
      induction z using TensorProduct.inductionOn with
      | tmul r b =>
        change (r • (1 : K)) ⊗ₜ[R] b = algebraMap R₁ K r ⊗ₜ[R] b
        rw [Algebra.smul_def, mul_one]
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    rw [he, map_sub, map_sum, map_one]
    have hterm (i : ι) : φ₁K (c₁ i * t₁ i) = c i * t i := by
      rw [map_mul, hφ₁K_eq, hφ₁K_eq, hc₁ i, ht₁ i]
      rfl
    simp only [hterm, hsum_c, sub_self]
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, hdiff₂_all⟩ :=
    exists_finiteType_one_tmul_eq_zero_finite (K := K) (R := R₁) hR₁_inj
      (ι := PUnit.{1}) (M := fun _ ↦ R₁ ⊗[R] B) (fun _ ↦ (∑ i : ι, c₁ i * t₁ i) - 1)
      (fun _ ↦ hdiffK)
  have hdiff₂ := hdiff₂_all PUnit.unit
  let instRR₂ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  obtain ⟨hT12, hT2K⟩ := isScalarTower_comp_toAlgebra (K := K) (R := R) (R₁ := R₁) (R₂ := R₂)
  let φ₁₂ : (R₁ ⊗[R] B) →ₐ[R] (R₂ ⊗[R] B) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R₁ R₂) (AlgHom.id R B)
  let t₂ : ι → R₂ ⊗[R] B := fun i ↦ φ₁₂ (t₁ i)
  let c₂ : ι → R₂ ⊗[R] B := fun i ↦ φ₁₂ (c₁ i)
  have hsum₂ : ∑ i : ι, c₂ i * t₂ i = 1 := by
    let eCancel₂ : (R₂ ⊗[R₁] (R₁ ⊗[R] B)) ≃ₐ[R₂] (R₂ ⊗[R] B) :=
      Algebra.TensorProduct.cancelBaseChange R R₁ R₂ R₂ B
    have he₂ (z : R₁ ⊗[R] B) : eCancel₂ ((1 : R₂) ⊗ₜ[R₁] z) = φ₁₂ z := by
      induction z using TensorProduct.inductionOn with
      | tmul r b =>
        change (r • (1 : R₂)) ⊗ₜ[R] b = algebraMap R₁ R₂ r ⊗ₜ[R] b
        rw [Algebra.smul_def, mul_one]
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    have h0 := congrArg eCancel₂ hdiff₂
    rw [map_zero, he₂, map_sub, map_sum, map_one, sub_eq_zero] at h0
    simpa only [c₂, t₂, map_mul] using h0
  refine ⟨R₂, inferInstance, instRR₂, inferInstance, hT2K, hR₂_inj, hR₂_ft, t₂, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one, ← hsum₂]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ (c₂ i) (Ideal.subset_span ⟨i, rfl⟩)
  · intro i
    have hcomp :
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R₂ K) (AlgHom.id R B)).comp φ₁₂ =
          φ₁K := by
      apply Algebra.TensorProduct.ext'
      intro r b
      simp [φ₁₂, φ₁K, IsScalarTower.algebraMap_apply R₁ R₂ K]
    have h1 := AlgHom.congr_fun hcomp (t₁ i)
    exact h1.trans (ht₁ i)

/-- Spread out `RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)` from `K ⊗[R] B`
to `R' ⊗[R] B` for a finitely presented `R`-algebra `B`. -/
lemma exists_finiteType_locally_isStandardSmoothOfRelativeDimension {R B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] [Algebra R K] (hR_inj : Function.Injective (algebraMap R K))
    [Algebra.FiniteType ℤ R] [Algebra.FinitePresentation R B] {d : ℕ}
    (hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap K (K ⊗[R] B))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
          (algebraMap R' (R' ⊗[R] B)) := by
  classical
  rw [RingHom.locally_iff_finite] at hloc
  obtain ⟨s, hs_span, hs_sm⟩ := hloc
  obtain ⟨R₁, _, _, _, _, hR₁_inj, hR₁_ft, t₁, ht₁_span, ht₁_map⟩ :=
    exists_finiteType_span_eq_top_tmul (K := K) (R := R) hR_inj (fun x : s ↦ (x : K ⊗[R] B))
      (by
        have hr : Set.range (fun x : s ↦ (x : K ⊗[R] B)) = (s : Set (K ⊗[R] B)) := by
          ext y; simp
        rw [hr]; exact hs_span)
  have hloc_step (x : s) :
      ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R₁ R') (_ : Algebra R' K)
        (_ : IsScalarTower R₁ R' K),
        Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
          Algebra.IsStandardSmoothOfRelativeDimension d R'
            (R' ⊗[R₁] Localization.Away (t₁ x)) := by
    let B₁ := R₁ ⊗[R] B
    let Bt := Localization.Away (t₁ x)
    have _ : Algebra.FinitePresentation R₁ B₁ := inferInstance
    have _ : Algebra.FinitePresentation B₁ Bt := IsLocalization.Away.finitePresentation (t₁ x)
    have _ : Algebra.FinitePresentation R₁ Bt := Algebra.FinitePresentation.trans R₁ B₁ Bt
    let eBase : (K ⊗[R₁] B₁) ≃ₐ[K] (K ⊗[R] B) :=
      Algebra.TensorProduct.cancelBaseChange R R₁ K K B
    have heBase_t : eBase ((1 : K) ⊗ₜ[R₁] (t₁ x)) = (x : K ⊗[R] B) := by
      have hgen (z : R₁ ⊗[R] B) : eBase ((1 : K) ⊗ₜ[R₁] z) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R₁ K) (AlgHom.id R B) z := by
        induction z using TensorProduct.inductionOn with
        | tmul r b =>
          change (r • (1 : K)) ⊗ₜ[R] b = algebraMap R₁ K r ⊗ₜ[R] b
          rw [Algebra.smul_def, mul_one]
        | add a b ha hb => simp [TensorProduct.tmul_add, map_add, ha, hb]
      exact (hgen (t₁ x)).trans (ht₁_map x)
    let eLoc1 : (K ⊗[R₁] Bt) ≃ₐ[K] Localization.Away ((1 : K) ⊗ₜ[R₁] t₁ x) :=
      (IsLocalization.Away.tensorProductEquivTMulRight R₁ K (t₁ x) Bt).restrictScalars K
    let eLoc2 : Localization.Away ((1 : K) ⊗ₜ[R₁] t₁ x) ≃ₐ[K] Localization.Away (x : K ⊗[R] B) :=
      IsLocalization.algEquivOfAlgEquiv
        (S := Localization.Away ((1 : K) ⊗ₜ[R₁] t₁ x))
        (Q := Localization.Away (x : K ⊗[R] B)) eBase
        (by rw [Submonoid.map_powers, heBase_t])
    have hsm_x : Algebra.IsStandardSmoothOfRelativeDimension d K
        (Localization.Away (x : K ⊗[R] B)) := by
      rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
        IsScalarTower.algebraMap_eq K (K ⊗[R] B) (Localization.Away (x : K ⊗[R] B))]
      exact hs_sm x.1 x.2
    have _ : Algebra.IsStandardSmoothOfRelativeDimension d K (K ⊗[R₁] Bt) :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (eLoc1.trans eLoc2).symm
    exact exists_finiteType_isStandardSmoothOfRelativeDimension (K := K) (R := R₁) (B := Bt)
      hR₁_inj
  choose Rloc instCR instAlg1 instAlgK instT1K hRloc_inj hRloc_ft hRloc_sm using hloc_step
  obtain ⟨R₂, _, _, _, _, _, _, _, hR₂_inj, hR₂_ft⟩ :=
    exists_finiteType_join_finite (K := K) (R := R₁) Rloc
  let instRR₂ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  obtain ⟨hT12, hT2K⟩ := isScalarTower_comp_toAlgebra (K := K) (R := R) (R₁ := R₁) (R₂ := R₂)
  let φ₁₂ : (R₁ ⊗[R] B) →ₐ[R] (R₂ ⊗[R] B) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R₁ R₂) (AlgHom.id R B)
  let t₂ : s → R₂ ⊗[R] B := fun x ↦ φ₁₂ (t₁ x)
  have ht₂_span : Ideal.span (Set.range t₂) = ⊤ := by
    rw [show Set.range t₂ = φ₁₂ '' Set.range t₁ from Set.range_comp _ _,
      ← Ideal.map_span, ht₁_span, Ideal.map_top]
  refine ⟨R₂, inferInstance, instRR₂, inferInstance, hT2K, hR₂_inj, hR₂_ft, ?_⟩
  refine RingHom.locally_of_exists
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))
    (algebraMap R₂ (R₂ ⊗[R] B)) t₂ ht₂_span (fun x ↦ Localization.Away (t₂ x)) fun x ↦ ?_
  let Bt := Localization.Away (t₁ x)
  let _ : Algebra.IsStandardSmoothOfRelativeDimension d (Rloc x) (Rloc x ⊗[R₁] Bt) := hRloc_sm x
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d R₂ (R₂ ⊗[Rloc x] (Rloc x ⊗[R₁] Bt)) :=
    inferInstance
  let eCancel1 : (R₂ ⊗[Rloc x] (Rloc x ⊗[R₁] Bt)) ≃ₐ[R₂] (R₂ ⊗[R₁] Bt) :=
    Algebra.TensorProduct.cancelBaseChange R₁ (Rloc x) R₂ R₂ Bt
  let eBase2 : (R₂ ⊗[R₁] (R₁ ⊗[R] B)) ≃ₐ[R₂] (R₂ ⊗[R] B) :=
    Algebra.TensorProduct.cancelBaseChange R R₁ R₂ R₂ B
  have heBase2_t : eBase2 ((1 : R₂) ⊗ₜ[R₁] t₁ x) = t₂ x := by
    have hgen (z : R₁ ⊗[R] B) : eBase2 ((1 : R₂) ⊗ₜ[R₁] z) = φ₁₂ z := by
      induction z using TensorProduct.inductionOn with
      | tmul r b =>
        change (r • (1 : R₂)) ⊗ₜ[R] b = algebraMap R₁ R₂ r ⊗ₜ[R] b
        rw [Algebra.smul_def, mul_one]
      | add a b ha hb => simp [TensorProduct.tmul_add, map_add, ha, hb]
    exact hgen (t₁ x)
  let eLoc1 : (R₂ ⊗[R₁] Bt) ≃ₐ[R₂] Localization.Away ((1 : R₂) ⊗ₜ[R₁] t₁ x) :=
    (IsLocalization.Away.tensorProductEquivTMulRight R₁ R₂ (t₁ x) Bt).restrictScalars R₂
  let eLoc2 : Localization.Away ((1 : R₂) ⊗ₜ[R₁] t₁ x) ≃ₐ[R₂] Localization.Away (t₂ x) :=
    IsLocalization.algEquivOfAlgEquiv
      (S := Localization.Away ((1 : R₂) ⊗ₜ[R₁] t₁ x))
      (Q := Localization.Away (t₂ x)) eBase2 (by rw [Submonoid.map_powers, heBase2_t])
  have hsm : Algebra.IsStandardSmoothOfRelativeDimension d R₂ (Localization.Away (t₂ x)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d)
      ((eCancel1.trans eLoc1).trans eLoc2)
  rw [← IsScalarTower.algebraMap_eq R₂ (R₂ ⊗[R] B) (Localization.Away (t₂ x)),
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hsm

private lemma locally_baseRingToStructurePresheaf_of_smoothOfRelativeDimension
    {S : Type u} [CommRing S] {X : Scheme.{u}} [X.Over (Spec (.of S))]
    {d : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of S))]
    {W : X.Opens} (hW : IsAffineOpen W) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      ((X.baseRingToStructurePresheaf S).app (op W)).hom := by
  have happ : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      ((X ↘ Spec (.of S)).appLE ⊤ W le_top).hom :=
    HasRingHomProperty.appLE (@SmoothOfRelativeDimension d) (X ↘ Spec (.of S))
      inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).right _
    ((Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv) happ

private lemma smoothOfRelativeDimension_of_locally_cover
    {S : Type u} [CommRing S] {X : Scheme.{u}} [X.Over (Spec (.of S))]
    {d : ℕ} {ι : Type*} (U : ι → X.Opens) (hU_aff : ∀ i, IsAffineOpen (U i))
    (hU_cov : ⨆ i, U i = ⊤)
    (hloc : ∀ i, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      ((X.baseRingToStructurePresheaf S).app (op (U i))).hom) :
    SmoothOfRelativeDimension d (X ↘ Spec (.of S)) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension d)
    (fun i ↦ ⟨U i, hU_aff i⟩) hU_cov fun i ↦ ?_
  have h := hloc i
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp] at h
  have h1 := (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).right _
    ((Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv) h
  have hcomp : (((X ↘ Spec (.of S)).appLE ⊤ (U i) le_top).hom.comp
      (Scheme.ΓSpecIso (.of S)).inv.hom).comp
      (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.toRingHom =
      ((X ↘ Spec (.of S)).appLE ⊤ (U i) le_top).hom := by
    change (((X ↘ Spec (.of S)).appLE ⊤ (U i) le_top).hom.comp
        (Scheme.ΓSpecIso (.of S)).inv.hom).comp (Scheme.ΓSpecIso (.of S)).hom.hom = _
    rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
      RingHom.comp_id]
  rwa [hcomp] at h1

private lemma locally_tensor_of_isPullback {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {W : X.Opens} (hW : IsAffineOpen W) {d : ℕ} :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom ↔
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap S (S ⊗[R] Γ(X, W))) := by
  intro _
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  let e : (S ⊗[R] Γ(X, W)) ≃ₐ[S] Γ(Y, g ⁻¹ᵁ W) := affineOpenBaseChangeEquiv H hW
  have hcomp : ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom =
      e.toRingEquiv.toRingHom.comp (algebraMap S (S ⊗[R] Γ(X, W))) := by
    ext s
    exact (e.commutes s).symm
  have hcomp' : algebraMap S (S ⊗[R] Γ(X, W)) =
      e.symm.toRingEquiv.toRingHom.comp
        ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom := by
    ext s
    exact (e.symm.commutes s).symm
  constructor
  · intro h
    rw [hcomp']
    exact (RingHom.locally_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).left _
      e.symm.toRingEquiv h
  · intro h
    rw [hcomp]
    exact (RingHom.locally_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).left _
      e.toRingEquiv h

private lemma finitePresentation_sections_of_isProper {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {W : X.Opens} (hW : IsAffineOpen W) :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    Algebra.FinitePresentation R Γ(X, W) := by
  intro _
  have hft : RingHom.FiniteType ((X ↘ Spec (.of R)).appLE ⊤ W le_top).hom :=
    HasRingHomProperty.appLE (@LocallyOfFiniteType) (X ↘ Spec (.of R))
      inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  have hft' : RingHom.FiniteType ((X.baseRingToStructurePresheaf R).app (op W)).hom := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.finiteType_respectsIso.right _
      ((Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv) hft
  exact (@Algebra.FinitePresentation.of_finiteType R Γ(X, W) _ _
    (((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra) _).mp hft'

/-- Spread out `SmoothOfRelativeDimension d` from `Proj I_K.quotientGrading / Spec K` to
`Proj (baseChangeHomIdeal I_R R').quotientGrading / Spec R'` for a finite-type `ℤ`-algebra `R'`
extending `R` inside `K`. -/
theorem exists_spread_smoothOfRelativeDimension {R : Type u} [CommRing R] [Algebra R K]
    (hR_inj : Function.Injective (algebraMap R K)) [Algebra.FiniteType ℤ R] {m d : ℕ}
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    [SmoothOfRelativeDimension d (Proj I_K.quotientGrading ↘ Spec (.of K))] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        SmoothOfRelativeDimension d
          (Proj (baseChangeHomIdeal I_R R').quotientGrading ↘ Spec (.of R')) := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let U_R : Fin (m + 1) → (Proj I_R.quotientGrading).Opens := fun j ↦
    Proj.basicOpen I_R.quotientGrading (Ideal.Quotient.mk I_R.toIdeal (MvPolynomial.X j))
  have hU_R_aff (j : Fin (m + 1)) : IsAffineOpen (U_R j) :=
    Proj.isAffineOpen_basicOpen I_R.quotientGrading _ (I_R.mk_X_mem_quotientGrading j) one_pos
  have HK := isPullback_projBaseChangeMapOfEq I_R I_K hIK
  have hchart (j : Fin (m + 1)) :
      ∃ (Rj : Type u) (_ : CommRing Rj) (_ : Algebra R Rj) (_ : Algebra Rj K)
        (_ : IsScalarTower R Rj K),
        Function.Injective (algebraMap Rj K) ∧ Algebra.FiniteType ℤ Rj ∧
          let _ : Algebra R Γ(Proj I_R.quotientGrading, U_R j) :=
            (((Proj I_R.quotientGrading).baseRingToStructurePresheaf R).app
              (op (U_R j))).hom.toAlgebra
          RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
            (algebraMap Rj (Rj ⊗[R] Γ(Proj I_R.quotientGrading, U_R j))) := by
    let _ : Algebra R Γ(Proj I_R.quotientGrading, U_R j) :=
      (((Proj I_R.quotientGrading).baseRingToStructurePresheaf R).app (op (U_R j))).hom.toAlgebra
    have _ : Algebra.FinitePresentation R Γ(Proj I_R.quotientGrading, U_R j) :=
      finitePresentation_sections_of_isProper (hU_R_aff j)
    have hpre_aff : IsAffineOpen (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ U_R j) := by
      have : IsAffineHom (projBaseChangeMapOfEq I_R I_K hIK) :=
        MorphismProperty.of_isPullback HK.flip inferInstance
      exact (hU_R_aff j).preimage _
    have hlocK : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (algebraMap K (K ⊗[R] Γ(Proj I_R.quotientGrading, U_R j))) :=
      (locally_tensor_of_isPullback HK (hU_R_aff j)).mp
        (locally_baseRingToStructurePresheaf_of_smoothOfRelativeDimension hpre_aff)
    exact exists_finiteType_locally_isStandardSmoothOfRelativeDimension
      (K := K) (R := R) hR_inj hlocK
  choose Rj instCR instAlgR instAlgK instTRK hRj_inj hRj_ft hRj_loc using hchart
  obtain ⟨R', _, _, _, _, _, _, _, hR'_inj, hR'_ft⟩ :=
    exists_finiteType_join_finite (K := K) (R := R) Rj
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hR'_inj, hR'_ft, ?_⟩
  let U' : Fin (m + 1) → (Proj (baseChangeHomIdeal I_R R').quotientGrading).Opens :=
    fun j ↦ projBaseChangeMap I_R R' ⁻¹ᵁ U_R j
  have hU'_aff (j : Fin (m + 1)) : IsAffineOpen (U' j) := by
    have : IsAffineHom (projBaseChangeMap I_R R') :=
      MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R') I_R).flip inferInstance
    exact (hU_R_aff j).preimage _
  have hU'_cov : ⨆ j, U' j = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, I_R.iSup_basicOpen_eq_top, Scheme.Hom.preimage_top]
  refine smoothOfRelativeDimension_of_locally_cover U' hU'_aff hU'_cov fun j ↦ ?_
  let _ : Algebra R Γ(Proj I_R.quotientGrading, U_R j) :=
    (((Proj I_R.quotientGrading).baseRingToStructurePresheaf R).app (op (U_R j))).hom.toAlgebra
  refine (locally_tensor_of_isPullback (isPullback_projBaseChangeMap (S := R') I_R)
    (hU_R_aff j)).mpr ?_
  have hbc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap R' (R' ⊗[Rj j] (Rj j ⊗[R] Γ(Proj I_R.quotientGrading, U_R j)))) :=
    (RingHom.locally_isStableUnderBaseChange
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))
      (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange d)).tensorProduct
      R' (hRj_loc j)
  let eCancel : (R' ⊗[Rj j] (Rj j ⊗[R] Γ(Proj I_R.quotientGrading, U_R j))) ≃ₐ[R']
      (R' ⊗[R] Γ(Proj I_R.quotientGrading, U_R j)) :=
    Algebra.TensorProduct.cancelBaseChange R (Rj j) R' R' Γ(Proj I_R.quotientGrading, U_R j)
  have hcomp : algebraMap R' (R' ⊗[R] Γ(Proj I_R.quotientGrading, U_R j)) =
      eCancel.toRingEquiv.toRingHom.comp
        (algebraMap R' (R' ⊗[Rj j] (Rj j ⊗[R] Γ(Proj I_R.quotientGrading, U_R j)))) := by
    ext r; exact (eCancel.commutes r).symm
  rw [hcomp]
  exact (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).left _
    eCancel.toRingEquiv hbc

end SmoothSpreading

end AlgebraicGeometry.NoriConnectivityLefschetz
