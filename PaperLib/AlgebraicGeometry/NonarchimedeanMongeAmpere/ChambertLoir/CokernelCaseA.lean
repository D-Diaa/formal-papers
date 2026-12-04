module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.IntegralBound

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Case A Integral-Closure Evaluation for Localized Cokernel Components

Proves `valSnapperSheaf_locComp_cokernel_eval` (Case A) and
`valSnapperSheaf_cokernel_eval_sum` (summing Case A and Case B over `topSpecialFiberPoints`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentExact
open AlgebraicGeometry.ValComponentBound
open AlgebraicGeometry.CokernelSnapper AlgebraicGeometry.ValEvaluation
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open AlgebraicGeometry.CokernelCaseB
open scoped BigOperators Cardinal TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelCaseA

section IntegralClosurePoly

private lemma algebraMap_stalkMap_model_ca {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (x : X) (c : NormedField.valuationSubring K) :
    j.stalkMap x (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk (j x)) c) =
      algebraMap K (X.presheaf.stalk x) (c : K) := by
  let R := NormedField.valuationSubring K
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk (j x))) ≫ j.stalkMap x) =
        Spec.map (CommRingCat.ofHom ((algebraMap K (X.presheaf.stalk x)).comp R.subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 (j x),
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, h𝒳.isPullback.w, ← Category.assoc,
      Scheme.fromSpecStalk_comp_over K X x, NormedField.specValuationSubringMap_def,
      ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma residueFieldCongr_algebraMap_ca {k : Type u} [Field k] {V : Scheme.{u}}
    [V.Over (Spec (.of k))] {x y : V} (h : x = y) (c : k) :
    (V.residueFieldCongr h).hom (algebraMap k (V.residueField x) c) =
      algebraMap k (V.residueField y) c := by
  subst h; simp

private lemma isIso_functionFieldMap_of_model_ca {Y 𝒴 : Scheme.{u}}
    [IsIntegral Y] [IsIntegral 𝒴] {jY : Y ⟶ 𝒴} [IsOpenImmersion jY] :
    IsIso jY.functionFieldMap := by
  have _ : IsDominant jY := inferInstance
  have _ : IsIso (jY.stalkMap (genericPoint Y)) := inferInstance
  have _ : IsIso (𝒴.presheaf.stalkSpecializes
      (specializes_of_eq jY.genericPoint_eq_of_isDominant)) :=
    ⟨𝒴.presheaf.stalkSpecializes (specializes_of_eq jY.genericPoint_eq_of_isDominant.symm),
      by simp, by simp⟩
  have hdef : 𝒴.presheaf.stalkSpecializes
        (specializes_of_eq jY.genericPoint_eq_of_isDominant) ≫
        jY.stalkMap (genericPoint Y) = jY.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [← hdef]
  infer_instance

private lemma exists_sandwich_subsheaf_bounds {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    [Flat (𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒴} (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ]
    (htΦ : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel Φ))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hξ₀ : π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    (e₁ : 𝒜₁.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1)
    (e₂ : 𝒜₂.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {p b : ℕ} (_hp : 1 ≤ p) (_hb : 1 ≤ b)
    (M_u M_v : InvertibleSheaf 𝒴) (F_u : Γ(M_u.obj, ⊤)) (F_v : Γ(M_v.obj, ⊤))
    (hξ_u : ξ.1 ∈ M_u.obj.nonvanishingLocus F_u)
    (hξ_v : ξ.1 ∈ M_v.obj.nonvanishingLocus F_v)
    (hη_u : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_u F_u (cokernel (invertibleNpowHom Φ b))) = 0)
    (hη_v : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M_v F_v (cokernel
        ((InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
          ((Scheme.Modules.baseRingToGlobalSections
            (NormedField.valuationSubring K) 𝒴 π) ^ p)))) = 0)
    (H : InvertibleSheaf 𝒴) (hH : H.IsGloballyGenerated) :
    let R := NormedField.valuationSubring K
    let Φ_b := invertibleNpowHom Φ b
    let u_p := (InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
      ((Scheme.Modules.baseRingToGlobalSections R 𝒴 π) ^ p)
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (𝒜₁.npow b).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow b).obj)
    let _ : (𝒜₂.npow b).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow b).obj)
    let _ : (InvertibleSheaf.trivial 𝒴).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒴).obj)
    let _ : (cokernel Φ_b).IsCoherent := inferInstance
    let _ : (cokernel u_p).IsCoherent := inferInstance
    let _ : (locComp M_u F_u (cokernel Φ_b)).IsCoherent := isCoherent_locComp _ _ _
    let _ : (locComp M_v F_v (cokernel u_p)).IsCoherent := isCoherent_locComp _ _ _
    let ht_b := isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ b
    let ht_p : IsBaseTorsion R 𝒴 (cokernel u_p) := ⟨π ^ p,
      pow_ne_zero p (fun h ↦ hπ0 (congrArg Subtype.val h)), by
        rw [← cancel_epi (cokernel.π u_p), ← Scheme.Modules.globalSectionsSmul_naturality,
          map_pow]
        exact cokernel.condition u_p⟩
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk ξ.1 →+* Y.functionField :=
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
    let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴
      (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
      (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose
    let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
      (Y.residueFieldCongr (exists_shilovPoint_of_trdeg_eq h𝒴
        (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose_spec.1.symm).hom.hom.comp
        (Y.residue (genericPoint Y)).hom
    let a_ξ := e₂ (stalkMapLinear ξ.1 Φ (e₁.symm 1))
    (‖(π : K)‖ ^ p ≤ q_ξ.seminorm (toRes (iB a_ξ)) ^ b →
      valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_u F_u (cokernel Φ_b))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_b) (fun _ ↦ H) ≤
        valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_v F_v (cokernel u_p))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_p) (fun _ ↦ H)) ∧
    (q_ξ.seminorm (toRes (iB a_ξ)) ^ b ≤ ‖(π : K)‖ ^ p →
      valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_v F_v (cokernel u_p))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_p) (fun _ ↦ H) ≤
        valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M_u F_u (cokernel Φ_b))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_b) (fun _ ↦ H)) := by
  intro R Φ_b u_p _ _ _ _ _ _ _ _ ht_b ht_p _ iB q_ξ toRes a_ξ
  have hq_gen : q_ξ.point = genericPoint Y :=
    (exists_shilovPoint_of_trdeg_eq h𝒴
      (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
      (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose_spec.1
  let _ : HasFiniteBiproducts 𝒴.Modules := .of_hasFiniteProducts
  let B := 𝒴.presheaf.stalk ξ.1
  have _ : IsIntegral 𝒳₀ := isIntegral_of_isProperFlatModelOver K h𝒳₀
  have _ : IsIntegral 𝒳₁ := isIntegral_of_isProperFlatModelOver K h𝒳₁
  have _ : IsIso jY.functionFieldMap := isIso_functionFieldMap_of_model_ca
  have hiB_inj : Function.Injective iB :=
    (RingEquiv.ofBijective jY.functionFieldMap.hom
      ((ConcreteCategory.isIso_iff_bijective jY.functionFieldMap).mp inferInstance)).injective.comp
      (IsFractionRing.injective B 𝒴.functionField)
  let π_B : B := algebraMap R B π
  have ha0 : a_ξ ≠ 0 := by
    intro h
    have hinj := stalkMapLinear_injective_of_mono ξ.1 Φ
    have heq : stalkMapLinear ξ.1 Φ (e₁.symm 1) = stalkMapLinear ξ.1 Φ 0 := by
      rw [map_zero]
      apply e₂.injective
      rw [map_zero]
      exact h
    have h10 : e₁.symm 1 = 0 := hinj heq
    have : (1 : B) = 0 := by
      have := congrArg e₁ h10
      rwa [e₁.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  have hiB_pi : iB π_B = algebraMap K Y.functionField (π : K) := by
    have _ : IsDominant jY := inferInstance
    have hsp : genericPoint 𝒴 ⤳ ξ.1 :=
      IsGenericPoint.specializes (genericPoint_spec 𝒴) (Set.mem_univ ξ.1)
    have hgen_eq : jY (genericPoint Y) = genericPoint 𝒴 :=
      Scheme.Hom.genericPoint_eq_of_isDominant jY
    have hsp' : algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField
          (algebraMap (NormedField.valuationSubring K) (𝒴.presheaf.stalk ξ.1) π) =
        algebraMap (NormedField.valuationSubring K) 𝒴.functionField π := by
      change 𝒴.presheaf.stalkSpecializes hsp
          (algebraMap R (𝒴.presheaf.stalk ξ.1) π) = algebraMap R 𝒴.functionField π
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
        Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToStalk_apply, Scheme.baseRingToFunctionField_apply]
      exact TopCat.Presheaf.germ_stalkSpecializes_apply 𝒴.presheaf trivial hsp _
    have hj_alg : jY.functionFieldMap.hom
        (algebraMap (NormedField.valuationSubring K) 𝒴.functionField π) =
        algebraMap K Y.functionField (π : K) := by
      have hspec :
          Spec.map (CommRingCat.ofHom (algebraMap R 𝒴.functionField) ≫ jY.functionFieldMap) =
            Spec.map (CommRingCat.ofHom ((algebraMap K Y.functionField).comp R.subtype)) := by
        rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over R 𝒴,
          Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒴.isPullback.w,
          ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
          NormedField.specValuationSubringMap_def, ← Spec.map_comp]
        rfl
      exact ConcreteCategory.congr_hom (Spec.map_injective hspec) π
    dsimp only [iB, π_B, B, R]
    rw [RingHom.comp_apply, hsp', hj_alg]
  have hπB0 : π_B ≠ 0 := by
    intro h
    have h1 : iB π_B = 0 := h ▸ map_zero iB
    rw [hiB_pi] at h1
    exact hπ0 ((injective_iff_map_eq_zero (algebraMap K Y.functionField)).mp
      (RingHom.injective _) _ h1)
  have hπ_val : q_ξ.seminorm (toRes (iB π_B)) = ‖(π : K)‖ := by
    have hres_eq : toRes (iB π_B) = Y.residueFieldFromBase K q_ξ.point (π : K) := by
      rw [hiB_pi]
      dsimp only [toRes]
      have hres_b : (Y.residue (genericPoint Y)).hom
          (algebraMap K Y.functionField (π : K)) =
          algebraMap K (Y.residueField (genericPoint Y)) (π : K) := by
        change (Y.residue (genericPoint Y)) (algebraMap K Y.functionField (π : K)) = _
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply,
          Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.residue_baseRingToStalk]
        rfl
      change (Y.residueFieldCongr hq_gen.symm).hom
          ((Y.residue (genericPoint Y)).hom (algebraMap K Y.functionField (π : K))) = _
      rw [hres_b, residueFieldCongr_algebraMap_ca hq_gen.symm (π : K)]
      rw [Scheme.residueFieldBaseAlgebra_eq_compHom, Algebra.compHom_algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
      rfl
    rw [hres_eq, q_ξ.extends_norm]
  let mkSetup : ∀ (r : ℕ) (hr : 1 ≤ r),
      ∃ (𝒦_inv : InvertibleSheaf 𝒴) (S_E : 𝒴.Modules) (_ : S_E.IsCoherent)
        (θ : S_E ⟶ 𝒦_inv.obj) (f₀ : 𝒦_inv.obj ⟶ Abelian.image θ)
        (e𝒦 : 𝒦_inv.obj.presheaf.stalk ξ.1 ≃ₗ[B] B)
        (g_gen : Fin r → (Abelian.image θ).presheaf.stalk ξ.1),
        (f₀ ≫ Abelian.image.ι θ = 𝒦_inv.obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ (p * (r - 1))))) ∧
        (∀ k : Fin r, e𝒦 (stalkMapLinear ξ.1 (Abelian.image.ι θ) (g_gen k)) =
          π_B ^ (p * (r - 1 - k.val)) * a_ξ ^ (b * k.val)) ∧
        (∀ x : (Abelian.image θ).presheaf.stalk ξ.1,
          ∃ coeff : Fin r → B, x = ∑ k : Fin r, coeff k • g_gen k) := by
    intro r hr
    let 𝒦_inv := 𝒜₂.npow (b * (r - 1))
    let ℒ : Fin r → InvertibleSheaf 𝒴 := fun k ↦
      (𝒜₁.npow (b * k.val)).tensorProduct (𝒜₂.npow (b * (r - 1 - k.val)))
    let e_src : ∀ k : Fin r, (ℒ k).obj ≅
        (𝒜₁.npow (b * k.val)).obj ⊗ (𝒜₂.npow (b * (r - 1 - k.val))).obj := fun k ↦
      InvertibleSheaf.tensorProductObjIso (𝒜₁.npow (b * k.val))
        (𝒜₂.npow (b * (r - 1 - k.val)))
    let e_dst : ∀ k : Fin r,
        (𝒜₂.npow (b * k.val)).obj ⊗ (𝒜₂.npow (b * (r - 1 - k.val))).obj ≅
          𝒦_inv.obj := fun k ↦
      npowAddObjIso 𝒜₂ (b * k.val) (b * (r - 1 - k.val)) ≪≫
        eqToIso (congrArg (fun n ↦ (𝒜₂.npow n).obj) (by
          rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt k.isLt)]))
    let θ_k : ∀ k : Fin r, (ℒ k).obj ⟶ 𝒦_inv.obj := fun k ↦
      (ℒ k).obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ (p * (r - 1 - k.val)))) ≫
        (e_src k).hom ≫
        (invertibleNpowHom Φ (b * k.val) ▷ (𝒜₂.npow (b * (r - 1 - k.val))).obj) ≫
        (e_dst k).hom
    let S_E : 𝒴.Modules := Limits.biproduct (fun k : Fin r ↦ (ℒ k).obj)
    have _ : ∀ k : Fin r, (ℒ k).obj.IsFinitePresentation := fun k ↦
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (ℒ k).obj)
    have _ : ∀ k : Fin r, (ℒ k).obj.IsCoherent := fun k ↦ inferInstance
    have hSE_coh : S_E.IsCoherent := isCoherent_biproduct_eval _
    let θ : S_E ⟶ 𝒦_inv.obj := Limits.biproduct.desc θ_k
    let E := Abelian.image θ
    let ι_E : E ⟶ 𝒦_inv.obj := Abelian.image.ι θ
    let k0 : Fin r := ⟨0, hr⟩
    have hθ0_eq : θ_k k0 = ((e_src k0 ≪≫ e_dst k0).hom) ≫
        𝒦_inv.obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ (p * (r - 1)))) := by
      dsimp only [θ_k]
      have hwh0 : (e_src k0).hom ≫
          (invertibleNpowHom Φ (b * k0.val) ▷
            (𝒜₂.npow (b * (r - 1 - k0.val))).obj) ≫
          (e_dst k0).hom = (e_src k0 ≪≫ e_dst k0).hom := by
        have h1 : ∀ (C : 𝒴.Modules)
            (f : (ℒ k0).obj ⟶ (InvertibleSheaf.trivial 𝒴).obj ⊗ C)
            (g : (InvertibleSheaf.trivial 𝒴).obj ⊗ C ⟶ 𝒦_inv.obj),
            f ≫ (invertibleNpowHom Φ 0 ▷ C) ≫ g = f ≫ g := fun C f g ↦
          (congrArg (fun k ↦ f ≫ k ≫ g)
            (MonoidalCategory.id_whiskerRight (InvertibleSheaf.trivial 𝒴).obj C)).trans
            (congrArg (f ≫ ·) (Category.id_comp g))
        exact h1 _ (e_src k0).hom (e_dst k0).hom
      change (ℒ k0).obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ (p * (r - 1)))) ≫
          (e_src k0).hom ≫ _ ≫ (e_dst k0).hom = _
      rw [hwh0]
      exact Scheme.Modules.globalSectionsSmul_naturality ((e_src k0 ≪≫ e_dst k0).hom) _
    let f₀ : 𝒦_inv.obj ⟶ E :=
      (e_src k0 ≪≫ e_dst k0).inv ≫ Limits.biproduct.ι (fun k : Fin r ↦ (ℒ k).obj) k0 ≫
        Abelian.factorThruImage θ
    have hfac : f₀ ≫ ι_E = 𝒦_inv.obj.globalSectionsSmul
        (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ (p * (r - 1)))) := by
      dsimp only [f₀, ι_E]
      rw [Category.assoc, Category.assoc, Abelian.image.fac, Limits.biproduct.ι_desc, hθ0_eq,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    obtain ⟨e𝒦⟩ := stalk_invertible_coord_equiv 𝒦_inv ξ.1
    let eℒ : ∀ k : Fin r, (ℒ k).obj.presheaf.stalk ξ.1 ≃ₗ[B] B := fun k ↦
      Classical.choice (stalk_invertible_coord_equiv (ℒ k) ξ.1)
    let g_raw : Fin r → E.presheaf.stalk ξ.1 := fun k ↦
      stalkMapLinear ξ.1 (Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k ≫
        Abelian.factorThruImage θ) ((eℒ k).symm 1)
    have ht_coord : ∀ k : Fin r, ∃ u : Bˣ,
        e𝒦 (stalkMapLinear ξ.1 ι_E (g_raw k)) =
          (u : B) * (π_B ^ (p * (r - 1 - k.val)) * a_ξ ^ (b * k.val)) := by
      intro k
      have hcomp_ι : Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k ≫
          Abelian.factorThruImage θ ≫ ι_E = θ_k k := by
        dsimp only [ι_E]
        rw [Abelian.image.fac, Limits.biproduct.ι_desc]
      have h1 : stalkMapLinear ξ.1 ι_E (g_raw k) =
          stalkMapLinear ξ.1 (θ_k k) ((eℒ k).symm 1) := by
        dsimp only [g_raw]
        change (stalkMapLinear ξ.1 ι_E ∘ₗ stalkMapLinear ξ.1 _) _ = _
        rw [stalkMapLinear_comp, Category.assoc, hcomp_ι]
      rw [h1]
      dsimp only [θ_k]
      rw [← stalkMapLinear_comp, ← stalkMapLinear_comp, ← stalkMapLinear_comp]
      simp only [LinearMap.comp_apply]
      rw [stalkMapLinear_globalSectionsSmul, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul, map_smul, map_smul, e𝒦.map_smul, smul_eq_mul]
      obtain ⟨e1k⟩ := stalk_invertible_coord_equiv (𝒜₁.npow (b * k.val)) ξ.1
      obtain ⟨e2k⟩ := stalk_invertible_coord_equiv (𝒜₂.npow (b * k.val)) ξ.1
      obtain ⟨e2rk⟩ := stalk_invertible_coord_equiv (𝒜₂.npow (b * (r - 1 - k.val))) ξ.1
      let e_src' : ((𝒜₁.npow (b * k.val)).obj ⊗
          (𝒜₂.npow (b * (r - 1 - k.val))).obj).presheaf.stalk ξ.1 ≃ₗ[B] B :=
        (stalkLinearEquivOfIsoCa ξ.1 (e_src k).symm).trans (eℒ k)
      let e_dst' : ((𝒜₂.npow (b * k.val)).obj ⊗
          (𝒜₂.npow (b * (r - 1 - k.val))).obj).presheaf.stalk ξ.1 ≃ₗ[B] B :=
        (stalkLinearEquivOfIsoCa ξ.1 (e_dst k)).trans e𝒦
      obtain ⟨uS, huS⟩ := stalk_iso_compat ξ.1 (eℒ k) e_src' (e_src k)
      obtain ⟨uD, huD⟩ := stalk_iso_compat ξ.1 e_dst' e𝒦 (e_dst k)
      obtain ⟨uT, huT⟩ := stalkMapLinear_tensor_coord ξ.1 (invertibleNpowHom Φ (b * k.val))
        (𝟙 (𝒜₂.npow (b * (r - 1 - k.val))).obj) e1k e2k e2rk e2rk e_src' e_dst'
      obtain ⟨uP, huP⟩ := stalkMapLinear_invertibleNpowHom_eq ξ.1 Φ e₁ e₂
        (b * k.val) e1k e2k
      have hs1 : stalkMapLinear ξ.1 (e_src k).hom ((eℒ k).symm 1) =
          (uS : B) • e_src'.symm 1 := by
        apply e_src'.injective
        have := huS ((eℒ k).symm 1)
        rw [(eℒ k).apply_symm_apply, mul_one] at this
        rw [this, e_src'.map_smul, e_src'.apply_symm_apply, smul_eq_mul, mul_one]
      have h2rk : e2rk (stalkMapLinear ξ.1 (𝟙 _) (e2rk.symm 1)) = 1 := by
        rw [stalkMapLinear_id_ca, LinearMap.id_apply, e2rk.apply_symm_apply]
      have hwh : (invertibleNpowHom Φ (b * k.val) ▷ (𝒜₂.npow (b * (r - 1 - k.val))).obj) =
          invertibleNpowHom Φ (b * k.val) ⊗ₘ 𝟙 _ :=
        (MonoidalCategory.tensorHom_id _ _).symm
      refine ⟨uS * (uD * (uT * uP)), ?_⟩
      rw [hs1, map_smul, map_smul, e𝒦.map_smul, smul_eq_mul, huD, hwh, huT, h2rk, mul_one, huP]
      simp only [map_pow, Units.val_mul]
      dsimp only [π_B]
      ring
    let u_coord : Fin r → Bˣ := fun k ↦ (ht_coord k).choose
    let g_gen : Fin r → E.presheaf.stalk ξ.1 := fun k ↦
      (((u_coord k)⁻¹ : Bˣ) : B) • g_raw k
    have hg_img : ∀ k : Fin r,
        e𝒦 (stalkMapLinear ξ.1 ι_E (g_gen k)) =
          π_B ^ (p * (r - 1 - k.val)) * a_ξ ^ (b * k.val) := by
      intro k
      dsimp only [g_gen]
      rw [map_smul, e𝒦.map_smul, smul_eq_mul, (ht_coord k).choose_spec, ← mul_assoc,
        Units.inv_mul, one_mul]
    have hg_span : ∀ x : E.presheaf.stalk ξ.1,
        ∃ coeff : Fin r → B, x = ∑ k : Fin r, coeff k • g_gen k := by
      intro x
      have hsurj := stalkMapLinear_surjective_of_epi_of_isAffine (Abelian.factorThruImage θ) ξ.1
      obtain ⟨s, rfl⟩ := hsurj x
      have hs_decomp : s = ∑ k : Fin r,
          stalkMapLinear ξ.1 (Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k)
            (stalkMapLinear ξ.1 (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s) := by
        have hid : 𝟙 S_E = ∑ k : Fin r,
            Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k ≫
              Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k :=
          Limits.biproduct.total.symm
        have hlin := congrArg (fun f : S_E ⟶ S_E ↦ stalkMapLinear ξ.1 f s) hid
        rw [stalkMapLinear_id_ca, LinearMap.id_apply] at hlin
        refine hlin.trans ?_
        have hsum_lin :
            stalkMapLinear ξ.1 (∑ k : Fin r,
              Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k ≫
                Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k) s =
            ∑ k : Fin r, stalkMapLinear ξ.1
              (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k ≫
                Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k) s := by
          clear hlin hid
          induction (Finset.univ : Finset (Fin r)) using Finset.induction with
          | empty => simp [stalkMapLinear_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, stalkMapLinear_add_ca,
              LinearMap.add_apply, ih]
        rw [hsum_lin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← stalkMapLinear_comp, LinearMap.comp_apply]
      refine ⟨fun k ↦ (u_coord k : B) * eℒ k
          (stalkMapLinear ξ.1 (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s), ?_⟩
      conv_lhs => rw [hs_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcomp_k : stalkMapLinear ξ.1 (Abelian.factorThruImage θ)
          (stalkMapLinear ξ.1 (Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k)
            (stalkMapLinear ξ.1 (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s)) =
          stalkMapLinear ξ.1 (Limits.biproduct.ι (fun i : Fin r ↦ (ℒ i).obj) k ≫
            Abelian.factorThruImage θ)
            (stalkMapLinear ξ.1 (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s) := by
        rw [← stalkMapLinear_comp]; rfl
      have hsk : stalkMapLinear ξ.1 (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s =
          (eℒ k (stalkMapLinear ξ.1
            (Limits.biproduct.π (fun i : Fin r ↦ (ℒ i).obj) k) s)) • (eℒ k).symm 1 := by
        apply (eℒ k).injective
        rw [(eℒ k).map_smul, (eℒ k).apply_symm_apply, smul_eq_mul, mul_one]
      rw [hcomp_k, hsk, map_smul]
      change _ • g_raw k = _
      dsimp only [g_gen]
      rw [smul_smul, mul_right_comm, Units.mul_inv, one_mul]
    exact ⟨𝒦_inv, S_E, hSE_coh, θ, f₀, e𝒦, g_gen, hfac, hg_img, hg_span⟩
  obtain ⟨eΦ₁⟩ := stalk_invertible_coord_equiv (𝒜₁.npow b) ξ.1
  obtain ⟨eΦ₂⟩ := stalk_invertible_coord_equiv (𝒜₂.npow b) ξ.1
  obtain ⟨uΦ, huΦ⟩ := stalkMapLinear_invertibleNpowHom_eq ξ.1 Φ e₁ e₂ b eΦ₁ eΦ₂
  obtain ⟨eT₁⟩ := stalk_invertible_coord_equiv (InvertibleSheaf.trivial 𝒴) ξ.1
  obtain ⟨eT₂⟩ := stalk_invertible_coord_equiv (InvertibleSheaf.trivial 𝒴) ξ.1
  obtain ⟨uT, huT⟩ := stalk_iso_compat ξ.1 eT₁ eT₂ (Iso.refl _)
  have hc_Φ : eΦ₂ (stalkMapLinear ξ.1 Φ_b (eΦ₁.symm 1)) = (uΦ : B) * a_ξ ^ b := huΦ
  have hc_u : eT₂ (stalkMapLinear ξ.1 u_p (eT₁.symm 1)) = (uT : B) * π_B ^ p := by
    dsimp only [u_p]
    rw [← map_pow, stalkMapLinear_globalSectionsSmul, LinearMap.smul_apply, LinearMap.id_apply,
      eT₂.map_smul, smul_eq_mul]
    have h1 := huT (eT₁.symm 1)
    rw [Iso.refl_hom, stalkMapLinear_id_ca, LinearMap.id_apply,
      eT₁.apply_symm_apply, mul_one] at h1
    rw [h1, mul_comm, map_pow]
  refine ⟨fun hupper ↦ ?_, fun hlower ↦ ?_⟩
  · have hle_sn : q_ξ.seminorm (toRes (iB (π_B ^ p))) ≤
        q_ξ.seminorm (toRes (iB (a_ξ ^ b))) := by
      simp only [map_pow, hπ_val]; exact hupper
    obtain ⟨r, hr, c, hc_rel⟩ := exists_monic_poly_rel_of_seminorm_div_le_one h𝒳₀ h𝒳₁
      h𝒴 π₁₀ hπ₁₀_over hj₁₀ hInj φ ψ hψ_over hjψ ξ hξ₀
      (pow_ne_zero b ha0) hle_sn
    obtain ⟨𝒦_inv, S_E, _, θ, f₀, e𝒦, g_gen, hfac, hg_img, hg_span⟩ := mkSetup r hr
    have hdvd : ∀ x : (Abelian.image θ).presheaf.stalk ξ.1,
        ∃ y : (Abelian.image θ).presheaf.stalk ξ.1,
          (eT₂ (stalkMapLinear ξ.1 u_p (eT₁.symm 1))) • x =
            (eΦ₂ (stalkMapLinear ξ.1 Φ_b (eΦ₁.symm 1))) • y := by
      have hg_dvd : ∀ k : Fin r, ∃ y : (Abelian.image θ).presheaf.stalk ξ.1,
          π_B ^ p • g_gen k = a_ξ ^ b • y := by
        intro k
        by_cases hk0 : (k : ℕ) = 0
        · refine ⟨∑ m : Fin r, c m • g_gen m, ?_⟩
          apply (stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι θ))
          apply e𝒦.injective
          rw [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img, map_smul, e𝒦.map_smul, smul_eq_mul,
            map_sum, map_sum, Finset.mul_sum]
          simp only [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img]
          rw [hk0, mul_zero, pow_zero, mul_one, ← pow_add]
          have hadd : p + p * (r - 1 - 0) = p * r := by
            rcases r with _ | r'
            · omega
            · simp [Nat.mul_succ, Nat.add_comm]
          rw [hadd]
          have hrel : (π_B ^ p) ^ r =
              ∑ m : Fin r, c m * (π_B ^ p) ^ (r - 1 - m.val) * (a_ξ ^ b) ^ (m.val + 1) := hc_rel
          simp only [← pow_mul] at hrel
          rw [hrel]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm1 : b * (m.val + 1) = b + b * m.val := by ring
          rw [hm1, pow_add]; ring
        · have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          let k_prev : Fin r := ⟨k.val - 1, by omega⟩
          refine ⟨g_gen k_prev, ?_⟩
          apply (stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι θ))
          apply e𝒦.injective
          rw [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img, map_smul, e𝒦.map_smul, smul_eq_mul,
            hg_img]
          have hk_prev : k_prev.val = k.val - 1 := rfl
          have hp_eq : p + p * (r - 1 - k.val) = p * (r - 1 - k_prev.val) := by
            rw [hk_prev, add_comm, ← Nat.mul_succ]
            congr 1
            omega
          have hb_eq : b + b * k_prev.val = b * k.val := by
            rw [hk_prev, add_comm, ← Nat.mul_succ]
            congr 1
            omega
          rw [← mul_assoc, ← pow_add, hp_eq, mul_left_comm, ← pow_add, hb_eq]
      intro x
      obtain ⟨coeff, rfl⟩ := hg_span x
      choose yk hyk using hg_dvd
      refine ⟨((uT : B) * ((uΦ⁻¹ : Bˣ) : B)) • ∑ k : Fin r, coeff k • yk k, ?_⟩
      rw [hc_u, hc_Φ, Finset.smul_sum, smul_smul, Finset.smul_sum]
      simp only [smul_smul, mul_assoc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ((uT : B) * (π_B ^ p * coeff k)) • g_gen k
          = ((uT : B) * coeff k) • (π_B ^ p • g_gen k) := by rw [smul_smul]; ring_nf
        _ = ((uT : B) * coeff k) • (a_ξ ^ b • yk k) := by rw [hyk k]
        _ = ((uΦ : B) * (a_ξ ^ b * ((uT : B) * (((uΦ⁻¹ : Bˣ) : B) * coeff k)))) •
            yk k := by
          rw [smul_smul]
          congr 1
          calc (uT : B) * coeff k * a_ξ ^ b
              = (uΦ : B) * ((uΦ⁻¹ : Bˣ) : B) * (uT : B) * coeff k * a_ξ ^ b := by
                rw [Units.mul_inv, one_mul]
            _ = (uΦ : B) * (a_ξ ^ b * ((uT : B) * (((uΦ⁻¹ : Bˣ) : B) * coeff k))) := by
                ring
    have _ : Mono Φ_b := invertibleNpowHom_mono Φ b
    have _ : Mono u_p := by
      dsimp only [u_p]
      rw [← map_pow]
      exact mono_globalSectionsSmul_of_invertible (InvertibleSheaf.trivial 𝒴)
        (pow_ne_zero p (fun h ↦ hπ0 (congrArg Subtype.val h)))
    exact valSnapperSheaf_locComp_cokernel_sandwich_le h𝒴 Φ_b u_p ht_b ht_p θ f₀ hπ0 hπ1
      (p * (r - 1)) hfac ξ eΦ₁ eΦ₂ eT₁ eT₂ hdvd M_u M_v F_u F_v hξ_u hξ_v hη_u hη_v
      H hH
  · have hle_sn : q_ξ.seminorm (toRes (iB (a_ξ ^ b))) ≤
        q_ξ.seminorm (toRes (iB (π_B ^ p))) := by
      simp only [map_pow, hπ_val]; exact hlower
    obtain ⟨r, hr, c, hc_rel⟩ := exists_monic_poly_rel_of_seminorm_div_le_one h𝒳₀ h𝒳₁
      h𝒴 π₁₀ hπ₁₀_over hj₁₀ hInj φ ψ hψ_over hjψ ξ hξ₀
      (pow_ne_zero p hπB0) hle_sn
    obtain ⟨𝒦_inv, S_E, _, θ, f₀, e𝒦, g_gen, hfac, hg_img, hg_span⟩ := mkSetup r hr
    have hdvd : ∀ x : (Abelian.image θ).presheaf.stalk ξ.1,
        ∃ y : (Abelian.image θ).presheaf.stalk ξ.1,
          (eΦ₂ (stalkMapLinear ξ.1 Φ_b (eΦ₁.symm 1))) • x =
            (eT₂ (stalkMapLinear ξ.1 u_p (eT₁.symm 1))) • y := by
      have hg_dvd : ∀ k : Fin r, ∃ y : (Abelian.image θ).presheaf.stalk ξ.1,
          a_ξ ^ b • g_gen k = π_B ^ p • y := by
        intro k
        by_cases hk_top : (k : ℕ) = r - 1
        · refine ⟨∑ m : Fin r, c m • g_gen ⟨r - 1 - m.val, by omega⟩, ?_⟩
          apply (stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι θ))
          apply e𝒦.injective
          rw [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img, map_smul, e𝒦.map_smul, smul_eq_mul,
            map_sum, map_sum, Finset.mul_sum]
          simp only [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img]
          have hsub : r - 1 - (k : ℕ) = 0 := by omega
          rw [hsub, mul_zero, pow_zero, one_mul, ← pow_add]
          have hadd : b + b * (k : ℕ) = b * r := by
            rw [hk_top]
            rcases r with _ | r'
            · omega
            · simp [Nat.mul_succ, Nat.add_comm]
          rw [hadd]
          have hrel : (a_ξ ^ b) ^ r =
              ∑ m : Fin r, c m * (a_ξ ^ b) ^ (r - 1 - m.val) * (π_B ^ p) ^ (m.val + 1) := hc_rel
          simp only [← pow_mul] at hrel
          rw [hrel]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm1 : p * (m.val + 1) = p + p * (r - 1 - (r - 1 - m.val)) := by
            have : r - 1 - (r - 1 - m.val) = m.val := by omega
            rw [this]; ring
          rw [hm1, pow_add]; ring
        · have hk_lt : k.val + 1 < r := by omega
          let k_next : Fin r := ⟨k.val + 1, hk_lt⟩
          refine ⟨g_gen k_next, ?_⟩
          apply (stalkMapLinear_injective_of_mono ξ.1 (Abelian.image.ι θ))
          apply e𝒦.injective
          rw [map_smul, e𝒦.map_smul, smul_eq_mul, hg_img, map_smul, e𝒦.map_smul, smul_eq_mul,
            hg_img]
          have hk_next : (k_next : ℕ) = (k : ℕ) + 1 := rfl
          have hp_eq : p * (r - 1 - (k_next : ℕ)) + p = p * (r - 1 - (k : ℕ)) := by
            rw [hk_next, ← Nat.mul_succ]
            congr 1
            omega
          have hb_eq : b + b * (k : ℕ) = b * (k_next : ℕ) := by
            rw [hk_next, add_comm, ← Nat.mul_succ]
          rw [← mul_assoc (a_ξ ^ b), mul_comm (a_ξ ^ b), mul_assoc, ← pow_add, hb_eq,
            ← mul_assoc (π_B ^ p), mul_comm (π_B ^ p) (π_B ^ _), ← pow_add, hp_eq]
      intro x
      obtain ⟨coeff, rfl⟩ := hg_span x
      choose yk hyk using hg_dvd
      refine ⟨((uΦ : B) * ((uT⁻¹ : Bˣ) : B)) • ∑ k : Fin r, coeff k • yk k, ?_⟩
      rw [hc_u, hc_Φ, Finset.smul_sum, smul_smul, Finset.smul_sum]
      simp only [smul_smul, mul_assoc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc ((uΦ : B) * (a_ξ ^ b * coeff k)) • g_gen k
          = ((uΦ : B) * coeff k) • (a_ξ ^ b • g_gen k) := by rw [smul_smul]; ring_nf
        _ = ((uΦ : B) * coeff k) • (π_B ^ p • yk k) := by rw [hyk k]
        _ = ((uT : B) * (π_B ^ p * ((uΦ : B) * (((uT⁻¹ : Bˣ) : B) * coeff k)))) • yk k := by
            rw [smul_smul]
            congr 1
            calc (uΦ : B) * coeff k * π_B ^ p
                = (uT : B) * ((uT⁻¹ : Bˣ) : B) * (uΦ : B) * coeff k * π_B ^ p := by
                    rw [Units.mul_inv, one_mul]
              _ = (uT : B) * (π_B ^ p * ((uΦ : B) * (((uT⁻¹ : Bˣ) : B) * coeff k))) := by ring
    have _ : Mono Φ_b := invertibleNpowHom_mono Φ b
    have _ : Mono u_p := by
      dsimp only [u_p]
      rw [← map_pow]
      exact mono_globalSectionsSmul_of_invertible (InvertibleSheaf.trivial 𝒴)
        (pow_ne_zero p (fun h ↦ hπ0 (congrArg Subtype.val h)))
    exact valSnapperSheaf_locComp_cokernel_sandwich_le h𝒴 u_p Φ_b ht_p ht_b θ f₀ hπ0 hπ1
      (p * (r - 1)) hfac ξ eT₁ eT₂ eΦ₁ eΦ₂ hdvd M_v M_u F_v F_u hξ_v hξ_u hη_v hη_u
      H hH

end IntegralClosurePoly

section CaseAEval

theorem valSnapperSheaf_locComp_cokernel_eval {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒴} (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ]
    (htΦ : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel Φ))
    (M : InvertibleSheaf 𝒴) (F : Γ(M.obj, ⊤))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴) (hξ_nv : ξ.1 ∈ M.obj.nonvanishingLocus F)
    (hξ₀ : π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    (hη_zero : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor M F (cokernel Φ)) = 0)
    (e₁ : 𝒜₁.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1)
    (e₂ : 𝒜₂.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1)
    (ℒs : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴) :
    let R := NormedField.valuationSubring K
    let _ : Flat (𝒴 ↘ Spec (.of R)) := h𝒴.flat_model
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜₁.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁.obj)
    let _ : 𝒜₂.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂.obj)
    let _ : (cokernel Φ).IsCoherent := inferInstance
    let _ : (locComp M F (cokernel Φ)).IsCoherent := isCoherent_locComp M F (cokernel Φ)
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk ξ.1 →+* Y.functionField :=
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
    let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
    let hq_gen : q_ξ.point = genericPoint Y :=
      (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
    let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
      (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
    let a_ξ := e₂ (stalkMapLinear ξ.1 Φ (e₁.symm 1))
    valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp M F (cokernel Φ))
        (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ) ℒs =
      (-Real.log (q_ξ.seminorm (toRes (iB a_ξ)))) *
        (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs : ℝ) := by
  intro R _ _ _ _ _ _ _ iB hξ_sf hξ_tr q_ξ hq_gen toRes a_ξ
  have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
  let d := Y.varietyDim K
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  let f₁ := (InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
    ((Scheme.Modules.baseRingToGlobalSections R 𝒴 π) ^ 1)
  have _ : (InvertibleSheaf.trivial 𝒴).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (M := (InvertibleSheaf.trivial 𝒴).obj)
  have _ : (cokernel f₁).IsCoherent := inferInstance
  have hkill_f₁ : (cokernel f₁).globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒴 (π ^ 1)) = 0 := by
    rw [← cancel_epi (cokernel.π f₁), ← Scheme.Modules.globalSectionsSmul_naturality,
      map_pow]
    exact cokernel.condition f₁
  have ht_f₁ : IsBaseTorsion R 𝒴 (cokernel f₁) :=
    ⟨π ^ 1, pow_ne_zero 1 (fun h ↦ hπ0 (congrArg Subtype.val h)), hkill_f₁⟩
  obtain ⟨ℋ_Y, hℋ_Y⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒴)
  obtain ⟨D₁, _, F₁, hξ₁, hη₁⟩ :=
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ_Y hπ0 hπ1 1 (cokernel f₁)
      hkill_f₁ ξ.2
  have _ : (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)).IsCoherent := isCoherent_locComp _ _ _
  have hη₁_zero : ∀ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor (ℋ_Y.npow D₁) F₁ (cokernel f₁)) = 0 :=
    fun η hne ↦ hη₁ η.1 η.2 (Subtype.coe_ne_coe.mpr hne)
  have h_logπ : 0 < -Real.log ‖(π : K)‖ :=
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hπ0) hπ1)
  have h_a_sn_pos : 0 < q_ξ.seminorm (toRes (iB a_ξ)) := by
    have _ : IsIntegral 𝒳₀ := isIntegral_of_isProperFlatModelOver K h𝒳₀
    have _ : IsIntegral 𝒳₁ := isIntegral_of_isProperFlatModelOver K h𝒳₁
    have _ : IsIso jY.functionFieldMap := isIso_functionFieldMap_of_model_ca
    have hiB_inj : Function.Injective iB :=
      (RingEquiv.ofBijective jY.functionFieldMap.hom
        ((ConcreteCategory.isIso_iff_bijective jY.functionFieldMap).mp
          inferInstance)).injective.comp
        (IsFractionRing.injective (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
    have ha0 : a_ξ ≠ 0 := by
      intro h
      have hinj := stalkMapLinear_injective_of_mono ξ.1 Φ
      have h10 : e₁.symm 1 = 0 :=
        hinj (by rw [map_zero]; apply e₂.injective; rw [map_zero]; exact h)
      have : (1 : 𝒴.presheaf.stalk ξ.1) = 0 := by
        have := congrArg e₁ h10; rwa [e₁.apply_symm_apply, map_zero] at this
      exact one_ne_zero this
    have hia0 : iB a_ξ ≠ 0 := fun h ↦ ha0 (hiB_inj (h.trans (map_zero iB).symm))
    exact q_ξ.seminorm_pos_iff.mpr (fun h ↦ hia0 ((injective_iff_map_eq_zero toRes).mp
      toRes.injective _ h))
  have h_a_sn_le1 : q_ξ.seminorm (toRes (iB a_ξ)) ≤ 1 := by
    have h_int :
        let _ := iB.toAlgebra
        _root_.IsIntegral (𝒴.presheaf.stalk ξ.1) (iB a_ξ) := by
      let _ := iB.toAlgebra
      exact isIntegral_algebraMap
    exact (integralClosure_stalk_eq_valuationSubring h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over
      hj₁₀ hInj φ ψ hψ_over hjψ ξ hξ₀ (iB a_ξ)).mp h_int
  let α : ℝ := (-Real.log (q_ξ.seminorm (toRes (iB a_ξ)))) / (-Real.log ‖(π : K)‖)
  let B₁ : (Fin d → InvertibleSheaf 𝒴) → ℝ := fun ℳs ↦
    valSnapperSheaf K 𝒴 d (locComp M F (cokernel Φ))
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ) ℳs
  let B₂ : (Fin d → InvertibleSheaf 𝒴) → ℝ := fun ℳs ↦
    α * valSnapperSheaf K 𝒴 d (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁))
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_f₁) ℳs
  have hdim_Y : topologicalKrullDim (specialFiberSupport R (locComp M F (cokernel Φ)) :
        Set (specialFiber R 𝒴)) ≤ (d : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans
      (topologicalKrullDim_specialFiber_le K h𝒴
        (specialFiberFst R 𝒴) (IsPullback.of_hasPullback _ _))
  have hdim_f₁ : topologicalKrullDim
      (specialFiberSupport R (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)) :
        Set (specialFiber R 𝒴)) ≤ (d : WithBot ℕ∞) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans
      (topologicalKrullDim_specialFiber_le K h𝒴
        (specialFiberFst R 𝒴) (IsPullback.of_hasPullback _ _))
  have hdiag : ∀ H : InvertibleSheaf 𝒴,
      H.IsVeryAmple R → B₁ (fun _ ↦ H) = B₂ (fun _ ↦ H) := by
    intro H hH
    have hH_gg : H.IsGloballyGenerated := hH.isGloballyGenerated
    let S_val := B₁ (fun _ ↦ H)
    let V_val := valSnapperSheaf K 𝒴 d (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁))
      (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_f₁) (fun _ ↦ H)
    change S_val = α * V_val
    have h_ratio : ∀ (p b : ℕ), 1 ≤ p → 1 ≤ b →
        (‖(π : K)‖ ^ p ≤ q_ξ.seminorm (toRes (iB a_ξ)) ^ b →
          (b : ℝ) * S_val ≤ (p : ℝ) * V_val) ∧
        (q_ξ.seminorm (toRes (iB a_ξ)) ^ b ≤ ‖(π : K)‖ ^ p →
          (p : ℝ) * V_val ≤ (b : ℝ) * S_val) := by
      intro p b hp hb
      let Φ_b := invertibleNpowHom Φ b
      let u_p := (InvertibleSheaf.trivial 𝒴).obj.globalSectionsSmul
        ((Scheme.Modules.baseRingToGlobalSections R 𝒴 π) ^ p)
      have _ : (𝒜₁.npow b).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₁.npow b).obj)
      have _ : (𝒜₂.npow b).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (𝒜₂.npow b).obj)
      have _ : (cokernel Φ_b).IsCoherent := inferInstance
      have _ : (cokernel u_p).IsCoherent := inferInstance
      have ht_b := isBaseTorsion_cokernel_invertibleNpowHom Φ htΦ b
      have ht_p : IsBaseTorsion R 𝒴 (cokernel u_p) := ⟨π ^ p,
        pow_ne_zero p (fun h ↦ hπ0 (congrArg Subtype.val h)), by
          rw [← cancel_epi (cokernel.π u_p), ← Scheme.Modules.globalSectionsSmul_naturality,
            map_pow]
          exact cokernel.condition u_p⟩
      let 𝒬_pb := cokernel Φ_b ⊞ cokernel u_p
      have _ : 𝒬_pb.IsCoherent := inferInstance
      have ht_pb := isBaseTorsion_biprod_eval ht_b ht_p
      obtain ⟨N_pb, _, hN_pb⟩ := isBaseTorsion_implies_kill_pow ht_pb hπ0 hπ1
      obtain ⟨D_pb, _, F_pb, hξ_pb, hη_pb⟩ :=
        exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ_Y hπ0 hπ1
          N_pb 𝒬_pb hN_pb ξ.2
      let M_pb := ℋ_Y.npow D_pb
      have hη_b : ∀ (η : topSpecialFiberPoints K Y 𝒴 h𝒴), η ≠ ξ →
          stalkMapLinear η.1 (multSectionMor M_pb F_pb (cokernel Φ_b)) = 0 := fun η hne ↦
        stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_pb F_pb biprod.inl
          (hη_pb η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
      have hη_p : ∀ (η : topSpecialFiberPoints K Y 𝒴 h𝒴), η ≠ ξ →
          stalkMapLinear η.1 (multSectionMor M_pb F_pb (cokernel u_p)) = 0 := fun η hne ↦
        stalkMapLinear_multSectionMor_eq_zero_of_mono η.1 M_pb F_pb biprod.inr
          (hη_pb η.1 η.2 (Subtype.coe_ne_coe.mpr hne))
      have _ : (locComp M_pb F_pb (cokernel Φ_b)).IsCoherent := isCoherent_locComp _ _ _
      have _ : (locComp M_pb F_pb (cokernel u_p)).IsCoherent := isCoherent_locComp _ _ _
      obtain ⟨hle_up, hle_lo⟩ := exists_sandwich_subsheaf_bounds h𝒳₀ h𝒳₁
        h𝒴 π₁₀ hπ₁₀_over hj₁₀ hInj φ ψ hψ_over hjψ Φ htΦ ξ hξ₀
        e₁ e₂ hπ0 hπ1 hp hb M_pb M_pb F_pb F_pb hξ_pb hξ_pb hη_b hη_p H hH_gg
      have h_b_eval := valSnapperSheaf_locComp_cokernel_npow_left h𝒴 Φ htΦ b M M_pb F F_pb
        ξ hξ_nv hξ_pb hη_zero hη_b (fun _ ↦ H)
      have h_p_eval := valSnapperSheaf_locComp_npow_eval h𝒴 hπ0 hπ1 p hp M_pb F_pb ξ hξ_pb
        hη_p (fun _ ↦ H)
      have h_1_eval := valSnapperSheaf_locComp_npow_eval h𝒴 hπ0 hπ1 1 le_rfl
        (ℋ_Y.npow D₁) F₁ ξ hξ₁ hη₁_zero (fun _ ↦ H)
      have h_u_eq : valSnapperSheaf K 𝒴 d (locComp M_pb F_pb (cokernel u_p))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_p) (fun _ ↦ H) =
          (p : ℝ) * V_val := by
        dsimp only [V_val]
        have he1 := h_1_eval
        simp only [Nat.cast_one, one_mul] at he1
        change _ = (p : ℝ) * valSnapperSheaf K 𝒴 d
          (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht_f₁) (fun _ ↦ H)
        rw [h_p_eval, he1]
        ring
      refine ⟨fun hpow ↦ ?_, fun hpow ↦ ?_⟩
      · have hle := hle_up hpow
        rw [h_b_eval, h_u_eq] at hle
        exact hle
      · have hle := hle_lo hpow
        rw [h_b_eval, h_u_eq] at hle
        exact hle
    have hdim_sf : topologicalKrullDim (specialFiber R 𝒴) < ((d + 1 : ℕ) : WithBot ℕ∞) :=
      lt_of_le_of_lt (topologicalKrullDim_specialFiber_le K h𝒴
          (specialFiberFst R 𝒴) (IsPullback.of_hasPullback _ _))
        (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)))
    have hS_nonneg : 0 ≤ S_val :=
      valSnapperSheaf_nonneg_of_isGloballyGenerated K 𝒴 d hdim_sf _ _ H hH_gg
    have hV_nonneg : 0 ≤ V_val :=
      valSnapperSheaf_nonneg_of_isGloballyGenerated K 𝒴 d hdim_sf _ _ H hH_gg
    rcases eq_or_lt_of_le h_a_sn_le1 with h1 | hlt1
    · have hα0 : α = 0 := by
        dsimp only [α]
        rw [h1, Real.log_one, neg_zero, zero_div]
      rw [hα0, zero_mul]
      have hle_b : ∀ b : ℕ, 1 ≤ b → (b : ℝ) * S_val ≤ V_val := fun b hb ↦ by
        have hp1 := (h_ratio 1 b le_rfl hb).1 (by
          rw [pow_one, h1, one_pow]
          exact hπ1.le)
        simpa only [Nat.cast_one, one_mul] using hp1
      have hS0 : S_val ≤ 0 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨N, hN⟩ := exists_nat_gt (V_val / S_val)
        have hN1 : 1 ≤ max N 1 := le_max_right _ _
        have hlt : V_val < ((max N 1 : ℕ) : ℝ) * S_val := by
          have h1' : V_val / S_val < (max N 1 : ℕ) :=
            lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left _ _))
          exact (div_lt_iff₀ hgt).mp h1'
        linarith [hle_b (max N 1) hN1]
      exact le_antisymm hS0 hS_nonneg
    · have hα_pos : 0 < α :=
        div_pos (neg_pos.mpr (Real.log_neg h_a_sn_pos hlt1)) h_logπ
      have h_ub : S_val ≤ α * V_val := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hle_if : ∀ q : ℚ, α < (q : ℝ) → S_val ≤ (q : ℝ) * V_val := fun q hq ↦ by
          have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (hα_pos.trans hq)
          let p := q.num.natAbs
          let b := q.den
          have hp1 : 1 ≤ p :=
            Nat.succ_le_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq_pos.ne'))
          have hb1 : 1 ≤ b := q.pos
          have hq_eq : (q : ℝ) = (p : ℝ) / (b : ℝ) := by
            have hnn : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
            have hnum : (q.num : ℝ) = ((p : ℕ) : ℝ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
            rw [Rat.cast_def, hnum]
          rw [hq_eq] at hq
          have hlog_ineq : (b : ℝ) * (-Real.log (q_ξ.seminorm (toRes (iB a_ξ)))) <
              (p : ℝ) * (-Real.log ‖(π : K)‖) := by
            have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
            have := (div_lt_div_iff₀ h_logπ hb_pos).mp hq
            linarith
          have hpow_le : ‖(π : K)‖ ^ p ≤ q_ξ.seminorm (toRes (iB a_ξ)) ^ b := by
            have hle_log : Real.log (‖(π : K)‖ ^ p) ≤
                Real.log (q_ξ.seminorm (toRes (iB a_ξ)) ^ b) := by
              rw [Real.log_pow, Real.log_pow]
              linarith
            exact (Real.log_le_log_iff (pow_pos (norm_pos_iff.mpr hπ0) p)
              (pow_pos h_a_sn_pos b)).mp hle_log
          have hrat := (h_ratio p b hp1 hb1).1 hpow_le
          rw [hq_eq, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hb1)]
          linarith
        by_cases hV0 : V_val = 0
        · obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one α)
          have := hle_if q hq1
          rw [hV0, mul_zero] at this ⊢
          linarith
        · have hV_pos : 0 < V_val := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show α < α + ε / V_val by
            linarith [div_pos hε hV_pos])
          have h1 := hle_if q hq1
          have h2 : (q : ℝ) * V_val ≤ (α + ε / V_val) * V_val :=
            mul_le_mul_of_nonneg_right hq2.le hV_nonneg
          have h3 : (α + ε / V_val) * V_val = α * V_val + ε := by field_simp
          linarith
      have h_lb : α * V_val ≤ S_val := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hle_if : ∀ q : ℚ, 0 < q → (q : ℝ) < α → (q : ℝ) * V_val ≤ S_val :=
          fun q hq_pos hq ↦ by
            let p := q.num.natAbs
            let b := q.den
            have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Int.natAbs_pos.mpr
              (Rat.num_ne_zero.mpr hq_pos.ne'))
            have hb1 : 1 ≤ b := q.pos
            have hq_eq : (q : ℝ) = (p : ℝ) / (b : ℝ) := by
              have hnn : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
              have hnum : (q.num : ℝ) = ((p : ℕ) : ℝ) := by
                rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
              rw [Rat.cast_def, hnum]
            rw [hq_eq] at hq
            have hlog_ineq : (p : ℝ) * (-Real.log ‖(π : K)‖) <
                (b : ℝ) * (-Real.log (q_ξ.seminorm (toRes (iB a_ξ)))) := by
              have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
              have := (div_lt_div_iff₀ hb_pos h_logπ).mp hq
              linarith
            have hpow_le : q_ξ.seminorm (toRes (iB a_ξ)) ^ b ≤ ‖(π : K)‖ ^ p := by
              have hle_log : Real.log (q_ξ.seminorm (toRes (iB a_ξ)) ^ b) ≤
                  Real.log (‖(π : K)‖ ^ p) := by
                rw [Real.log_pow, Real.log_pow]
                linarith
              exact (Real.log_le_log_iff (pow_pos h_a_sn_pos b)
                (pow_pos (norm_pos_iff.mpr hπ0) p)).mp hle_log
            have hrat := (h_ratio p b hp1 hb1).2 hpow_le
            rw [hq_eq, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb1)]
            linarith
        by_cases hV0 : V_val = 0
        · rw [hV0, mul_zero]; linarith
        · have hV_pos : 0 < V_val := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (α - ε / V_val) < α from
            max_lt hα_pos (by linarith [div_pos hε hV_pos]))
          have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp ((le_max_left _ _).trans_lt hq1)
          have hq_ge : α - ε / V_val ≤ (q : ℝ) := (le_max_right _ _).trans hq1.le
          have h1 := hle_if q hq_pos hq2
          have h2 : (α - ε / V_val) * V_val ≤ (q : ℝ) * V_val :=
            mul_le_mul_of_nonneg_right hq_ge hV_nonneg
          have h3 : (α - ε / V_val) * V_val = α * V_val - ε := by field_simp
          linarith
      exact le_antisymm h_ub h_lb
  have h_eq := symmetric_multilinear_eq_of_eq_on_veryAmple_diag B₁ B₂
    (fun _ _ h ↦ (valSnapperSheaf_congr_mk K 𝒴 d (locComp M F (cokernel Φ)) _ h).symm)
    (fun σ ℳs ↦ valSnapperSheaf_perm K 𝒴 (locComp M F (cokernel Φ)) _ σ ℳs)
    (fun ℳs i A B ↦ valSnapperSheaf_update_tensorProduct K 𝒴 (locComp M F (cokernel Φ)) _
      hdim_Y ℳs i A B)
    (fun ℳs i ↦ valSnapperSheaf_update_trivial K 𝒴 d (locComp M F (cokernel Φ)) _ ℳs i)
    (fun _ _ h ↦ by
      dsimp only [B₂]
      rw [(valSnapperSheaf_congr_mk K 𝒴 d
        (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)) _ h).symm])
    (fun σ ℳs ↦ by
      dsimp only [B₂]
      rw [valSnapperSheaf_perm K 𝒴 (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)) _ σ ℳs])
    (fun ℳs i A B ↦ by
      dsimp only [B₂]
      rw [valSnapperSheaf_update_tensorProduct K 𝒴
        (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)) _ hdim_f₁ ℳs i A B, mul_add])
    (fun ℳs i ↦ by
      dsimp only [B₂]
      rw [valSnapperSheaf_update_trivial K 𝒴 d
        (locComp (ℋ_Y.npow D₁) F₁ (cokernel f₁)) _ ℳs i, mul_zero])
    hdiag ℒs
  dsimp only [B₁, B₂] at h_eq
  rw [h_eq]
  have h_1_eval := valSnapperSheaf_locComp_npow_eval h𝒴 hπ0 hπ1 1 le_rfl (ℋ_Y.npow D₁) F₁
    ξ hξ₁ hη₁_zero ℒs
  simp only [Nat.cast_one, one_mul] at h_1_eval
  rw [h_1_eval]
  dsimp only [α, R]
  have hlog_ne : -Real.log ‖(π : K)‖ ≠ 0 := h_logπ.ne'
  have hlog_pos_ne : Real.log ‖(π : K)‖ ≠ 0 := neg_ne_zero.mp hlog_ne
  field_simp [hlog_pos_ne]

theorem valSnapperSheaf_cokernel_eval_sum {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴]
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒳₀) (NormedField.valuationSubring K)]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (hdim : Y.varietyDim K = X.varietyDim K)
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
    {𝒜₁ 𝒜₂ : InvertibleSheaf 𝒴} (Φ : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ]
    (htΦ : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel Φ))
    (e₁ : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      𝒜₁.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (e₂ : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      𝒜₂.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀) :
    let R := NormedField.valuationSubring K
    let _ : Flat (𝒴 ↘ Spec (.of R)) := h𝒴.flat_model
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜₁.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁.obj)
    let _ : 𝒜₂.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂.obj)
    let _ : (cokernel Φ).IsCoherent := inferInstance
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
        𝒴.presheaf.stalk ξ.1 →+* Y.functionField := fun ξ ↦
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
    let ℒs_Y : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴 := fun i ↦
      (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs (finCongr hdim i))
    valSnapperSheaf K 𝒴 (Y.varietyDim K) (cokernel Φ) htΦ ℒs_Y =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
          π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀),
        let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
        let hq_gen : q_ξ.point = genericPoint Y :=
          (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
        let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
          (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
        let a_ξ := (e₂ ξ) (stalkMapLinear ξ.1 Φ ((e₁ ξ).symm 1))
        (-Real.log (q_ξ.seminorm (toRes (iB ξ a_ξ)))) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ) := by
  intro R _ _ _ _ _ _ iB ℒs_Y
  have _ : IsProper (𝒴 ↘ Spec (.of R)) := h𝒴.isProper_model
  obtain ⟨π, hπ0, hπ1⟩ := exists_pseudoUniformizer_gp K
  obtain ⟨N, _, hN_kill⟩ := isBaseTorsion_implies_kill_pow htΦ hπ0 hπ1
  obtain ⟨ℋ_Y, hℋ_Y⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒴)
  let h_iso : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴, _ := fun ξ ↦
    exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒴 hℋ_Y hπ0 hπ1 N
      (cokernel Φ) hN_kill ξ.2
  let M : topSpecialFiberPoints K Y 𝒴 h𝒴 → InvertibleSheaf 𝒴 :=
    fun ξ ↦ ℋ_Y.npow (h_iso ξ).choose
  let F : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴, Γ((M ξ).obj, ⊤) :=
    fun ξ ↦ (h_iso ξ).choose_spec.choose_spec.choose
  have hξ_nv : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ.1 ∈ (M ξ).obj.nonvanishingLocus (F ξ) :=
    fun ξ ↦ (h_iso ξ).choose_spec.choose_spec.choose_spec.1
  have hη_zero : ∀ ξ η : topSpecialFiberPoints K Y 𝒴 h𝒴, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor (M ξ) (F ξ) (cokernel Φ)) = 0 :=
    fun ξ η hne ↦ (h_iso ξ).choose_spec.choose_spec.choose_spec.2 η.1 η.2
      (Subtype.coe_ne_coe.mpr hne)
  have _ : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      (locComp (M ξ) (F ξ) (cokernel Φ)).IsCoherent := fun ξ ↦ isCoherent_locComp _ _ _
  have hsplit := valSnapperSheaf_split_of_isolating K Y 𝒴 h𝒴 (cokernel Φ) htΦ M F
    hξ_nv hη_zero ℒs_Y
  rw [hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
  have h_caseA :
      ∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
          π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀),
        valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp (M ξ) (F ξ) (cokernel Φ))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ) ℒs_Y =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
          π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀),
        let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
        let hq_gen : q_ξ.point = genericPoint Y :=
          (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
        let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
          (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
        let a_ξ := (e₂ ξ) (stalkMapLinear ξ.1 Φ ((e₁ ξ).symm 1))
        (-Real.log (q_ξ.seminorm (toRes (iB ξ a_ξ)))) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ) := by
    refine Finset.sum_congr rfl fun ξ hξ_mem ↦ ?_
    have hξ₀ := (Finset.mem_filter.mp hξ_mem).2
    exact valSnapperSheaf_locComp_cokernel_eval h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over
      hj₁₀ hInj φ ψ hψ_over hjψ Φ htΦ (M ξ) (F ξ) ξ (hξ_nv ξ) hξ₀
      (fun η hne ↦ hη_zero ξ η hne) (e₁ ξ) (e₂ ξ) ℒs_Y
  have h_caseB :
      ∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
          ¬ (π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)),
        valSnapperSheaf K 𝒴 (Y.varietyDim K) (locComp (M ξ) (F ξ) (cokernel Φ))
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) htΦ) ℒs_Y = 0 := by
    refine Finset.sum_eq_zero fun ξ hξ_mem ↦ ?_
    have hnot : π₁₀ (ψ ξ.1) ∉ topSpecialFiberPoints K X 𝒳₀ h𝒳₀ :=
      (Finset.mem_filter.mp hξ_mem).2
    have hψπ_over : (ψ ≫ π₁₀) ≫ (𝒳₀ ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
      rw [Category.assoc, hπ₁₀_over, hψ_over]
    have hξ₀_sf : (𝒳₀ ↘ Spec (.of R)) (π₁₀ (ψ ξ.1)) =
        IsLocalRing.closedPoint R := by
      have h1 : ((ψ ≫ π₁₀) ≫ (𝒳₀ ↘ Spec (.of R))) ξ.1 =
          (𝒴 ↘ Spec (.of R)) ξ.1 :=
        congrArg (fun f : 𝒴 ⟶ Spec (.of R) ↦ f ξ.1) hψπ_over
      change (𝒳₀ ↘ Spec (.of R)) (π₁₀ (ψ ξ.1)) = (𝒴 ↘ Spec (.of R)) ξ.1 at h1
      rw [h1]
      exact closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    have _ : IsIntegral 𝒳₀ := isIntegral_of_isProperFlatModelOver K h𝒳₀
    have _ : Flat (𝒳₀ ↘ Spec (.of R)) := h𝒳₀.flat_model
    have _ : IsProper (X ↘ Spec (.of K)) := h𝒳₀.isProper_over
    have _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstance
    have htr_lt :
        let _ := (specialFiberResidueFieldHom K 𝒳₀ hξ₀_sf).toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳₀.residueField (π₁₀ (ψ ξ.1))) <
          (Y.varietyDim K : Cardinal) := by
      rw [hdim]
      have hle := trdeg_residueField_le_varietyDim_of_model K h𝒳₀ hξ₀_sf
      refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
      exact (mem_topSpecialFiberPoints_iff h𝒳₀).mpr
        ⟨hξ₀_sf, maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀_sf heq, heq⟩
    exact valSnapperSheaf_locComp_pullback_eq_zero_of_target_trdeg_lt
      inferInstance h𝒳₀ h𝒴 (ψ ≫ π₁₀) hψπ_over ξ hξ₀_sf htr_lt
      (cokernel Φ) htΦ (M ξ) (F ξ) (hξ_nv ξ) (fun η hne ↦ hη_zero ξ η hne)
      (fun i ↦ ℒs (finCongr hdim i))
  rw [h_caseA, h_caseB, add_zero]

end CaseAEval

end AlgebraicGeometry.CokernelCaseA
