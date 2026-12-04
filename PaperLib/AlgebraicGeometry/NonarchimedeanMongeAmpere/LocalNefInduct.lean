module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefCurve
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefSlice

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
import PaperLib.AlgebraicGeometry.Variety.Basic
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Dimension Induction for Local Semipositivity of Model Metrics

Reduces local-to-global semipositivity of locally globally semipositive model metrics on
arbitrary-dimensional proper varieties `X` over a nontrivially valued ultrametric field `K` to
the `1`-dimensional curve case by repeatedly slicing by nonzero horizontal primes inside affine
charts (`exists_nonzero_prime_lt_of_valuationSubring`).
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry

namespace AlgebraicGeometry

section LocalNefInduct

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma over_closedPoint_of_vertical {C 𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral C] (f : C ⟶ 𝒳)
    (hf : f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K)))) :
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (f (genericPoint C)) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  change (f ≫ (𝒳 ↘ Spec (.of R))) (genericPoint C) = _
  rw [hf, Scheme.Hom.comp_apply]
  have hpt : (C ↘ Spec (.of κ)) (genericPoint C) = IsLocalRing.closedPoint κ :=
    Subsingleton.elim _ _
  rw [hpt]
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)

private lemma trdeg_residueField_le_varietyDim_of_over {C 𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [C.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral C]
    [LocallyOfFiniteType
      (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    (f : C ⟶ 𝒳)
    (hf : f ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (C ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue (NormedField.valuationSubring K)))) :
    let ξ : 𝒳 := f (genericPoint C)
    let hξ := over_closedPoint_of_vertical K f hf
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) ≤
      (C.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) : Cardinal) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let ξ : 𝒳 := f (genericPoint C)
  have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R :=
    over_closedPoint_of_vertical K f hf
  let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let _ : Algebra κ (C.residueField (genericPoint C)) :=
    Scheme.residueFieldBaseAlgebra κ C (genericPoint C)
  have hcomm : ∀ c : R,
      (f.residueFieldMap (genericPoint C)).hom
          (algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c)) =
        algebraMap κ (C.residueField (genericPoint C)) (IsLocalRing.residue R c) := by
    intro c
    change (f.residueFieldMap (genericPoint C)).hom
        ((specialFiberResidueFieldHom K 𝒳 hξ) (IsLocalRing.residue R c)) =
      algebraMap κ (C.residueField (genericPoint C)) (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue K 𝒳 hξ c]
    have hL :
        Spec.map (CommRingCat.ofHom ((algebraMap κ (C.residueField (genericPoint C))).comp
          (IsLocalRing.residue R))) =
        C.fromSpecResidueField (genericPoint C) ≫ f ≫ (𝒳 ↘ Spec (.of R)) := by
      rw [hf, ← Category.assoc, Scheme.fromSpecResidueField_comp_over κ C (genericPoint C),
        ← Spec.map_comp]
      rfl
    have hR :
        Spec.map (CommRingCat.ofHom (((f.residueFieldMap (genericPoint C)).hom.comp
          (𝒳.residue ξ).hom).comp (algebraMap R (𝒳.presheaf.stalk ξ)))) =
        C.fromSpecResidueField (genericPoint C) ≫ f ≫ (𝒳 ↘ Spec (.of R)) := by
      have h1 : CommRingCat.ofHom (((f.residueFieldMap (genericPoint C)).hom.comp
          (𝒳.residue ξ).hom).comp (algebraMap R (𝒳.presheaf.stalk ξ))) =
          CommRingCat.ofHom (algebraMap R (𝒳.residueField ξ)) ≫
            f.residueFieldMap (genericPoint C) := rfl
      rw [h1, Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over R 𝒳 ξ,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
    exact (ConcreteCategory.congr_hom (Spec.map_injective (hL.trans hR.symm)) c).symm
  let _ : Algebra (𝒳.residueField ξ) (C.residueField (genericPoint C)) :=
    (f.residueFieldMap (genericPoint C)).hom.toAlgebra
  have _ : IsScalarTower κ (𝒳.residueField ξ) (C.residueField (genericPoint C)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
      exact (hcomm c).symm
  have hle : Algebra.trdeg κ (𝒳.residueField ξ) ≤
      Algebra.trdeg κ (C.residueField (genericPoint C)) := by
    rw [← trdeg_add_eq κ (𝒳.residueField ξ) (A := C.residueField (genericPoint C))]
    exact le_self_add
  let e_gen : C.presheaf.stalk (genericPoint C) ≃+* C.residueField (genericPoint C) :=
    RingEquiv.ofBijective (C.residue (genericPoint C)).hom
      ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
  let e_alg : C.functionField ≃ₐ[κ] C.residueField (genericPoint C) :=
    { toRingEquiv := e_gen
      commutes' := fun c ↦ by
        change (C.residue (genericPoint C)).hom (Scheme.baseRingToFunctionField κ C c) =
          algebraMap κ (C.residueField (genericPoint C)) c
        rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply]
        congr 1
        rw [Scheme.baseRingToFunctionField_apply, Scheme.baseRingToStalk_apply] }
  have heq : Algebra.trdeg κ (C.residueField (genericPoint C)) = (C.varietyDim κ : Cardinal) := by
    rw [Scheme.cast_varietyDim_eq_trdeg_functionField κ, e_alg.trdeg_eq]
  exact hle.trans_eq heq

private lemma exists_lift_preimage_of_over_bot {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (p : 𝒳)
    (hp_R : ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) p).asIdeal = ⊥) :
    ∃ x_p : X, j x_p = p := by
  let R := NormedField.valuationSubring K
  let hp_toK_ring : R →+* 𝒳.residueField p :=
    (𝒳.residue p).hom.comp (algebraMap R (𝒳.presheaf.stalk p))
  have hp_toK_inj : Function.Injective hp_toK_ring := by
    rw [RingHom.injective_iff_ker_eq_bot]
    let pt : Spec (.of (𝒳.residueField p)) := IsLocalRing.closedPoint _
    have h1 : Spec.map (CommRingCat.ofHom hp_toK_ring) pt = (𝒳 ↘ Spec (.of R)) p := by
      have hcomp : Spec.map (CommRingCat.ofHom hp_toK_ring) =
          𝒳.fromSpecResidueField p ≫ (𝒳 ↘ Spec (.of R)) :=
        (Scheme.fromSpecResidueField_comp_over R 𝒳 p).symm
      rw [hcomp, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have h2 : (Spec.map (CommRingCat.ofHom hp_toK_ring) pt).asIdeal =
        RingHom.ker hp_toK_ring := by
      have hbot : pt.asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top pt.asIdeal).resolve_right pt.isPrime.ne_top
      change Ideal.comap hp_toK_ring pt.asIdeal = _
      rw [hbot]; rfl
    rw [← h2, h1, hp_R]
  let hp_K : K →+* 𝒳.residueField p := IsFractionRing.lift (A := R) hp_toK_inj
  have hsq_p : Spec.map (CommRingCat.ofHom hp_K) ≫ NormedField.specValuationSubringMap K =
      𝒳.fromSpecResidueField p ≫ (𝒳 ↘ Spec (.of R)) := by
    rw [NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    have hcomp_ring : hp_K.comp (NormedField.valuationSubring K).subtype = hp_toK_ring :=
      RingHom.ext fun r ↦ IsFractionRing.lift_algebraMap (A := R) (K := K) hp_toK_inj r
    have hR : CommRingCat.ofHom (NormedField.valuationSubring K).subtype ≫ CommRingCat.ofHom hp_K =
        CommRingCat.ofHom hp_toK_ring := by
      rw [← CommRingCat.ofHom_comp, hcomp_ring]
    rw [hR]
    exact (Scheme.fromSpecResidueField_comp_over R 𝒳 p).symm
  let x_lift : Spec (.of (𝒳.residueField p)) ⟶ X :=
    h𝒳.isPullback.lift (𝒳.fromSpecResidueField p) (Spec.map (CommRingCat.ofHom hp_K)) hsq_p.symm
  let pt : Spec (.of (𝒳.residueField p)) := IsLocalRing.closedPoint (𝒳.residueField p)
  refine ⟨x_lift pt, ?_⟩
  have h1 := congrArg (fun f : Spec (.of (𝒳.residueField p)) ⟶ 𝒳 ↦ f pt)
    (h𝒳.isPullback.lift_fst (𝒳.fromSpecResidueField p)
      (Spec.map (CommRingCat.ofHom hp_K)) hsq_p.symm)
  exact (Scheme.Hom.comp_apply x_lift j pt).symm.trans
    (h1.trans (𝒳.fromSpecResidueField_apply p pt))

private lemma exists_slice_closedSubscheme_of_trdeg_lt {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (hdim2 : 2 ≤ X.varietyDim K)
    {ξ : 𝒳} (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hlt : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) < (X.varietyDim K : Cardinal)) :
    ∃ (Y 𝒴 : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (_ : IsIntegral Y)
      (_ : Y.IsProperVarietyOver K) (_ : CompactSpace (Y.BerkovichAnalytification K))
      (_ : 𝒴.Over (Spec (.of (NormedField.valuationSubring K)))) (_ : IsIntegral 𝒴)
      (jY : Y ⟶ 𝒴) (_ : IsProperFlatModelOver K Y 𝒴 jY)
      (ιY : Y ⟶ X) (_ : IsClosedImmersion ιY) (_ : ιY.IsOver (Spec (.of K)))
      (ι𝒴 : 𝒴 ⟶ 𝒳) (_ : IsClosedImmersion ι𝒴)
      (_ : ι𝒴 ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴 ↘ Spec (.of (NormedField.valuationSubring K))),
      jY ≫ ι𝒴 = ιY ≫ j ∧ Y.varietyDim K < X.varietyDim K ∧ ξ ∈ Set.range ι𝒴 ∧
      (∀ {C : Scheme.{u}} [IsReduced C] (f : C ⟶ 𝒳), Set.range f ⊆ Set.range ι𝒴 →
        ι𝒴.ker ≤ f.ker) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  obtain ⟨A_cat, g, _, y, φ, hφ, hgy, hA_ft⟩ :=
    (𝒳 ↘ Spec (.of R)).exists_isOpenImmersion_finiteType ξ
  let A : Type u := A_cat
  let _ : Algebra R A := φ.hom.toAlgebra
  have hA_fin : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp hA_ft
  let _ : Nonempty (Spec A_cat) := ⟨y⟩
  let _ : IsIntegral (Spec A_cat) := isIntegral_of_isOpenImmersion g
  have _ : IsDomain A := (affine_isIntegral_iff A_cat).mp inferInstance
  have hj_gen : j (genericPoint X) = genericPoint 𝒳 :=
    genericPoint_eq_of_isOpenImmersion j
  have hg_gen : g (genericPoint (Spec A_cat)) = genericPoint 𝒳 :=
    genericPoint_eq_of_isOpenImmersion g
  have hgen_SpecA : (genericPoint (Spec A_cat)).asIdeal = ⊥ := by
    let p_bot : Spec A_cat := ⟨⊥, Ideal.isPrime_bot⟩
    exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ p_bot).mpr
      (genericPoint_specializes p_bot))
  have h𝒳_gen_R : ((𝒳 ↘ Spec (.of R)) (genericPoint 𝒳)).asIdeal = ⊥ := by
    rw [← hj_gen, ← Scheme.Hom.comp_apply, h𝒳.isPullback.w, Scheme.Hom.comp_apply,
      NormedField.specValuationSubringMap_def]
    change Ideal.comap R.subtype ((X ↘ Spec (.of K)) (genericPoint X)).asIdeal = ⊥
    have hK_bot : ((X ↘ Spec (.of K)) (genericPoint X)).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right
        ((X ↘ Spec (.of K)) (genericPoint X)).isPrime.ne_top
    rw [hK_bot]
    ext r
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hRA_inj : Function.Injective (algebraMap R A) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hcomap : ((Spec.map φ) (genericPoint (Spec A_cat))).asIdeal = ⊥ := by
      have h1 : Spec.map φ (genericPoint (Spec A_cat)) =
          (𝒳 ↘ Spec (.of R)) (g (genericPoint (Spec A_cat))) :=
        congrArg (fun f : Spec A_cat ⟶ Spec (.of R) ↦ f (genericPoint (Spec A_cat))) hφ
      rw [h1, hg_gen, h𝒳_gen_R]
    change Ideal.comap φ.hom ⊥ = ⊥
    rw [← hgen_SpecA]
    exact hcomap
  let hK_to_Frac : K →+* FractionRing A :=
    IsFractionRing.lift (g := (algebraMap A (FractionRing A)).comp (algebraMap R A))
      ((IsFractionRing.injective A (FractionRing A)).comp hRA_inj)
  have hK_eq_R : ∀ r : R,
      hK_to_Frac (algebraMap R K r) = algebraMap A (FractionRing A) (algebraMap R A r) :=
    fun r ↦ IsFractionRing.lift_algebraMap _ r
  let _ : Algebra K (FractionRing A) := hK_to_Frac.toAlgebra
  have _ : IsScalarTower R K (FractionRing A) :=
    .of_algebraMap_eq fun r ↦ (hK_eq_R r).symm
  have _ : (Spec A_cat).Over (Spec (.of R)) := ⟨Spec.map φ⟩
  let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let Q : Ideal A := y.asIdeal
  have _ : Q.IsPrime := y.isPrime
  have hQ_R : Q.comap (algebraMap R A) = IsLocalRing.maximalIdeal R := by
    have h1 : (Spec.map φ y).asIdeal = (IsLocalRing.closedPoint R).asIdeal := by
      have h2 := congrArg (fun f : Spec A_cat ⟶ Spec (.of R) ↦ f y) hφ
      rw [h2, Scheme.Hom.comp_apply, hgy, hξ]
    exact h1
  let φQ_κ : κ →+* Q.ResidueField :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((algebraMap A Q.ResidueField).comp (algebraMap R A)) fun r hr ↦ by
      rw [RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero, ← Ideal.mem_comap, hQ_R]
      exact hr
  let _ : Algebra κ Q.ResidueField := φQ_κ.toAlgebra
  have _ : IsScalarTower R κ Q.ResidueField := .of_algebraMap_eq fun r ↦ rfl
  let e_resR : 𝒳.residueField (g y) ≃ₐ[R] Q.ResidueField := by
    let _ := Scheme.residueFieldBaseAlgebra R 𝒳 (g y)
    exact g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y
  have he_resR_κ : ∀ x,
      e_resR ((specialFiberResidueFieldHom K 𝒳 (hgy ▸ hξ)) x) =
        algebraMap κ Q.ResidueField x := by
    intro x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    subst hgy
    rw [specialFiberResidueFieldHom_residue K 𝒳 hξ r]
    let _ := Scheme.residueFieldBaseAlgebra R 𝒳 (g y)
    rw [e_resR.commutes, IsScalarTower.algebraMap_apply R A Q.ResidueField]
    rfl
  let e_res_κ : 𝒳.residueField ξ ≃ₐ[κ] Q.ResidueField :=
    { toRingEquiv := hgy ▸ e_resR.toRingEquiv
      commutes' := fun x ↦ by
        dsimp only
        subst hgy
        exact he_resR_κ x }
  have htr_Q : Algebra.trdeg κ Q.ResidueField = Algebra.trdeg κ (𝒳.residueField ξ) :=
    e_res_κ.symm.trdeg_eq
  obtain ⟨e_𝒳_A⟩ := Scheme.Hom.nonempty_functionField_algEquiv_of_isOpenImmersion g
    (show g ≫ (𝒳 ↘ Spec (.of R)) =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) from hφ.symm)
    (FractionRing A)
  have _ : IsIso j.functionFieldMap := by
    let e : Inseparable (j (genericPoint X)) (genericPoint 𝒳) := .of_eq hj_gen
    have heq : j.functionFieldMap =
        (𝒳.presheaf.stalkCongr e).inv ≫ j.stalkMap (genericPoint X) := by
      rw [eq_comm, j.eq_functionFieldMap_iff, Spec.map_comp_assoc]
      have hspec : Spec.map (𝒳.presheaf.stalkCongr e).inv ≫
          𝒳.fromSpecStalk (genericPoint 𝒳) = 𝒳.fromSpecStalk (j (genericPoint X)) :=
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk e.le
      rw [hspec, Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [heq]
    exact IsIso.comp_isIso
  let e_j : X.functionField ≃+* 𝒳.functionField :=
    (asIso (j.functionFieldMap)).symm.commRingCatIsoToRingEquiv
  let e_ff : X.functionField ≃+* FractionRing A := e_j.trans e_𝒳_A.toRingEquiv
  have he_ff_R : ∀ r : R,
      e_ff (algebraMap K X.functionField (algebraMap R K r)) =
        algebraMap K (FractionRing A) (algebraMap R K r) := fun r ↦ by
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap R 𝒳.functionField) ≫
          j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp R.subtype)) := by
      rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
        Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
        ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
        NormedField.specValuationSubringMap_def, ← Spec.map_comp]
      rfl
    have h1 : algebraMap K X.functionField (algebraMap R K r) =
        j.functionFieldMap (Scheme.baseRingToFunctionField R 𝒳 r) :=
      (ConcreteCategory.congr_hom (Spec.map_injective hspec) r).symm
    have h2 : e_j (j.functionFieldMap (Scheme.baseRingToFunctionField R 𝒳 r)) =
        Scheme.baseRingToFunctionField R 𝒳 r := by
      change ((asIso j.functionFieldMap).hom ≫ (asIso j.functionFieldMap).inv)
        (Scheme.baseRingToFunctionField R 𝒳 r) = _
      rw [Iso.hom_inv_id]
      rfl
    change e_𝒳_A (e_j (algebraMap K X.functionField (algebraMap R K r))) =
      algebraMap K (FractionRing A) (algebraMap R K r)
    rw [h1, h2]
    change e_𝒳_A (algebraMap R 𝒳.functionField r) =
      algebraMap K (FractionRing A) (algebraMap R K r)
    rw [e_𝒳_A.commutes, IsScalarTower.algebraMap_apply R K (FractionRing A)]
  let e_ff_K : X.functionField ≃ₐ[K] FractionRing A :=
    { toRingEquiv := e_ff
      commutes' := fun c ↦ by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) c
        change e_ff (algebraMap K X.functionField (algebraMap R K a / algebraMap R K b)) =
          algebraMap K (FractionRing A) (algebraMap R K a / algebraMap R K b)
        rw [map_div₀, map_div₀, map_div₀, he_ff_R a, he_ff_R b] }
  have htr_Frac : Algebra.trdeg K (FractionRing A) = (X.varietyDim K : Cardinal) := by
    rw [e_ff_K.symm.trdeg_eq, Scheme.cast_varietyDim_eq_trdeg_functionField K]
  have hQ_tr : Algebra.trdeg κ Q.ResidueField < Algebra.trdeg K (FractionRing A) := by
    rw [htr_Q, htr_Frac]
    exact hlt
  have hdim_ge2 : (2 : Cardinal) ≤ Algebra.trdeg K (FractionRing A) := by
    rw [htr_Frac]
    exact_mod_cast hdim2
  obtain ⟨P, hP_prime, hP_ne_bot, hP_lt_Q, hP_R⟩ :=
    exists_nonzero_prime_lt_of_valuationSubring K hRA_inj hA_fin hdim_ge2 hQ_R hQ_tr
  let p₀ : Spec A_cat := ⟨P, hP_prime⟩
  let p : 𝒳 := g p₀
  have hp_sp : p ⤳ ξ := by
    rw [← hgy]
    exact ((PrimeSpectrum.le_iff_specializes p₀ y).mp hP_lt_Q.le).map g.continuous
  have hp_ne_gen : p ≠ genericPoint 𝒳 := fun hpeq ↦ by
    have hp0_eq : p₀ = genericPoint (Spec A_cat) :=
      g.isOpenEmbedding.injective (hpeq.trans hg_gen.symm)
    exact hP_ne_bot (congrArg PrimeSpectrum.asIdeal hp0_eq |>.trans hgen_SpecA)
  have hp_R : ((𝒳 ↘ Spec (.of R)) p).asIdeal = ⊥ := by
    have h1 : (Spec.map φ p₀).asIdeal = ((𝒳 ↘ Spec (.of R)) p).asIdeal :=
      congrArg (fun f : Spec A_cat ⟶ Spec (.of R) ↦ (f p₀).asIdeal) hφ
    rw [← h1]
    exact hP_R
  let Z : TopologicalSpace.Closeds 𝒳 := ⟨closure {p}, isClosed_closure⟩
  let I : 𝒳.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  let 𝒴 := I.subscheme
  let ι𝒴 := I.subschemeι
  let _ : IsIntegral 𝒴 :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton p
  let _ : 𝒴.Over (Spec (.of R)) := ⟨ι𝒴 ≫ (𝒳 ↘ Spec (.of R))⟩
  let Y := (I.comap j).subscheme
  let ιY := (I.comap j).subschemeι
  let jY : Y ⟶ 𝒴 :=
    Scheme.IdealSheafData.subschemeMap (I.comap j) I j (I.le_map_comap j)
  let _ : Y.Over (Spec (.of K)) := ⟨ιY ≫ (X ↘ Spec (.of K))⟩
  have hjY_pb : IsPullback jY (Y ↘ Spec (.of K)) (𝒴 ↘ Spec (.of R))
      (NormedField.specValuationSubringMap K) :=
    Scheme.IdealSheafData.isPullback_subschemeMap_comap I (𝒳 ↘ Spec (.of R)) h𝒳.isPullback
  have hjY_ι : jY ≫ ι𝒴 = ιY ≫ j :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hpb_sub : IsPullback ιY jY j ι𝒴 :=
    isPullback_of_isClosedImmersion _ _ _ _ hjY_ι.symm
      (by simp only [ιY, ι𝒴, Scheme.IdealSheafData.ker_subschemeι])
  let _ : IsOpenImmersion jY :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_sub inferInstance
  obtain ⟨x_p, hx_p⟩ := exists_lift_preimage_of_over_bot K h𝒳 p hp_R
  have hx_p_range : x_p ∈ Set.range ιY := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    change j x_p ∈ (I.support : Set 𝒳)
    rw [hx_p, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure (Set.mem_singleton p)
  obtain ⟨y₀, hy₀⟩ := hx_p_range
  let _ : Nonempty Y := ⟨y₀⟩
  let _ : IsIntegral Y := isIntegral_of_isOpenImmersion jY
  let _ : ιY.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : Y.IsProperVarietyOver K := Scheme.IsProperVarietyOver.of_isClosedImmersion K ιY
  let _ : CompactSpace (Y.BerkovichAnalytification K) :=
    IsClosedImmersion.compactSpace_berkovich ιY
  have hjY_model : IsProperFlatModelOver K Y 𝒴 jY := by
    rw [isProperFlatModelOver_iff]
    refine ⟨?_, ?_, hjY_pb⟩
    · have _ : IsProper ι𝒴 := inferInstance
      have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
      change IsProper (ι𝒴 ≫ (𝒳 ↘ Spec (.of R)))
      exact inferInstance
    · exact flat_of_isIntegral_over_valuationSubring K jY hjY_pb.w
  have hY_range_ne : Set.range ιY ≠ Set.univ := by
    intro huniv
    have hmem : genericPoint X ∈ Set.range ιY := huniv ▸ Set.mem_univ _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap] at hmem
    change j (genericPoint X) ∈ (I.support : Set 𝒳) at hmem
    rw [hj_gen, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
    change genericPoint 𝒳 ∈ closure ({p} : Set 𝒳) at hmem
    rw [← specializes_iff_mem_closure] at hmem
    exact hp_ne_gen ((genericPoint_specializes p).antisymm hmem).eq.symm
  have hdim_lt : Y.varietyDim K < X.varietyDim K :=
    Scheme.varietyDim_lt_of_isClosedImmersion K ιY hY_range_ne
  have hξ_mem : ξ ∈ Set.range ι𝒴 := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.mp hp_sp
  refine ⟨Y, 𝒴, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, jY, hjY_model, ιY, inferInstance, inferInstance,
    ι𝒴, inferInstance, rfl, hjY_ι, hdim_lt, hξ_mem, ?_⟩
  intro C _ f hrange
  rw [Scheme.IdealSheafData.ker_subschemeι]
  refine Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f ?_
  rwa [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
    ← Scheme.IdealSheafData.range_subschemeι]

/-- If `IsVerticallyNefOver` holds for all `1`-dimensional proper integral varieties `Y` and all
proper flat models `(𝒴, ℒ_𝒴)` inducing locally globally semipositive model metrics, then it
holds in arbitrary dimension. -/
theorem isVerticallyNefOver_of_isLocallyGloballySemipositive_of_curveCase
    (hcurve : ∀ (Y 𝒴 : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y]
      [Y.IsProperVarietyOver K] [CompactSpace (Y.BerkovichAnalytification K)]
      [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒴]
      (jY : Y ⟶ 𝒴) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY), Y.varietyDim K = 1 →
      ∀ (L_Y : InvertibleSheaf Y) (m_Y : ContinuousMetric K L_Y)
        (ℒ_𝒴 : InvertibleSheaf 𝒴)
        (e_Y : (InvertibleSheaf.pullback jY).obj ℒ_𝒴 ≅ L_Y),
        IsInducedByModel h𝒴 ℒ_𝒴 e_Y m_Y →
        IsLocallyGloballySemipositive K m_Y →
        IsVerticallyNefOver K 𝒴 ℒ_𝒴) :
    ∀ n : ℕ, ∀ (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
      [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
      [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
      (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j), X.varietyDim K = n →
      ∀ (L : InvertibleSheaf X) (m : ContinuousMetric K L)
        (ℒ : InvertibleSheaf 𝒳)
        (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L),
        IsInducedByModel h𝒳 ℒ e m →
        IsLocallyGloballySemipositive K m →
        IsVerticallyNefOver K 𝒳 ℒ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X 𝒳 _ _ _ _ _ _ j h𝒳 hdim L m ℒ e hind hloc
    rcases eq_or_ne n 0 with rfl | hn0
    · exact isVerticallyNefOver_of_varietyDim_eq_zero K h𝒳 hdim ℒ
    · rcases eq_or_ne n 1 with rfl | hn1
      · exact hcurve X 𝒳 j h𝒳 hdim L m ℒ e hind hloc
      · have hn2 : 2 ≤ n := by omega
        rw [isVerticallyNefOver_iff]
        intro C _ _ _ _ hCdim f hf
        let R := NormedField.valuationSubring K
        let κ := IsLocalRing.ResidueField R
        let ξ : 𝒳 := f (genericPoint C)
        have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R :=
          over_closedPoint_of_vertical K f hf
        let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
        have htr_le : Algebra.trdeg κ (𝒳.residueField ξ) ≤ (1 : Cardinal) := by
          have h1 := trdeg_residueField_le_varietyDim_of_over K f hf
          rwa [hCdim, Nat.cast_one] at h1
        have hlt_dim : Algebra.trdeg κ (𝒳.residueField ξ) < (X.varietyDim K : Cardinal) := by
          refine htr_le.trans_lt ?_
          rw [hdim]
          exact_mod_cast (by omega : 1 < n)
        obtain ⟨Y, 𝒴, _, _, _, _, _, _, jY, hjY_model, ιY, _, _, ι𝒴, _, hι𝒴_over,
            hjY_ι, hY_lt, hξ_mem, hker_fn⟩ :=
          exists_slice_closedSubscheme_of_trdeg_lt K h𝒳 (hdim ▸ hn2) hξ hlt_dim
        have hrange_f : Set.range f ⊆ Set.range ι𝒴 := by
          rintro _ ⟨c, rfl⟩
          have hsp : ξ ⤳ f c := (genericPoint_specializes c).map f.continuous
          exact closure_minimal (Set.singleton_subset_iff.mpr hξ_mem)
            ι𝒴.isClosedEmbedding.isClosed_range hsp.mem_closure
        have hker : ι𝒴.ker ≤ f.ker := hker_fn f hrange_f
        let f' : C ⟶ 𝒴 := IsClosedImmersion.lift ι𝒴 f hker
        have hf'_comp : f' ≫ ι𝒴 = f := IsClosedImmersion.lift_fac ι𝒴 f hker
        have hf' : f' ≫ (𝒴 ↘ Spec (.of R)) =
            (C ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
          rw [← hι𝒴_over, ← Category.assoc, hf'_comp]
          exact hf
        obtain ⟨eY, hindY⟩ := hind.pullback ιY h𝒳 hjY_model ι𝒴 hι𝒴_over hjY_ι e
        have hlocY : IsLocallyGloballySemipositive K (m.pullback ιY) :=
          _root_.AlgebraicGeometry.IsLocallyGloballySemipositive.pullback K ιY hloc
        have hnefY : IsVerticallyNefOver K 𝒴 ((InvertibleSheaf.pullback ι𝒴).obj ℒ) :=
          ih (Y.varietyDim K) (hdim ▸ hY_lt) Y 𝒴 jY hjY_model rfl
            ((InvertibleSheaf.pullback ιY).obj L) (m.pullback ιY)
            ((InvertibleSheaf.pullback ι𝒴).obj ℒ) eY hindY hlocY
        have h0le := (isVerticallyNefOver_iff K _).mp hnefY C hCdim f' hf'
        rw [← hf'_comp, ← LineBundleClass.intersectionNumber_pullback κ f' ι𝒴
          (LineBundleClass.mk ℒ), LineBundleClass.pullback_mk]
        exact h0le

end LocalNefInduct

end AlgebraicGeometry
