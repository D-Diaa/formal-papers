/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteTrace

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Graph Correspondences and Left Pullback Calculus

For finite morphisms `f : F →ₐ[Ω] M` and `π : F →ₐ[Ω] M` between one-variable algebraic function
fields over an algebraically closed field `Ω`, this module establishes:

1. `graphCorr hM hF f` and injectivity of `ξ ↦ compCorr ξ (graphCorr π)`.
2. Explicit identification `compDivPrime (swap Γ_f) D = algConormDiv (doubleMapRight f) D` and
   left pullback `doubleMapLeft` / `conormDoubleMapLeft` commuting with `specDiv`, `Divisor.degree`,
   `transposeDiv`, principal divisors, and `mkDivCorr`.
3. Universal lifting (`exists_lift_with_ord_zero`) proving both
   `localGraphInter_conorm_doubleMapRight` and `localGraphInter_conorm_doubleMapLeft` without
   separability hypotheses.
4. The trace identities `rosatiTrace_comp_transpose_graph`,
   `rosatiTrace_transpose_graph_mul_graph`, and **`rosatiTrace_pullback`**:
   `rosatiTrace hM (compCorr (transpose (graphCorr π)) (compCorr ζ (graphCorr π))) =`
   `algFinrank π * rosatiTrace hF ζ`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section LeftPullback

variable {Ω M F F₁ F₂ M' : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field M] [Field F] [Field F₁] [Field F₂] [Field M']
  [Algebra Ω M] [Algebra Ω F] [Algebra Ω F₁] [Algebra Ω F₂] [Algebra Ω M']

/-! ### 1. Graph Correspondences and Right-Factor Composition -/

/-- Correspondence class `graphCorr hM hF f : DivCorrHom hM hF` attached to `f : F →ₐ[Ω] M`. -/
noncomputable def graphCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) : DivCorrHom hM hF :=
  mkDivCorr hM hF (WeilDivisor.ofPoint (graphPlace hM hF f).1)

theorem graphCorr_def (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) :
    graphCorr hM hF f = mkDivCorr hM hF (WeilDivisor.ofPoint (graphPlace hM hF f).1) := by rfl

theorem specDiv_ofPoint_graphPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M) :
    specDiv hM hF P (WeilDivisor.ofPoint (graphPlace hM hF f).1) =
      WeilDivisor.ofPoint (placeRestrictAlgHom hF hM f P) := by
  rw [specDiv_ofPoint_nonConst, specDivPrime_def]
  let Γ := graphPlace hM hF f
  let eΓ : PrimeCorrField Γ ≃ₐ[Ω] M :=
    { (graphResidueEquiv hM hF f).toRingEquiv with
      commutes' := fun c ↦ (graphResidueEquiv hM hF f).commutes (algebraMap Ω M c) }
  have hL : PrimeCorrField.leftHom Γ = eΓ.symm.toAlgHom := AlgHom.ext fun m ↦ eΓ.injective (by
    change eΓ (PrimeCorrField.leftHom Γ m) = eΓ (eΓ.symm m); rw [AlgEquiv.apply_symm_apply]
    exact (graphResidueEquiv hM hF f).commutes m)
  have hR : PrimeCorrField.rightHom Γ = eΓ.symm.toAlgHom.comp f := AlgHom.ext fun x ↦ by
    have hΓ := (graphPlace_eq_iff hM hF f Γ).mp rfl
    rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply, AlgHom.comp_apply, hL]
  have hL' : PrimeCorrField.leftHom Γ = eΓ.symm.toAlgHom.comp (AlgHom.id Ω M) := hL
  have hfr1 : algFinrank eΓ.symm.toAlgHom = 1 := by
    let _ := eΓ.symm.toAlgHom.toRingHom.toAlgebra
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl M) eΓ.toRingEquiv
      (RingHom.ext fun m ↦ by change m = eΓ (eΓ.symm m); rw [eΓ.apply_symm_apply])).trans
        (Module.finrank_self M)
  rw [hL', hR, spanDivisorHom_comp_tower hM hF hM (PrimeCorrField.isFunctionField Γ hM hF)
      (AlgHom.id Ω M) f eΓ.symm.toAlgHom, hfr1, Nat.cast_one, one_zsmul, spanDivisorHom_apply]
  have hcon_id : algConormDiv hM hM (AlgHom.id Ω M) (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint P := by
    let _ := (AlgHom.id Ω M).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ := finiteDimensional_of_isFunctionField hM hM (AlgHom.id Ω M)
    refine WeilDivisor.ext fun P' ↦ ?_
    change (Divisor.conorm Ω M (WeilDivisor.ofPoint P)).coeff P' = (WeilDivisor.ofPoint P).coeff P'
    rw [Divisor.coeff_conorm]
    have hid : P'.restrict Ω M = P' := Place.eq_of_integers_le fun y hy ↦
      (Place.mem_integers_restrict_iff (k := Ω) (F := M) P' y).mp hy
    have hram : Place.ramificationIdx M P' = 1 := by
      obtain ⟨t, ht⟩ := Place.exists_isUniformizer P'
      have ht1 : P'.ord t = 1 := P'.isUniformizer_iff_ord_eq_one.mp ht
      have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := M) (P' := P') t
      rw [hid, ht1, mul_one] at h1
      change P'.ord t = _ at h1; rw [ht1] at h1; exact_mod_cast h1.symm
    rw [hid, hram, Nat.cast_one, one_mul]
  rw [hcon_id]
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM f
  change Divisor.norm F (WeilDivisor.ofPoint P) =
    WeilDivisor.ofPoint (placeRestrictAlgHom hF hM f P)
  rw [Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hF hM P, Nat.cast_one, one_zsmul]
  rfl

theorem graphCorr_eq_spanCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (f : F →ₐ[Ω] M) :
    graphCorr hM hF f = spanCorr hM hF hM (AlgHom.id Ω M) f := by
  let Γ := graphPlace hM hF f
  let eΓ : PrimeCorrField Γ ≃ₐ[Ω] M :=
    { (graphResidueEquiv hM hF f).toRingEquiv with
      commutes' := fun c ↦ (graphResidueEquiv hM hF f).commutes (algebraMap Ω M c) }
  have hL : eΓ.toAlgHom.comp (PrimeCorrField.leftHom Γ) = AlgHom.id Ω M :=
    AlgHom.ext fun m ↦ (graphResidueEquiv hM hF f).commutes m
  have hR : eΓ.toAlgHom.comp (PrimeCorrField.rightHom Γ) = f := AlgHom.ext fun x ↦ by
    have hΓ := (graphPlace_eq_iff hM hF f Γ).mp rfl
    rw [AlgHom.comp_apply, AlgHom.congr_fun hΓ x, AlgHom.comp_apply]
    exact (graphResidueEquiv hM hF f).commutes (f x)
  rw [graphCorr, ← spanCorr_primeCorrField hM hF Γ,
    ← spanCorr_of_algEquiv hM hF (PrimeCorrField.isFunctionField Γ hM hF) hM
      (PrimeCorrField.leftHom Γ) (PrimeCorrField.rightHom Γ) eΓ, hL, hR]

/-- Right composition with `graphCorr π` is injective on `DivCorr hF`. -/
theorem compCorr_graphCorr_injective (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (F ⊗[Ω] F)]
    (π : F →ₐ[Ω] M) {ξ : DivCorr hF}
    (h0 : compCorr hM hF hF ξ (graphCorr hM hF π) = 0) : ξ = 0 := by
  apply toPicZeroHom_injective hF hF
  refine picZero_hom_ext fun A hA ↦ ?_
  let _ := π.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM π
  have hlift : ∀ Q : Place Ω F, ∃ P : Place Ω M, placeRestrictAlgHom hF hM π P = Q := fun Q ↦
    Place.restrict_surjective (k := Ω) (F := F) (k' := Ω) (F' := M) hM Q
  choose s hs using hlift
  let AM : Divisor Ω M := A.sum fun Q n ↦ n • WeilDivisor.ofPoint (s Q)
  have hdegAM : Divisor.degree AM = 0 := by
    have h1 : Divisor.degree AM = Divisor.degree A := by
      change Divisor.degree (A.sum fun Q n ↦ n • WeilDivisor.ofPoint (s Q)) = _
      rw [Finsupp.sum, map_sum]
      conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint A, map_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [map_zsmul, map_zsmul, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        place_degree_eq_one hM (s Q), place_degree_eq_one hF Q]; rfl
    rw [h1, hA]
  have hactAM : divAction hM hF (WeilDivisor.ofPoint (graphPlace hM hF π).1) AM = A := by
    change divAction hM hF _ (A.sum fun Q n ↦ n • WeilDivisor.ofPoint (s Q)) = A
    rw [Finsupp.sum, map_sum]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint A]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [map_zsmul, divAction_ofPoint, specDiv_ofPoint_graphPlace, hs Q]; rfl
  have hpic : toPicZeroHom hM hF (graphCorr hM hF π)
      ⟨(Place.orderSystem hM).divisorClass AM, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegAM]⟩ =
      ⟨(Place.orderSystem hF).divisorClass A, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩ := by
    apply Subtype.ext
    rw [graphCorr, toPicZeroHom_mkDivCorr, coe_divToPicZeroHom_mk hM hF _ AM hdegAM, hactAM]
  have hcomp := congrArg (fun f ↦ f ⟨(Place.orderSystem hM).divisorClass AM, by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegAM]⟩)
    (congrArg (toPicZeroHom hM hF) h0)
  rw [toPicZeroHom_compCorr, map_zero, AddMonoidHom.comp_apply, hpic, AddMonoidHom.zero_apply]
    at hcomp
  rw [map_zero, AddMonoidHom.zero_apply]
  exact congrArg Subtype.val hcomp

/-- Left composition with `swap Γ_f` equals `algConormDiv (doubleMapRight f)`. -/
theorem compDivPrime_swap_graphPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hM' : IsFunctionField Ω M') [IsDomain (M ⊗[Ω] F)] [IsDomain (M ⊗[Ω] M')]
    [IsDomain (M' ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M')] (f : F →ₐ[Ω] M')
    (D : Divisor M (DoubleField Ω M F)) :
    compDivPrime hM hF hM' (swapNonConstPlace hM' hF (graphPlace hM' hF f)) D =
      algConormDiv (isFunctionField_doubleField (K := M) hF)
        (isFunctionField_doubleField (K := M) hM') (doubleMapRight (M := M) f) D := by
  let Γ := graphPlace hM' hF f
  let u := swapNonConstPlace hM' hF Γ
  let hEu := PrimeCorrField.isFunctionField u hF hM'
  have _ : IsDomain (M ⊗[Ω] PrimeCorrField u) := isDomain_tensorProduct_of_isAlgClosed (K := M) hEu
  let eΓ : PrimeCorrField Γ ≃ₐ[Ω] M' :=
    { (graphResidueEquiv hM' hF f).toRingEquiv with
      commutes' := fun c ↦ (graphResidueEquiv hM' hF f).commutes (algebraMap Ω M' c) }
  let e : PrimeCorrField u ≃ₐ[Ω] M' := (swapPrimeCorrField hM' hF Γ).symm.trans eΓ
  have hR : PrimeCorrField.rightHom u = e.symm.toAlgHom := AlgHom.ext fun m ↦ e.injective (by
    change e (PrimeCorrField.rightHom u m) = e (e.symm m); rw [AlgEquiv.apply_symm_apply]
    change eΓ ((swapPrimeCorrField hM' hF Γ).symm (PrimeCorrField.rightHom u m)) = m
    have hsw : (swapPrimeCorrField hM' hF Γ).symm (PrimeCorrField.rightHom u m) =
        PrimeCorrField.leftHom Γ m := by
      apply (swapPrimeCorrField hM' hF Γ).injective
      rw [AlgEquiv.apply_symm_apply]
      exact (swapPrimeCorrField_leftHom hM' hF Γ m).symm
    rw [hsw]; exact (graphResidueEquiv hM' hF f).commutes m)
  have hL : PrimeCorrField.leftHom u = e.symm.toAlgHom.comp f := AlgHom.ext fun x ↦ e.injective (by
    change e (PrimeCorrField.leftHom u x) = e (e.symm (f x)); rw [AlgEquiv.apply_symm_apply]
    change eΓ ((swapPrimeCorrField hM' hF Γ).symm (PrimeCorrField.leftHom u x)) = f x
    have hsw : (swapPrimeCorrField hM' hF Γ).symm (PrimeCorrField.leftHom u x) =
        PrimeCorrField.rightHom Γ x := by
      apply (swapPrimeCorrField hM' hF Γ).injective
      rw [AlgEquiv.apply_symm_apply]
      exact (swapPrimeCorrField_rightHom hM' hF Γ x).symm
    rw [hsw]
    have hΓ := (graphPlace_eq_iff hM' hF f Γ).mp rfl
    rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply]
    exact (graphResidueEquiv hM' hF f).commutes (f x))
  have hcomp_R : doubleMapRight (M := M) (PrimeCorrField.leftHom u) =
      (doubleMapRight (M := M) e.symm.toAlgHom).comp (doubleMapRight (M := M) f) := by
    rw [hL, doubleMapRight_comp]
  have hfr1 : algFinrank (doubleMapRight (M := M) e.symm.toAlgHom) = 1 := by
    have _ : IsDomain (M' ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := M') hM
    have _ : IsDomain (PrimeCorrField u ⊗[Ω] M) :=
      isDomain_tensorProduct_of_isAlgClosed (K := PrimeCorrField u) hM
    rw [finrank_doubleMapRight hM hM' hEu e.symm.toAlgHom]
    let _ := e.symm.toAlgHom.toRingHom.toAlgebra
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl M') e.toRingEquiv
      (RingHom.ext fun m ↦ by change m = e (e.symm m); rw [e.apply_symm_apply])).trans
        (Module.finrank_self M')
  rw [compDivPrime_apply, hR, hcomp_R,
    algConormDiv_comp (isFunctionField_doubleField (K := M) hF)
      (isFunctionField_doubleField (K := M) hM') (isFunctionField_doubleField (K := M) hEu),
    algNormDiv_algConormDiv (isFunctionField_doubleField (K := M) hM')
      (isFunctionField_doubleField (K := M) hEu), hfr1, Nat.cast_one, one_zsmul]

/-! ### 2. Left Pullback `doubleMapLeft` and `conormDoubleMapLeft` -/

/-- Left-factor embedding `DoubleField Ω F₁ F₂ →ₐ[Ω] DoubleField Ω M F₂` induced by
`π : F₁ →ₐ[Ω] M`. -/
noncomputable def doubleMapLeft (π : F₁ →ₐ[Ω] M) [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] :
    DoubleField Ω F₁ F₂ →ₐ[Ω] DoubleField Ω M F₂ :=
  ((swapDF Ω M F₂).symm.toAlgHom.restrictScalars Ω).comp
    (((doubleMapRight (M := F₂) π).restrictScalars Ω).comp
      ((swapDF Ω F₁ F₂).toAlgHom.restrictScalars Ω))

omit [IsAlgClosed Ω] in
@[simp]
theorem swapDF_doubleMapLeft (π : F₁ →ₐ[Ω] M) [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (z : DoubleField Ω F₁ F₂) :
    swapDF Ω M F₂ (doubleMapLeft (F₂ := F₂) π z) = doubleMapRight (M := F₂) π (swapDF Ω F₁ F₂ z) :=
  (swapDF Ω M F₂).apply_symm_apply _

omit [IsAlgClosed Ω] in
theorem doubleMapLeft_includeLeft (π : F₁ →ₐ[Ω] M) [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (x : F₁) :
    doubleMapLeft (F₂ := F₂) π (includeLeftDF Ω F₁ F₂ x) = includeLeftDF Ω M F₂ (π x) := by
  apply (swapDF Ω M F₂).injective
  rw [swapDF_doubleMapLeft, swapDF_includeLeft, doubleMapRight_includeRight, swapDF_includeLeft]

omit [IsAlgClosed Ω] in
@[simp]
theorem doubleMapLeft_includeRight (π : F₁ →ₐ[Ω] M) [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (y : F₂) :
    doubleMapLeft (F₂ := F₂) π (includeRightDF Ω F₁ F₂ y) = includeRightDF Ω M F₂ y := by
  apply (swapDF Ω M F₂).injective
  rw [swapDF_doubleMapLeft, swapDF_includeRight, swapDF_includeRight]
  exact (doubleMapRight (M := F₂) π).commutes y

omit [IsAlgClosed Ω] in
@[simp]
theorem doubleMapLeft_algebraMap_tmul (π : F₁ →ₐ[Ω] M) [IsDomain (F₂ ⊗[Ω] F₁)]
    [IsDomain (F₂ ⊗[Ω] M)] (x : F₁) (y : F₂) :
    doubleMapLeft (F₂ := F₂) π (algebraMap (F₁ ⊗[Ω] F₂) (DoubleField Ω F₁ F₂) (x ⊗ₜ[Ω] y)) =
      algebraMap (M ⊗[Ω] F₂) (DoubleField Ω M F₂) (π x ⊗ₜ[Ω] y) := by
  rw [algebraMap_tmul_eq, algebraMap_tmul_eq, map_mul,
    show algebraMap F₁ (DoubleField Ω F₁ F₂) x = includeLeftDF Ω F₁ F₂ x from rfl,
    doubleMapLeft_includeLeft, doubleMapLeft_includeRight]; rfl

theorem constPlace_valuation_doubleMapLeft (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (Q : Place Ω F₂) (z : DoubleField Ω F₁ F₂) :
    (constPlace M hF₂ Q).valuation (doubleMapLeft (F₂ := F₂) π z) =
      (constPlace F₁ hF₂ Q).valuation z := by
  let t := (Q.exists_ne_zero_ord_eq 1).choose
  have ht : Q.ord t = 1 := (Q.exists_ne_zero_ord_eq 1).choose_spec.2
  have hcomm : doubleToLaurent (K := M) hF₂ Q ht ∘ doubleMapLeft (F₂ := F₂) π =
      HahnSeries.mapRingHom π.toRingHom ∘ doubleToLaurent (K := F₁) hF₂ Q ht := by
    have hring : (doubleToLaurent (K := M) hF₂ Q ht).comp (doubleMapLeft (F₂ := F₂) π).toRingHom =
        (HahnSeries.mapRingHom π.toRingHom).comp (doubleToLaurent (K := F₁) hF₂ Q ht) := by
      apply IsFractionRing.ringHom_ext (A := F₁ ⊗[Ω] F₂)
      intro r
      induction r using TensorProduct.inductionOn with
      | tmul a b =>
        change doubleToLaurent (K := M) hF₂ Q ht
            (doubleMapLeft (F₂ := F₂) π (algebraMap (F₁ ⊗[Ω] F₂) _ (a ⊗ₜ[Ω] b))) =
          HahnSeries.mapRingHom π.toRingHom
            (doubleToLaurent (K := F₁) hF₂ Q ht (algebraMap (F₁ ⊗[Ω] F₂) _ (a ⊗ₜ[Ω] b)))
        rw [doubleMapLeft_algebraMap_tmul, algebraMap_tmul_eq, algebraMap_tmul_eq, map_mul, map_mul,
          map_mul, doubleToLaurent_includeLeft, doubleToLaurent_includeLeft,
          doubleToLaurent_includeRight, doubleToLaurent_includeRight]
        congr 1
        · ext n
          simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          rw [← mul_one (algebraMap M (LaurentSeries M) (π a)),
            ← mul_one (algebraMap F₁ (LaurentSeries F₁) a),
            TauCeti.LaurentSeries.coeff_algebraMap_mul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
            HahnSeries.coeff_one, HahnSeries.coeff_one]
          split_ifs <;> simp
        · ext n
          simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, π.commutes]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact congrArg DFunLike.coe hring
  change (Valued.v : Valuation (LaurentSeries M) _)
      (doubleToLaurent (K := M) hF₂ Q ht (doubleMapLeft (F₂ := F₂) π z)) =
    (Valued.v : Valuation (LaurentSeries F₁) _) (doubleToLaurent (K := F₁) hF₂ Q ht z)
  rw [show doubleToLaurent (K := M) hF₂ Q ht (doubleMapLeft (F₂ := F₂) π z) =
      HahnSeries.mapRingHom π.toRingHom (doubleToLaurent (K := F₁) hF₂ Q ht z) from
    congrFun hcomm z]
  exact TauCeti.LaurentSeries.valuation_mapRingHom π.toRingHom _

theorem constPlace_ord_doubleMapLeft (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (Q : Place Ω F₂) (z : DoubleField Ω F₁ F₂) :
    (constPlace M hF₂ Q).ord (doubleMapLeft (F₂ := F₂) π z) =
      (constPlace F₁ hF₂ Q).ord z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hz' : doubleMapLeft (F₂ := F₂) π z ≠ 0 := (map_ne_zero _).mpr hz
    have hv := constPlace_valuation_doubleMapLeft hF₂ π Q z
    rw [(constPlace M hF₂ Q).valuation_eq_exp_neg_ord hz',
      (constPlace F₁ hF₂ Q).valuation_eq_exp_neg_ord hz, WithZero.exp_inj] at hv
    omega

/-- Left-factor divisor pullback along `π : F₁ →ₐ[Ω] M`. -/
noncomputable def conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M) :
    Divisor F₁ (DoubleField Ω F₁ F₂) →+ Divisor M (DoubleField Ω M F₂) :=
  (constConorm M hF₂).comp (constPart hF₂) +
    (transposeDiv hF₂ hM).comp
      ((algConormDiv (isFunctionField_doubleField (K := F₂) hF₁)
        (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)).comp
        (transposeDiv hF₁ hF₂))

theorem conormDoubleMapLeft_apply (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M)
    (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    conormDoubleMapLeft hF₁ hM hF₂ π D =
      constConorm M hF₂ (constPart hF₂ D) +
        transposeDiv hF₂ hM
          (algConormDiv (isFunctionField_doubleField (K := F₂) hF₁)
            (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)
            (transposeDiv hF₁ hF₂ D)) := by rfl

@[simp]
theorem conormDoubleMapLeft_ofPoint_constPlace (hF₁ : IsFunctionField Ω F₁)
    (hM : IsFunctionField Ω M) (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (Q : Place Ω F₂) :
    conormDoubleMapLeft hF₁ hM hF₂ π (WeilDivisor.ofPoint (constPlace F₁ hF₂ Q)) =
      WeilDivisor.ofPoint (constPlace M hF₂ Q) := by
  simp [conormDoubleMapLeft, constPart_ofPoint_constPlace, constConorm_ofPoint]

@[simp]
theorem conormDoubleMapLeft_constConorm (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M) (C : Divisor Ω F₂) :
    conormDoubleMapLeft hF₁ hM hF₂ π (constConorm F₁ hF₂ C) = constConorm M hF₂ C := by
  simp [conormDoubleMapLeft, constPart_constConorm]

theorem conormDoubleMapLeft_ofPoint_nonConst (hF₁ : IsFunctionField Ω F₁)
    (hM : IsFunctionField Ω M) (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M) (v : NonConstPlace Ω F₁ F₂) :
    conormDoubleMapLeft hF₁ hM hF₂ π (WeilDivisor.ofPoint v.1) =
      compDivPrime hM hF₁ hF₂ v (WeilDivisor.ofPoint (graphPlace hM hF₁ π).1) := by
  have h1 := transposeDiv_compDivPrime hM hF₁ hF₂ (graphPlace hM hF₁ π) v
  rw [compDivPrime_swap_graphPlace hF₂ hF₁ hM π] at h1
  have h2 := congrArg (transposeDiv hF₂ hM) h1
  rw [transposeDiv_transposeDiv hM hF₂] at h2
  have hnc : nonConstPart (M := M) hF₂ (compDivPrime hM hF₁ hF₂ v
      (WeilDivisor.ofPoint (graphPlace hM hF₁ π).1)) =
      compDivPrime hM hF₁ hF₂ v (WeilDivisor.ofPoint (graphPlace hM hF₁ π).1) := by
    refine WeilDivisor.ext fun w ↦ ?_
    by_cases hw : w ∈ Set.range (constPlace M hF₂)
    · rcases hw with ⟨Q, rfl⟩; rw [coeff_nonConstPart_constPlace, coeff_compDivPrime_constPlace]
    · exact coeff_nonConstPart_nonConst hF₂ _ ⟨w, (mem_nonConstPlace_iff hF₂ w).mpr hw⟩
  rw [hnc] at h2
  simp only [conormDoubleMapLeft, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    constPart_ofPoint_nonConst, map_zero, zero_add, transposeDiv_ofPoint_nonConst]
  exact h2.symm

theorem conormDoubleMapLeft_nonneg (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M)
    {D : Divisor F₁ (DoubleField Ω F₁ F₂)} (hD : 0 ≤ D) :
    0 ≤ conormDoubleMapLeft hF₁ hM hF₂ π D := by
  have h1 : 0 ≤ constConorm M hF₂ (constPart hF₂ D) := WeilDivisor.le_iff.mpr fun v ↦ by
    by_cases hv : v ∈ Set.range (constPlace M hF₂)
    · rcases hv with ⟨Q, rfl⟩
      rw [WeilDivisor.coeff_zero, coeff_constConorm_constPlace, coeff_constPart]
      exact WeilDivisor.coeff_nonneg hD (constPlace F₁ hF₂ Q)
    · rw [WeilDivisor.coeff_zero, coeff_constConorm_of_not_mem_range hF₂ _ hv]
  have h2 : 0 ≤ transposeDiv hF₂ hM (algConormDiv (isFunctionField_doubleField (K := F₂) hF₁)
      (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)
      (transposeDiv hF₁ hF₂ D)) :=
    transposeDiv_nonneg hF₂ hM (algConormDiv_nonneg (isFunctionField_doubleField (K := F₂) hF₁)
      (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)
      (transposeDiv_nonneg hF₁ hF₂ hD))
  exact add_nonneg h1 h2

theorem specDiv_conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (P : Place Ω M) (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    specDiv hM hF₂ P (conormDoubleMapLeft hF₁ hM hF₂ π D) =
      specDiv hF₁ hF₂ (placeRestrictAlgHom hF₁ hM π P) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul]; congr 1
    by_cases hv : v ∈ Set.range (constPlace F₁ hF₂)
    · rcases hv with ⟨Q, rfl⟩
      rw [conormDoubleMapLeft_ofPoint_constPlace, specDiv_ofPoint_constPlace,
        specDiv_ofPoint_constPlace]
    · let vnc : NonConstPlace Ω F₁ F₂ := ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩
      change specDiv hM hF₂ P (conormDoubleMapLeft hF₁ hM hF₂ π (WeilDivisor.ofPoint vnc.1)) =
        specDiv hF₁ hF₂ (placeRestrictAlgHom hF₁ hM π P) (WeilDivisor.ofPoint vnc.1)
      rw [conormDoubleMapLeft_ofPoint_nonConst, specDiv_compDivPrime,
        specDiv_ofPoint_graphPlace, specDiv_ofPoint_nonConst]

theorem degree_conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    Divisor.degree (conormDoubleMapLeft hF₁ hM hF₂ π D) = Divisor.degree D := by
  obtain ⟨P⟩ := Place.nonempty hM
  rw [← degree_specDiv hM hF₂ P, specDiv_conormDoubleMapLeft, degree_specDiv]

theorem constPlace_restrict_doubleMapRight (_hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    (φ : F₁ →ₐ[Ω] F₂) (Q₂ : Place Ω F₂) :
    let _ := φ.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
    let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
      IsScalarTower.of_algebraMap_eq fun m ↦ ((doubleMapRight (M := M) φ).commutes m).symm
    have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ)
    (constPlace M hF₂ Q₂).restrict M (DoubleField Ω M F₁) =
      constPlace M hF₁ (Q₂.restrict Ω F₁) := by
  intro _ _ _ _ _ _
  let v := (constPlace M hF₂ Q₂).restrict M (DoubleField Ω M F₁)
  let Q₀ := Q₂.restrict Ω F₁
  obtain ⟨π₀, hπ₀⟩ := Place.exists_isUniformizer Q₀
  have hπ₀_ord : Q₀.ord π₀ = 1 := Q₀.isUniformizer_iff_ord_eq_one.mp hπ₀
  have hinv_not : π₀⁻¹ ∉ Q₀.integers := by
    rw [Q₀.mem_integers_iff_ord_nonneg, Q₀.ord_inv]; omega
  have hnot_v : includeRightDF Ω M F₁ π₀⁻¹ ∉ v.integers := fun hmem ↦ by
    have h1 := (Place.mem_integers_restrict_iff (k := M) (F := DoubleField Ω M F₁)
      (constPlace M hF₂ Q₂) (includeRightDF Ω M F₁ π₀⁻¹)).mp hmem
    change doubleMapRight (M := M) φ (includeRightDF Ω M F₁ π₀⁻¹) ∈ (constPlace M hF₂ Q₂).integers
      at h1
    rw [doubleMapRight_includeRight, Place.mem_integers_iff, constPlace_valuation_includeRight,
      ← Place.mem_integers_iff] at h1
    exact hinv_not ((Place.mem_integers_restrict_iff (k := Ω) (F := F₁) Q₂ π₀⁻¹).mpr h1)
  obtain ⟨Q', hQ'⟩ := exists_constPlace_eq_of_not_mem_integers hF₁ hnot_v
  have hQ'_eq : Q' = Q₀ := by
    refine Place.eq_of_integers_le fun x hx ↦ ?_
    have h1 : includeRightDF Ω M F₁ x ∈ (constPlace M hF₁ Q').integers := by
      rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact Q'.mem_integers_iff.mp hx
    rw [← hQ'] at h1
    have h2 := (Place.mem_integers_restrict_iff (k := M) (F := DoubleField Ω M F₁)
      (constPlace M hF₂ Q₂) (includeRightDF Ω M F₁ x)).mp h1
    change doubleMapRight (M := M) φ (includeRightDF Ω M F₁ x) ∈ (constPlace M hF₂ Q₂).integers
      at h2
    rw [doubleMapRight_includeRight, Place.mem_integers_iff, constPlace_valuation_includeRight,
      ← Place.mem_integers_iff] at h2
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F₁) Q₂ x).mpr h2
  exact hQ'.trans (congrArg (constPlace M hF₁) hQ'_eq)

private theorem algConormDiv_doubleMapRight_nonConst_supp (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] (φ : F₁ →ₐ[Ω] F₂)
    {D : Divisor M (DoubleField Ω M F₁)}
    (hD : ∀ Q : Place Ω F₁, D.coeff (constPlace M hF₁ Q) = 0) (Q₂ : Place Ω F₂) :
    (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D).coeff
        (constPlace M hF₂ Q₂) = 0 := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := M) hF₁)
    (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ)
  change (Divisor.conorm M (DoubleField Ω M F₂) D).coeff (constPlace M hF₂ Q₂) = 0
  rw [Divisor.coeff_conorm, constPlace_restrict_doubleMapRight hM hF₁ hF₂ φ Q₂, hD, mul_zero]

theorem transposeDiv_conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M)
    (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    transposeDiv hM hF₂ (conormDoubleMapLeft hF₁ hM hF₂ π D) =
      algConormDiv (isFunctionField_doubleField (K := F₂) hF₁)
        (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)
        (transposeDiv hF₁ hF₂ D) := by
  simp only [conormDoubleMapLeft, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
    transposeDiv_constConorm, zero_add, transposeDiv_transposeDiv]
  refine WeilDivisor.ext fun v ↦ ?_
  by_cases hv : v ∈ Set.range (constPlace F₂ hM)
  · rcases hv with ⟨P, rfl⟩
    rw [coeff_nonConstPart_constPlace,
      algConormDiv_doubleMapRight_nonConst_supp hF₂ hF₁ hM π (fun Q ↦ coeff_transposeDiv_constPlace
        hF₁ hF₂ D Q) P]
  · exact coeff_nonConstPart_nonConst hM _ ⟨v, (mem_nonConstPlace_iff hM v).mpr hv⟩

theorem transposeDiv_algConormDiv_doubleMapRight (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] M)]
    (φ : F₁ →ₐ[Ω] F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    transposeDiv hM hF₂ (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) =
      conormDoubleMapLeft hF₁ hF₂ hM φ (transposeDiv hM hF₁ D) := by
  have h1 := transposeDiv_conormDoubleMapLeft hF₁ hF₂ hM φ (transposeDiv hM hF₁ D)
  have h2 := congrArg (transposeDiv hM hF₂) h1
  rw [transposeDiv_transposeDiv hF₂ hM, transposeDiv_transposeDiv hM hF₁] at h2
  have hL : nonConstPart (M := F₂) hM (conormDoubleMapLeft hF₁ hF₂ hM φ (transposeDiv hM hF₁ D)) =
      conormDoubleMapLeft hF₁ hF₂ hM φ (transposeDiv hM hF₁ D) := by
    refine WeilDivisor.ext fun v ↦ ?_
    by_cases hv : v ∈ Set.range (constPlace F₂ hM)
    · rcases hv with ⟨P, rfl⟩
      rw [coeff_nonConstPart_constPlace]
      simp only [conormDoubleMapLeft, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        WeilDivisor.coeff_add, coeff_constConorm_constPlace, coeff_constPart,
        coeff_transposeDiv_constPlace, zero_add]
    · exact coeff_nonConstPart_nonConst hM _ ⟨v, (mem_nonConstPlace_iff hM v).mpr hv⟩
  have hR : algConormDiv (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ)
      (nonConstPart (M := M) hF₁ D) =
      nonConstPart (M := M) hF₂ (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
    conv_rhs => rw [← constConorm_constPart_add_nonConstPart hF₁ D, map_add, map_add]
    have hconst : nonConstPart (M := M) hF₂ (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ)
        (constConorm M hF₁ (constPart hF₁ D))) = 0 := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [WeilDivisor.coeff_zero]
      by_cases hv : v ∈ Set.range (constPlace M hF₂)
      · rcases hv with ⟨Q, rfl⟩; exact coeff_nonConstPart_constPlace hF₂ _ Q
      · rw [coeff_nonConstPart_nonConst hF₂ _ ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩]
        let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
        have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
          IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
        have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := M) hF₁)
          (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ)
        change (Divisor.conorm M (DoubleField Ω M F₂) (constConorm M hF₁ (constPart hF₁ D))).coeff v
          = 0
        rw [Divisor.coeff_conorm]
        have hv0 : v.restrict M (DoubleField Ω M F₁) ∉ Set.range (constPlace M hF₁) := by
          rintro ⟨Q₁, hQ₁⟩
          have h1 : ∀ r : M ⊗[Ω] F₁, algebraMap (M ⊗[Ω] F₁) _ r ∈
              (v.restrict M (DoubleField Ω M F₁)).integers := fun r ↦ by
            rw [Place.mem_integers_restrict_iff]
            change doubleMapRight (M := M) φ (algebraMap (M ⊗[Ω] F₁) _ r) ∈ v.integers
            induction r using TensorProduct.inductionOn with
            | tmul m x =>
              rw [doubleMapRight_algebraMap_tmul]
              exact (mem_nonConstPlace_iff hF₂ v).mpr hv _
            | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
          exact ((mem_nonConstPlace_iff hF₁ _).mp h1) ⟨Q₁, hQ₁⟩
        rw [coeff_constConorm_of_not_mem_range hF₁ _ hv0, mul_zero]
    rw [hconst, zero_add]
    refine WeilDivisor.ext fun v ↦ ?_
    by_cases hv : v ∈ Set.range (constPlace M hF₂)
    · rcases hv with ⟨Q, rfl⟩
      rw [coeff_nonConstPart_constPlace,
        algConormDiv_doubleMapRight_nonConst_supp hM hF₁ hF₂ φ
          (fun Q₁ ↦ coeff_nonConstPart_constPlace hF₁ D Q₁) Q]
    · exact (coeff_nonConstPart_nonConst hF₂ _ ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩).symm
  rw [hL, hR] at h2
  have htr : transposeDiv hM hF₂ (nonConstPart (M := M) hF₂
      (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D)) =
      transposeDiv hM hF₂ (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
    change transposeDiv hM hF₂ (_ - constConorm M hF₂ _) = _
    rw [map_sub, transposeDiv_constConorm, sub_zero]; rfl
  exact htr.symm.trans h2.symm

theorem degree_transposeDiv_algConormDiv_doubleMapRight (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂)
    [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] M)]
    [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)]
    (φ : F₁ →ₐ[Ω] F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    Divisor.degree (transposeDiv hM hF₂ (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D)) =
      Divisor.degree (transposeDiv hM hF₁ D) := by
  rw [transposeDiv_algConormDiv_doubleMapRight hM hF₁ hF₂ φ D,
    degree_conormDoubleMapLeft hF₁ hF₂ hM φ]

theorem degree_transposeDiv_conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁)
    (hM : IsFunctionField Ω M) (hF₂ : IsFunctionField Ω F₂)
    [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    Divisor.degree (transposeDiv hM hF₂ (conormDoubleMapLeft hF₁ hM hF₂ π D)) =
      (algFinrank π : ℤ) * Divisor.degree (transposeDiv hF₁ hF₂ D) := by
  rw [transposeDiv_conormDoubleMapLeft hF₁ hM hF₂ π D,
    degree_algConormDiv (isFunctionField_doubleField (K := F₂) hF₁)
      (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π),
    finrank_doubleMapRight hF₂ hF₁ hM π]

theorem conormDoubleMapLeft_principal (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] (π : F₁ →ₐ[Ω] M)
    (z : (DoubleField Ω F₁ F₂)ˣ) :
    conormDoubleMapLeft hF₁ hM hF₂ π
      (Divisor.principal (isFunctionField_doubleField (K := F₁) hF₂) z) =
      Divisor.principal (isFunctionField_doubleField (K := M) hF₂)
        (Units.map (doubleMapLeft (F₂ := F₂) π).toRingHom.toMonoidHom z) := by
  let w := Units.map (doubleMapLeft (F₂ := F₂) π).toRingHom.toMonoidHom z
  refine WeilDivisor.ext fun v ↦ ?_
  by_cases hv : v ∈ Set.range (constPlace M hF₂)
  · rcases hv with ⟨Q, rfl⟩
    simp only [conormDoubleMapLeft, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      WeilDivisor.coeff_add, coeff_constConorm_constPlace, coeff_constPart,
      coeff_transposeDiv_constPlace, add_zero, Divisor.coeff_principal]
    exact (constPlace_ord_doubleMapLeft hF₂ π Q z).symm
  · let vnc : NonConstPlace Ω M F₂ := ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩
    let vsw : NonConstPlace Ω F₂ M := swapNonConstPlace hM hF₂ vnc
    change (conormDoubleMapLeft hF₁ hM hF₂ π _).coeff vnc.1 =
      (Divisor.principal (isFunctionField_doubleField (K := M) hF₂) w).coeff vnc.1
    simp only [conormDoubleMapLeft, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      WeilDivisor.coeff_add,
      coeff_constConorm_of_not_mem_range hF₂ _ ((mem_nonConstPlace_iff hF₂ vnc.1).mp vnc.2),
      zero_add, coeff_transposeDiv_nonConst]
    let _ := (doubleMapRight (M := F₂) π).toRingHom.toAlgebra
    have _ : IsScalarTower F₂ (DoubleField Ω F₂ F₁) (DoubleField Ω F₂ M) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := F₂) π).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := F₂) hF₁)
      (isFunctionField_doubleField (K := F₂) hM) (doubleMapRight (M := F₂) π)
    have htr_z := transposeDiv_principal hF₁ hF₂ z
    have htr_w := transposeDiv_principal hM hF₂ w
    have hcoef_nc : ∀ D : Divisor F₂ (DoubleField Ω F₂ F₁),
        (Divisor.conorm F₂ (DoubleField Ω F₂ M) (nonConstPart (M := F₂) hF₁ D)).coeff vsw.1 =
          (Divisor.conorm F₂ (DoubleField Ω F₂ M) D).coeff vsw.1 := fun D ↦ by
      rw [Divisor.coeff_conorm, Divisor.coeff_conorm]
      have hvsw_nc : vsw.1.restrict F₂ (DoubleField Ω F₂ F₁) ∉ Set.range (constPlace F₂ hF₁) := by
        rintro ⟨Q₁, hQ₁⟩
        have h1 : ∀ r : F₂ ⊗[Ω] F₁, algebraMap (F₂ ⊗[Ω] F₁) _ r ∈
            (vsw.1.restrict F₂ (DoubleField Ω F₂ F₁)).integers := fun r ↦ by
          rw [Place.mem_integers_restrict_iff]
          change doubleMapRight (M := F₂) π (algebraMap (F₂ ⊗[Ω] F₁) _ r) ∈ vsw.1.integers
          induction r using TensorProduct.inductionOn with
          | tmul m x => rw [doubleMapRight_algebraMap_tmul]; exact vsw.2 _
          | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
        exact ((mem_nonConstPlace_iff hF₁ _).mp h1) ⟨Q₁, hQ₁⟩
      rw [coeff_nonConstPart_nonConst hF₁ D ⟨_, (mem_nonConstPlace_iff hF₁ _).mpr hvsw_nc⟩]
    change (Divisor.conorm F₂ (DoubleField Ω F₂ M) (transposeDiv hF₁ hF₂ _)).coeff vsw.1 = _
    rw [htr_z, hcoef_nc, Divisor.conorm_principal F₂ (DoubleField Ω F₂ M)
        (isFunctionField_doubleField (K := F₂) hF₁) (isFunctionField_doubleField (K := F₂) hM)]
    have hpr : ∀ u₁ u₂ : (DoubleField Ω F₂ M)ˣ, (u₁ : DoubleField Ω F₂ M) = u₂ →
        (Divisor.principal (isFunctionField_doubleField (K := F₂) hM) u₁).coeff vsw.1 =
          (Divisor.principal (isFunctionField_doubleField (K := F₂) hM) u₂).coeff vsw.1 :=
      fun u₁ u₂ h ↦ by rw [Units.ext h]
    rw [hpr _ (Units.map (swapDF Ω M F₂ : _ →* _) w)
        (swapDF_doubleMapLeft (F₂ := F₂) π (z : DoubleField Ω F₁ F₂)).symm,
      ← coeff_nonConstPart_nonConst hM _ vsw, ← htr_w,
      coeff_transposeDiv_nonConst hM hF₂ _ vsw]
    have hsw2 : swapNonConstPlace hF₂ hM vsw = vnc := by
      dsimp only [vsw]; rw [← swapNonConstPlace_symm hM hF₂, Equiv.symm_apply_apply]
    rw [hsw2]

theorem mkDivCorr_conormDoubleMapLeft (hF₁ : IsFunctionField Ω F₁) (hM : IsFunctionField Ω M)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₂ ⊗[Ω] F₁)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (M ⊗[Ω] F₁)] [IsDomain (F₁ ⊗[Ω] M)]
    (π : F₁ →ₐ[Ω] M) (D : Divisor F₁ (DoubleField Ω F₁ F₂)) :
    mkDivCorr hM hF₂ (conormDoubleMapLeft hF₁ hM hF₂ π D) =
      compCorr hM hF₁ hF₂ (mkDivCorr hF₁ hF₂ D) (graphCorr hM hF₁ π) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      AddMonoidHom.zsmul_apply]; congr 1
    by_cases hv : v ∈ Set.range (constPlace F₁ hF₂)
    · rcases hv with ⟨Q, rfl⟩
      rw [conormDoubleMapLeft_ofPoint_constPlace, ← constConorm_ofPoint, ← constConorm_ofPoint,
        mkDivCorr_constConorm, mkDivCorr_constConorm, map_zero, AddMonoidHom.zero_apply]
    · let vnc : NonConstPlace Ω F₁ F₂ := ⟨v, (mem_nonConstPlace_iff hF₂ v).mpr hv⟩
      change mkDivCorr hM hF₂ (conormDoubleMapLeft hF₁ hM hF₂ π (WeilDivisor.ofPoint vnc.1)) =
        compCorr hM hF₁ hF₂ (mkDivCorr hF₁ hF₂ (WeilDivisor.ofPoint vnc.1)) (graphCorr hM hF₁ π)
      rw [conormDoubleMapLeft_ofPoint_nonConst, graphCorr, compCorr_mkDivCorr,
        compDiv_ofPoint_nonConst]


end LeftPullback

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
