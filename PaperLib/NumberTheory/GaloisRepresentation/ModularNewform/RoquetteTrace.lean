/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteSemicontinuity
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Principal Graph Intersections and the Additive Rosati Trace

This file establishes the global principal graph intersection formula `graphInter_principal` via
Kähler–Weil differentials and constructs the additive Rosati trace `rosatiTrace : DivCorr hF →+ ℤ`,
proving `rosatiTrace hF 1 = 2 * genus Ω F` and `rosatiTrace hF (star ξ) = rosatiTrace hF ξ`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
-/

public section

open TauCeti AlgebraicGeometry
open scoped TensorProduct IntermediateField

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section RosatiTrace

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

/-- If `E ≥ 0` and `(specDiv P E).coeff (f^* P) = 0`, then `localGraphInter f P E = 0`. -/
theorem localGraphInter_eq_zero_of_specDiv_coeff_zero (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M)
    {E : Divisor M (DoubleField Ω M F)} (hE : 0 ≤ E)
    (hcoeff : (specDiv hM hF P E).coeff (placeRestrictAlgHom hF hM f P) = 0) :
    localGraphInter hM hF f P E = 0 := by
  classical
  conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint E]
  rw [map_sum]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hv_pos : 0 < E.coeff v := lt_of_le_of_ne (WeilDivisor.coeff_nonneg hE v)
    (Ne.symm (Finsupp.mem_support_iff.mp hv))
  have hv_le : WeilDivisor.ofPoint v ≤ E := WeilDivisor.le_iff.mpr fun u ↦ by
    by_cases huv : u = v
    · subst huv; rw [WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne huv]; exact WeilDivisor.coeff_nonneg hE u
  have hspec_v : (specDiv hM hF P (WeilDivisor.ofPoint v)).coeff
      (placeRestrictAlgHom hF hM f P) = 0 := by
    have hle := WeilDivisor.coeff_le_coeff (specDiv_nonneg hM hF P (sub_nonneg.mpr hv_le))
      (placeRestrictAlgHom hF hM f P)
    have h0 := WeilDivisor.coeff_nonneg (specDiv_nonneg hM hF P (WeilDivisor.ofPoint_nonneg v))
      (placeRestrictAlgHom hF hM f P)
    rw [map_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_zero, hcoeff] at hle
    omega
  rw [map_zsmul]
  suffices hpt : localGraphInter hM hF f P (WeilDivisor.ofPoint v) = 0 by rw [hpt, smul_zero]
  by_cases hvc : v ∈ Set.range (constPlace M hF)
  · rcases hvc with ⟨Q₁, rfl⟩
    rw [specDiv_ofPoint_constPlace] at hspec_v
    have hQ₁_ne : Q₁ ≠ placeRestrictAlgHom hF hM f P := fun heq ↦ by
      rw [heq, WeilDivisor.coeff_ofPoint_self] at hspec_v; omega
    rw [localGraphInter_ofPoint_constPlace]
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF hM f
    change (Divisor.conorm Ω M (WeilDivisor.ofPoint Q₁)).coeff P = 0
    rw [Divisor.coeff_conorm, show P.restrict Ω F = placeRestrictAlgHom hF hM f P from rfl,
      WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQ₁_ne), mul_zero]
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hvc⟩
    change localGraphInter hM hF f P (WeilDivisor.ofPoint vnc.1) = 0
    rw [localGraphInter_ofPoint_nonConst]
    refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
    refine primePlaceInter_eq_zero_of_ne hM hF f vnc w.1 fun hQw ↦ ?_
    rw [w.2] at hQw
    have hL := PrimeCorrField.isFunctionField vnc hM hF
    rw [show WeilDivisor.ofPoint v = WeilDivisor.ofPoint vnc.1 from rfl,
      specDiv_ofPoint_nonConst] at hspec_v
    have h1 : 0 < (specDivPrime hM hF vnc (WeilDivisor.ofPoint P)).coeff
        (placeRestrictAlgHom hF hM f P) := by
      change 0 < (algNormDiv hF hL (PrimeCorrField.rightHom vnc)
        (algConormDiv hM hL (PrimeCorrField.leftHom vnc) (WeilDivisor.ofPoint P))).coeff
          (placeRestrictAlgHom hF hM f P)
      have _ : FiniteDimensional M (PrimeCorrField vnc) :=
        v.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hF)
      let _ := (PrimeCorrField.rightHom vnc).toRingHom.toAlgebra
      have _ : IsScalarTower Ω F (PrimeCorrField vnc) :=
        IsScalarTower.of_algebraMap_eq fun r ↦ ((PrimeCorrField.rightHom vnc).commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hL (PrimeCorrField.rightHom vnc)
      have hw_le : WeilDivisor.ofPoint w.1 ≤
          algConormDiv hM hL (PrimeCorrField.leftHom vnc) (WeilDivisor.ofPoint P) :=
        WeilDivisor.le_iff.mpr fun w' ↦ by
          by_cases hww' : w' = w.1
          · subst hww'
            rw [WeilDivisor.coeff_ofPoint_self]
            let _ := (PrimeCorrField.leftHom vnc).toRingHom.toAlgebra
            have _ : IsScalarTower Ω M (PrimeCorrField vnc) :=
              IsScalarTower.of_algebraMap_eq fun r ↦ ((PrimeCorrField.leftHom vnc).commutes r).symm
            have _ := finiteDimensional_of_isFunctionField hM hL (PrimeCorrField.leftHom vnc)
            change 1 ≤ (Divisor.conorm Ω (PrimeCorrField vnc) (WeilDivisor.ofPoint P)).coeff w.1
            rw [Divisor.coeff_conorm, show w.1.restrict Ω M = P from w.2,
              WeilDivisor.coeff_ofPoint_self, mul_one]
            exact_mod_cast Place.ramificationIdx_pos M w.1
          · rw [WeilDivisor.coeff_ofPoint_of_ne hww']
            exact WeilDivisor.coeff_nonneg
              (algConormDiv_nonneg hM hL (PrimeCorrField.leftHom vnc)
                (WeilDivisor.ofPoint_nonneg P)) w'
      have hnorm_le := algNormDiv_nonneg hF hL (PrimeCorrField.rightHom vnc)
        (sub_nonneg.mpr hw_le)
      have hle_c := WeilDivisor.coeff_le_coeff hnorm_le (placeRestrictAlgHom hF hM f P)
      rw [map_sub, WeilDivisor.coeff_sub, WeilDivisor.coeff_zero] at hle_c
      have hpt_pos : 0 < (algNormDiv hF hL (PrimeCorrField.rightHom vnc)
          (WeilDivisor.ofPoint w.1)).coeff (placeRestrictAlgHom hF hM f P) := by
        change 0 < (Divisor.norm F (WeilDivisor.ofPoint w.1)).coeff (placeRestrictAlgHom hF hM f P)
        rw [Divisor.norm_ofPoint, show w.1.restrict Ω F = placeRestrictAlgHom hF hM f P from hQw,
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        exact_mod_cast Place.one_le_relativeDegree Ω F w.1
      omega
    omega

/-- The degree of `transposeDiv (div z)` equals `- ∑ᶠ P, (constPlace F hM P).ord (swapDF z)`. -/
theorem degree_transposeDiv_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (z : (DoubleField Ω M F)ˣ) :
    Divisor.degree (transposeDiv hM hF
      (Divisor.principal (isFunctionField_doubleField (K := M) hF) z)) =
      - ∑ᶠ P : Place Ω M, (constPlace F hM P).ord (swapDF Ω M F z) := by
  let hEF := isFunctionField_doubleField (K := F) hM
  let sz : (DoubleField Ω F M)ˣ :=
    Units.map (swapDF Ω M F : DoubleField Ω M F →* DoubleField Ω F M) z
  have hD := constConorm_constPart_add_nonConstPart (M := F) hM (Divisor.principal hEF sz)
  have hdeg0 : Divisor.degree (Divisor.principal hEF sz) = 0 :=
    Divisor.degree_principal hEF sz
  have h1 := congrArg Divisor.degree hD
  rw [map_add, degree_constConorm, hdeg0, ← transposeDiv_principal hM hF z] at h1
  have hconst_deg : Divisor.degree (constPart (M := F) hM (Divisor.principal hEF sz)) =
      ∑ᶠ P : Place Ω M, (constPlace F hM P).ord (swapDF Ω M F z) := by
    let C := constPart (M := F) hM (Divisor.principal hEF sz)
    have hC_coeff : ∀ P : Place Ω M, C.coeff P = (constPlace F hM P).ord (swapDF Ω M F z) :=
      fun P ↦ by
        rw [coeff_constPart, Divisor.coeff_principal]
        rfl
    rw [finsum_eq_sum_of_support_subset _ (s := C.support) (fun P hP ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]; change C.coeff P ≠ 0; rwa [hC_coeff P])]
    change Divisor.degree C = _
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint C]
    rw [map_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, place_degree_eq_one hM P,
        Nat.cast_one, mul_one, hC_coeff P]
  omega

/-- Global principal graph intersection formula when `Γ_f.ord z = 0`. -/
private theorem graphInter_principal_of_ord_eq_zero (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (f : F →ₐ[Ω] M) (z : (DoubleField Ω M F)ˣ)
    (hz : (graphPlace hM hF f).1.ord (z : DoubleField Ω M F) = 0) :
    let hE := isFunctionField_doubleField (K := M) hF
    graphInter hM hF f (Divisor.principal hE z) =
      Divisor.degree (transposeDiv hM hF (Divisor.principal hE z)) := by
  dsimp only
  let hE := isFunctionField_doubleField (K := M) hF
  let hEF := isFunctionField_doubleField (K := F) hM
  let D := Divisor.principal hE z
  have hcoeff0 : D.coeff (graphPlace hM hF f).1 = 0 := by
    rw [Divisor.coeff_principal]; exact hz
  rw [graphInter_eq_finsum_of_coeff_eq_zero hM hF f hcoeff0,
    degree_transposeDiv_principal hM hF z]
  have hmem_z : (z : DoubleField Ω M F) ∈ (graphPlace hM hF f).1.integers :=
    (graphPlace hM hF f).1.mem_integers_iff_ord_nonneg.mpr hz.ge
  let ev : M := evalAtGraph hM hF f ⟨z, hmem_z⟩
  have hev_ne : ev ≠ 0 := fun h0 ↦ by
    have hlt := (evalAtGraph_eq_zero_iff hM hF f ⟨z, hmem_z⟩).mp h0
    have hpos := ((graphPlace hM hF f).1.valuation_lt_one_iff_ord_pos z.ne_zero).mp hlt
    omega
  have hsupp_const : (Function.support fun P : Place Ω M ↦
      (constPlace F hM P).ord (swapDF Ω M F z)).Finite := by
    let sz : (DoubleField Ω F M)ˣ :=
      Units.map (swapDF Ω M F : DoubleField Ω M F →* DoubleField Ω F M) z
    exact (constPart (M := F) hM (Divisor.principal hEF sz)).support.finite_toSet.subset
      fun P hP ↦ by
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        change (constPart (M := F) hM (Divisor.principal hEF sz)).coeff P ≠ 0
        rw [coeff_constPart, Divisor.coeff_principal]
        exact hP
  have hsum_ev : ∑ᶠ P : Place Ω M, P.ord ev = 0 := by
    have hdeg := Divisor.degree_principal hM (Units.mk0 ev hev_ne)
    rw [finsum_eq_sum_of_support_subset _
      (s := (Divisor.principal hM (Units.mk0 ev hev_ne)).support) (fun P hP ↦ by
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        change WeilDivisor.coeff (Divisor.principal hM (Units.mk0 ev hev_ne)) P ≠ 0
        rw [Divisor.coeff_principal, Units.val_mk0]; exact hP)]
    have h2 : Divisor.degree (Divisor.principal hM (Units.mk0 ev hev_ne)) =
        ∑ P ∈ (Divisor.principal hM (Units.mk0 ev hev_ne)).support, P.ord ev := by
      conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint (Divisor.principal hM _)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun P _ ↦ by
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, place_degree_eq_one hM P,
          Nat.cast_one, mul_one, Divisor.coeff_principal, Units.val_mk0]
    linarith
  have hpt : ∀ P : Place Ω M,
      localGraphInter hM hF f P D + (constPlace F hM P).ord (swapDF Ω M F z) = P.ord ev :=
    fun P ↦ localGraphInter_principal hM hF f P z hz
  have hadd := finsum_add_distrib (finite_support_localGraphInter hM hF f D) hsupp_const
  simp_rw [hpt] at hadd
  rw [hsum_ev] at hadd
  omega

/-- For a uniformizer `u` of `Q = f^* P`, `uΓ = 1 ⊗ u - f u ⊗ 1` has `localGraphInter = 0`
and `(constPlace F hM P).ord (swapDF uΓ) = 0`. -/
private theorem localGraphInter_principal_sub_uniformizer_eq_zero (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (f : F →ₐ[Ω] M) (P : Place Ω M) {u : F}
    (huQ : (placeRestrictAlgHom hF hM f P).ord u = 1) :
    let hE := isFunctionField_doubleField (K := M) hF
    let uΓ := includeRightDF Ω M F u - includeLeftDF Ω M F (f u)
    ∃ huΓ0 : uΓ ≠ 0,
      localGraphInter hM hF f P (Divisor.principal hE (Units.mk0 uΓ huΓ0)) = 0 ∧
      (constPlace F hM P).ord (swapDF Ω M F uΓ) = 0 := by
  dsimp only
  let hE := isFunctionField_doubleField (K := M) hF
  let Q := placeRestrictAlgHom hF hM f P
  let uΓ := includeRightDF Ω M F u - includeLeftDF Ω M F (f u)
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at huQ; omega
  have hfu_pos : 0 < P.ord (f u) := by
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF hM f
    have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := P) u
    change P.ord (f u) = (Place.ramificationIdx F P : ℤ) * Q.ord u at h1
    rw [h1, huQ, mul_one]; exact_mod_cast Place.ramificationIdx_pos F P
  have hfu_int : f u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hfu_pos.le
  have hfu_ev0 : evalAtPlace hM P ⟨f u, hfu_int⟩ = 0 :=
    (evalAtPlace_eq_zero_iff hM P ⟨f u, hfu_int⟩).mpr
      ((P.valuation_lt_one_iff_ord_pos ((map_ne_zero f).mpr hu0)).mpr hfu_pos)
  have huΓ_int : swapDF Ω M F uΓ ∈ (constPlace F hM P).integers := by
    rw [show uΓ = includeRightDF Ω M F u - includeLeftDF Ω M F (f u) from rfl,
      map_sub, swapDF_includeRight, swapDF_includeLeft]
    refine sub_mem ((constPlace F hM P).algebraMap_mem_integers u) ?_
    rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
    exact P.mem_integers_iff.mp hfu_int
  have hred_uΓ : reduceAtP hM P uΓ = u := by
    have _hR : swapDF Ω M F (includeRightDF Ω M F u) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeRight]; exact (constPlace F hM P).algebraMap_mem_integers u
    have _hL : swapDF Ω M F (includeLeftDF Ω M F (f u)) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp hfu_int
    have hneg : reduceAtP hM P (-includeLeftDF Ω M F (f u)) =
        -reduceAtP hM P (includeLeftDF Ω M F (f u)) := by
      have := reduceAtP_add hM P (includeLeftDF Ω M F (f u)) (-includeLeftDF Ω M F (f u))
      rw [add_neg_cancel, reduceAtP_zero] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    rw [show uΓ = includeRightDF Ω M F u + (-includeLeftDF Ω M F (f u)) from sub_eq_add_neg _ _,
      reduceAtP_add hM P (includeRightDF Ω M F u) (-includeLeftDF Ω M F (f u)), hneg,
      reduceAtP_includeRight, reduceAtP_includeLeft hM P ⟨f u, hfu_int⟩, hfu_ev0, map_zero,
      neg_zero, add_zero]
  have huΓ0 : uΓ ≠ 0 := fun h0 ↦ hu0 (by rw [← hred_uΓ, h0, reduceAtP_zero])
  have huΓ_ordP : (constPlace F hM P).ord (swapDF Ω M F uΓ) = 0 :=
    (reduceAtP_ne_zero_iff hM P huΓ_int huΓ0).mp (hred_uΓ.symm ▸ hu0)
  refine ⟨huΓ0, ?_, huΓ_ordP⟩
  obtain ⟨hu_tr, hu_sep⟩ := Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF huQ
  have _ : Algebra.IsSeparable Ω⟮u⟯ F := hu_sep
  have hΓ_ord1 : (graphPlace hM hF f).1.ord uΓ = 1 := graphPlace_ord_sub_eq_one hM hF f hu_tr
  let poles_u : Divisor Ω F := Divisor.poles hF (Units.mk0 u hu0)
  let E : Divisor M (DoubleField Ω M F) :=
    Divisor.principal hE (Units.mk0 uΓ huΓ0) + constConorm M hF poles_u -
      WeilDivisor.ofPoint (graphPlace hM hF f).1
  have hE_nonneg : 0 ≤ E := WeilDivisor.le_iff.mpr fun v ↦ by
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      Divisor.coeff_principal, Units.val_mk0]
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q₁, rfl⟩
      rw [coeff_constConorm_constPlace,
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦
          ((mem_nonConstPlace_iff hF _).mp (graphPlace hM hF f).2) ⟨Q₁, h⟩),
        sub_zero]
      have hL0 : (constPlace M hF Q₁).ord (includeLeftDF Ω M F (f u)) = 0 :=
        (constPlace M hF Q₁).ord_algebraMap _
      have hR : (constPlace M hF Q₁).ord (includeRightDF Ω M F u) = Q₁.ord u :=
        constPlace_ord_includeRight hF Q₁ u
      have hpoles : poles_u.coeff Q₁ = max 0 (-Q₁.ord u) := by
        rw [Divisor.coeff_poles, Units.val_mk0]; omega
      have hval_le : (constPlace M hF Q₁).valuation uΓ ≤
          max ((constPlace M hF Q₁).valuation (includeRightDF Ω M F u))
            ((constPlace M hF Q₁).valuation (includeLeftDF Ω M F (f u))) := by
        rw [show uΓ = includeRightDF Ω M F u + (-includeLeftDF Ω M F (f u)) from sub_eq_add_neg _ _]
        exact (constPlace M hF Q₁).valuation.map_add _ _ |>.trans
          (by rw [(constPlace M hF Q₁).valuation.map_neg])
      have hord_ge : min (Q₁.ord u) 0 ≤ (constPlace M hF Q₁).ord uΓ := by
        rcases le_max_iff.mp hval_le with h1 | h2
        · rw [(constPlace M hF Q₁).valuation_eq_exp_neg_ord huΓ0,
            (constPlace M hF Q₁).valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hu0),
            WithZero.exp_le_exp, hR] at h1
          omega
        · rw [(constPlace M hF Q₁).valuation_eq_exp_neg_ord huΓ0,
            (constPlace M hF Q₁).valuation_eq_exp_neg_ord
              ((map_ne_zero _).mpr ((map_ne_zero f).mpr hu0)),
            WithZero.exp_le_exp, hL0] at h2
          omega
      omega
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      rw [coeff_constConorm_of_not_mem_range hF poles_u hv, add_zero]
      by_cases hvΓ : v = (graphPlace hM hF f).1
      · subst hvΓ; rw [WeilDivisor.coeff_ofPoint_self, hΓ_ord1]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hvΓ, sub_zero]
        have huΓ_mem : uΓ ∈ v.integers := by
          have h1 := vnc.2 ((1 : M) ⊗ₜ[Ω] u - f u ⊗ₜ[Ω] (1 : F))
          rwa [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul,
            map_one, mul_one] at h1
        exact v.mem_integers_iff_ord_nonneg.mp huΓ_mem
  have hQ_poles0 : poles_u.coeff Q = 0 := by
    rw [Divisor.coeff_poles, Units.val_mk0, huQ]; omega
  have hspec_E_Q : (specDiv hM hF P E).coeff Q = 0 := by
    have h1 := specDiv_principal hM hF P uΓ huΓ0 huΓ_int (hred_uΓ.symm ▸ hu0)
    simp only [hred_uΓ] at h1
    have hspecΓ : specDiv hM hF P (WeilDivisor.ofPoint (graphPlace hM hF f).1) =
        WeilDivisor.ofPoint Q := by
      rw [specDiv_ofPoint_nonConst]
      let eΓ : PrimeCorrField (graphPlace hM hF f) ≃ₐ[Ω] M :=
        { (graphResidueEquiv hM hF f).toRingEquiv with
          commutes' := fun c ↦ (graphResidueEquiv hM hF f).commutes (algebraMap Ω M c) }
      let _L := PrimeCorrField (graphPlace hM hF f)
      have hL := PrimeCorrField.isFunctionField (graphPlace hM hF f) hM hF
      have hcomp_R : PrimeCorrField.rightHom (graphPlace hM hF f) =
          eΓ.symm.toAlgHom.comp f := AlgHom.ext fun x ↦ by
        apply eΓ.injective
        change eΓ (PrimeCorrField.rightHom (graphPlace hM hF f) x) = eΓ (eΓ.symm (f x))
        rw [AlgEquiv.apply_symm_apply]
        have hΓ := (graphPlace_eq_iff hM hF f (graphPlace hM hF f)).mp rfl
        rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply]
        exact (graphResidueEquiv hM hF f).commutes (f x)
      have hcomp_L : PrimeCorrField.leftHom (graphPlace hM hF f) = eΓ.symm.toAlgHom :=
        AlgHom.ext fun m ↦ eΓ.injective (by
          change eΓ (PrimeCorrField.leftHom (graphPlace hM hF f) m) = eΓ (eΓ.symm m)
          rw [AlgEquiv.apply_symm_apply]
          exact (graphResidueEquiv hM hF f).commutes m)
      have hact : specDivPrime hM hF (graphPlace hM hF f) (WeilDivisor.ofPoint P) =
          algNormDiv hF hM f (WeilDivisor.ofPoint P) := by
        change spanDivisorHom hM hF hL (PrimeCorrField.leftHom _) (PrimeCorrField.rightHom _) _ = _
        rw [hcomp_L, hcomp_R, spanDivisorHom_apply,
          algNormDiv_comp hF hM hL f eΓ.symm.toAlgHom,
          algNormDiv_algConormDiv hM hL eΓ.symm.toAlgHom]
        have hfr1 : algFinrank eΓ.symm.toAlgHom = 1 := by
          let _ := eΓ.symm.toAlgHom.toRingHom.toAlgebra
          exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl M) eΓ.toRingEquiv
            (RingHom.ext fun m ↦ by change m = eΓ (eΓ.symm m); rw [eΓ.apply_symm_apply])).trans
              (Module.finrank_self M)
        rw [hfr1, Nat.cast_one, one_zsmul]
      rw [hact]
      let _ := f.toRingHom.toAlgebra
      have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hM f
      change Divisor.norm F (WeilDivisor.ofPoint P) = WeilDivisor.ofPoint Q
      rw [Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hF hM P, Nat.cast_one,
        one_zsmul]; rfl
    have h2 : specDiv hM hF P E = Divisor.principal hF (Units.mk0 u hu0) + poles_u -
        WeilDivisor.ofPoint Q := by
      simp only [E, map_sub, map_add, specDiv_constConorm, hspecΓ, h1]
    rw [h2, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0,
      huQ, hQ_poles0, WeilDivisor.coeff_ofPoint_self]; omega
  have hE_lgi : localGraphInter hM hF f P E = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hM hF f P hE_nonneg hspec_E_Q
  have hpoles_lgi : localGraphInter hM hF f P (constConorm M hF poles_u) = 0 := by
    rw [localGraphInter_constConorm]
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF hM f
    change (Divisor.conorm Ω M poles_u).coeff P = 0
    rw [Divisor.coeff_conorm, show P.restrict Ω F = Q from rfl, hQ_poles0, mul_zero]
  have heq : Divisor.principal hE (Units.mk0 uΓ huΓ0) =
      E - constConorm M hF poles_u + WeilDivisor.ofPoint (graphPlace hM hF f).1 := by
    simp only [E]; abel
  rw [heq, map_add, map_sub, hE_lgi, hpoles_lgi, localGraphInter_ofPoint_graphPlace]; ring

/-- Global principal graph intersection formula for `tΓ = 1 ⊗ t - f t ⊗ 1` (`t` separating). -/
private theorem graphInter_principal_sub_separating (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (f : F →ₐ[Ω] M) {t : F} (ht : Transcendental Ω t) [Algebra.IsSeparable Ω⟮t⟯ F] :
    let hE := isFunctionField_doubleField (K := M) hF
    let tΓ := includeRightDF Ω M F t - includeLeftDF Ω M F (f t)
    ∃ htΓ0 : tΓ ≠ 0,
      graphInter hM hF f (Divisor.principal hE (Units.mk0 tΓ htΓ0)) =
        Divisor.degree (transposeDiv hM hF (Divisor.principal hE (Units.mk0 tΓ htΓ0))) := by
  dsimp only
  let hE := isFunctionField_doubleField (K := M) hF
  let hEF := isFunctionField_doubleField (K := F) hM
  let tΓ := includeRightDF Ω M F t - includeLeftDF Ω M F (f t)
  have hΓ_ord1 : (graphPlace hM hF f).1.ord tΓ = 1 := graphPlace_ord_sub_eq_one hM hF f ht
  have htΓ0 : tΓ ≠ 0 := fun h0 ↦ by rw [h0, (graphPlace hM hF f).1.ord_zero] at hΓ_ord1; omega
  refine ⟨htΓ0, ?_⟩
  let hexF : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  let ωt := weilDifferentialOfSeparating hF ht
  have hωt_ne : (ωt : Module.Dual Ω ↥(repartitionSpace Ω F)) ≠ 0 :=
    coe_weilDifferentialOfSeparating_ne_zero hF ht
  let W : Divisor Ω F := weilDifferentialDivisor hF hexF ωt.2 hωt_ne
  let Dt : Divisor M (DoubleField Ω M F) := Divisor.principal hE (Units.mk0 tΓ htΓ0)
  have hpt : ∀ P : Place Ω M,
      localGraphInter hM hF f P Dt + (constPlace F hM P).ord (swapDF Ω M F tΓ) =
        (algConormDiv hF hM f W).coeff P := by
    intro P
    let Q := placeRestrictAlgHom hF hM f P
    obtain ⟨u, hu⟩ := Place.exists_isUniformizer Q
    have huQ : Q.ord u = 1 := Q.isUniformizer_iff_ord_eq_one.mp hu
    obtain ⟨hu_tr, hu_sep⟩ := Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF huQ
    have _ : Algebra.IsSeparable Ω⟮u⟯ F := hu_sep
    obtain ⟨huΓ0, huΓ_lgi, huΓ_ordP⟩ :=
      localGraphInter_principal_sub_uniformizer_eq_zero hM hF f P huQ
    let uΓ := includeRightDF Ω M F u - includeLeftDF Ω M F (f u)
    have huΓ_ord1 : (graphPlace hM hF f).1.ord uΓ = 1 := graphPlace_ord_sub_eq_one hM hF f hu_tr
    let qU : (DoubleField Ω M F)ˣ := Units.mk0 tΓ htΓ0 / Units.mk0 uΓ huΓ0
    have hqU_ord0 : (graphPlace hM hF f).1.ord (qU : DoubleField Ω M F) = 0 := by
      change (graphPlace hM hF f).1.ord (tΓ / uΓ) = 0
      rw [(graphPlace hM hF f).1.ord_div htΓ0 huΓ0, hΓ_ord1, huΓ_ord1, sub_self]
    have hloc := localGraphInter_principal hM hF f P qU hqU_ord0
    dsimp only at hloc
    have hdiv_q : Divisor.principal hE qU =
        Dt - Divisor.principal hE (Units.mk0 uΓ huΓ0) := Divisor.principal_div hE _ _
    have hev_q := evalAtGraph_div_sub_eq_derivative hM hF f hu_tr t
    dsimp only at hev_q
    obtain ⟨hmem_q, hev_eq⟩ := hev_q
    have hord_q : (constPlace F hM P).ord (swapDF Ω M F (qU : DoubleField Ω M F)) =
        (constPlace F hM P).ord (swapDF Ω M F tΓ) := by
      change (constPlace F hM P).ord (swapDF Ω M F (tΓ / uΓ)) = _
      rw [map_div₀, (constPlace F hM P).ord_div ((map_ne_zero _).mpr htΓ0)
        ((map_ne_zero _).mpr huΓ0), huΓ_ordP, sub_zero]
    rw [hdiv_q, map_sub, huΓ_lgi, sub_zero, hord_q,
      show evalAtGraph hM hF f ⟨(qU : DoubleField Ω M F), _⟩ =
        evalAtGraph hM hF f ⟨tΓ / uΓ, hmem_q⟩ from rfl, hev_eq] at hloc
    rw [hloc]
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF hM f
    have hord_f := Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := P)
      (derivativeOfSeparating hu_tr t)
    change P.ord (f (derivativeOfSeparating hu_tr t)) =
      (Place.ramificationIdx F P : ℤ) * Q.ord (derivativeOfSeparating hu_tr t) at hord_f
    have hder := Q.ord_derivativeOfSeparating_eq_sub hF hexF hu_tr ht
    have _ : Algebra.IsSeparable Ω Q.ResidueField :=
      Q.isSeparable_residueField_of_degree_eq_one (place_degree_eq_one hF Q)
    have hdu0 := weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hexF hu_tr huQ
    rw [hdu0, sub_zero] at hder
    change _ = (Divisor.conorm Ω M W).coeff P
    rw [Divisor.coeff_conorm, show P.restrict Ω F = Q from rfl, hord_f, hder,
      coeff_weilDifferentialDivisor]
  have hsupp_const : (Function.support fun P : Place Ω M ↦
      (constPlace F hM P).ord (swapDF Ω M F tΓ)).Finite := by
    let sz : (DoubleField Ω F M)ˣ :=
      Units.map (swapDF Ω M F : DoubleField Ω M F →* DoubleField Ω F M) (Units.mk0 tΓ htΓ0)
    exact (constPart (M := F) hM (Divisor.principal hEF sz)).support.finite_toSet.subset
      fun P hP ↦ by
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        change (constPart (M := F) hM (Divisor.principal hEF sz)).coeff P ≠ 0
        rw [coeff_constPart, Divisor.coeff_principal]
        exact hP
  have hadd := finsum_add_distrib (finite_support_localGraphInter hM hF f Dt) hsupp_const
  simp_rw [hpt] at hadd
  have hsum_conorm : ∑ᶠ P : Place Ω M, (algConormDiv hF hM f W).coeff P =
      (algFinrank f : ℤ) * (2 * (genus Ω F : ℤ) - 2) := by
    have hdegW : Divisor.degree W = 2 * (genus Ω F : ℤ) - 2 :=
      degree_weilDifferentialDivisor hF hexF ωt.2 hωt_ne
    have hdeg_c := degree_algConormDiv hF hM f W
    rw [hdegW] at hdeg_c
    rw [← hdeg_c, finsum_eq_sum_of_support_subset _ (s := (algConormDiv hF hM f W).support)
      (fun P hP ↦ by rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hP)]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint (algConormDiv hF hM f W)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, place_degree_eq_one hM P,
        Nat.cast_one, mul_one]
  rw [hsum_conorm] at hadd
  have hdeg_tr := degree_transposeDiv_principal hM hF (Units.mk0 tΓ htΓ0)
  rw [Units.val_mk0] at hdeg_tr
  let D0 := Dt - Dt.coeff (graphPlace hM hF f).1 • WeilDivisor.ofPoint (graphPlace hM hF f).1
  have hD0_coeff : D0.coeff (graphPlace hM hF f).1 = 0 := by simp [D0]
  have hgi_Dt : graphInter hM hF f Dt =
      (∑ᶠ P : Place Ω M, localGraphInter hM hF f P Dt) +
        Dt.coeff (graphPlace hM hF f).1 * (2 * (algFinrank f : ℤ) * (1 - (genus Ω F : ℤ))) := by
    have hsplit : Dt = D0 + Dt.coeff (graphPlace hM hF f).1 •
        WeilDivisor.ofPoint (graphPlace hM hF f).1 := by simp [D0]
    conv_lhs => rw [hsplit]
    rw [map_add, map_zsmul, graphInter_eq_finsum_of_coeff_eq_zero hM hF f hD0_coeff,
      graphInter_ofPoint_graphPlace, zsmul_eq_mul]
    have hsum_eq : (∑ᶠ P : Place Ω M, localGraphInter hM hF f P D0) =
        ∑ᶠ P : Place Ω M, localGraphInter hM hF f P Dt :=
      finsum_congr fun P ↦ by simp [D0, localGraphInter_ofPoint_graphPlace]
    rw [hsum_eq, Int.cast_id]; ring
  change graphInter hM hF f Dt = Divisor.degree (transposeDiv hM hF Dt)
  rw [hgi_Dt, Divisor.coeff_principal, Units.val_mk0, hΓ_ord1, hdeg_tr]
  linarith

/-- **Global intersection formula for principal divisors**: for every morphism `f : F →ₐ[Ω] M` and
every `z : (DoubleField Ω M F)ˣ`,
`graphInter hM hF f (Divisor.principal hE z) = Divisor.degree (transposeDiv hM hF (div z))`. -/
theorem graphInter_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (f : F →ₐ[Ω] M) (z : (DoubleField Ω M F)ˣ) :
    let hE := isFunctionField_doubleField (K := M) hF
    graphInter hM hF f (Divisor.principal hE z) =
      Divisor.degree (transposeDiv hM hF (Divisor.principal hE z)) := by
  dsimp only
  let _hE := isFunctionField_doubleField (K := M) hF
  obtain ⟨Q₀⟩ := Place.nonempty hF
  obtain ⟨t, ht_u⟩ := Place.exists_isUniformizer Q₀
  obtain ⟨ht_tr, ht_sep⟩ :=
    Q₀.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF
      (Q₀.isUniformizer_iff_ord_eq_one.mp ht_u)
  have _ : Algebra.IsSeparable Ω⟮t⟯ F := ht_sep
  obtain ⟨htΓ0, ht_eq⟩ := graphInter_principal_sub_separating hM hF f ht_tr
  let tΓ := includeRightDF Ω M F t - includeLeftDF Ω M F (f t)
  have ht_ord1 : (graphPlace hM hF f).1.ord tΓ = 1 := graphPlace_ord_sub_eq_one hM hF f ht_tr
  let k : ℤ := (graphPlace hM hF f).1.ord (z : DoubleField Ω M F)
  let z₀ : (DoubleField Ω M F)ˣ := z * (Units.mk0 tΓ htΓ0) ^ (-k)
  have hz₀_ord0 : (graphPlace hM hF f).1.ord (z₀ : DoubleField Ω M F) = 0 := by
    rw [show (z₀ : DoubleField Ω M F) = (z : DoubleField Ω M F) * tΓ ^ (-k) by simp [z₀],
      (graphPlace hM hF f).1.ord_mul z.ne_zero (zpow_ne_zero _ htΓ0),
      (graphPlace hM hF f).1.ord_zpow tΓ (-k), ht_ord1, mul_one]
    omega
  have hz_eq : z = z₀ * (Units.mk0 tΓ htΓ0) ^ k := by
    simp [z₀, mul_assoc]
  have h0 := graphInter_principal_of_ord_eq_zero hM hF f z₀ hz₀_ord0
  dsimp only at h0
  rw [hz_eq, Divisor.principal_mul, Divisor.principal_zpow, map_add, map_zsmul, map_add,
    map_zsmul, map_add, map_zsmul, h0, ht_eq]

/-- The additive **Rosati trace** `rosatiTrace hF : DivCorr hF →+ ℤ`, descending
`D ↦ Divisor.degree D + Divisor.degree (transposeDiv hF hF D) - graphInter hF hF id D`. -/
noncomputable def rosatiTrace (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)] :
    DivCorr hF →+ ℤ :=
  QuotientAddGroup.lift (trivialDivSubgroup hF hF)
    ((Divisor.degree.comp (AddMonoidHom.id _)) +
      (Divisor.degree.comp (transposeDiv hF hF)) - graphInter hF hF (AlgHom.id Ω F))
    fun D hD ↦ by
      rw [AddMonoidHom.mem_ker]
      obtain ⟨z, C, rfl⟩ := (mem_trivialDivSubgroup_iff hF hF D).mp hD
      change Divisor.degree (Divisor.principal _ z + constConorm F hF C) +
          Divisor.degree (transposeDiv hF hF (Divisor.principal _ z + constConorm F hF C)) -
          graphInter hF hF (AlgHom.id Ω F) (Divisor.principal _ z + constConorm F hF C) = 0
      rw [map_add, map_add, map_add, map_add, Divisor.degree_principal, degree_constConorm,
        transposeDiv_constConorm, map_zero, graphInter_principal hF hF (AlgHom.id Ω F) z,
        graphInter_constConorm, show algFinrank (AlgHom.id Ω F) = 1 from Module.finrank_self F,
        Nat.cast_one, one_mul]
      omega

@[simp]
theorem rosatiTrace_mkDivCorr (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)]
    (D : Divisor F (DoubleField Ω F F)) :
    rosatiTrace hF (mkDivCorr hF hF D) =
      Divisor.degree D + Divisor.degree (transposeDiv hF hF D) -
        graphInter hF hF (AlgHom.id Ω F) D := by rfl

@[simp]
theorem rosatiTrace_one (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)] :
    rosatiTrace hF 1 = 2 * (genus Ω F : ℤ) := by
  have h1 : (1 : DivCorr hF) = mkDivCorr hF hF (WeilDivisor.ofPoint (graphPlace hF hF
      (AlgHom.id Ω F)).1) := by
    apply toPicZeroHom_injective hF hF
    refine picZero_hom_ext fun A hdeg ↦ ?_
    rw [show (1 : DivCorr hF) = idCorr hF from rfl, toPicZeroHom_idCorr, toPicZeroHom_mkDivCorr,
      coe_divToPicZeroHom_mk _ _ _ A hdeg]
    change (Place.orderSystem hF).divisorClass A =
      (Place.orderSystem hF).divisorClass (divAction hF hF
        (WeilDivisor.ofPoint (graphPlace hF hF (AlgHom.id Ω F)).1) A)
    congr 1; symm
    clear hdeg
    induction A using Finsupp.induction_linear with
    | zero => simp
    | add X Y hX hY => rw [map_add, hX, hY]
    | single P n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, divAction_ofPoint,
        specDiv_ofPoint_nonConst]
      congr 1
      let eΓ : PrimeCorrField (graphPlace hF hF (AlgHom.id Ω F)) ≃ₐ[Ω] F :=
        { (graphResidueEquiv hF hF (AlgHom.id Ω F)).toRingEquiv with
          commutes' := fun c ↦
            (graphResidueEquiv hF hF (AlgHom.id Ω F)).commutes (algebraMap Ω F c) }
      let _L := PrimeCorrField (graphPlace hF hF (AlgHom.id Ω F))
      have hL := PrimeCorrField.isFunctionField (graphPlace hF hF (AlgHom.id Ω F)) hF hF
      have hcomp_R : PrimeCorrField.rightHom (graphPlace hF hF (AlgHom.id Ω F)) =
          eΓ.symm.toAlgHom := AlgHom.ext fun x ↦ eΓ.injective (by
        change eΓ (PrimeCorrField.rightHom (graphPlace hF hF (AlgHom.id Ω F)) x) = eΓ (eΓ.symm x)
        rw [AlgEquiv.apply_symm_apply]
        have hΓ := (graphPlace_eq_iff hF hF (AlgHom.id Ω F)
          (graphPlace hF hF (AlgHom.id Ω F))).mp rfl
        rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply, AlgHom.id_apply]
        exact (graphResidueEquiv hF hF (AlgHom.id Ω F)).commutes x)
      have hcomp_L : PrimeCorrField.leftHom (graphPlace hF hF (AlgHom.id Ω F)) =
          eΓ.symm.toAlgHom := AlgHom.ext fun m ↦ eΓ.injective (by
        change eΓ (PrimeCorrField.leftHom (graphPlace hF hF (AlgHom.id Ω F)) m) = eΓ (eΓ.symm m)
        rw [AlgEquiv.apply_symm_apply]
        exact (graphResidueEquiv hF hF (AlgHom.id Ω F)).commutes m)
      change spanDivisorHom hF hF hL (PrimeCorrField.leftHom _) (PrimeCorrField.rightHom _) _ = _
      rw [hcomp_L, hcomp_R, spanDivisorHom_apply,
        algNormDiv_algConormDiv hF hL eΓ.symm.toAlgHom]
      have hfr1 : algFinrank eΓ.symm.toAlgHom = 1 := by
        let _ := eΓ.symm.toAlgHom.toRingHom.toAlgebra
        exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl F) eΓ.toRingEquiv
          (RingHom.ext fun m ↦ by change m = eΓ (eΓ.symm m); rw [eΓ.apply_symm_apply])).trans
            (Module.finrank_self F)
      rw [hfr1, Nat.cast_one, one_zsmul]
  rw [h1, rosatiTrace_mkDivCorr, Divisor.degree_ofPoint, graphPlace_degree,
    transposeDiv_ofPoint_nonConst, Divisor.degree_ofPoint,
    show swapNonConstPlace hF hF (graphPlace hF hF (AlgHom.id Ω F)) =
      graphPlace hF hF (AlgHom.id Ω F) by
      rw [graphPlace_eq_iff]; ext x
      have hsw := swapPrimeCorrField_leftHom hF hF (graphPlace hF hF (AlgHom.id Ω F)) x
      have hsw' := swapPrimeCorrField_rightHom hF hF (graphPlace hF hF (AlgHom.id Ω F)) x
      have hΓ := (graphPlace_eq_iff hF hF (AlgHom.id Ω F) (graphPlace hF hF (AlgHom.id Ω F))).mp
        rfl
      have hx := AlgHom.congr_fun hΓ x
      apply (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm.injective
      change (swapPrimeCorrField hF hF _).symm (PrimeCorrField.rightHom _ x) =
        (swapPrimeCorrField hF hF _).symm (PrimeCorrField.leftHom _ x)
      have h1' : (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm
          (PrimeCorrField.rightHom (swapNonConstPlace hF hF _) x) =
          PrimeCorrField.leftHom (graphPlace hF hF (AlgHom.id Ω F)) x := by
        apply (swapPrimeCorrField hF hF _).injective
        rw [AlgEquiv.apply_symm_apply]; exact hsw.symm
      have h2' : (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm
          (PrimeCorrField.leftHom (swapNonConstPlace hF hF _) x) =
          PrimeCorrField.rightHom (graphPlace hF hF (AlgHom.id Ω F)) x := by
        apply (swapPrimeCorrField hF hF _).injective
        rw [AlgEquiv.apply_symm_apply]; exact hsw'.symm
      rw [h1', h2']; exact hx.symm,
    graphPlace_degree, graphInter_ofPoint_graphPlace,
    show algFinrank (AlgHom.id Ω F) = 1 from Module.finrank_self F]
  push_cast; ring

/-- Symmetry of the diagonal intersection under transposition on non-constant divisors. -/
private theorem graphInter_id_transposeDiv_ofPoint (hF : IsFunctionField Ω F)
    [IsDomain (F ⊗[Ω] F)] (v : NonConstPlace Ω F F) :
    graphInter hF hF (AlgHom.id Ω F) (WeilDivisor.ofPoint (swapNonConstPlace hF hF v).1) =
      graphInter hF hF (AlgHom.id Ω F) (WeilDivisor.ofPoint v.1) := by
  have hΓ_swap : swapNonConstPlace hF hF (graphPlace hF hF (AlgHom.id Ω F)) =
      graphPlace hF hF (AlgHom.id Ω F) := by
    rw [graphPlace_eq_iff]; ext x
    have hsw := swapPrimeCorrField_leftHom hF hF (graphPlace hF hF (AlgHom.id Ω F)) x
    have hsw' := swapPrimeCorrField_rightHom hF hF (graphPlace hF hF (AlgHom.id Ω F)) x
    have hx := AlgHom.congr_fun
      ((graphPlace_eq_iff hF hF (AlgHom.id Ω F) (graphPlace hF hF (AlgHom.id Ω F))).mp rfl) x
    apply (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm.injective
    change (swapPrimeCorrField hF hF _).symm (PrimeCorrField.rightHom _ x) =
      (swapPrimeCorrField hF hF _).symm (PrimeCorrField.leftHom _ x)
    have h1' : (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm
        (PrimeCorrField.rightHom (swapNonConstPlace hF hF _) x) =
        PrimeCorrField.leftHom (graphPlace hF hF (AlgHom.id Ω F)) x := by
      apply (swapPrimeCorrField hF hF _).injective; rw [AlgEquiv.apply_symm_apply]; exact hsw.symm
    have h2' : (swapPrimeCorrField hF hF (graphPlace hF hF (AlgHom.id Ω F))).symm
        (PrimeCorrField.leftHom (swapNonConstPlace hF hF _) x) =
        PrimeCorrField.rightHom (graphPlace hF hF (AlgHom.id Ω F)) x := by
      apply (swapPrimeCorrField hF hF _).injective; rw [AlgEquiv.apply_symm_apply]; exact hsw'.symm
    rw [h1', h2']; exact hx.symm
  by_cases hv : v = graphPlace hF hF (AlgHom.id Ω F)
  · subst hv; rw [hΓ_swap]
  · have hv' : swapNonConstPlace hF hF v ≠ graphPlace hF hF (AlgHom.id Ω F) := fun h ↦
      hv ((swapNonConstPlace hF hF).injective (h.trans hΓ_swap.symm))
    rw [graphInter_ofPoint_nonConst_ne hF hF (AlgHom.id Ω F) hv',
      graphInter_ofPoint_nonConst_ne hF hF (AlgHom.id Ω F) hv]
    let e := swapPrimeCorrField hF hF v
    let hE := PrimeCorrField.isFunctionField v hF hF
    let hE' := PrimeCorrField.isFunctionField (swapNonConstPlace hF hF v) hF hF
    rw [← finsum_comp_equiv (Place.mapEquiv e)]
    refine finsum_congr fun w ↦ ?_
    have hresL : placeRestrictAlgHom hF hE' (PrimeCorrField.leftHom (swapNonConstPlace hF hF v))
        (Place.mapEquiv e w) = placeRestrictAlgHom hF hE (PrimeCorrField.rightHom v) w := by
      have hcomp : (PrimeCorrField.leftHom (swapNonConstPlace hF hF v)) =
          e.toAlgHom.comp (PrimeCorrField.rightHom v) :=
        AlgHom.ext fun x ↦ (swapPrimeCorrField_rightHom hF hF v x).symm
      rw [hcomp, placeRestrictAlgHom_comp hF hE hE' (PrimeCorrField.rightHom v) e.toAlgHom]
      congr 1
      refine Place.eq_of_integers_le fun y hy ↦ ?_
      have h1 : (Place.mapEquiv e w).valuation (e y) = w.valuation y := by
        rw [Place.mapEquiv_apply, Place.valuation_map, AlgEquiv.symm_apply_apply]
      let _ := e.toAlgHom.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (PrimeCorrField v) (PrimeCorrField (swapNonConstPlace hF hF v)) :=
        IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hE hE' e.toAlgHom
      have h2 := (Place.mem_integers_restrict_iff (k := Ω) (F := PrimeCorrField v)
        (Place.mapEquiv e w) y).mp hy
      rw [Place.mem_integers_iff] at h2 ⊢
      change (Place.mapEquiv e w).valuation (e y) ≤ 1 at h2
      rwa [h1] at h2
    have hresR : placeRestrictAlgHom hF hE' (PrimeCorrField.rightHom (swapNonConstPlace hF hF v))
        (Place.mapEquiv e w) = placeRestrictAlgHom hF hE (PrimeCorrField.leftHom v) w := by
      have hcomp : (PrimeCorrField.rightHom (swapNonConstPlace hF hF v)) =
          e.toAlgHom.comp (PrimeCorrField.leftHom v) :=
        AlgHom.ext fun x ↦ (swapPrimeCorrField_leftHom hF hF v x).symm
      rw [hcomp, placeRestrictAlgHom_comp hF hE hE' (PrimeCorrField.leftHom v) e.toAlgHom]
      congr 1
      refine Place.eq_of_integers_le fun y hy ↦ ?_
      have h1 : (Place.mapEquiv e w).valuation (e y) = w.valuation y := by
        rw [Place.mapEquiv_apply, Place.valuation_map, AlgEquiv.symm_apply_apply]
      let _ := e.toAlgHom.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (PrimeCorrField v) (PrimeCorrField (swapNonConstPlace hF hF v)) :=
        IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hE hE' e.toAlgHom
      have h2 := (Place.mem_integers_restrict_iff (k := Ω) (F := PrimeCorrField v)
        (Place.mapEquiv e w) y).mp hy
      rw [Place.mem_integers_iff] at h2 ⊢
      change (Place.mapEquiv e w).valuation (e y) ≤ 1 at h2
      rwa [h1] at h2
    have hid : ∀ P : Place Ω F, placeRestrictAlgHom hF hF (AlgHom.id Ω F) P = P := fun P ↦
      Place.eq_of_integers_le fun y hy ↦ by
        let _ := (AlgHom.id Ω F).toRingHom.toAlgebra
        have _ : IsScalarTower Ω F F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ := finiteDimensional_of_isFunctionField hF hF (AlgHom.id Ω F)
        exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) P y).mp hy
    by_cases hsame : placeRestrictAlgHom hF hE (PrimeCorrField.rightHom v) w =
        placeRestrictAlgHom hF hE (PrimeCorrField.leftHom v) w
    · let Q := placeRestrictAlgHom hF hE (PrimeCorrField.leftHom v) w
      obtain ⟨u, hu⟩ := Place.exists_isUniformizer Q
      have huQ : Q.ord u = 1 := Q.isUniformizer_iff_ord_eq_one.mp hu
      rw [primePlaceInter_eq_of_uniformizer hF hF (AlgHom.id Ω F) hv' (Place.mapEquiv e w)
          (by rw [hid, hresR, hresL, hsame]) (by rw [hid, hresL, hsame]; exact huQ),
        primePlaceInter_eq_of_uniformizer hF hF (AlgHom.id Ω F) hv w
          (by rw [hid, hsame]) (by rw [hid]; exact huQ)]
      rw [Place.mapEquiv_apply, Place.ord_map]
      have hmap : e.symm (PrimeCorrField.rightHom (swapNonConstPlace hF hF v) u -
          PrimeCorrField.leftHom (swapNonConstPlace hF hF v) u) =
          -(PrimeCorrField.rightHom v u - PrimeCorrField.leftHom v u) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply, map_neg, map_sub,
          ← swapPrimeCorrField_leftHom hF hF v u, ← swapPrimeCorrField_rightHom hF hF v u]
        ring
      change w.ord (e.symm (PrimeCorrField.rightHom _ u - PrimeCorrField.leftHom _ u)) = _
      rw [hmap, w.ord_neg]; rfl
    · rw [primePlaceInter_eq_zero_of_ne hF hF (AlgHom.id Ω F) (swapNonConstPlace hF hF v)
          (Place.mapEquiv e w) (by rw [hid, hresR, hresL]; exact Ne.symm hsame),
        primePlaceInter_eq_zero_of_ne hF hF (AlgHom.id Ω F) v w (by rw [hid]; exact hsame)]

/-- The Rosati trace is invariant under the Rosati involution:
`rosatiTrace (star ξ) = rosatiTrace ξ`. -/
@[simp]
theorem rosatiTrace_star (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)] (ξ : DivCorr hF) :
    rosatiTrace hF (star ξ) = rosatiTrace hF ξ := by
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hF hF ξ
  have hmk : mkDivCorr hF hF D = mkDivCorr hF hF (nonConstPart (M := F) hF D) :=
    (mkDivCorr_nonConstPart hF hF D).symm
  rw [hmk]
  let D₀ := nonConstPart (M := F) hF D
  have hstar : star (mkDivCorr hF hF D₀) = mkDivCorr hF hF (transposeDiv hF hF D₀) :=
    transpose_mkDivCorr hF hF D₀
  rw [hstar, rosatiTrace_mkDivCorr, rosatiTrace_mkDivCorr, transposeDiv_transposeDiv,
    show nonConstPart (M := F) hF D₀ = D₀ from by
      refine WeilDivisor.ext fun v ↦ ?_
      by_cases hv : v ∈ Set.range (constPlace F hF)
      · rcases hv with ⟨Q, rfl⟩; simp [D₀]
      · simp [D₀, coeff_nonConstPart_nonConst hF _ ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩]]
  have hgi : graphInter hF hF (AlgHom.id Ω F) (transposeDiv hF hF D₀) =
      graphInter hF hF (AlgHom.id Ω F) D₀ := by
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul]; congr 1
    have hv_nc : v ∉ Set.range (constPlace F hF) := fun ⟨Q, hQ⟩ ↦
      (Finsupp.mem_support_iff.mp hv) (by
        rw [← hQ]; change (nonConstPart (M := F) hF D).coeff (constPlace F hF Q) = 0
        exact coeff_nonConstPart_constPlace hF D Q)
    let vnc : NonConstPlace Ω F F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv_nc⟩
    change graphInter hF hF (AlgHom.id Ω F) (transposeDiv hF hF (WeilDivisor.ofPoint vnc.1)) =
      graphInter hF hF (AlgHom.id Ω F) (WeilDivisor.ofPoint vnc.1)
    rw [transposeDiv_ofPoint_nonConst]
    exact graphInter_id_transposeDiv_ofPoint hF vnc
  rw [hgi]; ring

end RosatiTrace

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
