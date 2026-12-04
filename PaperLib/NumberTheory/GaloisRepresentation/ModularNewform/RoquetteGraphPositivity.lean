/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGenericDivisor

/-!
# Roquette's Multiplicity Identity and Rosati Positivity on Sums of Graphs

This module completes Roquette's arithmetic Castelnuovo–Severi inequality on `ℤ`-linear
combinations of graphs `ψ = ∑ c_i • graphCorr hM hF f_i`:

1. **Exact local multiplicity identity (`localGraphInter_normCorrDiv_eq_specDiv_transpose`)**:
   `localGraphInter hMg hFg f_g P A_ψ = (specDiv hFg hMg Q₀_g (transposeDiv A_{ψ - η})).coeff P`.
2. **Global intersection identity (`graphInter_normCorrDiv_eq_qInvariant`)**:
   `graphInter hMg hFg f_g A_ψ = qInvariant hM hF P₀ (ψ - η)`.
3. **Trace-difference identity (`rosatiTrace_comp_transpose_graph_eq_qInvariant`)**:
   `rosatiTrace hMg (η^* ∘ ψ) = algFinrank f * genus Ω F + q(ψ) - q(ψ - η)`.
4. **Quadratic form identity (`two_mul_qInvariant_eq_rosatiTrace`)** and **positivity on sums of
   graphs (`rosatiTrace_pos_of_sum_graphs`)**:
   for any nonzero `ψ = ∑ c_i • graphCorr hM hF f_i`, `0 < rosatiTrace hM (ψ^* ∘ ψ)`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, 1948.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section GraphPositivity

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field M] [Algebra Ω M] [Field F] [Algebra Ω F]

/-- **Avoidance #4**: neither `Γ_{f_g}` nor `constPlace Q₀_g` lies in the support of
`normCorrDiv hM hF P₀ ψ`. -/
theorem normCorrDiv_coeff_avoidance (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    (ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let A := normCorrDiv hM hF P₀ ψ
    let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
    A.coeff (graphPlace hMg hFg (doubleMapRight (M := Kg) f)).1 = 0 ∧
      A.coeff (constPlace (DoubleField Ω Kg M) hFg Q₀g) = 0 := by
  dsimp only
  let g := genus Ω F
  let Kg := (genericStage hF g).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let A := normCorrDiv hM hF P₀ ψ
  let P₀g := constPlace Kg hM P₀
  let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
  have hB0 : (genericDivisor hF g).coeff Q₀g = 0 :=
    coeff_genericDivisor_constPlace hF g (placeRestrictAlgHom hF hM f P₀)
  have hA_nn : 0 ≤ A := normCorrDiv_nonneg hM hF P₀ ψ
  have hle_spec : ∀ v, (A.coeff v • specDiv hMg hFg P₀g (WeilDivisor.ofPoint v)).coeff Q₀g ≤
      (genericDivisor hF g).coeff Q₀g := fun v ↦ by
    rw [← specDiv_normCorrDiv_base hM hF P₀ ψ]
    change _ ≤ (specDiv hMg hFg P₀g A).coeff Q₀g
    conv_rhs =>
      rw [WeilDivisor.eq_sum_coeff_smul_ofPoint A, map_sum, weilDivisor_coeff_finset_sum]
    by_cases hv : v ∈ A.support
    · exact Finset.single_le_sum (f := fun w ↦ (specDiv hMg hFg P₀g (A.coeff w •
        WeilDivisor.ofPoint w)).coeff Q₀g) (fun w _ ↦ by
          rw [map_zsmul, WeilDivisor.coeff_zsmul]
          exact mul_nonneg (WeilDivisor.coeff_nonneg hA_nn w)
            (WeilDivisor.coeff_nonneg
              (specDiv_nonneg hMg hFg P₀g (WeilDivisor.ofPoint_nonneg w)) Q₀g))
        hv |> fun h ↦ by rwa [map_zsmul] at h
    · have h0 : A.coeff v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [h0, zero_smul, WeilDivisor.coeff_zero]
      exact Finset.sum_nonneg fun w _ ↦ by
        rw [map_zsmul, WeilDivisor.coeff_zsmul]
        exact mul_nonneg (WeilDivisor.coeff_nonneg hA_nn w)
          (WeilDivisor.coeff_nonneg
            (specDiv_nonneg hMg hFg P₀g (WeilDivisor.ofPoint_nonneg w)) Q₀g)
  refine ⟨?_, ?_⟩
  · have h1 := hle_spec (graphPlace hMg hFg (doubleMapRight (M := Kg) f)).1
    rw [specDiv_ofPoint_graphPlace,
      placeRestrictAlgHom_doubleMapRight_constPlace (K := Kg) hM hF f P₀,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one, hB0] at h1
    have hnn := WeilDivisor.coeff_nonneg hA_nn (graphPlace hMg hFg (doubleMapRight (M := Kg) f)).1
    change A.coeff _ = 0
    omega
  · have h1 := hle_spec (constPlace (DoubleField Ω Kg M) hFg Q₀g)
    rw [← constConorm_ofPoint, specDiv_constConorm, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, mul_one, hB0] at h1
    have hnn := WeilDivisor.coeff_nonneg hA_nn (constPlace (DoubleField Ω Kg M) hFg Q₀g)
    exact le_antisymm h1 hnn

private theorem exists_const_eq_of_dim_eq_one {K E : Type u} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) {D : Divisor K E} (hD : 0 ≤ D) (hdim : D.dim = 1)
    {x : E} (hx : x ∈ riemannRochSpace D) : ∃ c : K, x = algebraMap K E c := by
  have _ := finiteDimensional_riemannRochSpace hE D
  have h1 : (1 : E) ∈ riemannRochSpace D :=
    (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mpr fun P ↦ by
      rw [P.ord_one]; have := WeilDivisor.coeff_nonneg hD P; omega
  have hspan : Submodule.span K ({⟨(1 : E), h1⟩} : Set (riemannRochSpace D)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (show (⟨(1 : E), h1⟩ : riemannRochSpace D) ≠ 0 from
        fun h ↦ one_ne_zero (congrArg Subtype.val h)), ← Divisor.dim_def, hdim]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (⟨x, hx⟩ : riemannRochSpace D) ∈ _ from hspan.symm ▸ Submodule.mem_top)
  refine ⟨c, ?_⟩
  have hval := congrArg Subtype.val hc
  rw [Submodule.coe_smul, Algebra.smul_def, mul_one] at hval
  exact hval.symm

private theorem reduceAtP_includeLeft_mul {K M' F' : Type u} [Field K] [IsAlgClosed K]
    [Field M'] [Algebra K M'] [Field F'] [Algebra K F'] (hM' : IsFunctionField K M')
    [IsDomain (F' ⊗[K] M')] (P : Place K M') (a : M')
    (ha : a ∈ P.integers) (z : DoubleField K M' F')
    (hz : swapDF K M' F' z ∈ (constPlace F' hM' P).integers) :
    reduceAtP hM' P (includeLeftDF K M' F' a * z) =
      algebraMap K F' (evalAtPlace hM' P ⟨a, ha⟩) * reduceAtP hM' P z := by
  have ha_int : swapDF K M' F' (includeLeftDF K M' F' a) ∈ (constPlace F' hM' P).integers := by
    rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
    exact P.mem_integers_iff.mp ha
  rw [reduceAtP_mul hM' P ha_int hz, reduceAtP_includeLeft hM' P ⟨a, ha⟩]

private theorem reduceAtP_sub {K M' F' : Type u} [Field K] [IsAlgClosed K]
    [Field M'] [Algebra K M'] [Field F'] [Algebra K F'] (hM' : IsFunctionField K M')
    [IsDomain (F' ⊗[K] M')] (P : Place K M')
    {z₁ z₂ : DoubleField K M' F'}
    (hz₂ : swapDF K M' F' z₂ ∈ (constPlace F' hM' P).integers) :
    reduceAtP hM' P (z₁ - z₂) = reduceAtP hM' P z₁ - reduceAtP hM' P z₂ := by
  have h1 : reduceAtP hM' P (-z₂) = -reduceAtP hM' P z₂ := by
    have hmul := reduceAtP_includeLeft_mul hM' P (-1) (neg_mem (one_mem _)) z₂ hz₂
    rw [map_neg, map_one, neg_one_mul] at hmul
    have hev : evalAtPlace hM' P ⟨-1, neg_mem (one_mem _)⟩ = -1 := by
      rw [show (⟨-1, neg_mem (one_mem _)⟩ : P.integers) = -(1 : P.integers) from Subtype.ext rfl,
        map_neg, map_one]
    rw [hev, map_neg, map_one, neg_one_mul] at hmul
    exact hmul
  rw [sub_eq_add_neg, reduceAtP_add hM' P z₁ (-z₂), h1, sub_eq_add_neg]

private theorem reduceAtP_eq_zero_of_ord_pos {K M' F' : Type u} [Field K] [IsAlgClosed K]
    [Field M'] [Algebra K M'] [Field F'] [Algebra K F'] (hM' : IsFunctionField K M')
    [IsDomain (M' ⊗[K] F')] [IsDomain (F' ⊗[K] M')] (P : Place K M')
    {z : DoubleField K M' F'} (hpos : 0 < (constPlace F' hM' P).ord (swapDF K M' F' z)) :
    reduceAtP hM' P z = 0 := by
  by_cases hz : z = 0
  · subst hz
    have h0_int : swapDF K M' F' (0 : DoubleField K M' F') ∈ (constPlace F' hM' P).integers := by
      rw [map_zero]; exact zero_mem _
    have h := reduceAtP_includeLeft_mul hM' P 0 (zero_mem _) 0 h0_int
    rw [show (⟨0, zero_mem _⟩ : P.integers) = 0 from Subtype.ext rfl, map_zero, zero_mul, map_zero,
      map_zero, zero_mul] at h
    exact h
  · by_contra hne
    have hint : swapDF K M' F' z ∈ (constPlace F' hM' P).integers :=
      (constPlace F' hM' P).mem_integers_iff_ord_nonneg.mpr hpos.le
    have h0 := (reduceAtP_ne_zero_iff hM' P hint hz).mp hne
    omega

private theorem localGraphInter_constConorm_ofPoint_zero {K M' F' : Type u} [Field K]
    [IsAlgClosed K] [Field M'] [Algebra K M'] [Field F'] [Algebra K F']
    (hM' : IsFunctionField K M') (hF' : IsFunctionField K F') [IsDomain (M' ⊗[K] F')]
    (f : F' →ₐ[K] M') (P : Place K M') {Q₀ : Place K F'}
    (hne : Q₀ ≠ placeRestrictAlgHom hF' hM' f P) :
    localGraphInter hM' hF' f P (constConorm M' hF' (WeilDivisor.ofPoint Q₀)) = 0 := by
  rw [localGraphInter_constConorm]
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower K F' M' := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF' hM' f
  change (Divisor.conorm K M' (WeilDivisor.ofPoint Q₀)).coeff P = 0
  rw [Divisor.coeff_conorm]
  change (Place.ramificationIdx F' P : ℤ) *
    (WeilDivisor.ofPoint Q₀).coeff (placeRestrictAlgHom hF' hM' f P) = 0
  rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]

/-! ### 1. Roquette's Exact Local Multiplicity Identity -/

private theorem shift_props_aux {Kg Mg Fg : Type u}
    [Field Kg] [IsAlgClosed Kg] [Field Mg] [Algebra Kg Mg] [Field Fg] [Algebra Kg Fg]
    (hMg : IsFunctionField Kg Mg) (hFg : IsFunctionField Kg Fg)
    [IsDomain (Mg ⊗[Kg] Fg)] [IsDomain (Fg ⊗[Kg] Mg)]
    (fg : Fg →ₐ[Kg] Mg) (P : Place Kg Mg) (Q₀g : Place Kg Fg)
    (A A' : Divisor Mg (DoubleField Kg Mg Fg))
    (hA_nn : 0 ≤ A) (hA'_nn : 0 ≤ A')
    (hA_Q₀ : A.coeff (constPlace Mg hFg Q₀g) = 0)
    (hQQ₀ : placeRestrictAlgHom hFg hMg fg P ≠ Q₀g)
    (hDP_Q₀ : (specDiv hMg hFg P A).coeff Q₀g = 0)
    (zP : (DoubleField Kg Mg Fg)ˣ)
    (hzP_div : Divisor.principal (isFunctionField_doubleField (K := Mg) hFg) zP =
      A' - A + WeilDivisor.ofPoint (graphPlace hMg hFg fg).1 -
        constConorm Mg hFg (WeilDivisor.ofPoint Q₀g))
    (hzP_Γ : (graphPlace hMg hFg fg).1.ord zP.1 = 1)
    (hzP_Q₀ : (constPlace Mg hFg Q₀g).ord zP.1 = -1)
    (πP : Mg) (hπP_ne : πP ≠ 0) (hπP_ord : P.ord πP = 1)
    (tQ₀ : Fg) (htQ₀_ne : tQ₀ ≠ 0) (htQ₀_ord : Q₀g.ord tQ₀ = 1)
    (hwz_Q₀_int : swapDF Kg Fg Mg (includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg zP.1) ∈
      (constPlace Mg hFg Q₀g).integers)
    (hr_wz_ne : reduceAtP hFg Q₀g (includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg zP.1) ≠ 0)
    (hP_ord_wz : P.ord (reduceAtP hFg Q₀g (includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg zP.1)) =
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P)
    (h : Mg) (hh_ne : h ≠ 0) (hh_ord : P.ord h = 0) :
    ∃ hu_ne : zP.1 - includeLeftDF Kg Mg Fg h ≠ 0,
      0 ≤ Divisor.principal (isFunctionField_doubleField (K := Mg) hFg)
          (Units.mk0 (zP.1 - includeLeftDF Kg Mg Fg h) hu_ne) + A +
            constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) ∧
      (Divisor.principal (isFunctionField_doubleField (K := Mg) hFg)
          (Units.mk0 (zP.1 - includeLeftDF Kg Mg Fg h) hu_ne) + A +
            constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)).coeff (constPlace Mg hFg Q₀g) = 0 ∧
      localGraphInter hMg hFg fg P A =
        (constPlace Fg hMg P).ord (swapDF Kg Mg Fg (zP.1 - includeLeftDF Kg Mg Fg h)) +
          localGraphInter hMg hFg fg P
            (Divisor.principal (isFunctionField_doubleField (K := Mg) hFg)
              (Units.mk0 (zP.1 - includeLeftDF Kg Mg Fg h) hu_ne) + A +
                constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)) ∧
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg
        (Divisor.principal (isFunctionField_doubleField (K := Mg) hFg)
          (Units.mk0 (zP.1 - includeLeftDF Kg Mg Fg h) hu_ne) + A +
            constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)))).coeff P =
        (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P -
          (constPlace Fg hMg P).ord (swapDF Kg Mg Fg (zP.1 - includeLeftDF Kg Mg Fg h)) := by
  let hE := isFunctionField_doubleField (K := Mg) hFg
  let hEsw := isFunctionField_doubleField (K := Fg) hMg
  let Γf := graphPlace hMg hFg fg
  let w_z : DoubleField Kg Fg Mg := includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg zP.1
  let u : DoubleField Kg Mg Fg := zP.1 - includeLeftDF Kg Mg Fg h
  have hΓ_h0 : Γf.1.ord (includeLeftDF Kg Mg Fg h) = 0 := by
    rw [includeLeftDF_apply]; exact Γf.1.ord_algebraMap h
  have hΓ_val_lt : Γf.1.valuation zP.1 < Γf.1.valuation (includeLeftDF Kg Mg Fg h) := by
    rw [Γf.1.valuation_eq_exp_neg_ord zP.ne_zero,
      Γf.1.valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hh_ne), hzP_Γ, hΓ_h0,
      WithZero.exp_lt_exp]
    omega
  have hu_val_Γ : Γf.1.valuation u = Γf.1.valuation (includeLeftDF Kg Mg Fg h) := by
    have h1 : u = -(includeLeftDF Kg Mg Fg h - zP.1) := by ring
    rw [h1, Valuation.map_neg]
    exact Valuation.map_sub_eq_of_lt_left Γf.1.valuation hΓ_val_lt
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu_val_Γ
    exact (Valuation.ne_zero_iff Γf.1.valuation).mpr ((map_ne_zero _).mpr hh_ne) hu_val_Γ.symm
  have hu_Γ_ord : Γf.1.ord u = 0 := by
    rw [Γf.1.valuation_eq_exp_neg_ord hu_ne,
      Γf.1.valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hh_ne), hΓ_h0,
      WithZero.exp_inj] at hu_val_Γ
    omega
  let Eu := Divisor.principal hE (Units.mk0 u hu_ne) + A +
    constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)
  let k := (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u)
  have hEu_nn : 0 ≤ Eu := fun v ↦ by
    change 0 ≤ (Divisor.principal hE (Units.mk0 u hu_ne) + A +
      constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)).coeff v
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have hmin : min (v.ord zP.1) (v.ord (includeLeftDF Kg Mg Fg h)) ≤ v.ord u := by
      have h1 : v.valuation u ≤ max (v.valuation zP.1)
          (v.valuation (includeLeftDF Kg Mg Fg h)) :=
        v.valuation.map_sub_le (le_max_left _ _) (le_max_right _ _)
      rcases le_max_iff.mp h1 with hle | hle
      · rw [v.valuation_eq_exp_neg_ord hu_ne, v.valuation_eq_exp_neg_ord zP.ne_zero,
          WithZero.exp_le_exp] at hle
        exact (min_le_left _ _).trans (by omega)
      · rw [v.valuation_eq_exp_neg_ord hu_ne,
          v.valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hh_ne), WithZero.exp_le_exp] at hle
        exact (min_le_right _ _).trans (by omega)
    have hord_h : v.ord (includeLeftDF Kg Mg Fg h) = 0 := by
      rw [includeLeftDF_apply]; exact v.ord_algebraMap h
    have hord_zP : v.ord zP.1 =
        A'.coeff v - A.coeff v + (WeilDivisor.ofPoint Γf.1).coeff v -
          (constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)).coeff v := by
      have h1 := congrArg (fun D ↦ D.coeff v) hzP_div
      simpa [Divisor.coeff_principal] using h1
    have hA'_v := WeilDivisor.coeff_nonneg hA'_nn v
    have hA_v := WeilDivisor.coeff_nonneg hA_nn v
    have hΓ_v := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Γf.1) v
    have hQ₀_v : 0 ≤ (constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)).coeff v := by
      by_cases hv : v ∈ Set.range (constPlace Mg hFg)
      · rcases hv with ⟨Q', rfl⟩; rw [coeff_constConorm_constPlace]
        exact WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₀g) Q'
      · rw [coeff_constConorm_of_not_mem_range hFg _ hv]
    omega
  have hu_Q₀_ord : (constPlace Mg hFg Q₀g).ord u = -1 := by
    have h0 : (constPlace Mg hFg Q₀g).ord (includeLeftDF Kg Mg Fg h) = 0 := by
      rw [includeLeftDF_apply]; exact (constPlace Mg hFg Q₀g).ord_algebraMap h
    have hlt : (constPlace Mg hFg Q₀g).valuation (includeLeftDF Kg Mg Fg h) <
        (constPlace Mg hFg Q₀g).valuation zP.1 := by
      rw [(constPlace Mg hFg Q₀g).valuation_eq_exp_neg_ord ((map_ne_zero _).mpr hh_ne),
        (constPlace Mg hFg Q₀g).valuation_eq_exp_neg_ord zP.ne_zero, h0, hzP_Q₀,
        WithZero.exp_lt_exp]
      omega
    have heq := Valuation.map_sub_eq_of_lt_left (constPlace Mg hFg Q₀g).valuation hlt
    rw [(constPlace Mg hFg Q₀g).valuation_eq_exp_neg_ord hu_ne,
      (constPlace Mg hFg Q₀g).valuation_eq_exp_neg_ord zP.ne_zero, hzP_Q₀,
      WithZero.exp_inj] at heq
    omega
  have hEu_Q₀ : Eu.coeff (constPlace Mg hFg Q₀g) = 0 := by
    simp only [Eu, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, hu_Q₀_ord,
      hA_Q₀, coeff_constConorm_constPlace, WeilDivisor.coeff_ofPoint_self]
    ring
  have hlgi_u : localGraphInter hMg hFg fg P A = k + localGraphInter hMg hFg fg P Eu := by
    have hprin := localGraphInter_principal hMg hFg fg P (Units.mk0 u hu_ne) hu_Γ_ord
    dsimp only at hprin
    have hdiv_u : Divisor.principal hE (Units.mk0 u hu_ne) =
        Eu - A - constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) := by simp only [Eu]; abel
    have hlgi_Q₀ : localGraphInter hMg hFg fg P
        (constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)) = 0 :=
      localGraphInter_constConorm_ofPoint_zero hMg hFg fg P hQQ₀.symm
    have hev_u : evalAtGraph hMg hFg fg ⟨u, Γf.1.mem_integers_iff_ord_nonneg.mpr hu_Γ_ord.ge⟩ =
        -h := by
      change Γf.1.ord zP.1 = 1 at hzP_Γ
      have hz_int : zP.1 ∈ Γf.1.integers :=
        Γf.1.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hh_int : includeLeftDF Kg Mg Fg h ∈ Γf.1.integers :=
        Γf.1.algebraMap_mem_integers h
      have hev_z : evalAtGraph hMg hFg fg ⟨zP.1, hz_int⟩ = 0 :=
        (evalAtGraph_eq_zero_iff hMg hFg fg ⟨_, hz_int⟩).mpr
          ((Γf.1.valuation_lt_one_iff_ord_pos zP.ne_zero).mpr (by omega))
      have hsub : (⟨u, Γf.1.mem_integers_iff_ord_nonneg.mpr hu_Γ_ord.ge⟩ : Γf.1.integers) =
          ⟨zP.1, hz_int⟩ - ⟨includeLeftDF Kg Mg Fg h, hh_int⟩ :=
        Subtype.ext rfl
      rw [hsub, map_sub, hev_z, evalAtGraph_includeLeft, zero_sub]
    rw [hdiv_u, map_sub, map_sub, hlgi_Q₀, sub_zero] at hprin
    change localGraphInter hMg hFg fg P Eu - localGraphInter hMg hFg fg P A + k =
      P.ord (evalAtGraph hMg hFg fg ⟨u, Γf.1.mem_integers_iff_ord_nonneg.mpr hu_Γ_ord.ge⟩) at hprin
    rw [hev_u, P.ord_neg, hh_ord] at hprin
    omega
  have htr_Eu : (specDiv hFg hMg Q₀g (transposeDiv hMg hFg Eu)).coeff P =
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P - k := by
    let u_s : DoubleField Kg Mg Fg := includeLeftDF Kg Mg Fg (πP ^ (-k)) * u
    have hus_ne : u_s ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) hu_ne
    let w_u : DoubleField Kg Fg Mg := includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg u_s
    have hwu_ne : w_u ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr htQ₀_ne) ((map_ne_zero _).mpr hus_ne)
    have hwu_Q₀_ord : (constPlace Mg hFg Q₀g).ord (swapDF Kg Fg Mg w_u) = 0 := by
      have hsw : swapDF Kg Fg Mg w_u = includeRightDF Kg Mg Fg tQ₀ * u_s := by
        simp only [w_u, map_mul, swapDF_includeLeft]
        congr 1; rw [← swapDF_symm]; exact (swapDF Kg Mg Fg).symm_apply_apply _
      rw [hsw, (constPlace Mg hFg Q₀g).ord_mul ((map_ne_zero _).mpr htQ₀_ne) hus_ne,
        constPlace_ord_includeRight, htQ₀_ord,
        (constPlace Mg hFg Q₀g).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) hu_ne,
        includeLeftDF_apply, (constPlace Mg hFg Q₀g).ord_algebraMap (πP ^ (-k)), hu_Q₀_ord]
      ring
    have hwu_Q₀_int : swapDF Kg Fg Mg w_u ∈ (constPlace Mg hFg Q₀g).integers :=
      (constPlace Mg hFg Q₀g).mem_integers_iff_ord_nonneg.mpr hwu_Q₀_ord.ge
    have hr_wu_ne : reduceAtP hFg Q₀g w_u ≠ 0 :=
      (reduceAtP_ne_zero_iff hFg Q₀g hwu_Q₀_int hwu_ne).mpr hwu_Q₀_ord
    have hred_wu : reduceAtP hFg Q₀g w_u = πP ^ (-k) * reduceAtP hFg Q₀g w_z := by
      let err : DoubleField Kg Fg Mg :=
        includeLeftDF Kg Fg Mg tQ₀ * includeRightDF Kg Fg Mg (πP ^ (-k) * h)
      have hdecomp : w_u = includeRightDF Kg Fg Mg (πP ^ (-k)) * w_z - err := by
        simp only [w_u, w_z, u_s, u, err, map_mul, map_sub, swapDF_includeLeft]
        ring
      have hπ_int : swapDF Kg Fg Mg (includeRightDF Kg Fg Mg (πP ^ (-k))) ∈
          (constPlace Mg hFg Q₀g).integers := by
        rw [swapDF_includeRight, includeLeftDF_apply]
        exact (constPlace Mg hFg Q₀g).algebraMap_mem_integers (πP ^ (-k))
      have herr_ord : 0 < (constPlace Mg hFg Q₀g).ord (swapDF Kg Fg Mg err) := by
        have hsw : swapDF Kg Fg Mg err =
            includeRightDF Kg Mg Fg tQ₀ * includeLeftDF Kg Mg Fg (πP ^ (-k) * h) := by
          simp only [err, map_mul, swapDF_includeLeft, swapDF_includeRight]
        rw [hsw, (constPlace Mg hFg Q₀g).ord_mul ((map_ne_zero _).mpr htQ₀_ne)
            ((map_ne_zero _).mpr (mul_ne_zero (zpow_ne_zero _ hπP_ne) hh_ne)),
          constPlace_ord_includeRight, htQ₀_ord, includeLeftDF_apply,
          (constPlace Mg hFg Q₀g).ord_algebraMap (πP ^ (-k) * h)]
        omega
      have herr_int : swapDF Kg Fg Mg err ∈ (constPlace Mg hFg Q₀g).integers :=
        (constPlace Mg hFg Q₀g).mem_integers_iff_ord_nonneg.mpr herr_ord.le
      rw [hdecomp, reduceAtP_sub hFg Q₀g herr_int,
        reduceAtP_eq_zero_of_ord_pos hFg Q₀g herr_ord, sub_zero,
        reduceAtP_mul hFg Q₀g hπ_int hwz_Q₀_int, reduceAtP_includeRight]
    have hdiv_wu : Divisor.principal hEsw (Units.mk0 w_u hwu_ne) =
        Divisor.principal hEsw (Units.map (swapDF Kg Mg Fg : _ →* _) (Units.mk0 u_s hus_ne)) := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.coe_map,
        MonoidHom.coe_ofClass, Units.val_mk0, v.ord_mul ((map_ne_zero _).mpr htQ₀_ne)
          ((map_ne_zero _).mpr hus_ne), includeLeftDF_apply,
        v.ord_algebraMap tQ₀, zero_add]
    have hdiv_us : Divisor.principal hE (Units.mk0 u_s hus_ne) =
        Divisor.principal hE (Units.mk0 u hu_ne) := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.val_mk0,
        v.ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) hu_ne, includeLeftDF_apply,
        v.ord_algebraMap (πP ^ (-k)), zero_add]
    have hnc_wu : nonConstPart (M := Fg) hMg (Divisor.principal hEsw (Units.mk0 w_u hwu_ne)) =
        transposeDiv hMg hFg Eu - transposeDiv hMg hFg A := by
      rw [hdiv_wu, ← transposeDiv_principal hMg hFg (Units.mk0 u_s hus_ne), hdiv_us,
        show Divisor.principal hE (Units.mk0 u hu_ne) =
          Eu - A - constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) from by simp only [Eu]; abel,
        map_sub, map_sub, transposeDiv_constConorm, sub_zero]
    have hcp_wu : (constPart (M := Fg) hMg
        (Divisor.principal hEsw (Units.mk0 w_u hwu_ne))).coeff P = 0 := by
      rw [coeff_constPart, hdiv_wu, Divisor.coeff_principal, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_mk0]
      simp only [u_s, map_mul, swapDF_includeLeft]
      rw [(constPlace Fg hMg P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne))
          ((map_ne_zero _).mpr hu_ne),
        constPlace_ord_includeRight, P.ord_zpow πP (-k), hπP_ord]
      dsimp only [k]; ring
    have hsp := specDiv_principal hFg hMg Q₀g w_u hwu_ne hwu_Q₀_int hr_wu_ne
    have hcoeff := congrArg (fun D : Divisor Kg Mg ↦ D.coeff P) hsp
    rw [← constConorm_constPart_add_nonConstPart hMg
        (Divisor.principal hEsw (Units.mk0 w_u hwu_ne)),
      map_add, specDiv_constConorm, hnc_wu, map_sub, WeilDivisor.coeff_add,
      WeilDivisor.coeff_sub, hcp_wu, zero_add, Divisor.coeff_principal, Units.val_mk0,
      hred_wu, P.ord_mul (zpow_ne_zero _ hπP_ne) hr_wz_ne, P.ord_zpow πP (-k), hπP_ord,
      hP_ord_wz] at hcoeff
    have hA_tr0 : (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A)).coeff P = 0 :=
      (specDiv_transposeDiv_coeff_eq_zero_iff hMg hFg hA_nn P Q₀g hA_Q₀).mpr hDP_Q₀
    rw [hA_tr0, sub_zero] at hcoeff
    linarith
  exact ⟨hu_ne, hEu_nn, hEu_Q₀, hlgi_u, htr_Eu⟩

private theorem localGraphInter_eq_specDiv_transpose_aux {Kg Mg Fg : Type u}
    [Field Kg] [IsAlgClosed Kg] [Field Mg] [Algebra Kg Mg] [Field Fg] [Algebra Kg Fg]
    (hMg : IsFunctionField Kg Mg) (hFg : IsFunctionField Kg Fg)
    [IsDomain (Mg ⊗[Kg] Fg)] [IsDomain (Fg ⊗[Kg] Mg)]
    (fg : Fg →ₐ[Kg] Mg) (P₀g P : Place Kg Mg) (Q₀g : Place Kg Fg)
    (hQ₀g : placeRestrictAlgHom hFg hMg fg P₀g = Q₀g)
    (A A' : Divisor Mg (DoubleField Kg Mg Fg))
    (hA_nn : 0 ≤ A) (hA'_nn : 0 ≤ A')
    {ψ : DivCorrHom hMg hFg} (hmkA : mkDivCorr hMg hFg A = ψ)
    (hmkA' : mkDivCorr hMg hFg A' = ψ - graphCorr hMg hFg fg)
    {B₀ : Divisor Kg Fg} (hspecA : specDiv hMg hFg P₀g A = B₀)
    (hspecA' : specDiv hMg hFg P₀g A' = B₀)
    (hA_Γ : A.coeff (graphPlace hMg hFg fg).1 = 0)
    (hA_Q₀ : A.coeff (constPlace Mg hFg Q₀g) = 0)
    (hA'_Γ : A'.coeff (graphPlace hMg hFg fg).1 = 0)
    (hA'_Q₀ : A'.coeff (constPlace Mg hFg Q₀g) = 0)
    (hdim_DP : (specDiv hMg hFg P A).dim = 1)
    (hdim_DP' : (specDiv hMg hFg P A').dim = 1)
    (havoid_eq_A : placeRestrictAlgHom hFg hMg fg P = Q₀g → (specDiv hMg hFg P A).coeff Q₀g = 0)
    (havoid_eq_A' : placeRestrictAlgHom hFg hMg fg P = Q₀g →
      (specDiv hMg hFg P A').coeff Q₀g = 0)
    (havoid_both_A : placeRestrictAlgHom hFg hMg fg P ≠ Q₀g →
      ¬(1 ≤ (specDiv hMg hFg P A).coeff (placeRestrictAlgHom hFg hMg fg P) ∧
        1 ≤ (specDiv hMg hFg P A).coeff Q₀g)) :
    localGraphInter hMg hFg fg P A =
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P := by
  classical
  have hmk0 : mkDivCorr hMg hFg (A' - A + WeilDivisor.ofPoint (graphPlace hMg hFg fg).1) = 0 := by
    rw [map_add, map_sub, hmkA', hmkA, ← graphCorr_def]; abel
  have hspec_eq : specDiv hMg hFg P₀g A' = specDiv hMg hFg P₀g A := hspecA'.trans hspecA.symm
  let hE := isFunctionField_doubleField (K := Mg) hFg
  let hEsw := isFunctionField_doubleField (K := Fg) hMg
  let Γf := graphPlace hMg hFg fg
  let Q := placeRestrictAlgHom hFg hMg fg P
  let DP := specDiv hMg hFg P A
  let DP' := specDiv hMg hFg P A'
  have hDP_nn : 0 ≤ DP := specDiv_nonneg hMg hFg P hA_nn
  have hDP'_nn : 0 ≤ DP' := specDiv_nonneg hMg hFg P hA'_nn
  -- Construct `zP` with `div zP = A' - A + Γf - constConorm Q₀g` and `ord_{P}(swapDF zP) = 0`.
  have hzP_exists : ∃ zP : (DoubleField Kg Mg Fg)ˣ,
      Divisor.principal hE zP =
        A' - A + WeilDivisor.ofPoint Γf.1 - constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) ∧
      (constPlace Fg hMg P).ord (swapDF Kg Mg Fg zP.1) = 0 := by
    obtain ⟨u, C, huC⟩ := (mem_trivialDivSubgroup_iff hMg hFg _).mp
      ((mkDivCorr_eq_zero_iff hMg hFg _).mp hmk0)
    obtain ⟨π₀, hπ₀_ne, hπ₀_ord⟩ := P₀g.exists_ne_zero_ord_eq 1
    let m₀ : ℤ := (constPlace Fg hMg P₀g).ord (swapDF Kg Mg Fg u.1)
    let u₀ : (DoubleField Kg Mg Fg)ˣ :=
      Units.mk0 (includeLeftDF Kg Mg Fg (π₀ ^ (-m₀)) * u.1)
        (mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπ₀_ne)) u.ne_zero)
    have hu₀_div : Divisor.principal hE u₀ = Divisor.principal hE u := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, v.ord_mul
        ((map_ne_zero _).mpr (zpow_ne_zero _ hπ₀_ne)) u.ne_zero, includeLeftDF_apply,
        v.ord_algebraMap (π₀ ^ (-m₀)), zero_add]
    have hu₀_ord : (constPlace Fg hMg P₀g).ord (swapDF Kg Mg Fg u₀.1) = 0 := by
      rw [Units.val_mk0, map_mul, swapDF_includeLeft,
        (constPlace Fg hMg P₀g).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπ₀_ne))
          ((map_ne_zero _).mpr u.ne_zero),
        constPlace_ord_includeRight, P₀g.ord_zpow π₀ (-m₀), hπ₀_ord]
      dsimp only [m₀]; ring
    have hu₀_int : swapDF Kg Mg Fg u₀.1 ∈ (constPlace Fg hMg P₀g).integers :=
      (constPlace Fg hMg P₀g).mem_integers_iff_ord_nonneg.mpr hu₀_ord.ge
    have hr₀_ne : reduceAtP hMg P₀g u₀.1 ≠ 0 :=
      (reduceAtP_ne_zero_iff hMg P₀g hu₀_int u₀.ne_zero).mpr hu₀_ord
    have hsp_u₀ : specDiv hMg hFg P₀g (Divisor.principal hE u₀) =
        Divisor.principal hFg (Units.mk0 (reduceAtP hMg P₀g u₀.1) hr₀_ne) := by
      have hsp := specDiv_principal hMg hFg P₀g u₀.1 u₀.ne_zero hu₀_int hr₀_ne
      rwa [show Units.mk0 u₀.1 u₀.ne_zero = u₀ from Units.ext rfl] at hsp
    have hsp0 := congrArg (specDiv hMg hFg P₀g) huC
    rw [map_add, map_sub, hspec_eq, sub_self, zero_add, specDiv_ofPoint_graphPlace, hQ₀g,
      ← hu₀_div, map_add, hsp_u₀, specDiv_constConorm] at hsp0
    let z₀ : (DoubleField Kg Mg Fg)ˣ :=
      u₀ * (Units.map (includeRightDF Kg Mg Fg).toRingHom.toMonoidHom
        (Units.mk0 (reduceAtP hMg P₀g u₀.1) hr₀_ne))⁻¹
    have hz₀_div : Divisor.principal hE z₀ =
        A' - A + WeilDivisor.ofPoint Γf.1 - constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) := by
      have hC : C = WeilDivisor.ofPoint Q₀g - Divisor.principal hFg
          (Units.mk0 (reduceAtP hMg P₀g u₀.1) hr₀_ne) :=
        eq_sub_of_add_eq' hsp0.symm
      rw [huC, ← hu₀_div, hC, map_sub, constConorm_principal, Divisor.principal_mul,
        Divisor.principal_inv]; abel
    obtain ⟨πP, hπP_ne, hπP_ord⟩ := P.exists_ne_zero_ord_eq 1
    let mP : ℤ := (constPlace Fg hMg P).ord (swapDF Kg Mg Fg z₀.1)
    let zP : (DoubleField Kg Mg Fg)ˣ :=
      Units.mk0 (includeLeftDF Kg Mg Fg (πP ^ (-mP)) * z₀.1)
        (mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) z₀.ne_zero)
    refine ⟨zP, ?_, ?_⟩
    · rw [← hz₀_div]
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, v.ord_mul
        ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) z₀.ne_zero, includeLeftDF_apply,
        v.ord_algebraMap (πP ^ (-mP)), zero_add]
    · rw [Units.val_mk0, map_mul, swapDF_includeLeft,
        (constPlace Fg hMg P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne))
          ((map_ne_zero _).mpr z₀.ne_zero),
        constPlace_ord_includeRight, P.ord_zpow πP (-mP), hπP_ord]
      dsimp only [mP]; ring
  obtain ⟨zP, hzP_div, hzP_ord⟩ := hzP_exists
  have hzP_int : swapDF Kg Mg Fg zP.1 ∈ (constPlace Fg hMg P).integers :=
    (constPlace Fg hMg P).mem_integers_iff_ord_nonneg.mpr hzP_ord.ge
  let rP : Fg := reduceAtP hMg P zP.1
  have hrP_ne : rP ≠ 0 := (reduceAtP_ne_zero_iff hMg P hzP_int zP.ne_zero).mpr hzP_ord
  have hrP_div : Divisor.principal hFg (Units.mk0 rP hrP_ne) =
      DP' - DP + WeilDivisor.ofPoint Q - WeilDivisor.ofPoint Q₀g := by
    have hsp_zP : specDiv hMg hFg P (Divisor.principal hE zP) =
        Divisor.principal hFg (Units.mk0 rP hrP_ne) := by
      have hsp := specDiv_principal hMg hFg P zP.1 zP.ne_zero hzP_int hrP_ne
      rwa [show Units.mk0 zP.1 zP.ne_zero = zP from Units.ext rfl] at hsp
    have h1 := congrArg (specDiv hMg hFg P) hzP_div
    rw [hsp_zP, map_sub, map_add, map_sub, specDiv_ofPoint_graphPlace, specDiv_constConorm] at h1
    exact h1
  -- Case split on whether `Q` lies in the support of `DP`.
  by_cases hQ_supp : DP.coeff Q = 0
  · have hLHS : localGraphInter hMg hFg fg P A = 0 :=
      localGraphInter_eq_zero_of_specDiv_coeff_zero hMg hFg fg P hA_nn hQ_supp
    have hDP'_Q₀ : DP'.coeff Q₀g = 0 := by
      by_cases hQQ₀ : Q = Q₀g
      · exact havoid_eq_A' hQQ₀
      · by_contra hne0
        have hpos : 1 ≤ DP'.coeff Q₀g := by have := WeilDivisor.coeff_nonneg hDP'_nn Q₀g; omega
        let E := DP' - WeilDivisor.ofPoint Q₀g + WeilDivisor.ofPoint Q
        have hE_nn : 0 ≤ E := fun v ↦ by
          change 0 ≤ (DP' - WeilDivisor.ofPoint Q₀g + WeilDivisor.ofPoint Q).coeff v
          rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub]
          by_cases hv : v = Q₀g
          · subst v; rw [WeilDivisor.coeff_ofPoint_self]
            have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q) Q₀g; omega
          · rw [WeilDivisor.coeff_ofPoint_of_ne hv]
            have := WeilDivisor.coeff_nonneg hDP'_nn v
            have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q) v; omega
        have hE_eq : E = DP + Divisor.principal hFg (Units.mk0 rP hrP_ne) := by
          rw [hrP_div]; simp only [E]; abel
        have hEDP : E = DP :=
          eq_of_nonneg_of_principal_add_of_dim_eq_one hFg hDP_nn hE_nn hdim_DP hE_eq
        have hQ_pos : 1 ≤ E.coeff Q := by
          simp only [E, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQQ₀]
          have := WeilDivisor.coeff_nonneg hDP'_nn Q; omega
        rw [hEDP, hQ_supp] at hQ_pos; omega
    have hRHS : (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P = 0 :=
      (specDiv_transposeDiv_coeff_eq_zero_iff hMg hFg hA'_nn P Q₀g hA'_Q₀).mpr hDP'_Q₀
    rw [hLHS, hRHS]
  · have hQ_pos : 1 ≤ DP.coeff Q := by have := WeilDivisor.coeff_nonneg hDP_nn Q; omega
    have hQQ₀ : Q ≠ Q₀g := fun heq ↦ by
      have h0 := havoid_eq_A heq
      rw [← heq] at h0; exact hQ_supp h0
    have hDP_Q₀ : DP.coeff Q₀g = 0 := by
      have hnot := havoid_both_A hQQ₀
      by_contra hne0
      have h1 : 1 ≤ DP.coeff Q₀g := by have := WeilDivisor.coeff_nonneg hDP_nn Q₀g; omega
      exact hnot ⟨hQ_pos, h1⟩
    have hDP'_eq : DP' = DP - WeilDivisor.ofPoint Q + WeilDivisor.ofPoint Q₀g := by
      let E := DP - WeilDivisor.ofPoint Q + WeilDivisor.ofPoint Q₀g
      have hE_nn : 0 ≤ E := fun v ↦ by
        change 0 ≤ (DP - WeilDivisor.ofPoint Q + WeilDivisor.ofPoint Q₀g).coeff v
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub]
        by_cases hv : v = Q
        · subst v; rw [WeilDivisor.coeff_ofPoint_self]
          have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₀g) Q; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hv]
          have := WeilDivisor.coeff_nonneg hDP_nn v
          have := WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg Q₀g) v; omega
      have hE_eq : E = DP' + Divisor.principal hFg (Units.mk0 rP hrP_ne)⁻¹ := by
        rw [Divisor.principal_inv, hrP_div]; simp only [E]; abel
      exact (eq_of_nonneg_of_principal_add_of_dim_eq_one hFg hDP'_nn hE_nn hdim_DP' hE_eq).symm
    have hrP_div0 : Divisor.principal hFg (Units.mk0 rP hrP_ne) = 0 := by
      rw [hrP_div, hDP'_eq]; abel
    have hrP_mem0 : rP ∈ riemannRochSpace (0 : Divisor Kg Fg) := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hrP_ne]
      intro v
      have h1 := congrArg (fun D : Divisor Kg Fg ↦ D.coeff v) hrP_div0
      rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zero] at h1
      rw [WeilDivisor.coeff_zero]
      omega
    obtain ⟨c₀, hc₀⟩ := exists_const_eq_of_dim_eq_one hFg (le_refl 0)
      (Divisor.dim_zero_of_isIntegrallyClosedIn hFg isIntegrallyClosedIn_of_isAlgClosed) hrP_mem0
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hrP_ne (by rw [hc₀, h0, map_zero])
    -- Uniformizers `πP` at `P` and `tQ₀` at `Q₀g`.
    obtain ⟨πP, hπP_ne, hπP_ord⟩ := P.exists_ne_zero_ord_eq 1
    obtain ⟨tQ₀, htQ₀_ne, htQ₀_ord⟩ := Q₀g.exists_ne_zero_ord_eq 1
    -- Orders of `zP` at `Γf` and `constPlace Q₀g`.
    have hzP_Γ : Γf.1.ord zP.1 = 1 := by
      have h1 := congrArg (fun D ↦ D.coeff Γf.1) hzP_div
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
        WeilDivisor.coeff_sub, hA'_Γ, hA_Γ, WeilDivisor.coeff_ofPoint_self,
        coeff_constConorm_of_not_mem_range hFg _ ((mem_nonConstPlace_iff hFg Γf.1).mp Γf.2)] at h1
      omega
    have hzP_Q₀ : (constPlace Mg hFg Q₀g).ord zP.1 = -1 := by
      have h1 := congrArg (fun D ↦ D.coeff (constPlace Mg hFg Q₀g)) hzP_div
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
        WeilDivisor.coeff_sub, hA'_Q₀, hA_Q₀,
        WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦
          ((mem_nonConstPlace_iff hFg Γf.1).mp Γf.2) ⟨Q₀g, heq⟩),
        coeff_constConorm_constPlace, WeilDivisor.coeff_ofPoint_self] at h1
      omega
    -- Auxiliary `w_z = includeLeftDF tQ₀ * swapDF zP` in `DoubleField Kg Fg Mg`.
    let w_z : DoubleField Kg Fg Mg := includeLeftDF Kg Fg Mg tQ₀ * swapDF Kg Mg Fg zP.1
    have hwz_ne : w_z ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr htQ₀_ne) ((map_ne_zero _).mpr zP.ne_zero)
    have hwz_Q₀_ord : (constPlace Mg hFg Q₀g).ord (swapDF Kg Fg Mg w_z) = 0 := by
      have hsw : swapDF Kg Fg Mg w_z = includeRightDF Kg Mg Fg tQ₀ * zP.1 := by
        simp only [w_z, map_mul, swapDF_includeLeft]
        congr 1; rw [← swapDF_symm]; exact (swapDF Kg Mg Fg).symm_apply_apply _
      rw [hsw, (constPlace Mg hFg Q₀g).ord_mul ((map_ne_zero _).mpr htQ₀_ne) zP.ne_zero,
        constPlace_ord_includeRight, htQ₀_ord, hzP_Q₀]
      ring
    have hwz_Q₀_int : swapDF Kg Fg Mg w_z ∈ (constPlace Mg hFg Q₀g).integers :=
      (constPlace Mg hFg Q₀g).mem_integers_iff_ord_nonneg.mpr hwz_Q₀_ord.ge
    have hr_wz_ne : reduceAtP hFg Q₀g w_z ≠ 0 :=
      (reduceAtP_ne_zero_iff hFg Q₀g hwz_Q₀_int hwz_ne).mpr hwz_Q₀_ord
    have hP_ord_wz : P.ord (reduceAtP hFg Q₀g w_z) =
        (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P := by
      have hdiv_wz : Divisor.principal hEsw (Units.mk0 w_z hwz_ne) =
          Divisor.principal hEsw (Units.map (swapDF Kg Mg Fg : _ →* _) zP) := by
        refine WeilDivisor.ext fun v ↦ ?_
        rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.coe_map,
          MonoidHom.coe_ofClass, v.ord_mul ((map_ne_zero _).mpr htQ₀_ne)
            ((map_ne_zero _).mpr zP.ne_zero), includeLeftDF_apply,
          v.ord_algebraMap tQ₀, zero_add]
      have hnc_wz : nonConstPart (M := Fg) hMg (Divisor.principal hEsw (Units.mk0 w_z hwz_ne)) =
          transposeDiv hMg hFg A' - transposeDiv hMg hFg A +
            transposeDiv hMg hFg (WeilDivisor.ofPoint Γf.1) := by
        rw [hdiv_wz, ← transposeDiv_principal hMg hFg zP, hzP_div, map_sub, map_add, map_sub,
          transposeDiv_constConorm, sub_zero]
      have hcp_wz : (constPart (M := Fg) hMg (Divisor.principal hEsw (Units.mk0 w_z hwz_ne))).coeff
          P = 0 := by
        rw [coeff_constPart, hdiv_wz, Divisor.coeff_principal, Units.coe_map, MonoidHom.coe_ofClass]
        exact hzP_ord
      have hsp := specDiv_principal hFg hMg Q₀g w_z hwz_ne hwz_Q₀_int hr_wz_ne
      have hcoeff := congrArg (fun D : Divisor Kg Mg ↦ D.coeff P) hsp
      rw [← constConorm_constPart_add_nonConstPart hMg
          (Divisor.principal hEsw (Units.mk0 w_z hwz_ne)),
        map_add, specDiv_constConorm, hnc_wz, map_add, map_sub, WeilDivisor.coeff_add,
        WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hcp_wz, zero_add,
        Divisor.coeff_principal, Units.val_mk0] at hcoeff
      have hA_tr0 : (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A)).coeff P = 0 :=
        (specDiv_transposeDiv_coeff_eq_zero_iff hMg hFg hA_nn P Q₀g hA_Q₀).mpr hDP_Q₀
      have hΓ_tr0 :
          (specDiv hFg hMg Q₀g (transposeDiv hMg hFg (WeilDivisor.ofPoint Γf.1))).coeff P = 0 := by
        refine (specDiv_transposeDiv_coeff_eq_zero_iff hMg hFg (WeilDivisor.ofPoint_nonneg _) P Q₀g
          ?_).mpr ?_
        · exact WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦
            ((mem_nonConstPlace_iff hFg Γf.1).mp Γf.2) ⟨Q₀g, heq⟩)
        · rw [specDiv_ofPoint_graphPlace]
          exact WeilDivisor.coeff_ofPoint_of_ne hQQ₀.symm
      rw [hA_tr0, hΓ_tr0, sub_zero, add_zero] at hcoeff
      exact hcoeff.symm
    -- Maximize `k` over `1 ≤ k ≤ M₀ := ((specDiv Q₀g A'^*).coeff P).toNat`.
    let M₀ : ℕ := ((specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P).toNat
    have hM₀_eq : (M₀ : ℤ) = (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P :=
      Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg
        (specDiv_nonneg hFg hMg Q₀g (transposeDiv_nonneg hMg hFg hA'_nn)) P)
    let pred : ℕ → Prop := fun m ↦ ∃ h : Mg, h ≠ 0 ∧ P.ord h = 0 ∧
      (m : ℤ) ≤ (constPlace Fg hMg P).ord (swapDF Kg Mg Fg (zP.1 - includeLeftDF Kg Mg Fg h))
    have hpred1 : pred 1 := by
      refine ⟨algebraMap Kg Mg c₀, (map_ne_zero _).mpr hc₀_ne, P.ord_algebraMap c₀, ?_⟩
      let u₀ : DoubleField Kg Mg Fg := zP.1 - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₀)
      obtain ⟨hu₀_ne, _, _, _, _⟩ := shift_props_aux hMg hFg fg P Q₀g A A' hA_nn hA'_nn hA_Q₀ hQQ₀
        hDP_Q₀ zP hzP_div hzP_Γ hzP_Q₀ πP hπP_ne hπP_ord tQ₀ htQ₀_ne htQ₀_ord hwz_Q₀_int hr_wz_ne
        hP_ord_wz (algebraMap Kg Mg c₀) ((map_ne_zero _).mpr hc₀_ne) (P.ord_algebraMap c₀)
      have hc₀_int : swapDF Kg Mg Fg (includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₀)) ∈
          (constPlace Fg hMg P).integers := by
        rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
        exact P.mem_integers_iff.mp (P.algebraMap_mem_integers c₀)
      have hu₀_int : swapDF Kg Mg Fg u₀ ∈ (constPlace Fg hMg P).integers := by
        rw [map_sub]; exact sub_mem hzP_int hc₀_int
      have hred0 : reduceAtP hMg P u₀ = 0 := by
        rw [reduceAtP_sub hMg P hc₀_int,
          reduceAtP_includeLeft hMg P ⟨algebraMap Kg Mg c₀, P.algebraMap_mem_integers c₀⟩,
          show (⟨algebraMap Kg Mg c₀, P.algebraMap_mem_integers c₀⟩ : P.integers) =
            algebraMap Kg P.integers c₀ from Subtype.ext rfl,
          evalAtPlace_algebraMap]
        change rP - algebraMap Kg Fg c₀ = 0
        rw [hc₀, sub_self]
      have hord_nn : 0 ≤ (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u₀) :=
        (constPlace Fg hMg P).mem_integers_iff_ord_nonneg.mp hu₀_int
      have hord_ne0 : (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u₀) ≠ 0 := fun h0 ↦
        (reduceAtP_ne_zero_iff hMg P hu₀_int hu₀_ne).mpr h0 hred0
      change (1 : ℤ) ≤ (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u₀)
      omega
    have hpred_le : ∀ m, pred m → m ≤ M₀ := fun m ⟨h, hh_ne, hh, hm⟩ ↦ by
      obtain ⟨hu_ne, hEu_nn, _, _, htr_Eu⟩ := shift_props_aux hMg hFg fg P Q₀g A A' hA_nn hA'_nn
        hA_Q₀ hQQ₀ hDP_Q₀ zP hzP_div hzP_Γ hzP_Q₀ πP hπP_ne hπP_ord tQ₀ htQ₀_ne htQ₀_ord
        hwz_Q₀_int hr_wz_ne hP_ord_wz h hh_ne hh
      have hnn := WeilDivisor.coeff_nonneg
        (specDiv_nonneg hFg hMg Q₀g (transposeDiv_nonneg hMg hFg hEu_nn)) P
      omega
    let k_max : ℕ := Nat.findGreatest pred M₀
    have hk_pred : pred k_max :=
      Nat.findGreatest_spec (m := 1) (hpred_le 1 hpred1) hpred1
    have hk_ge1 : 1 ≤ k_max :=
      Nat.le_findGreatest (hpred_le 1 hpred1) hpred1
    have hk_max : ∀ m, pred m → m ≤ k_max := fun m hm ↦
      Nat.le_findGreatest (hpred_le m hm) hm
    obtain ⟨h, hh_ne, hh_ord, hk_le⟩ := hk_pred
    obtain ⟨hu_ne, hEu_nn, hEu_Q₀, hlgi_u, htr_Eu⟩ := shift_props_aux hMg hFg fg P Q₀g A A' hA_nn
      hA'_nn hA_Q₀ hQQ₀ hDP_Q₀ zP hzP_div hzP_Γ hzP_Q₀ πP hπP_ne hπP_ord tQ₀ htQ₀_ne htQ₀_ord
      hwz_Q₀_int hr_wz_ne hP_ord_wz h hh_ne hh_ord
    let u : DoubleField Kg Mg Fg := zP.1 - includeLeftDF Kg Mg Fg h
    let Eu := Divisor.principal hE (Units.mk0 u hu_ne) + A +
      constConorm Mg hFg (WeilDivisor.ofPoint Q₀g)
    let k : ℤ := (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u)
    change (k_max : ℤ) ≤ k at hk_le
    change 0 ≤ Eu at hEu_nn
    change Eu.coeff (constPlace Mg hFg Q₀g) = 0 at hEu_Q₀
    change localGraphInter hMg hFg fg P A = k + localGraphInter hMg hFg fg P Eu at hlgi_u
    change (specDiv hFg hMg Q₀g (transposeDiv hMg hFg Eu)).coeff P =
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg A')).coeff P - k at htr_Eu
    have hk_eq : k = (k_max : ℤ) := by
      have _hle_M₀ : k ≤ (M₀ : ℤ) := by
        have hnn := WeilDivisor.coeff_nonneg
          (specDiv_nonneg hFg hMg Q₀g (transposeDiv_nonneg hMg hFg hEu_nn)) P
        omega
      have hk_nat_le : k.toNat ≤ k_max :=
        hk_max k.toNat ⟨h, hh_ne, hh_ord, by change (k.toNat : ℤ) ≤ k; omega⟩
      omega
    -- Set `v = includeLeftDF (πP ^ (-k)) * u`, `rv = reduceAtP P v`.
    let v : DoubleField Kg Mg Fg := includeLeftDF Kg Mg Fg (πP ^ (-k)) * u
    have hv_ne : v ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) hu_ne
    have hv_ord : (constPlace Fg hMg P).ord (swapDF Kg Mg Fg v) = 0 := by
      simp only [v, map_mul, swapDF_includeLeft]
      rw [(constPlace Fg hMg P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne))
          ((map_ne_zero _).mpr hu_ne),
        constPlace_ord_includeRight, P.ord_zpow πP (-k), hπP_ord]
      dsimp only [k]; ring
    have hv_int : swapDF Kg Mg Fg v ∈ (constPlace Fg hMg P).integers :=
      (constPlace Fg hMg P).mem_integers_iff_ord_nonneg.mpr hv_ord.ge
    let rv : Fg := reduceAtP hMg P v
    have hrv_ne : rv ≠ 0 := (reduceAtP_ne_zero_iff hMg P hv_int hv_ne).mpr hv_ord
    have hrv_div : Divisor.principal hFg (Units.mk0 rv hrv_ne) =
        specDiv hMg hFg P Eu - DP - WeilDivisor.ofPoint Q₀g := by
      have hdiv_v : Divisor.principal hE (Units.mk0 v hv_ne) =
          Eu - A - constConorm Mg hFg (WeilDivisor.ofPoint Q₀g) := by
        have h1 : Divisor.principal hE (Units.mk0 v hv_ne) =
            Divisor.principal hE (Units.mk0 u hu_ne) := by
          refine WeilDivisor.ext fun w ↦ ?_
          rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.val_mk0,
            w.ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne)) hu_ne, includeLeftDF_apply,
            w.ord_algebraMap (πP ^ (-k)), zero_add]
        rw [h1]; simp only [Eu]; abel
      have hsp := congrArg (specDiv hMg hFg P) hdiv_v
      rw [specDiv_principal hMg hFg P v hv_ne hv_int hrv_ne, map_sub, map_sub,
        specDiv_constConorm] at hsp
      exact hsp
    -- Step A: `(specDiv P Eu).coeff Q₀g = 0` by maximality of `k_max`.
    have hspecEu_Q₀ : (specDiv hMg hFg P Eu).coeff Q₀g = 0 := by
      by_contra hne0
      have hpos : 1 ≤ (specDiv hMg hFg P Eu).coeff Q₀g := by
        have := WeilDivisor.coeff_nonneg (specDiv_nonneg hMg hFg P hEu_nn) Q₀g; omega
      have hrv_DP : rv ∈ riemannRochSpace DP := by
        rw [mem_riemannRochSpace_iff_neg_le_ord hrv_ne]
        intro R
        have h1 := congrArg (fun D : Divisor Kg Fg ↦ D.coeff R) hrv_div
        rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_sub] at h1
        by_cases hR : R = Q₀g
        · subst hR; rw [WeilDivisor.coeff_ofPoint_self] at h1; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hR] at h1
          have := WeilDivisor.coeff_nonneg (specDiv_nonneg hMg hFg P hEu_nn) R; omega
      obtain ⟨c₁, hc₁⟩ := exists_const_eq_of_dim_eq_one hFg hDP_nn hdim_DP hrv_DP
      have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hrv_ne (by rw [hc₁, h0, map_zero])
      let h' : Mg := h + algebraMap Kg Mg c₁ * πP ^ k
      have h2_ne : algebraMap Kg Mg c₁ * πP ^ k ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc₁_ne) (zpow_ne_zero _ hπP_ne)
      have h2_ord : P.ord (algebraMap Kg Mg c₁ * πP ^ k) = k := by
        rw [P.ord_mul ((map_ne_zero _).mpr hc₁_ne) (zpow_ne_zero _ hπP_ne),
          P.ord_algebraMap c₁, P.ord_zpow πP k, hπP_ord]; ring
      have hlt_h' : P.valuation (algebraMap Kg Mg c₁ * πP ^ k) < P.valuation h := by
        rw [P.valuation_eq_exp_neg_ord h2_ne, P.valuation_eq_exp_neg_ord hh_ne, h2_ord, hh_ord,
          WithZero.exp_lt_exp]
        omega
      have heq_h' : P.valuation h' = P.valuation h := by
        change P.valuation (h + algebraMap Kg Mg c₁ * πP ^ k) = P.valuation h
        rw [add_comm]
        exact Valuation.map_add_eq_of_lt_right P.valuation hlt_h'
      have hh'_ne : h' ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at heq_h'
        exact (Valuation.ne_zero_iff P.valuation).mpr hh_ne heq_h'.symm
      have hh'_ord : P.ord h' = 0 := by
        rw [P.valuation_eq_exp_neg_ord hh'_ne, P.valuation_eq_exp_neg_ord hh_ne, hh_ord,
          WithZero.exp_inj] at heq_h'
        omega
      let u' : DoubleField Kg Mg Fg := zP.1 - includeLeftDF Kg Mg Fg h'
      have hu'_eq : u' = includeLeftDF Kg Mg Fg (πP ^ k) *
          (v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁)) := by
        simp only [u', h', v, u, map_add, map_mul]
        have hcancel : includeLeftDF Kg Mg Fg (πP ^ k) * includeLeftDF Kg Mg Fg (πP ^ (-k)) = 1 :=
          by rw [← map_mul, ← zpow_add₀ hπP_ne, add_neg_cancel, zpow_zero, map_one]
        calc zP.1 - (includeLeftDF Kg Mg Fg h +
              includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁) * includeLeftDF Kg Mg Fg (πP ^ k))
            = 1 * (zP.1 - includeLeftDF Kg Mg Fg h) -
              includeLeftDF Kg Mg Fg (πP ^ k) * includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁) := by
              ring
          _ = includeLeftDF Kg Mg Fg (πP ^ k) * includeLeftDF Kg Mg Fg (πP ^ (-k)) *
              (zP.1 - includeLeftDF Kg Mg Fg h) -
              includeLeftDF Kg Mg Fg (πP ^ k) * includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁) := by
              rw [hcancel]
          _ = _ := by ring
      have hc₁_int : swapDF Kg Mg Fg (includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁)) ∈
          (constPlace Fg hMg P).integers := by
        rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
        exact P.mem_integers_iff.mp (P.algebraMap_mem_integers c₁)
      have hv_sub_int : swapDF Kg Mg Fg (v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁)) ∈
          (constPlace Fg hMg P).integers := by
        rw [map_sub]; exact sub_mem hv_int hc₁_int
      have hv_sub_red : reduceAtP hMg P (v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁)) = 0 := by
        rw [reduceAtP_sub hMg P hc₁_int,
          reduceAtP_includeLeft hMg P ⟨algebraMap Kg Mg c₁, P.algebraMap_mem_integers c₁⟩,
          show (⟨algebraMap Kg Mg c₁, P.algebraMap_mem_integers c₁⟩ : P.integers) =
            algebraMap Kg P.integers c₁ from Subtype.ext rfl,
          evalAtPlace_algebraMap]
        change rv - algebraMap Kg Fg c₁ = 0
        rw [hc₁, sub_self]
      obtain ⟨hu'_ne, _, _, _, _⟩ := shift_props_aux hMg hFg fg P Q₀g A A' hA_nn hA'_nn hA_Q₀ hQQ₀
        hDP_Q₀ zP hzP_div hzP_Γ hzP_Q₀ πP hπP_ne hπP_ord tQ₀ htQ₀_ne htQ₀_ord hwz_Q₀_int hr_wz_ne
        hP_ord_wz h' hh'_ne hh'_ord
      have hv_sub_ne : v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁) ≠ 0 := fun h0 ↦
        hu'_ne (by change u' = 0; rw [hu'_eq, h0, mul_zero])
      have hv_sub_ord : 1 ≤ (constPlace Fg hMg P).ord
          (swapDF Kg Mg Fg (v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁))) := by
        have hnn := (constPlace Fg hMg P).mem_integers_iff_ord_nonneg.mp hv_sub_int
        have hne0 : (constPlace Fg hMg P).ord
            (swapDF Kg Mg Fg (v - includeLeftDF Kg Mg Fg (algebraMap Kg Mg c₁))) ≠ 0 := fun h0 ↦
          (reduceAtP_ne_zero_iff hMg P hv_sub_int hv_sub_ne).mpr h0 hv_sub_red
        omega
      have hu'_ord : ((k_max + 1 : ℕ) : ℤ) ≤ (constPlace Fg hMg P).ord (swapDF Kg Mg Fg u') := by
        rw [hu'_eq, map_mul, swapDF_includeLeft,
          (constPlace Fg hMg P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπP_ne))
            ((map_ne_zero _).mpr hv_sub_ne),
          constPlace_ord_includeRight, P.ord_zpow πP k, hπP_ord]
        push_cast; omega
      have hcontra := hk_max (k_max + 1) ⟨h', hh'_ne, hh'_ord, hu'_ord⟩
      omega
    -- Step B: `(specDiv Q₀g (transposeDiv Eu)).coeff P = 0` → `k = (specDiv Q₀g A'^*).coeff P`.
    have htr_Eu0 : (specDiv hFg hMg Q₀g (transposeDiv hMg hFg Eu)).coeff P = 0 :=
      (specDiv_transposeDiv_coeff_eq_zero_iff hMg hFg hEu_nn P Q₀g hEu_Q₀).mpr hspecEu_Q₀
    -- Step C: `(specDiv P Eu).coeff Q = 0` since `DP'.dim = 1` and `Q₀g.ord rv = -1`.
    have hrv_Q₀ : Q₀g.ord rv = -1 := by
      have h1 := congrArg (fun D : Divisor Kg Fg ↦ D.coeff Q₀g) hrv_div
      rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
        hspecEu_Q₀, hDP_Q₀, WeilDivisor.coeff_ofPoint_self] at h1
      omega
    have hspecEu_Q : (specDiv hMg hFg P Eu).coeff Q = 0 := by
      by_contra hne0
      have hpos : 1 ≤ (specDiv hMg hFg P Eu).coeff Q := by
        have := WeilDivisor.coeff_nonneg (specDiv_nonneg hMg hFg P hEu_nn) Q; omega
      have hrv_DP' : rv ∈ riemannRochSpace DP' := by
        rw [mem_riemannRochSpace_iff_neg_le_ord hrv_ne]
        intro R
        have h1 := congrArg (fun D : Divisor Kg Fg ↦ D.coeff R) hrv_div
        have h2 := congrArg (fun D : Divisor Kg Fg ↦ D.coeff R) hDP'_eq
        rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_sub] at h1
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub] at h2
        by_cases hR : R = Q
        · subst hR; rw [WeilDivisor.coeff_ofPoint_self] at h2; omega
        · rw [WeilDivisor.coeff_ofPoint_of_ne hR] at h2
          have := WeilDivisor.coeff_nonneg (specDiv_nonneg hMg hFg P hEu_nn) R; omega
      obtain ⟨c₂, hc₂⟩ := exists_const_eq_of_dim_eq_one hFg hDP'_nn hdim_DP' hrv_DP'
      have hord0 : Q₀g.ord rv = 0 := by rw [hc₂]; exact Q₀g.ord_algebraMap c₂
      omega
    have hlgi_Eu0 : localGraphInter hMg hFg fg P Eu = 0 :=
      localGraphInter_eq_zero_of_specDiv_coeff_zero hMg hFg fg P hEu_nn hspecEu_Q
    omega

/-- **Roquette's exact multiplicity identity**: for any base-changed graph sum `ψ`, any
`f : F →ₐ[Ω] M`, and any place `P : Place K M_g`,
`localGraphInter f_g P A_ψ = (specDiv Q₀_g (transposeDiv A_{ψ - Γ_{f_g}})).coeff P`. -/
theorem localGraphInter_normCorrDiv_eq_specDiv_transpose (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ)
    (P : Place (genericStage hF (genus Ω F)).K
      (DoubleField Ω (genericStage hF (genus Ω F)).K M)) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let fg := doubleMapRight (M := Kg) f
    let η := graphCorr hMg hFg fg
    let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
    localGraphInter hMg hFg fg P (normCorrDiv hM hF P₀ ψ) =
      (specDiv hFg hMg Q₀g (transposeDiv hMg hFg (normCorrDiv hM hF P₀ (ψ - η)))).coeff P := by
  dsimp only
  have hψ' : IsBaseChangedGraphSum hM hF
      (ψ - graphCorr (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
        (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f)) :=
    isBaseChangedGraphSum_sub_graph hM hF hψ f
  have hav := normCorrDiv_coeff_avoidance hM hF P₀ f ψ
  dsimp only at hav
  have hav' := normCorrDiv_coeff_avoidance hM hF P₀ f
    (ψ - graphCorr (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
      (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f))
  dsimp only at hav'
  refine localGraphInter_eq_specDiv_transpose_aux
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
    (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
    (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f)
    (constPlace (genericStage hF (genus Ω F)).K hM P₀) P
    (constPlace (genericStage hF (genus Ω F)).K hF (placeRestrictAlgHom hF hM f P₀))
    (placeRestrictAlgHom_doubleMapRight_constPlace (K := (genericStage hF (genus Ω F)).K)
      hM hF f P₀)
    (normCorrDiv hM hF P₀ ψ)
    (normCorrDiv hM hF P₀
      (ψ - graphCorr (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
        (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)
        (doubleMapRight (M := (genericStage hF (genus Ω F)).K) f)))
    (normCorrDiv_nonneg hM hF P₀ ψ)
    (normCorrDiv_nonneg hM hF P₀ _)
    (mkDivCorr_normCorrDiv hM hF P₀ ψ)
    (mkDivCorr_normCorrDiv hM hF P₀ _)
    (specDiv_normCorrDiv_base hM hF P₀ ψ)
    (specDiv_normCorrDiv_base hM hF P₀ _)
    hav.1 hav.2 hav'.1 hav'.2
    (dim_specDiv_normCorrDiv_eq_one hM hF P₀ hψ P)
    (dim_specDiv_normCorrDiv_eq_one hM hF P₀ hψ' P)
    (coeff_specDiv_normCorrDiv_Q0_eq_zero_of_eq hM hF P₀ f hψ P)
    (coeff_specDiv_normCorrDiv_Q0_eq_zero_of_eq hM hF P₀ f hψ' P)
    ?_
  intro hne
  have hnb := not_supp_both_of_ne hM hF P₀ f hψ P hne
  dsimp only at hnb
  exact hnb

/-! ### 2. Global Intersection, Trace-Difference, and Positivity on Sums of Graphs -/

/-- Global intersection identity: `graphInter f_g A_ψ = qInvariant (ψ - Γ_{f_g})`. -/
theorem graphInter_normCorrDiv_eq_qInvariant (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let fg := doubleMapRight (M := Kg) f
    graphInter hMg hFg fg (normCorrDiv hM hF P₀ ψ) =
      qInvariant hM hF P₀ (ψ - graphCorr hMg hFg fg) := by
  dsimp only
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let fg := doubleMapRight (M := Kg) f
  let Q₀g := constPlace Kg hF (placeRestrictAlgHom hF hM f P₀)
  let B := specDiv hFg hMg Q₀g
    (transposeDiv hMg hFg (normCorrDiv hM hF P₀ (ψ - graphCorr hMg hFg fg)))
  rw [graphInter_eq_finsum_of_coeff_eq_zero hMg hFg fg
    (normCorrDiv_coeff_avoidance hM hF P₀ f ψ).1]
  have hfn : (fun P ↦ localGraphInter hMg hFg fg P (normCorrDiv hM hF P₀ ψ)) =
      (fun P ↦ B.coeff P) :=
    funext fun P ↦ localGraphInter_normCorrDiv_eq_specDiv_transpose hM hF P₀ f hψ P
  rw [hfn]
  change ∑ᶠ P, B P = _
  rw [finsum_eq_sum_of_support_subset _ (s := B.support) fun P hP ↦
      Finsupp.mem_support_iff.mpr hP]
  have hdegB : ∑ P ∈ B.support, B P = Divisor.degree B := by
    rw [Divisor.degree_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [place_degree_eq_one hMg P, Nat.cast_one, mul_one]
  rw [hdegB, degree_specDiv, qInvariant_def]

/-- Roquette's trace-difference identity:
`rosatiTrace (Γ_{f_g}^T ∘ ψ) = algFinrank f * g + q(ψ) - q(ψ - Γ_{f_g})`. -/
theorem rosatiTrace_comp_transpose_graph_eq_qInvariant (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F)
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) (f : F →ₐ[Ω] M)
    {ψ : DivCorrHom (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hM)
      (isFunctionField_doubleField (K := (genericStage hF (genus Ω F)).K) hF)}
    (hψ : IsBaseChangedGraphSum hM hF ψ) :
    let Kg := (genericStage hF (genus Ω F)).K
    let hMg := isFunctionField_doubleField (K := Kg) hM
    let hFg := isFunctionField_doubleField (K := Kg) hF
    let fg := doubleMapRight (M := Kg) f
    rosatiTrace hMg (compCorr hMg hFg hMg (transpose hMg hFg (graphCorr hMg hFg fg)) ψ) =
      (algFinrank f : ℤ) * (genus Ω F : ℤ) + qInvariant hM hF P₀ ψ -
        qInvariant hM hF P₀ (ψ - graphCorr hMg hFg fg) := by
  dsimp only
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  let fg := doubleMapRight (M := Kg) f
  have h1 := rosatiTrace_comp_transpose_graph hMg hFg fg (normCorrDiv hM hF P₀ ψ)
  rw [mkDivCorr_normCorrDiv, degree_normCorrDiv, algFinrank_doubleMapRight_field hF hM f,
    graphInter_normCorrDiv_eq_qInvariant hM hF P₀ f hψ, ← qInvariant_def hM hF P₀ ψ] at h1
  exact h1

private theorem divAction_divisorClass_eq_zero_of_mkDivCorr_eq_zero {K M' F' : Type u}
    [Field K] [IsAlgClosed K] [Field M'] [Algebra K M'] [Field F'] [Algebra K F']
    (hM' : IsFunctionField K M') (hF' : IsFunctionField K F')
    [IsDomain (M' ⊗[K] F')] [IsDomain (F' ⊗[K] M')]
    {D : Divisor M' (DoubleField K M' F')} (hD : mkDivCorr hM' hF' D = 0)
    {A : Divisor K M'} (hA : Divisor.degree A = 0) :
    (Place.orderSystem hF').divisorClass (divAction hM' hF' D A) = 0 := by
  have hpic := congrArg (fun φ ↦ φ ⟨(Place.orderSystem hM').divisorClass A, by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩)
    (congrArg (toPicZeroHom hM' hF') hD)
  rw [toPicZeroHom_mkDivCorr, map_zero, AddMonoidHom.zero_apply] at hpic
  have hval := congrArg Subtype.val hpic
  rwa [coe_divToPicZeroHom_mk hM' hF' D A hA] at hval

/-- Base-changing a finite `ℤ`-linear combination of graphs from `Ω` to `K` is injective on
`DivCorrHom hM hF`. -/
theorem baseChange_graphSum_eq_zero_imp {K : Type u} [Field K] [IsAlgClosed K] [Algebra Ω K]
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (K ⊗[Ω] M)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω K M) ⊗[K] (DoubleField Ω K F))]
    {n : ℕ} (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M))
    (h0 : (∑ i : Fin n, c i • graphCorr (isFunctionField_doubleField (K := K) hM)
        (isFunctionField_doubleField (K := K) hF) (doubleMapRight (M := K) (fs i))) = 0) :
    (∑ i : Fin n, c i • graphCorr hM hF (fs i)) = 0 := by
  let hMg := isFunctionField_doubleField (K := K) hM
  let hFg := isFunctionField_doubleField (K := K) hF
  let D := ∑ i : Fin n, c i • WeilDivisor.ofPoint (graphPlace hM hF (fs i)).1
  let Dg := ∑ i : Fin n, c i • WeilDivisor.ofPoint
    (graphPlace hMg hFg (doubleMapRight (M := K) (fs i))).1
  have hmk : mkDivCorr hM hF D = ∑ i : Fin n, c i • graphCorr hM hF (fs i) := by
    simp only [D, map_sum, map_zsmul, graphCorr_def]
  have hmkg : mkDivCorr hMg hFg Dg = 0 := by
    simpa only [Dg, map_sum, map_zsmul, graphCorr_def] using h0
  have hact_eq : ∀ A : Divisor Ω M, divAction hMg hFg Dg (constConorm K hM A) =
      constConorm K hF (divAction hM hF D A) := fun A ↦ by
    induction A using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | single P m =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        constConorm_ofPoint, divAction_ofPoint, divAction_ofPoint]
      congr 1
      simp only [Dg, D, map_sum, map_zsmul, specDiv_ofPoint_graphPlace, constConorm_ofPoint]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [placeRestrictAlgHom_doubleMapRight_constPlace (K := K) hM hF (fs i) P]
  rw [← hmk]
  have _ : IsDomain (F ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := F) hM
  have _ : IsDomain (DoubleField Ω K F ⊗[K] DoubleField Ω K M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := DoubleField Ω K F) hMg
  apply toPicZeroHom_injective hM hF
  refine picZero_hom_ext fun A hA ↦ ?_
  rw [map_zero, AddMonoidHom.zero_apply, toPicZeroHom_mkDivCorr,
    coe_divToPicZeroHom_mk hM hF D A hA]
  have hdegAg : Divisor.degree (constConorm K hM A) = 0 := by rw [degree_constConorm, hA]
  have hval := divAction_divisorClass_eq_zero_of_mkDivCorr_eq_zero hMg hFg hmkg hdegAg
  rw [hact_eq A] at hval
  have hlin :
      (Place.orderSystem hFg).LinearlyEquivalent (constConorm K hF (divAction hM hF D A)) 0 :=
    (Place.orderSystem hFg).divisorClass_eq_iff.mp (hval.trans (map_zero _).symm)
  have hdim_con : (constConorm K hF (divAction hM hF D A)).dim = 1 := by
    rw [Divisor.dim_eq_of_linearlyEquivalent hFg hlin,
      Divisor.dim_zero_of_isIntegrallyClosedIn hFg (isIntegrallyClosedIn_doubleField hF)]
  have hdim_act : (divAction hM hF D A).dim = 1 := by
    rwa [dim_constConorm] at hdim_con
  have hdeg_act : Divisor.degree (divAction hM hF D A) = 0 := by
    have h1 := degree_constConorm (K := K) hF (divAction hM hF D A)
    rw [← h1, Divisor.degree_eq_of_linearlyEquivalent hFg hlin, Divisor.degree_zero]
  obtain ⟨u, hu⟩ :=
    (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hdeg_act).mp (by omega)
  have hlinF : (Place.orderSystem hF).LinearlyEquivalent (divAction hM hF D A) 0 :=
    (Divisor.linearlyEquivalent_iff hF).mpr ⟨u, by rw [hu, sub_zero]⟩
  exact ((Place.orderSystem hF).divisorClass_eq_iff.mpr hlinF).trans (map_zero _)

/-- **Roquette's quadratic-form identity**: for any `ℤ`-linear combination of graphs
`ψ = ∑ c_i • graphCorr hM hF f_i` and its base change `ψ_g`,
`2 * q(ψ_g) = rosatiTrace hM (ψ^* ∘ ψ)`. -/
theorem two_mul_qInvariant_eq_rosatiTrace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] M)]
    [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K F))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K F) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    [IsDomain ((DoubleField Ω (genericStage hF (genus Ω F)).K M) ⊗[(genericStage hF (genus Ω F)).K]
      (DoubleField Ω (genericStage hF (genus Ω F)).K M))]
    (P₀ : Place Ω M) :
    ∀ (N : ℕ) {n : ℕ} (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M)),
      (∑ i : Fin n, (c i).natAbs) = N →
      let Kg := (genericStage hF (genus Ω F)).K
      let hMg := isFunctionField_doubleField (K := Kg) hM
      let hFg := isFunctionField_doubleField (K := Kg) hF
      let ψ := ∑ i : Fin n, c i • graphCorr hM hF (fs i)
      let ψg := ∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
      2 * qInvariant hM hF P₀ ψg = rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ) ψ) := by
  let Kg := (genericStage hF (genus Ω F)).K
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  -- Helper: base change preserves `rosatiTrace (Γ_f^T ∘ ψ)` on sums of graphs.
  have htrace_bc : ∀ {n : ℕ} (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M)) (f : F →ₐ[Ω] M),
      rosatiTrace hMg (compCorr hMg hFg hMg
          (transpose hMg hFg (graphCorr hMg hFg (doubleMapRight (M := Kg) f)))
          (∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)))) =
        rosatiTrace hM (compCorr hM hF hM (transpose hM hF (graphCorr hM hF f))
          (∑ i : Fin n, c i • graphCorr hM hF (fs i))) := fun c fs f ↦ by
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; exact rosatiTrace_baseChange_graph (K := Kg) hM hF f (fs i)
  -- Helper: `rosatiTrace (ψ^* ∘ η) = rosatiTrace (η^* ∘ ψ)`.
  have htrace_symm : ∀ (ξ₁ ξ₂ : DivCorrHom hM hF),
      rosatiTrace hM (compCorr hM hF hM (transpose hM hF ξ₁) ξ₂) =
        rosatiTrace hM (compCorr hM hF hM (transpose hM hF ξ₂) ξ₁) := fun ξ₁ ξ₂ ↦ by
    rw [← rosatiTrace_star hM, show star (compCorr hM hF hM (transpose hM hF ξ₁) ξ₂) =
      transpose hM hM (compCorr hM hF hM (transpose hM hF ξ₁) ξ₂) from rfl,
      transpose_compCorr hM hF hM, transpose_transpose]
  intro N
  induction N with
  | zero =>
    intro n c fs hN
    dsimp only
    have hc0 : ∀ i : Fin n, c i = 0 := fun i ↦ by
      have h1 : (c i).natAbs ≤ ∑ j : Fin n, (c j).natAbs :=
        Finset.single_le_sum (f := fun j ↦ (c j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    simp [hc0, qInvariant_zero]
  | succ N ih =>
    intro n c fs hN
    dsimp only
    have hex : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin n, (c i).natAbs = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let f := fs i₀
    let η := graphCorr hM hF f
    let ηg := graphCorr hMg hFg (doubleMapRight (M := Kg) f)
    by_cases hpos : 0 < c i₀
    · -- Reduce `c i₀` by `1`: `ψ = ψ' + η`.
      let c' : Fin n → ℤ := Function.update c i₀ (c i₀ - 1)
      have hN' : ∑ i : Fin n, (c' i).natAbs = N := by
        have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ (c i).natAbs) (Finset.mem_univ i₀)
        have hsum' := Finset.add_sum_erase Finset.univ (fun i ↦ (c' i).natAbs) (Finset.mem_univ i₀)
        have herase : ∑ i ∈ Finset.univ.erase i₀, (c' i).natAbs =
            ∑ i ∈ Finset.univ.erase i₀, (c i).natAbs :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hi₀_eq : (c' i₀).natAbs + 1 = (c i₀).natAbs := by simp [c']; omega
        omega
      let ψ := ∑ i : Fin n, c i • graphCorr hM hF (fs i)
      let ψ' := ∑ i : Fin n, c' i • graphCorr hM hF (fs i)
      let ψg := ∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
      let ψ'g := ∑ i : Fin n, c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
      have hψ_split : ψ = ψ' + η := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ c i • graphCorr hM hF (fs i))
          (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c' i • graphCorr hM hF (fs i))
          (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, c' i • graphCorr hM hF (fs i) =
            ∑ i ∈ Finset.univ.erase i₀, c i • graphCorr hM hF (fs i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [ψ, ψ', η, f]
        rw [← h1, ← h2, her]
        simp only [c', Function.update_self, sub_zsmul, one_zsmul]; abel
      have hψg_split : ψg - ηg = ψ'g := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun i ↦ c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))) (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀,
              c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)) =
            ∑ i ∈ Finset.univ.erase i₀,
              c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [ψg, ψ'g, ηg, f]
        rw [← h1, ← h2, her]
        simp only [c', Function.update_self, sub_zsmul, one_zsmul]; abel
      have hIH := ih c' fs hN'
      dsimp only at hIH
      have hstep := rosatiTrace_comp_transpose_graph_eq_qInvariant hM hF P₀ f ⟨n, c, fs, rfl⟩
      dsimp only at hstep
      rw [hψg_split, htrace_bc c fs f] at hstep
      have hexp : rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ) ψ) =
          rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ') ψ') +
            2 * rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) ψ) -
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) η) := by
        have htr_add : transpose hM hF (ψ' + η) = transpose hM hF ψ' + transpose hM hF η :=
          map_add _ _ _
        have hca : compCorr hM hF hM (transpose hM hF ψ' + transpose hM hF η) =
            compCorr hM hF hM (transpose hM hF ψ') + compCorr hM hF hM (transpose hM hF η) :=
          map_add _ _ _
        have hlin1 : rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ) ψ) =
            rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ') ψ') +
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ') η) +
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) ψ') +
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) η) := by
          rw [hψ_split, htr_add, hca, AddMonoidHom.add_apply, map_add, map_add, map_add,
            map_add, map_add]; ring
        have hlin2 : rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) ψ) =
            rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) ψ') +
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) η) := by
          rw [hψ_split, map_add, map_add]
        rw [hlin1, hlin2, htrace_symm ψ' η]; ring
      rw [hexp, ← hIH, hstep, rosatiTrace_transpose_graph_mul_graph]; ring
    · -- Increase `c i₀` by `1` (`c i₀ < 0`): `ψ' = ψ + η`, i.e., `ψ' - η = ψ`.
      have hneg : c i₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi₀
      let c' : Fin n → ℤ := Function.update c i₀ (c i₀ + 1)
      have hN' : ∑ i : Fin n, (c' i).natAbs = N := by
        have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ (c i).natAbs) (Finset.mem_univ i₀)
        have hsum' := Finset.add_sum_erase Finset.univ (fun i ↦ (c' i).natAbs) (Finset.mem_univ i₀)
        have herase : ∑ i ∈ Finset.univ.erase i₀, (c' i).natAbs =
            ∑ i ∈ Finset.univ.erase i₀, (c i).natAbs :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hi₀_eq : (c' i₀).natAbs + 1 = (c i₀).natAbs := by simp [c']; omega
        omega
      let ψ := ∑ i : Fin n, c i • graphCorr hM hF (fs i)
      let ψ' := ∑ i : Fin n, c' i • graphCorr hM hF (fs i)
      let ψg := ∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
      let ψ'g := ∑ i : Fin n, c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
      have hψ_split : ψ = ψ' - η := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ c i • graphCorr hM hF (fs i))
          (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c' i • graphCorr hM hF (fs i))
          (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, c' i • graphCorr hM hF (fs i) =
            ∑ i ∈ Finset.univ.erase i₀, c i • graphCorr hM hF (fs i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [ψ, ψ', η, f]
        rw [← h1, ← h2, her]
        simp only [c', Function.update_self, add_zsmul, one_zsmul]; abel
      have hψg_split : ψ'g - ηg = ψg := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun i ↦ c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))) (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀,
              c' i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)) =
            ∑ i ∈ Finset.univ.erase i₀,
              c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        dsimp only [ψg, ψ'g, ηg, f]
        rw [← h1, ← h2, her]
        simp only [c', Function.update_self, add_zsmul, one_zsmul]; abel
      have hIH := ih c' fs hN'
      dsimp only at hIH
      have hstep := rosatiTrace_comp_transpose_graph_eq_qInvariant hM hF P₀ f ⟨n, c', fs, rfl⟩
      dsimp only at hstep
      rw [hψg_split, htrace_bc c' fs f] at hstep
      have hexp : rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ) ψ) =
          rosatiTrace hM (compCorr hM hF hM (transpose hM hF ψ') ψ') -
            2 * rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) ψ') +
              rosatiTrace hM (compCorr hM hF hM (transpose hM hF η) η) := by
        have htr_sub : transpose hM hF (ψ' - η) = transpose hM hF ψ' - transpose hM hF η :=
          map_sub _ _ _
        have hcs : compCorr hM hF hM (transpose hM hF ψ' - transpose hM hF η) =
            compCorr hM hF hM (transpose hM hF ψ') - compCorr hM hF hM (transpose hM hF η) :=
          map_sub _ _ _
        rw [hψ_split, htr_sub, hcs, AddMonoidHom.sub_apply, map_sub, map_sub, map_sub,
          map_sub, map_sub, htrace_symm ψ' η]; ring
      rw [hexp, ← hIH, hstep, rosatiTrace_transpose_graph_mul_graph]; ring

/-- **Rosati positivity on `ℤ`-linear combinations of graphs**: for any nonzero finite `ℤ`-linear
combination `ψ = ∑ c_i • graphCorr hM hF f_i`, `0 < rosatiTrace hM (ψ^* ∘ ψ)`. -/
theorem rosatiTrace_pos_of_sum_graphs (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)]
    {n : ℕ} (c : Fin n → ℤ) (fs : Fin n → (F →ₐ[Ω] M))
    (hne : (∑ i : Fin n, c i • graphCorr hM hF (fs i)) ≠ 0) :
    0 < rosatiTrace hM (compCorr hM hF hM
      (transpose hM hF (∑ i : Fin n, c i • graphCorr hM hF (fs i)))
      (∑ i : Fin n, c i • graphCorr hM hF (fs i))) := by
  obtain ⟨P₀⟩ := Place.nonempty hM
  let Kg := (genericStage hF (genus Ω F)).K
  have _ : IsDomain (Kg ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := Kg) hM
  have _ : IsDomain (Kg ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := Kg) hF
  let hMg := isFunctionField_doubleField (K := Kg) hM
  let hFg := isFunctionField_doubleField (K := Kg) hF
  have _ : IsDomain (DoubleField Ω Kg M ⊗[Kg] DoubleField Ω Kg F) :=
    isDomain_tensorProduct_of_isAlgClosed (K := DoubleField Ω Kg M) hFg
  have _ : IsDomain (DoubleField Ω Kg F ⊗[Kg] DoubleField Ω Kg M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := DoubleField Ω Kg F) hMg
  have _ : IsDomain (DoubleField Ω Kg M ⊗[Kg] DoubleField Ω Kg M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := DoubleField Ω Kg M) hMg
  let ψg := ∑ i : Fin n, c i • graphCorr hMg hFg (doubleMapRight (M := Kg) (fs i))
  have hψg_ne : ψg ≠ 0 := fun h0 ↦ hne (baseChange_graphSum_eq_zero_imp (K := Kg) hM hF c fs h0)
  have hq_pos : 0 < qInvariant hM hF P₀ ψg :=
    lt_of_le_of_ne (qInvariant_nonneg hM hF P₀ ψg)
      (fun h0 ↦ hψg_ne ((qInvariant_eq_zero_iff hM hF P₀ ψg).mp h0.symm))
  have heq := two_mul_qInvariant_eq_rosatiTrace hM hF P₀ (∑ i : Fin n, (c i).natAbs) c fs rfl
  dsimp only at heq
  linarith

end GraphPositivity

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
