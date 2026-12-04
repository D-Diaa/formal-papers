/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteLeftPullback

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Rosati Trace Pullback and Graph Intersection Functoriality

This module proves graph evaluation compatibility under `doubleMapRight` and `doubleMapLeft`,
the universal lifting lemma `exists_lift_with_ord_zero`, local and global graph intersection
pullback formulas, and the main Rosati trace identities:

* `rosatiTrace_comp_transpose_graph`
* `rosatiTrace_transpose_graph_mul_graph`
* `rosatiTrace_pullback`

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField TensorProduct

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

section TracePullback

variable {Ω M F F₁ F₂ M' : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field M] [Field F] [Field F₁] [Field F₂] [Field M']
  [Algebra Ω M] [Algebra Ω F] [Algebra Ω F₁] [Algebra Ω F₂] [Algebra Ω M']

/-! ### 3. Evaluation on Graphs under `doubleMapRight` and `doubleMapLeft` -/

omit [IsAlgClosed Ω] in
private theorem placeRestrictAlgHom_id (hM : IsFunctionField Ω M) (P : Place Ω M) :
    placeRestrictAlgHom hM hM (AlgHom.id Ω M) P = P := by
  let _ := (AlgHom.id Ω M).toRingHom.toAlgebra
  have _ : IsScalarTower Ω M M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField hM hM (AlgHom.id Ω M)
  exact Place.eq_of_integers_le fun x hx ↦
    (Place.mem_integers_restrict_iff (k := Ω) (F := M) P x).mp hx

omit [IsAlgClosed Ω] in
private theorem algConormDiv_id (hM : IsFunctionField Ω M) (D : Divisor Ω M) :
    algConormDiv hM hM (AlgHom.id Ω M) D = D := by
  let _ := (AlgHom.id Ω M).toRingHom.toAlgebra
  have _ : IsScalarTower Ω M M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ := finiteDimensional_of_isFunctionField hM hM (AlgHom.id Ω M)
  refine WeilDivisor.ext fun P ↦ ?_
  change (Divisor.conorm Ω M D).coeff P = D.coeff P
  rw [Divisor.coeff_conorm]
  have hres : P.restrict Ω M = P := placeRestrictAlgHom_id hM P
  obtain ⟨t, ht⟩ := Place.exists_isUniformizer P
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have hord := Place.ord_algebraMap_restrict (k := Ω) (F := M) (P' := P) t
  rw [hres, ht1, mul_one] at hord
  change P.ord t = _ at hord
  rw [ht1] at hord
  have he : (Place.ramificationIdx M P : ℤ) = 1 := hord.symm
  rw [he, hres, one_mul]

private theorem swapNonConstPlace_graphPlace_id (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)] :
    swapNonConstPlace hF hF (graphPlace hF hF (AlgHom.id Ω F)) =
      graphPlace hF hF (AlgHom.id Ω F) := by
  let Γid := graphPlace hF hF (AlgHom.id Ω F)
  rw [graphPlace_eq_iff]; ext x
  have hsw := swapPrimeCorrField_leftHom hF hF Γid x
  have hsw' := swapPrimeCorrField_rightHom hF hF Γid x
  have hx := AlgHom.congr_fun ((graphPlace_eq_iff hF hF (AlgHom.id Ω F) Γid).mp rfl) x
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx ⊢
  apply (swapPrimeCorrField hF hF Γid).symm.injective
  have h1' : (swapPrimeCorrField hF hF Γid).symm
      (PrimeCorrField.rightHom (swapNonConstPlace hF hF Γid) x) =
      PrimeCorrField.leftHom Γid x := by
    apply (swapPrimeCorrField hF hF Γid).injective; rw [AlgEquiv.apply_symm_apply]; exact hsw.symm
  have h2' : (swapPrimeCorrField hF hF Γid).symm
      (PrimeCorrField.leftHom (swapNonConstPlace hF hF Γid) x) =
      PrimeCorrField.rightHom Γid x := by
    apply (swapPrimeCorrField hF hF Γid).injective; rw [AlgEquiv.apply_symm_apply]; exact hsw'.symm
  rw [h1', h2']; exact hx.symm

theorem evalAtGraph_doubleMapRight (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (M ⊗[Ω] M)] (f : F →ₐ[Ω] M)
    {z : DoubleField Ω M F} (hz : z ∈ (graphPlace hM hF f).1.integers) :
    ∃ hz' : doubleMapRight (M := M) f z ∈ (graphPlace hM hM (AlgHom.id Ω M)).1.integers,
      evalAtGraph hM hM (AlgHom.id Ω M) ⟨doubleMapRight (M := M) f z, hz'⟩ =
        evalAtGraph hM hF f ⟨z, hz⟩ ∧
      ((graphPlace hM hF f).1.ord z = 0 →
        (graphPlace hM hM (AlgHom.id Ω M)).1.ord (doubleMapRight (M := M) f z) = 0) := by
  let α := doubleMapRight (M := M) f
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F) (DoubleField Ω M M) :=
    IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := M) hF)
    (isFunctionField_doubleField (K := M) hM) α
  let Γf := graphPlace hM hF f
  let Γid := graphPlace hM hM (AlgHom.id Ω M)
  have hres : Γid.1.restrict M (DoubleField Ω M F) = Γf.1 := by
    let v0 := Γid.1.restrict M (DoubleField Ω M F)
    have hv0_nc : v0 ∉ Set.range (constPlace M hF) := by
      rintro ⟨Q₁, hQ₁⟩
      have h1 : ∀ r : M ⊗[Ω] F, algebraMap (M ⊗[Ω] F) _ r ∈ v0.integers := fun r ↦ by
        rw [Place.mem_integers_restrict_iff]
        change α (algebraMap (M ⊗[Ω] F) _ r) ∈ Γid.1.integers
        induction r using TensorProduct.inductionOn with
        | tmul m x => rw [doubleMapRight_algebraMap_tmul]; exact Γid.2 _
        | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      exact ((mem_nonConstPlace_iff hF v0).mp h1) ⟨Q₁, hQ₁⟩
    let v0nc : NonConstPlace Ω M F := ⟨v0, (mem_nonConstPlace_iff hF v0).mpr hv0_nc⟩
    have hEq : v0nc = Γf := by
      rw [graphPlace_eq_iff]; ext x
      have hlt_up : Γid.1.valuation (α (includeRightDF Ω M F x - includeLeftDF Ω M F (f x))) < 1 :=
        by
          rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
          have hR : includeRightDF Ω M M (f x) ∈ Γid.1.integers := by
            have := Γid.2 ((1 : M) ⊗ₜ[Ω] f x); rwa [algebraMap_tmul_eq, map_one, one_mul] at this
          have hL := Γid.1.algebraMap_mem_integers (f x)
          exact (evalAtGraph_eq_zero_iff hM hM (AlgHom.id Ω M) ⟨_, sub_mem hR hL⟩).mp (by
            rw [show (⟨includeRightDF Ω M M (f x) - algebraMap M _ (f x), sub_mem hR hL⟩ :
                Γid.1.integers) = ⟨_, hR⟩ - ⟨includeLeftDF Ω M M (f x), hL⟩ from Subtype.ext rfl,
              map_sub, evalAtGraph_includeRight, evalAtGraph_includeLeft]; exact sub_self (f x))
      have hval := Place.valuation_algebraMap_restrict (k := M) (F := DoubleField Ω M F)
        (P' := Γid.1) (includeRightDF Ω M F x - includeLeftDF Ω M F (f x))
      change Γid.1.valuation (α _) = v0.valuation _ ^ _ at hval
      have h1 : v0.valuation (includeRightDF Ω M F x - includeLeftDF Ω M F (f x)) < 1 := by
        rw [hval] at hlt_up; by_contra hge; push Not at hge
        exact hlt_up.not_ge (one_le_pow₀ hge)
      rw [← sub_eq_zero]
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := v0.integers)
        ⟨includeRightDF Ω M F x - includeLeftDF Ω M F (f x),
          v0.mem_integers_iff.mpr h1.le⟩).mpr (v0.mem_maximalIdeal_iff_valuation_lt_one.mpr h1)
      have h3 : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] x - f x ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]; convert h2 using 2; apply Subtype.ext
        change algebraMap (M ⊗[Ω] F) _ (1 ⊗ₜ[Ω] x - f x ⊗ₜ[Ω] 1) = _
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      rw [map_sub] at h3
      have hR : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] x) = PrimeCorrField.rightHom v0nc x := rfl
      have hL : (v0.residueHom v0nc.2) (f x ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v0nc (f x) :=
        (v0.residueHom v0nc.2).commutes (f x)
      rwa [hR, hL] at h3
    exact congrArg Subtype.val hEq
  have hz' : α z ∈ Γid.1.integers :=
    (Place.mem_integers_restrict_iff (k := M) (F := DoubleField Ω M F) Γid.1 z).mp (hres.symm ▸ hz)
  refine ⟨hz', ?_, fun hz0 ↦ ?_⟩
  · let m := evalAtGraph hM hF f ⟨z, hz⟩
    have hlt_base : Γf.1.valuation (z - includeLeftDF Ω M F m) < 1 :=
      (evalAtGraph_eq_zero_iff hM hF f
        (⟨z, hz⟩ - ⟨includeLeftDF Ω M F m, Γf.1.algebraMap_mem_integers m⟩)).mp
        (by rw [map_sub, evalAtGraph_includeLeft, sub_self])
    have hlt_up : Γid.1.valuation (α z - includeLeftDF Ω M M m) < 1 := by
      have hval := Place.valuation_algebraMap_restrict (k := M) (F := DoubleField Ω M F)
        (P' := Γid.1) (z - includeLeftDF Ω M F m)
      change Γid.1.valuation (α (z - includeLeftDF Ω M F m)) = _ at hval
      rw [map_sub, includeLeftDF_apply, α.commutes, hres] at hval
      rw [includeLeftDF_apply, hval]
      exact pow_lt_one₀ zero_le hlt_base (Place.ramificationIdx_pos _ _).ne'
    have h0 := (evalAtGraph_eq_zero_iff hM hM (AlgHom.id Ω M)
      (⟨α z, hz'⟩ - ⟨includeLeftDF Ω M M m, Γid.1.algebraMap_mem_integers m⟩)).mpr hlt_up
    rw [map_sub, evalAtGraph_includeLeft, sub_eq_zero] at h0
    exact h0
  · have hord := Place.ord_algebraMap_restrict (k := M) (F := DoubleField Ω M F) (P' := Γid.1) z
    change Γid.1.ord (α z) = _ at hord
    rw [hres, hz0, mul_zero] at hord
    exact hord

theorem evalAtGraph_doubleMapLeft (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] F)] [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (π : F →ₐ[Ω] M)
    {z : DoubleField Ω F F} (hz : z ∈ (graphPlace hF hF (AlgHom.id Ω F)).1.integers) :
    ∃ hz' : doubleMapLeft (F₂ := F) π z ∈ (graphPlace hM hF π).1.integers,
      evalAtGraph hM hF π ⟨doubleMapLeft (F₂ := F) π z, hz'⟩ =
        π (evalAtGraph hF hF (AlgHom.id Ω F) ⟨z, hz⟩) ∧
      ((graphPlace hF hF (AlgHom.id Ω F)).1.ord z = 0 →
        (graphPlace hM hF π).1.ord (doubleMapLeft (F₂ := F) π z) = 0) := by
  let α := doubleMapRight (M := F) π
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower F (DoubleField Ω F F) (DoubleField Ω F M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := F) hF)
    (isFunctionField_doubleField (K := F) hM) α
  let Γid := graphPlace hF hF (AlgHom.id Ω F)
  let Γπ := graphPlace hM hF π
  let Γπsw := swapNonConstPlace hM hF Γπ
  have hΓid_sw : swapNonConstPlace hF hF Γid = Γid := swapNonConstPlace_graphPlace_id hF
  have hres : Γπsw.1.restrict F (DoubleField Ω F F) = Γid.1 := by
    let v0 := Γπsw.1.restrict F (DoubleField Ω F F)
    have hv0_nc : v0 ∉ Set.range (constPlace F hF) := by
      rintro ⟨Q₁, hQ₁⟩
      have h1 : ∀ r : F ⊗[Ω] F, algebraMap (F ⊗[Ω] F) _ r ∈ v0.integers := fun r ↦ by
        rw [Place.mem_integers_restrict_iff]
        change α (algebraMap (F ⊗[Ω] F) _ r) ∈ Γπsw.1.integers
        induction r using TensorProduct.inductionOn with
        | tmul a b => rw [doubleMapRight_algebraMap_tmul]; exact Γπsw.2 _
        | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      exact ((mem_nonConstPlace_iff hF v0).mp h1) ⟨Q₁, hQ₁⟩
    let v0nc : NonConstPlace Ω F F := ⟨v0, (mem_nonConstPlace_iff hF v0).mpr hv0_nc⟩
    have hEq : v0nc = Γid := by
      rw [graphPlace_eq_iff]; ext x
      have hlt_up : Γπsw.1.valuation (α (includeRightDF Ω F F x - includeLeftDF Ω F F x)) < 1 := by
        have hmap : α (includeRightDF Ω F F x - includeLeftDF Ω F F x) =
            swapDF Ω M F (includeLeftDF Ω M F (π x) - includeRightDF Ω M F x) := by
          rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes, map_sub,
            swapDF_includeLeft, swapDF_includeRight]; rfl
        rw [hmap, swapNonConstPlace_valuation hM hF Γπ]
        have hL : includeLeftDF Ω M F (π x) ∈ Γπ.1.integers :=
          Γπ.1.algebraMap_mem_integers (π x)
        have hR : includeRightDF Ω M F x ∈ Γπ.1.integers := by
          have := Γπ.2 ((1 : M) ⊗ₜ[Ω] x); rwa [algebraMap_tmul_eq, map_one, one_mul] at this
        exact (evalAtGraph_eq_zero_iff hM hF π ⟨_, sub_mem hL hR⟩).mp (by
          have hsub : (⟨includeLeftDF Ω M F (π x) - includeRightDF Ω M F x,
              sub_mem hL hR⟩ : Γπ.1.integers) =
              ⟨includeLeftDF Ω M F (π x), hL⟩ - ⟨includeRightDF Ω M F x, hR⟩ :=
            Subtype.ext rfl
          rw [hsub, map_sub, evalAtGraph_includeLeft, evalAtGraph_includeRight, sub_self])
      have hval := Place.valuation_algebraMap_restrict (k := F) (F := DoubleField Ω F F)
        (P' := Γπsw.1) (includeRightDF Ω F F x - includeLeftDF Ω F F x)
      change Γπsw.1.valuation (α _) = v0.valuation _ ^ _ at hval
      have h1 : v0.valuation (includeRightDF Ω F F x - includeLeftDF Ω F F x) < 1 := by
        rw [hval] at hlt_up; by_contra hge; push Not at hge
        exact hlt_up.not_ge (one_le_pow₀ hge)
      rw [← sub_eq_zero]
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := v0.integers)
        ⟨includeRightDF Ω F F x - includeLeftDF Ω F F x,
          v0.mem_integers_iff.mpr h1.le⟩).mpr (v0.mem_maximalIdeal_iff_valuation_lt_one.mpr h1)
      have h3 : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] x - x ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]; convert h2 using 2; apply Subtype.ext
        change algebraMap (F ⊗[Ω] F) _ (1 ⊗ₜ[Ω] x - x ⊗ₜ[Ω] 1) = _
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      rw [map_sub] at h3
      have hR : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] x) = PrimeCorrField.rightHom v0nc x := rfl
      have hL : (v0.residueHom v0nc.2) (x ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v0nc x :=
        (v0.residueHom v0nc.2).commutes x
      rwa [hR, hL] at h3
    exact congrArg Subtype.val hEq
  have hval_pull : ∀ y : DoubleField Ω F F,
      Γπ.1.valuation (doubleMapLeft (F₂ := F) π y) =
        Γid.1.valuation y ^ Place.ramificationIdx (DoubleField Ω F F) Γπsw.1 := fun y ↦ by
    have h1 : Γπ.1.valuation (doubleMapLeft (F₂ := F) π y) =
        Γπsw.1.valuation (α (swapDF Ω F F y)) := by
      rw [← swapDF_doubleMapLeft, swapNonConstPlace_valuation hM hF Γπ]
    have h2 := Place.valuation_algebraMap_restrict (k := F) (F := DoubleField Ω F F)
      (P' := Γπsw.1) (swapDF Ω F F y)
    change Γπsw.1.valuation (α (swapDF Ω F F y)) = _ at h2
    have h3 : Γid.1.valuation (swapDF Ω F F y) = Γid.1.valuation y := by
      conv_lhs => rw [← hΓid_sw]
      exact swapNonConstPlace_valuation hF hF Γid y
    rw [h1, h2, hres, h3]
  have hz' : doubleMapLeft (F₂ := F) π z ∈ Γπ.1.integers := by
    rw [Place.mem_integers_iff, hval_pull]
    exact pow_le_one₀ zero_le (Γid.1.mem_integers_iff.mp hz)
  refine ⟨hz', ?_, fun hz0 ↦ ?_⟩
  · let a := evalAtGraph hF hF (AlgHom.id Ω F) ⟨z, hz⟩
    have hlt_base : Γid.1.valuation (z - includeLeftDF Ω F F a) < 1 :=
      (evalAtGraph_eq_zero_iff hF hF (AlgHom.id Ω F)
        (⟨z, hz⟩ - ⟨includeLeftDF Ω F F a, Γid.1.algebraMap_mem_integers a⟩)).mp
        (by rw [map_sub, evalAtGraph_includeLeft, sub_self])
    have hlt_up : Γπ.1.valuation (doubleMapLeft (F₂ := F) π z - includeLeftDF Ω M F (π a)) < 1 := by
      rw [← doubleMapLeft_includeLeft (F₂ := F) π a, ← map_sub, hval_pull]
      exact pow_lt_one₀ zero_le hlt_base (Place.ramificationIdx_pos _ _).ne'
    have h0 := (evalAtGraph_eq_zero_iff hM hF π
      (⟨doubleMapLeft (F₂ := F) π z, hz'⟩ -
        ⟨includeLeftDF Ω M F (π a), Γπ.1.algebraMap_mem_integers (π a)⟩)).mpr hlt_up
    rw [map_sub, evalAtGraph_includeLeft, sub_eq_zero] at h0
    exact h0
  · by_cases hz_ne : z = 0
    · subst hz_ne; simp
    · have hv1 : Γid.1.valuation z = 1 := by
        rw [Γid.1.valuation_eq_exp_neg_ord hz_ne, hz0, neg_zero]; rfl
      refine ord_eq_zero_of_valuation_eq_one Γπ.1 ((map_ne_zero _).mpr hz_ne) ?_
      rw [hval_pull, hv1, one_pow]

/-! ### 4. Lifting Lemma and Local Intersection Pullback Formulas -/

private theorem localGraphInter_constConorm_ofPoint_eq_zero (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] (f : F →ₐ[Ω] M) (P : Place Ω M)
    {Qinf : Place Ω F} (hne : Qinf ≠ placeRestrictAlgHom hF hM f P) :
    localGraphInter hM hF f P (constConorm M hF (WeilDivisor.ofPoint Qinf)) = 0 := by
  rw [localGraphInter_constConorm]
  let _ := f.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM f
  change (Divisor.conorm Ω M (WeilDivisor.ofPoint Qinf)).coeff P = 0
  rw [Divisor.coeff_conorm]
  change (Place.ramificationIdx F P : ℤ) *
    (WeilDivisor.ofPoint Qinf).coeff (placeRestrictAlgHom hF hM f P) = 0
  rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]

/-- Universal lifting lemma: for `v ≠ Γ_f` and `P : Place Ω M` (`Q = f^* P`), there exist
`Qinf ≠ Q`, `N : ℕ`, `z : (DoubleField Ω M F)ˣ`, and `E ≥ 0` with `div z = v + E - N • Qinf`,
`Γ_f.ord z = 0`, `(constPlace P).ord (swapDF z) = 0`, and `(specDiv P E).coeff Q = 0`. -/
private theorem exists_lift_with_ord_zero (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (f : F →ₐ[Ω] M) (P : Place Ω M)
    (v : NonConstPlace Ω M F) (hv : v ≠ graphPlace hM hF f) :
    let hE := isFunctionField_doubleField (K := M) hF
    let Q := placeRestrictAlgHom hF hM f P
    ∃ (Qinf : Place Ω F) (N : ℕ) (z : (DoubleField Ω M F)ˣ) (E : Divisor M (DoubleField Ω M F)),
      Qinf ≠ Q ∧ 0 ≤ E ∧
      Divisor.principal hE z =
        WeilDivisor.ofPoint v.1 + E - (N : ℤ) • constConorm M hF (WeilDivisor.ofPoint Qinf) ∧
      (graphPlace hM hF f).1.ord (z : DoubleField Ω M F) = 0 ∧
      (constPlace F hM P).ord (swapDF Ω M F (z : DoubleField Ω M F)) = 0 ∧
      (specDiv hM hF P E).coeff Q = 0 := by
  classical
  dsimp only
  let hE := isFunctionField_doubleField (K := M) hF
  let Q := placeRestrictAlgHom hF hM f P
  have _ : Infinite (Place Ω F) := Place.infinite hF
  let S : Finset (Place Ω F) := insert Q (specDiv hM hF P (WeilDivisor.ofPoint v.1)).support
  obtain ⟨Qinf, hQinf⟩ := Infinite.exists_notMem_finset S
  have hQinf_ne : Qinf ≠ Q := fun h ↦ hQinf (Finset.mem_insert.mpr (Or.inl h))
  let N : ℕ := 2 * genus Ω F + v.1.degree + 2
  let D₁ : Divisor M (DoubleField Ω M F) :=
    (N : ℤ) • constConorm M hF (WeilDivisor.ofPoint Qinf) - WeilDivisor.ofPoint v.1
  have hdeg_D₁ : Divisor.degree D₁ = (2 * genus Ω F + 2 : ℤ) := by
    simp only [D₁, map_sub, map_zsmul, degree_constConorm, Divisor.degree_ofPoint,
      place_degree_eq_one hF Qinf, N]
    push_cast; ring
  have hdeg_sp : Divisor.degree (specDiv hM hF P D₁) = (2 * genus Ω F + 2 : ℤ) := by
    rw [degree_specDiv, hdeg_D₁]
  have hdim_D₁ : (D₁.dim : ℤ) = (genus Ω F : ℤ) + 3 := by
    have h1 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hE
      (isIntegrallyClosedIn_doubleField (K := M) hF) (D := D₁)
      (by rw [genus_doubleField (K := M) hF, hdeg_D₁]; omega)
    rw [genus_doubleField (K := M) hF, hdeg_D₁] at h1; omega
  have hdim_sp : ((specDiv hM hF P D₁).dim : ℤ) = (genus Ω F : ℤ) + 3 := by
    have h1 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF
      isIntegrallyClosedIn_of_isAlgClosed (D := specDiv hM hF P D₁) (by rw [hdeg_sp]; omega)
    rw [hdeg_sp] at h1; omega
  have hdim_sub : ((specDiv hM hF P D₁ - WeilDivisor.ofPoint Q).dim : ℤ) = (genus Ω F : ℤ) + 2 :=
    by
      have hdeg_sub : Divisor.degree (specDiv hM hF P D₁ - WeilDivisor.ofPoint Q) =
          (2 * genus Ω F + 1 : ℤ) := by
        rw [map_sub, hdeg_sp, Divisor.degree_ofPoint, place_degree_eq_one hF Q]; ring
      have h1 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF
        isIntegrallyClosedIn_of_isAlgClosed (D := specDiv hM hF P D₁ - WeilDivisor.ofPoint Q)
        (by rw [hdeg_sub]; omega)
      rw [hdeg_sub] at h1; omega
  have hdim_eq : D₁.dim = (specDiv hM hF P D₁).dim := by omega
  have hr_exists : ∃ r₁ ∈ riemannRochSpace (specDiv hM hF P D₁),
      r₁ ∉ riemannRochSpace (specDiv hM hF P D₁ - WeilDivisor.ofPoint Q) := by
    by_contra hall; push Not at hall
    have hle : riemannRochSpace (specDiv hM hF P D₁) ≤
        riemannRochSpace (specDiv hM hF P D₁ - WeilDivisor.ofPoint Q) := fun r hr ↦ hall r hr
    have _ : FiniteDimensional Ω (riemannRochSpace (specDiv hM hF P D₁ - WeilDivisor.ofPoint Q)) :=
      finiteDimensional_riemannRochSpace hF _
    have hfr := Submodule.finrank_mono hle
    rw [← Divisor.dim_def, ← Divisor.dim_def] at hfr
    omega
  obtain ⟨r₁, hr₁_mem, hr₁_not⟩ := hr_exists
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hr₁_not (h0 ▸ Submodule.zero_mem _)
  obtain ⟨z₁, hz₁_mem, hz₁_ne, hz₁_int, hz₁_ord, hz₁_red⟩ :=
    exists_reduceAtP_eq_of_dim_eq hM hF P D₁ hdim_eq hr₁_mem hr₁_ne
  let Γ := graphPlace hM hF f
  have hD₁_Γ : D₁.coeff Γ.1 = 0 := by
    simp only [D₁, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      coeff_constConorm_of_not_mem_range hF _ ((mem_nonConstPlace_iff hF Γ.1).mp Γ.2), mul_zero,
      zero_sub, neg_eq_zero]
    exact WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hv (Subtype.ext heq.symm))
  have hΓ_nonneg : 0 ≤ Γ.1.ord z₁ := by
    have h1 := mem_riemannRochSpace_iff.mp hz₁_mem Γ.1
    rw [hD₁_Γ, Γ.1.valuation_eq_exp_neg_ord hz₁_ne, WithZero.exp_le_exp] at h1
    omega
  have hΓ_ord0 : Γ.1.ord z₁ = 0 := by
    by_contra hne
    have hpos : 1 ≤ Γ.1.ord z₁ := by omega
    have hz₁_sub : z₁ ∈ riemannRochSpace (D₁ - WeilDivisor.ofPoint Γ.1) := by
      rw [mem_riemannRochSpace_iff]
      intro w
      rw [w.valuation_eq_exp_neg_ord hz₁_ne, WithZero.exp_le_exp, WeilDivisor.coeff_sub]
      by_cases hw : w = Γ.1
      · subst hw; rw [WeilDivisor.coeff_ofPoint_self, hD₁_Γ]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hw, sub_zero]
        have h1 := mem_riemannRochSpace_iff.mp hz₁_mem w
        rwa [w.valuation_eq_exp_neg_ord hz₁_ne, WithZero.exp_le_exp] at h1
    have hr_sub := reduceAtP_mem_riemannRochSpace_specDiv hM hF P (D₁ - WeilDivisor.ofPoint Γ.1)
      hz₁_sub hz₁_ne hz₁_ord
    rw [hz₁_red, map_sub, specDiv_ofPoint_graphPlace] at hr_sub
    exact hr₁_not hr_sub
  let E : Divisor M (DoubleField Ω M F) := Divisor.principal hE (Units.mk0 z₁ hz₁_ne) + D₁
  have hE_nonneg : 0 ≤ E := fun w ↦ by
    change 0 ≤ (Divisor.principal hE (Units.mk0 z₁ hz₁_ne) + D₁).coeff w
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have h1 := mem_riemannRochSpace_iff.mp hz₁_mem w
    rw [w.valuation_eq_exp_neg_ord hz₁_ne, WithZero.exp_le_exp] at h1
    omega
  have hE_eq : Divisor.principal hE (Units.mk0 z₁ hz₁_ne) =
      WeilDivisor.ofPoint v.1 + E - (N : ℤ) • constConorm M hF (WeilDivisor.ofPoint Qinf) := by
    simp only [E, D₁]; abel
  have hspecE_Q : (specDiv hM hF P E).coeff Q = 0 := by
    have hspE : specDiv hM hF P E =
        Divisor.principal hF (Units.mk0 r₁ hr₁_ne) + specDiv hM hF P D₁ := by
      simp only [E, map_add, specDiv_principal hM hF P z₁ hz₁_ne hz₁_int (hz₁_red.symm ▸ hr₁_ne),
        hz₁_red]
    have hge : 0 ≤ (specDiv hM hF P E).coeff Q := specDiv_nonneg hM hF P hE_nonneg Q
    by_contra hne
    have hpos : 1 ≤ (specDiv hM hF P E).coeff Q := by omega
    apply hr₁_not
    rw [mem_riemannRochSpace_iff]
    intro Q'
    rw [Q'.valuation_eq_exp_neg_ord hr₁_ne, WithZero.exp_le_exp, WeilDivisor.coeff_sub]
    by_cases hQ' : Q' = Q
    · subst hQ'; rw [WeilDivisor.coeff_ofPoint_self]
      rw [hspE, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0] at hpos
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ', sub_zero]
      have h1 := mem_riemannRochSpace_iff.mp hr₁_mem Q'
      rwa [Q'.valuation_eq_exp_neg_ord hr₁_ne, WithZero.exp_le_exp] at h1
  exact ⟨Qinf, N, Units.mk0 z₁ hz₁_ne, E, hQinf_ne, hE_nonneg, hE_eq, hΓ_ord0, hz₁_ord, hspecE_Q⟩

/-- Local intersection invariance under right-factor pullback `algConormDiv (doubleMapRight f)`. -/
theorem localGraphInter_conorm_doubleMapRight (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)] (f : F →ₐ[Ω] M)
    (P : Place Ω M) (v : NonConstPlace Ω M F) (hv : v ≠ graphPlace hM hF f) :
    localGraphInter hM hM (AlgHom.id Ω M) P
      (algConormDiv (isFunctionField_doubleField (K := M) hF)
        (isFunctionField_doubleField (K := M) hM) (doubleMapRight (M := M) f)
        (WeilDivisor.ofPoint v.1)) =
      localGraphInter hM hF f P (WeilDivisor.ofPoint v.1) := by
  let hEF := isFunctionField_doubleField (K := M) hF
  let hEM := isFunctionField_doubleField (K := M) hM
  let Q := placeRestrictAlgHom hF hM f P
  obtain ⟨Qinf, N, z, E, hQinf_ne, hE_nonneg, hz_div, hz_Γ, hz_P, hspecE_Q⟩ :=
    exists_lift_with_ord_zero hM hF f P v hv
  have hlgi_E : localGraphInter hM hF f P E = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hM hF f P hE_nonneg hspecE_Q
  have hlgi_Qinf : localGraphInter hM hF f P (constConorm M hF (WeilDivisor.ofPoint Qinf)) = 0 :=
    localGraphInter_constConorm_ofPoint_eq_zero hM hF f P hQinf_ne
  have hbase := localGraphInter_principal hM hF f P z hz_Γ
  dsimp only at hbase
  rw [hz_div, map_sub, map_add, map_zsmul, hlgi_E, hlgi_Qinf, add_zero, smul_zero, sub_zero,
    hz_P, add_zero] at hbase
  -- Now push `z` forward via `doubleMapRight f` to `M × M`.
  let α := doubleMapRight (M := M) f
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F) (DoubleField Ω M M) :=
    IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
  have _ := finiteDimensional_of_isFunctionField hEF hEM α
  let w : (DoubleField Ω M M)ˣ := Units.map α.toRingHom.toMonoidHom z
  have hz_int_Γ : (z : DoubleField Ω M F) ∈ (graphPlace hM hF f).1.integers :=
    (graphPlace hM hF f).1.mem_integers_iff_ord_nonneg.mpr hz_Γ.ge
  obtain ⟨hw_int_Γ, hw_ev, hw_Γ⟩ := evalAtGraph_doubleMapRight hM hF f hz_int_Γ
  have hw_Γ0 : (graphPlace hM hM (AlgHom.id Ω M)).1.ord (w : DoubleField Ω M M) = 0 := hw_Γ hz_Γ
  have hw_div : Divisor.principal hEM w =
      algConormDiv hEF hEM α (WeilDivisor.ofPoint v.1) + algConormDiv hEF hEM α E -
        (N : ℤ) • algConormDiv hEF hEM α (constConorm M hF (WeilDivisor.ofPoint Qinf)) := by
    have h1 : Divisor.principal hEM w = algConormDiv hEF hEM α (Divisor.principal hEF z) :=
      (Divisor.conorm_principal M (DoubleField Ω M M) hEF hEM z).symm
    rw [h1, hz_div, map_sub, map_add, map_zsmul]
  have hw_P0 : (constPlace M hM P).ord (swapDF Ω M M (w : DoubleField Ω M M)) = 0 := by
    have hsw : swapDF Ω M M (w : DoubleField Ω M M) =
        doubleMapLeft (F₂ := M) f (swapDF Ω M F (z : DoubleField Ω M F)) := by
      apply (swapDF Ω M M).injective
      rw [swapDF_doubleMapLeft]
      have h1 : swapDF Ω M M (swapDF Ω M M (w : DoubleField Ω M M)) = (w : DoubleField Ω M M) := by
        rw [← swapDF_symm]; exact (swapDF Ω M M).apply_symm_apply _
      have h2 : swapDF Ω F M (swapDF Ω M F (z : DoubleField Ω M F)) = (z : DoubleField Ω M F) := by
        rw [← swapDF_symm]; exact (swapDF Ω M F).symm_apply_apply _
      rw [h1, h2]; rfl
    rw [hsw, constPlace_ord_doubleMapLeft hM f P (swapDF Ω M F z), hz_P]
  have hcon_E_nonneg : 0 ≤ algConormDiv hEF hEM α E :=
    Divisor.conorm_nonneg M (DoubleField Ω M M) hE_nonneg
  have hcon_Qinf_nonneg :
      0 ≤ algConormDiv hEF hEM α (constConorm M hF (WeilDivisor.ofPoint Qinf)) :=
    Divisor.conorm_nonneg M (DoubleField Ω M M) (fun u ↦ by
      change 0 ≤ (constConorm M hF (WeilDivisor.ofPoint Qinf)).coeff u
      by_cases hu : u ∈ Set.range (constPlace M hF)
      · rcases hu with ⟨Q', rfl⟩
        rw [coeff_constConorm_constPlace]
        exact WeilDivisor.ofPoint_nonneg Qinf Q'
      · rw [coeff_constConorm_of_not_mem_range hF _ hu])
  have hspec_con : ∀ D : Divisor M (DoubleField Ω M F), (specDiv hM hF P D).coeff Q = 0 →
      (specDiv hM hM P (algConormDiv hEF hEM α D)).coeff
        (placeRestrictAlgHom hM hM (AlgHom.id Ω M) P) = 0 := fun D hD ↦ by
    rw [← specDiv_conorm_doubleMapRight hM hF hM P f D, placeRestrictAlgHom_id hM P]
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hM f
    change (Divisor.conorm Ω M (specDiv hM hF P D)).coeff P = 0
    rw [Divisor.coeff_conorm]
    change (Place.ramificationIdx F P : ℤ) * (specDiv hM hF P D).coeff Q = 0
    rw [hD, mul_zero]
  have hlgi_con_E : localGraphInter hM hM (AlgHom.id Ω M) P (algConormDiv hEF hEM α E) = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hM hM (AlgHom.id Ω M) P hcon_E_nonneg
      (hspec_con E hspecE_Q)
  have hlgi_con_Qinf : localGraphInter hM hM (AlgHom.id Ω M) P
      (algConormDiv hEF hEM α (constConorm M hF (WeilDivisor.ofPoint Qinf))) = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hM hM (AlgHom.id Ω M) P hcon_Qinf_nonneg
      (hspec_con _ (by rw [specDiv_constConorm, WeilDivisor.coeff_ofPoint_of_ne hQinf_ne.symm]))
  have hup := localGraphInter_principal hM hM (AlgHom.id Ω M) P w hw_Γ0
  dsimp only at hup
  rw [hw_div, map_sub, map_add, map_zsmul, hlgi_con_E, hlgi_con_Qinf, add_zero, smul_zero, sub_zero,
    hw_P0, add_zero] at hup
  exact hup.trans (by rw [show evalAtGraph hM hM (AlgHom.id Ω M) ⟨w, _⟩ =
    evalAtGraph hM hF f ⟨z, hz_int_Γ⟩ from hw_ev]; exact hbase.symm)

/-- Global intersection invariance under right-factor pullback `algConormDiv (doubleMapRight f)`. -/
theorem graphInter_conorm_doubleMapRight (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)] (f : F →ₐ[Ω] M)
    (D : Divisor M (DoubleField Ω M F)) :
    graphInter hM hM (AlgHom.id Ω M)
      (algConormDiv (isFunctionField_doubleField (K := M) hF)
        (isFunctionField_doubleField (K := M) hM) (doubleMapRight (M := M) f) D) =
      graphInter hM hF f D := by
  let hEF := isFunctionField_doubleField (K := M) hF
  let hEM := isFunctionField_doubleField (K := M) hM
  let α := doubleMapRight (M := M) f
  let Γf := graphPlace hM hF f
  let Γid := graphPlace hM hM (AlgHom.id Ω M)
  have hne_case : ∀ D₀ : Divisor M (DoubleField Ω M F), D₀.coeff Γf.1 = 0 →
      graphInter hM hM (AlgHom.id Ω M) (algConormDiv hEF hEM α D₀) = graphInter hM hF f D₀ := by
    intro D₀ hD₀
    have hcoeff_id : (algConormDiv hEF hEM α D₀).coeff Γid.1 = 0 := by
      let _ := α.toRingHom.toAlgebra
      have _ : IsScalarTower M (DoubleField Ω M F) (DoubleField Ω M M) :=
        IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
      have _ := finiteDimensional_of_isFunctionField hEF hEM α
      change (Divisor.conorm M (DoubleField Ω M M) D₀).coeff Γid.1 = 0
      rw [Divisor.coeff_conorm]
      have hres : Γid.1.restrict M (DoubleField Ω M F) = Γf.1 :=
        (Place.eq_of_integers_le (P := Γf.1) (Q := Γid.1.restrict M (DoubleField Ω M F))
          fun y hy ↦ by
            obtain ⟨hy', _, _⟩ := evalAtGraph_doubleMapRight hM hF f hy
            exact (Place.mem_integers_restrict_iff
              (k := M) (F := DoubleField Ω M F) Γid.1 y).mpr hy').symm
      rw [hres, hD₀, mul_zero]
    rw [graphInter_eq_finsum_of_coeff_eq_zero hM hM (AlgHom.id Ω M) hcoeff_id,
      graphInter_eq_finsum_of_coeff_eq_zero hM hF f hD₀]
    refine finsum_congr fun P ↦ ?_
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul]; congr 1
    by_cases hv_c : v ∈ Set.range (constPlace M hF)
    · rcases hv_c with ⟨Q, rfl⟩
      have hconst_eq : algConormDiv hEF hEM α (constConorm M hF (WeilDivisor.ofPoint Q)) =
          constConorm M hM (algConormDiv hF hM f (WeilDivisor.ofPoint Q)) := by
        refine WeilDivisor.ext fun w ↦ ?_
        let _ := α.toRingHom.toAlgebra
        have _ : IsScalarTower M (DoubleField Ω M F) (DoubleField Ω M M) :=
          IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
        have _ := finiteDimensional_of_isFunctionField hEF hEM α
        by_cases hw : w ∈ Set.range (constPlace M hM)
        · rcases hw with ⟨P', rfl⟩
          change (Divisor.conorm M (DoubleField Ω M M) _).coeff (constPlace M hM P') = _
          rw [Divisor.coeff_conorm, constPlace_restrict_doubleMapRight hM hF hM f P',
            coeff_constConorm_constPlace, coeff_constConorm_constPlace]
          let _ := f.toRingHom.toAlgebra
          have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
          have _ := finiteDimensional_of_isFunctionField hF hM f
          change (Place.ramificationIdx (DoubleField Ω M F) (constPlace M hM P') : ℤ) * _ =
            (Divisor.conorm Ω M (WeilDivisor.ofPoint Q)).coeff P'
          rw [Divisor.coeff_conorm]
          congr 1
          obtain ⟨tQ, htQ⟩ := Place.exists_isUniformizer (P'.restrict Ω F)
          have htQ1 : (P'.restrict Ω F).ord tQ = 1 :=
            (P'.restrict Ω F).isUniformizer_iff_ord_eq_one.mp htQ
          have h1 := Place.ord_algebraMap_restrict (k := M) (F := DoubleField Ω M F)
            (P' := constPlace M hM P') (includeRightDF Ω M F tQ)
          rw [constPlace_restrict_doubleMapRight hM hF hM f P', constPlace_ord_includeRight,
            htQ1, mul_one] at h1
          have h2 : (constPlace M hM P').ord (α (includeRightDF Ω M F tQ)) =
              P'.ord (f tQ) := by
            rw [doubleMapRight_includeRight, constPlace_ord_includeRight]
          have h3 := Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := P') tQ
          rw [htQ1, mul_one] at h3
          change (constPlace M hM P').ord (α (includeRightDF Ω M F tQ)) = _ at h1
          rw [h2] at h1
          exact_mod_cast (h1.symm.trans h3)
        · change (Divisor.conorm M (DoubleField Ω M M) _).coeff w = _
          rw [Divisor.coeff_conorm, coeff_constConorm_of_not_mem_range hM _ hw]
          have hw_nc : w.restrict M (DoubleField Ω M F) ∉ Set.range (constPlace M hF) := by
            rintro ⟨Q', hQ'⟩
            have h1 : ∀ r : M ⊗[Ω] F, algebraMap (M ⊗[Ω] F) _ r ∈
                (w.restrict M (DoubleField Ω M F)).integers := fun r ↦ by
              rw [Place.mem_integers_restrict_iff]
              change α (algebraMap (M ⊗[Ω] F) _ r) ∈ w.integers
              induction r using TensorProduct.inductionOn with
              | tmul m x =>
                rw [doubleMapRight_algebraMap_tmul]
                exact (mem_nonConstPlace_iff hM w).mpr hw _
              | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
            exact ((mem_nonConstPlace_iff hF _).mp h1) ⟨Q', hQ'⟩
          rw [coeff_constConorm_of_not_mem_range hF _ hw_nc, mul_zero]
      rw [← constConorm_ofPoint, hconst_eq, localGraphInter_constConorm,
        localGraphInter_constConorm, algConormDiv_id]
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv_c⟩
      have hv_ne : vnc ≠ Γf := fun h ↦
        (Finsupp.mem_support_iff.mp hv) (by
          change D₀.coeff v = 0; rw [show v = Γf.1 from congrArg Subtype.val h]; exact hD₀)
      exact localGraphInter_conorm_doubleMapRight hM hF f P vnc hv_ne
  -- Reduce arbitrary `D` to `D₀ := D - (D.coeff Γf) • div tΓ`.
  obtain ⟨Q₀⟩ := Place.nonempty hF
  obtain ⟨t, ht_u⟩ := Place.exists_isUniformizer Q₀
  obtain ⟨ht_tr, ht_sep⟩ := Q₀.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF
    (Q₀.isUniformizer_iff_ord_eq_one.mp ht_u)
  have _ : Algebra.IsSeparable Ω⟮t⟯ F := ht_sep
  let tΓ := includeRightDF Ω M F t - includeLeftDF Ω M F (f t)
  have ht_ord1 : Γf.1.ord tΓ = 1 := graphPlace_ord_sub_eq_one hM hF f ht_tr
  have ht_ne : tΓ ≠ 0 := fun h0 ↦ by rw [h0, Γf.1.ord_zero] at ht_ord1; omega
  let k : ℤ := D.coeff Γf.1
  let D₀ : Divisor M (DoubleField Ω M F) := D - k • Divisor.principal hEF (Units.mk0 tΓ ht_ne)
  have hD₀ : D₀.coeff Γf.1 = 0 := by
    simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, Divisor.coeff_principal,
      Units.val_mk0, ht_ord1, mul_one, sub_self, k]
  have hD_eq : D = D₀ + k • Divisor.principal hEF (Units.mk0 tΓ ht_ne) := by simp [D₀]
  have hprin : graphInter hM hM (AlgHom.id Ω M)
      (algConormDiv hEF hEM α (Divisor.principal hEF (Units.mk0 tΓ ht_ne))) =
      graphInter hM hF f (Divisor.principal hEF (Units.mk0 tΓ ht_ne)) := by
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M F) (DoubleField Ω M M) :=
      IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
    have _ := finiteDimensional_of_isFunctionField hEF hEM α
    have hcon_p : algConormDiv hEF hEM α (Divisor.principal hEF (Units.mk0 tΓ ht_ne)) =
        Divisor.principal hEM (Units.map α.toRingHom.toMonoidHom (Units.mk0 tΓ ht_ne)) :=
      Divisor.conorm_principal M (DoubleField Ω M M) hEF hEM (Units.mk0 tΓ ht_ne)
    rw [hcon_p, graphInter_principal hM hM (AlgHom.id Ω M), ← hcon_p,
      degree_transposeDiv_algConormDiv_doubleMapRight hM hF hM f,
      graphInter_principal hM hF f]
  rw [hD_eq, map_add, map_zsmul, map_add, map_zsmul, map_add, map_zsmul, hne_case D₀ hD₀, hprin]

/-- **Rosati trace of `Γ_f^T ∘ ψ`**: for `ψ = mkDivCorr hM hF D` and `f : F →ₐ[Ω] M`,
`rosatiTrace hM (compCorr (transpose (graphCorr f)) ψ) =`
`algFinrank f * deg D + deg (transposeDiv D) - graphInter f D`. -/
theorem rosatiTrace_comp_transpose_graph (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)] (f : F →ₐ[Ω] M)
    (D : Divisor M (DoubleField Ω M F)) :
    rosatiTrace hM (compCorr hM hF hM (transpose hM hF (graphCorr hM hF f)) (mkDivCorr hM hF D)) =
      (algFinrank f : ℤ) * Divisor.degree D + Divisor.degree (transposeDiv hM hF D) -
        graphInter hM hF f D := by
  rw [graphCorr_def, transpose_mkDivCorr, transposeDiv_ofPoint_nonConst, compCorr_mkDivCorr,
    compDiv_ofPoint_nonConst, compDivPrime_swap_graphPlace hM hF hM f D, rosatiTrace_mkDivCorr,
    degree_transposeDiv_algConormDiv_doubleMapRight hM hF hM f D,
    graphInter_conorm_doubleMapRight hM hF f D,
    degree_algConormDiv (isFunctionField_doubleField (K := M) hF)
      (isFunctionField_doubleField (K := M) hM) (doubleMapRight (M := M) f) D,
    finrank_doubleMapRight hM hF hM f]

@[simp]
theorem rosatiTrace_transpose_graph_mul_graph (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)] (f : F →ₐ[Ω] M) :
    rosatiTrace hM (compCorr hM hF hM (transpose hM hF (graphCorr hM hF f)) (graphCorr hM hF f)) =
      2 * (algFinrank f : ℤ) * (genus Ω F : ℤ) := by
  have htr_gr :=
    rosatiTrace_comp_transpose_graph hM hF f (WeilDivisor.ofPoint (graphPlace hM hF f).1)
  rw [← graphCorr_def] at htr_gr
  rw [htr_gr, Divisor.degree_ofPoint, graphPlace_degree, transposeDiv_ofPoint_nonConst,
    Divisor.degree_ofPoint, graphInter_ofPoint_graphPlace]
  have hdeg_sw : ((swapNonConstPlace hM hF (graphPlace hM hF f)).1.degree : ℤ) = algFinrank f := by
    have h1 := degree_specDiv hF hM (Classical.choice (Place.nonempty hF))
      (WeilDivisor.ofPoint (swapNonConstPlace hM hF (graphPlace hM hF f)).1)
    rw [Divisor.degree_ofPoint] at h1
    rw [← h1]
    have htr : specDiv hF hM (Classical.choice (Place.nonempty hF))
        (WeilDivisor.ofPoint (swapNonConstPlace hM hF (graphPlace hM hF f)).1) =
        algConormDiv hF hM f (WeilDivisor.ofPoint (Classical.choice (Place.nonempty hF))) := by
      let _Q := Classical.choice (Place.nonempty hF)
      let Γ := graphPlace hM hF f
      let u := swapNonConstPlace hM hF Γ
      let eΓ : PrimeCorrField Γ ≃ₐ[Ω] M :=
        { (graphResidueEquiv hM hF f).toRingEquiv with
          commutes' := fun c ↦ (graphResidueEquiv hM hF f).commutes (algebraMap Ω M c) }
      let e : PrimeCorrField u ≃ₐ[Ω] M := (swapPrimeCorrField hM hF Γ).symm.trans eΓ
      have hR : PrimeCorrField.rightHom u = e.symm.toAlgHom := AlgHom.ext fun m ↦ e.injective (by
        change e (PrimeCorrField.rightHom u m) = e (e.symm m); rw [AlgEquiv.apply_symm_apply]
        have hsw : (swapPrimeCorrField hM hF Γ).symm (PrimeCorrField.rightHom u m) =
            PrimeCorrField.leftHom Γ m := by
          apply (swapPrimeCorrField hM hF Γ).injective; rw [AlgEquiv.apply_symm_apply]
          exact (swapPrimeCorrField_leftHom hM hF Γ m).symm
        change eΓ ((swapPrimeCorrField hM hF Γ).symm (PrimeCorrField.rightHom u m)) = m
        rw [hsw]; exact (graphResidueEquiv hM hF f).commutes m)
      have hL : PrimeCorrField.leftHom u = e.symm.toAlgHom.comp f :=
          AlgHom.ext fun x ↦ e.injective (by
        change e (PrimeCorrField.leftHom u x) = e (e.symm (f x)); rw [AlgEquiv.apply_symm_apply]
        have hsw : (swapPrimeCorrField hM hF Γ).symm (PrimeCorrField.leftHom u x) =
            PrimeCorrField.rightHom Γ x := by
          apply (swapPrimeCorrField hM hF Γ).injective; rw [AlgEquiv.apply_symm_apply]
          exact (swapPrimeCorrField_rightHom hM hF Γ x).symm
        change eΓ ((swapPrimeCorrField hM hF Γ).symm (PrimeCorrField.leftHom u x)) = f x
        rw [hsw]
        have hΓ := (graphPlace_eq_iff hM hF f Γ).mp rfl
        rw [AlgHom.congr_fun hΓ x, AlgHom.comp_apply]
        exact (graphResidueEquiv hM hF f).commutes (f x))
      have hfr1 : algFinrank e.symm.toAlgHom = 1 := by
        let _ := e.symm.toAlgHom.toRingHom.toAlgebra
        exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl M) e.toRingEquiv
          (RingHom.ext fun m ↦ by change m = e (e.symm m); rw [e.apply_symm_apply])).trans
            (Module.finrank_self M)
      rw [specDiv_ofPoint_nonConst, specDivPrime_def, spanDivisorHom_apply, hL, hR,
        algConormDiv_comp hF hM (PrimeCorrField.isFunctionField u hF hM) f e.symm.toAlgHom,
        algNormDiv_algConormDiv hM (PrimeCorrField.isFunctionField u hF hM) e.symm.toAlgHom, hfr1,
        Nat.cast_one, one_zsmul]
    rw [htr, degree_algConormDiv hF hM f, Divisor.degree_ofPoint, place_degree_eq_one hF]
    push_cast; ring
  rw [hdeg_sw]; push_cast; ring

/-! ### 5. Left Pullback of Intersection and the Rosati Trace Pullback Formula -/

/-- Local intersection under left-factor pullback `conormDoubleMapLeft π`. -/
theorem localGraphInter_conorm_doubleMapLeft (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] F)] [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (π : F →ₐ[Ω] M)
    (P : Place Ω M) (v : NonConstPlace Ω F F) (hv : v ≠ graphPlace hF hF (AlgHom.id Ω F)) :
    let _ := π.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hM π
    localGraphInter hM hF π P (conormDoubleMapLeft hF hM hF π (WeilDivisor.ofPoint v.1)) =
      (Place.ramificationIdx F P : ℤ) *
        localGraphInter hF hF (AlgHom.id Ω F) (placeRestrictAlgHom hF hM π P)
          (WeilDivisor.ofPoint v.1) := by
  let _ := π.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM π
  let _hEF := isFunctionField_doubleField (K := F) hF
  let hEM := isFunctionField_doubleField (K := M) hF
  let Q := placeRestrictAlgHom hF hM π P
  obtain ⟨Qinf, N, z, E, hQinf_ne, hE_nonneg, hz_div, hz_Γ, hz_Q, hspecE_Q⟩ :=
    exists_lift_with_ord_zero hF hF (AlgHom.id Ω F) Q v hv
  have hlgi_E : localGraphInter hF hF (AlgHom.id Ω F) Q E = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hF hF (AlgHom.id Ω F) Q hE_nonneg hspecE_Q
  have hlgi_Qinf : localGraphInter hF hF (AlgHom.id Ω F) Q
      (constConorm F hF (WeilDivisor.ofPoint Qinf)) = 0 :=
    localGraphInter_constConorm_ofPoint_eq_zero hF hF (AlgHom.id Ω F) Q hQinf_ne
  have hbase := localGraphInter_principal hF hF (AlgHom.id Ω F) Q z hz_Γ
  dsimp only at hbase
  rw [hz_div, map_sub, map_add, map_zsmul, hlgi_E, hlgi_Qinf, add_zero, smul_zero, sub_zero,
    hz_Q, add_zero] at hbase
  let w : (DoubleField Ω M F)ˣ := Units.map (doubleMapLeft (F₂ := F) π).toRingHom.toMonoidHom z
  have hz_int_Γ : (z : DoubleField Ω F F) ∈ (graphPlace hF hF (AlgHom.id Ω F)).1.integers :=
    (graphPlace hF hF (AlgHom.id Ω F)).1.mem_integers_iff_ord_nonneg.mpr hz_Γ.ge
  obtain ⟨hw_int_Γ, hw_ev, hw_Γ⟩ := evalAtGraph_doubleMapLeft hF hM π hz_int_Γ
  have hw_Γ0 : (graphPlace hM hF π).1.ord (w : DoubleField Ω M F) = 0 := hw_Γ hz_Γ
  have hw_div : Divisor.principal hEM w =
      conormDoubleMapLeft hF hM hF π (WeilDivisor.ofPoint v.1) +
        conormDoubleMapLeft hF hM hF π E -
        (N : ℤ) • constConorm M hF (WeilDivisor.ofPoint Qinf) := by
    rw [← conormDoubleMapLeft_principal hF hM hF π z, hz_div, map_sub, map_add, map_zsmul,
      conormDoubleMapLeft_constConorm]
  have hw_P0 : (constPlace F hM P).ord (swapDF Ω M F (w : DoubleField Ω M F)) = 0 := by
    have hsw : swapDF Ω M F (w : DoubleField Ω M F) =
        doubleMapRight (M := F) π (swapDF Ω F F (z : DoubleField Ω F F)) :=
      swapDF_doubleMapLeft (F₂ := F) π (z : DoubleField Ω F F)
    let _ := (doubleMapRight (M := F) π).toRingHom.toAlgebra
    have _ : IsScalarTower F (DoubleField Ω F F) (DoubleField Ω F M) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := F) π).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := F) hF)
      (isFunctionField_doubleField (K := F) hM) (doubleMapRight (M := F) π)
    have hord := Place.ord_algebraMap_restrict (k := F) (F := DoubleField Ω F F)
      (P' := constPlace F hM P) (swapDF Ω F F (z : DoubleField Ω F F))
    change (constPlace F hM P).ord (doubleMapRight (M := F) π (swapDF Ω F F z)) = _ at hord
    rw [constPlace_restrict_doubleMapRight hF hF hM π P, show P.restrict Ω F = Q from rfl,
      hz_Q, mul_zero] at hord
    rw [hsw, hord]
  have hlgi_con_E : localGraphInter hM hF π P (conormDoubleMapLeft hF hM hF π E) = 0 :=
    localGraphInter_eq_zero_of_specDiv_coeff_zero hM hF π P
      (conormDoubleMapLeft_nonneg hF hM hF π hE_nonneg)
      (by
        rw [specDiv_conormDoubleMapLeft]
        rw [placeRestrictAlgHom_id hF Q] at hspecE_Q
        exact hspecE_Q)
  have hlgi_con_Qinf :
      localGraphInter hM hF π P (constConorm M hF (WeilDivisor.ofPoint Qinf)) = 0 :=
    localGraphInter_constConorm_ofPoint_eq_zero hM hF π P
      (by rw [placeRestrictAlgHom_id hF Q] at hQinf_ne; exact hQinf_ne)
  have hup := localGraphInter_principal hM hF π P w hw_Γ0
  dsimp only at hup
  rw [hw_div, map_sub, map_add, map_zsmul, hlgi_con_E, hlgi_con_Qinf, add_zero, smul_zero, sub_zero,
    hw_P0, add_zero] at hup
  have hord_ev : P.ord (evalAtGraph hM hF π
      ⟨doubleMapLeft (F₂ := F) π (z : DoubleField Ω F F), hw_int_Γ⟩) =
      (Place.ramificationIdx F P : ℤ) *
        Q.ord (evalAtGraph hF hF (AlgHom.id Ω F) ⟨z, hz_int_Γ⟩) := by
    rw [hw_ev]
    exact Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := P)
      (evalAtGraph hF hF (AlgHom.id Ω F) ⟨z, hz_int_Γ⟩)
  rw [hup, show evalAtGraph hM hF π ⟨(w : DoubleField Ω M F), _⟩ =
      evalAtGraph hM hF π ⟨doubleMapLeft (F₂ := F) π (z : DoubleField Ω F F), hw_int_Γ⟩ from rfl,
    hord_ev, ← hbase]

/-- Global intersection under left-factor pullback `conormDoubleMapLeft π`. -/
theorem graphInter_conorm_doubleMapLeft (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] F)] [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (π : F →ₐ[Ω] M)
    (D : Divisor F (DoubleField Ω F F)) :
    graphInter hM hF π (conormDoubleMapLeft hF hM hF π D) =
      (algFinrank π : ℤ) * graphInter hF hF (AlgHom.id Ω F) D := by
  classical
  let _ := π.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun c ↦ (π.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hM π
  let hEF := isFunctionField_doubleField (K := F) hF
  let _hEM := isFunctionField_doubleField (K := M) hF
  let Γid := graphPlace hF hF (AlgHom.id Ω F)
  let Γπ := graphPlace hM hF π
  have hne_case : ∀ D₀ : Divisor F (DoubleField Ω F F), D₀.coeff Γid.1 = 0 →
      graphInter hM hF π (conormDoubleMapLeft hF hM hF π D₀) =
        (algFinrank π : ℤ) * graphInter hF hF (AlgHom.id Ω F) D₀ := by
    intro D₀ hD₀
    have hcoeff_π : (conormDoubleMapLeft hF hM hF π D₀).coeff Γπ.1 = 0 := by
      simp only [conormDoubleMapLeft_apply, WeilDivisor.coeff_add,
        coeff_constConorm_of_not_mem_range hF _ ((mem_nonConstPlace_iff hF Γπ.1).mp Γπ.2),
        zero_add, coeff_transposeDiv_nonConst]
      let _ := (doubleMapRight (M := F) π).toRingHom.toAlgebra
      have _ : IsScalarTower F (DoubleField Ω F F) (DoubleField Ω F M) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := F) π).commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hEF (isFunctionField_doubleField (K := F) hM)
        (doubleMapRight (M := F) π)
      change (Divisor.conorm F (DoubleField Ω F M) (transposeDiv hF hF D₀)).coeff
        (swapNonConstPlace hM hF Γπ).1 = 0
      rw [Divisor.coeff_conorm]
      have hΓid_sw : swapNonConstPlace hF hF Γid = Γid := swapNonConstPlace_graphPlace_id hF
      have hres : (swapNonConstPlace hM hF Γπ).1.restrict F (DoubleField Ω F F) = Γid.1 :=
        (Place.eq_of_integers_le (P := Γid.1)
          (Q := (swapNonConstPlace hM hF Γπ).1.restrict F (DoubleField Ω F F)) fun y hy ↦ by
          have hy_sw : swapDF Ω F F y ∈ Γid.1.integers := by
            rw [Place.mem_integers_iff] at hy ⊢
            rw [← hΓid_sw, swapNonConstPlace_valuation hF hF Γid]; exact hy
          obtain ⟨hy', _, _⟩ := evalAtGraph_doubleMapLeft hF hM π hy_sw
          rw [Place.mem_integers_restrict_iff]
          change doubleMapRight (M := F) π y ∈ (swapNonConstPlace hM hF Γπ).1.integers
          have hmap : doubleMapRight (M := F) π y =
              swapDF Ω M F (doubleMapLeft (F₂ := F) π (swapDF Ω F F y)) := by
            rw [swapDF_doubleMapLeft]
            congr 1
            exact ((swapDF Ω F F).apply_symm_apply y).symm.trans (by rw [swapDF_symm])
          rw [hmap, Place.mem_integers_iff, swapNonConstPlace_valuation hM hF Γπ]
          exact Γπ.1.mem_integers_iff.mp hy').symm
      rw [hres, coeff_transposeDiv_nonConst hF hF D₀ Γid, hΓid_sw, hD₀, mul_zero]
    rw [graphInter_eq_finsum_of_coeff_eq_zero hM hF π hcoeff_π,
      graphInter_eq_finsum_of_coeff_eq_zero hF hF (AlgHom.id Ω F) hD₀]
    have hloc : ∀ P : Place Ω M,
        localGraphInter hM hF π P (conormDoubleMapLeft hF hM hF π D₀) =
          (Place.ramificationIdx F P : ℤ) *
            localGraphInter hF hF (AlgHom.id Ω F) (placeRestrictAlgHom hF hM π P) D₀ := fun P ↦ by
      conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
      conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D₀]
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [map_zsmul, map_zsmul, map_zsmul]
      suffices h1 : localGraphInter hM hF π P (conormDoubleMapLeft hF hM hF π
          (WeilDivisor.ofPoint v)) = (Place.ramificationIdx F P : ℤ) *
          localGraphInter hF hF (AlgHom.id Ω F) (placeRestrictAlgHom hF hM π P)
            (WeilDivisor.ofPoint v) by
        rw [h1]; simp only [zsmul_eq_mul]; ring
      by_cases hv_c : v ∈ Set.range (constPlace F hF)
      · rcases hv_c with ⟨Q, rfl⟩
        rw [conormDoubleMapLeft_ofPoint_constPlace, ← constConorm_ofPoint, ← constConorm_ofPoint,
          localGraphInter_constConorm, localGraphInter_constConorm, algConormDiv_id]
        change (Divisor.conorm Ω M (WeilDivisor.ofPoint Q)).coeff P = _
        rw [Divisor.coeff_conorm]; rfl
      · let vnc : NonConstPlace Ω F F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv_c⟩
        have hv_ne : vnc ≠ Γid := fun h ↦ (Finsupp.mem_support_iff.mp hv) (by
          change D₀.coeff v = 0; rw [show v = Γid.1 from congrArg Subtype.val h]; exact hD₀)
        exact localGraphInter_conorm_doubleMapLeft hF hM π P vnc hv_ne
    simp_rw [hloc]
    let S_F := (finite_support_localGraphInter hF hF (AlgHom.id Ω F) D₀).toFinset
    let S_M := S_F.biUnion fun Q ↦
      (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := S_M) fun P hP ↦ ?_,
      finsum_eq_sum_of_support_subset _ (s := S_F) fun Q hQ ↦ (Set.Finite.mem_toFinset _).mpr hQ,
      Finset.mul_sum]
    · rw [← Finset.sum_fiberwise_of_maps_to (s := S_M) (t := S_F)
        (g := fun P ↦ placeRestrictAlgHom hF hM π P) fun P hP ↦ by
          rcases Finset.mem_biUnion.mp hP with ⟨Q, hQ, hPQ⟩
          have heq : placeRestrictAlgHom hF hM π P = Q := (Set.Finite.mem_toFinset _).mp hPQ
          rwa [heq]]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hfib : S_M.filter (fun P ↦ placeRestrictAlgHom hF hM π P = Q) =
          (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset := by
        ext P; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        change P ∈ S_M ∧ P.restrict Ω F = Q ↔ P.restrict Ω F = Q
        rw [and_iff_right_iff_imp]
        intro hPQ
        exact Finset.mem_biUnion.mpr ⟨Q, hQ, (Set.Finite.mem_toFinset _).mpr hPQ⟩
      rw [hfib]
      have hcongr : ∑ P ∈ (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset,
          (Place.ramificationIdx F P : ℤ) *
            localGraphInter hF hF (AlgHom.id Ω F) (placeRestrictAlgHom hF hM π P) D₀ =
          ∑ P ∈ (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset,
            (Place.ramificationIdx F P : ℤ) * localGraphInter hF hF (AlgHom.id Ω F) Q D₀ :=
        Finset.sum_congr rfl fun P hP ↦ by
          have hPQ : placeRestrictAlgHom hF hM π P = Q := (Set.Finite.mem_toFinset _).mp hP
          rw [hPQ]
      rw [hcongr, ← Finset.sum_mul]
      congr 1
      have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
        (k' := Ω) (F' := M) Ω F hF Q
        (s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset)
        (fun _ ↦ Set.Finite.mem_toFinset _)
      have h1 : ∑ P ∈ (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset,
          Place.ramificationIdx F P * Place.relativeDegree Ω F P =
          ∑ P ∈ (Place.finite_setOf_restrict_eq (k' := Ω) (F' := M) Ω F Q).toFinset,
            Place.ramificationIdx F P :=
        Finset.sum_congr rfl fun P _ ↦ by
          rw [relativeDegree_eq_one_of_isAlgClosed hF hM P, mul_one]
      rw [h1] at hfund
      exact_mod_cast hfund
    · have hne : localGraphInter hF hF (AlgHom.id Ω F) (placeRestrictAlgHom hF hM π P) D₀ ≠ 0 :=
        fun h0 ↦ hP (by simp [h0])
      exact Finset.mem_biUnion.mpr
        ⟨placeRestrictAlgHom hF hM π P, (Set.Finite.mem_toFinset _).mpr hne,
          (Set.Finite.mem_toFinset _).mpr rfl⟩
  -- Reduce arbitrary `D` to `D₀ := D - (D.coeff Γid) • div tΓ`.
  obtain ⟨Q₀⟩ := Place.nonempty hF
  obtain ⟨t, ht_u⟩ := Place.exists_isUniformizer Q₀
  obtain ⟨ht_tr, ht_sep⟩ := Q₀.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF
    (Q₀.isUniformizer_iff_ord_eq_one.mp ht_u)
  have _ : Algebra.IsSeparable Ω⟮t⟯ F := ht_sep
  let tΓ := includeRightDF Ω F F t - includeLeftDF Ω F F t
  have ht_ord1 : Γid.1.ord tΓ = 1 := graphPlace_ord_sub_eq_one hF hF (AlgHom.id Ω F) ht_tr
  have ht_ne : tΓ ≠ 0 := fun h0 ↦ by rw [h0, Γid.1.ord_zero] at ht_ord1; omega
  let k : ℤ := D.coeff Γid.1
  let D₀ : Divisor F (DoubleField Ω F F) := D - k • Divisor.principal hEF (Units.mk0 tΓ ht_ne)
  have hD₀ : D₀.coeff Γid.1 = 0 := by
    simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, Divisor.coeff_principal,
      Units.val_mk0, ht_ord1, mul_one, sub_self, k]
  have hD_eq : D = D₀ + k • Divisor.principal hEF (Units.mk0 tΓ ht_ne) := by simp [D₀]
  have hprin : graphInter hM hF π
      (conormDoubleMapLeft hF hM hF π (Divisor.principal hEF (Units.mk0 tΓ ht_ne))) =
      (algFinrank π : ℤ) *
        graphInter hF hF (AlgHom.id Ω F) (Divisor.principal hEF (Units.mk0 tΓ ht_ne)) := by
    rw [conormDoubleMapLeft_principal hF hM hF π (Units.mk0 tΓ ht_ne),
      graphInter_principal hM hF π, ← conormDoubleMapLeft_principal hF hM hF π (Units.mk0 tΓ ht_ne),
      degree_transposeDiv_conormDoubleMapLeft hF hM hF π,
      graphInter_principal hF hF (AlgHom.id Ω F)]
  rw [hD_eq, map_add, map_zsmul, map_add, map_zsmul, map_add, map_zsmul, hne_case D₀ hD₀, hprin]
  simp only [zsmul_eq_mul]; ring

/-- **Rosati trace pullback formula**: for any finite cover `π : F →ₐ[Ω] M` and any
`ζ : DivCorr hF`,
`rosatiTrace hM (Γ_π^T ∘ ζ ∘ Γ_π) = algFinrank π * rosatiTrace hF ζ`. -/
theorem rosatiTrace_pullback (hF : IsFunctionField Ω F) (hM : IsFunctionField Ω M)
    [IsDomain (F ⊗[Ω] F)] [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] M)]
    (π : F →ₐ[Ω] M) (ζ : DivCorr hF) :
    rosatiTrace hM (compCorr hM hF hM (transpose hM hF (graphCorr hM hF π))
      (compCorr hM hF hF ζ (graphCorr hM hF π))) =
      (algFinrank π : ℤ) * rosatiTrace hF ζ := by
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hF hF ζ
  rw [← mkDivCorr_conormDoubleMapLeft hF hM hF π D,
    rosatiTrace_comp_transpose_graph hM hF π (conormDoubleMapLeft hF hM hF π D),
    degree_conormDoubleMapLeft hF hM hF π D,
    degree_transposeDiv_conormDoubleMapLeft hF hM hF π D,
    graphInter_conorm_doubleMapLeft hF hM π D,
    rosatiTrace_mkDivCorr]
  ring

end TracePullback

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
