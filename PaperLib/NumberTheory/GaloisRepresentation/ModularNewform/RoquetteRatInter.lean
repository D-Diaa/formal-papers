module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGraphInter

import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Local Graph Intersection Formula for the Rational Function Field

Over an algebraically closed field `Ω` and a function field `M / Ω`, this module proves the local
intersection formula on the graph `Γ_f` of a finite morphism `f : RatFunc Ω →ₐ[Ω] M`:

* `ord_eq_zero_of_valuation_eq_one` and `evalAtPlace_algHom_restrict`: valuation-to-order and
  residue-evaluation compatibility utilities used throughout the local intersection calculus.
* `localGraphInter_principal_ratFunc`: for any place `P : Place Ω M` and any unit
  `z : (DoubleField Ω M (RatFunc Ω))ˣ` with
  `(graphPlace hM (IsFunctionField.ratFunc Ω) f).1.ord z = 0`,
  `localGraphInter f P (div z) + (constPlace (RatFunc Ω) hM P).ord (swapDF z) =`
  `P.ord (evalAtGraph f z)`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField Polynomial TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

section LocalGraphInterRatFunc

variable {Ω M : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Algebra Ω M]

theorem ord_eq_zero_of_valuation_eq_one {k E : Type*} [Field k] [Field E] [Algebra k E]
    (w : Place k E) {x : E} (hx : x ≠ 0) (h : w.valuation x = 1) : w.ord x = 0 := by
  rw [w.valuation_eq_exp_neg_ord hx, ← WithZero.exp_zero, WithZero.exp_inj] at h; omega

theorem evalAtPlace_algHom_restrict {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    [Algebra Ω F₁] [Algebra Ω F₂] (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂)
    (φ : F₁ →ₐ[Ω] F₂) (w : Place Ω F₂) {P : Place Ω F₁}
    (hw : placeRestrictAlgHom hF₁ hF₂ φ w = P) (x : P.integers)
    (hx : φ x.1 ∈ w.integers) :
    evalAtPlace hF₂ w ⟨φ x.1, hx⟩ = evalAtPlace hF₁ P x := by
  set c := evalAtPlace hF₁ P x
  have hltP : P.valuation (x.1 - algebraMap Ω F₁ c) < 1 :=
    (evalAtPlace_eq_zero_iff hF₁ P ⟨x.1 - algebraMap Ω F₁ c,
      sub_mem x.2 (P.algebraMap_mem_integers c)⟩).mp (by
      rw [show (⟨x.1 - algebraMap Ω F₁ c, _⟩ : P.integers) = x - algebraMap Ω P.integers c from
        Subtype.ext rfl, map_sub, evalAtPlace_algebraMap, sub_self])
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  have hval := Place.valuation_algebraMap_restrict (k := Ω) (F := F₁) (P' := w)
    (x.1 - algebraMap Ω F₁ c)
  change w.valuation (φ (x.1 - algebraMap Ω F₁ c)) =
    (placeRestrictAlgHom hF₁ hF₂ φ w).valuation (x.1 - algebraMap Ω F₁ c) ^ _ at hval
  rw [hw, map_sub, φ.commutes] at hval
  have hltw : w.valuation (φ x.1 - algebraMap Ω F₂ c) < 1 :=
    hval ▸ pow_lt_one₀ zero_le hltP (Place.ramificationIdx_pos F₁ w).ne'
  have h0 := (evalAtPlace_eq_zero_iff hF₂ w ⟨φ x.1 - algebraMap Ω F₂ c,
    sub_mem hx (w.algebraMap_mem_integers c)⟩).mpr hltw
  rw [show (⟨φ x.1 - algebraMap Ω F₂ c, _⟩ : w.integers) =
      ⟨φ x.1, hx⟩ - algebraMap Ω w.integers c from Subtype.ext rfl,
    map_sub, evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0

private theorem one_lt_valuation_of_ord_neg {k E : Type*} [Field k] [Field E] [Algebra k E]
    (w : Place k E) {x : E} (hx : x ≠ 0) (h : w.ord x < 0) : 1 < w.valuation x := by
  rw [w.valuation_eq_exp_neg_ord hx, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by omega)

/-- Additivity of `reduceAtP` over finite sums. -/
theorem reduceAtP_sum {F : Type u} [Field F] [Algebra Ω F]
    [IsDomain (F ⊗[Ω] M)] (hM : IsFunctionField Ω M) (P : Place Ω M)
    {ι : Type*} (s : Finset ι) (g : ι → DoubleField Ω M F) :
    reduceAtP hM P (∑ i ∈ s, g i) = ∑ i ∈ s, reduceAtP hM P (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, reduceAtP_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduceAtP_add, ih]

private theorem place_mapEquiv_infty_eq [IsDomain (M ⊗[Ω] RatFunc Ω)] :
    Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm (Place.infty M) =
      constPlace M (IsFunctionField.ratFunc Ω) (Place.infty Ω) := by
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let v := Place.mapEquiv e.symm (Place.infty M)
  have hvX : v.ord (includeRightDF Ω M (RatFunc Ω) RatFunc.X) = -1 := by
    rw [show v = (Place.infty M).map e.symm from Place.mapEquiv_apply e.symm (Place.infty M),
      Place.ord_map, AlgEquiv.symm_symm, doubleFieldRatFuncEquiv_includeRight_X, Place.ord_infty,
      RatFunc.intDegree_X]
  obtain ⟨Q, hQ⟩ := (mem_range_constPlace_iff (IsFunctionField.ratFunc Ω) v).mpr
    ⟨RatFunc.X, by rw [Place.mem_integers_iff_ord_nonneg, hvX]; omega⟩
  have hQX : Q.ord (RatFunc.X : RatFunc Ω) = -1 := by
    rw [← constPlace_ord_includeRight (K := M) (IsFunctionField.ratFunc Ω) Q RatFunc.X, hQ, hvX]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q with rfl | ⟨p, hp, rfl⟩
  · exact hQ.symm
  · have h0 : 0 ≤ (Place.adicOfIrreducible hp).ord (RatFunc.X : RatFunc Ω) := by
      rw [← RatFunc.algebraMap_X, Place.ord_adicOfIrreducible_algebraMap hp]
      exact Nat.cast_nonneg _
    omega

/-- Minimal polynomial and primitive-element generation for `β = rightHom vnc RatFunc.X` in the
residue field `PrimeCorrField vnc` of an irreducible polynomial `q ∈ M[X]`. -/
private theorem ratFunc_irreducible_beta_setup [IsDomain (M ⊗[Ω] RatFunc Ω)]
    {q : M[X]} (hq_monic : q.Monic) (hq_irr : Irreducible q)
    (hv_nc : Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm
      (Place.adicOfIrreducible hq_irr) ∉ Set.range (constPlace M (IsFunctionField.ratFunc Ω))) :
    let hRF := IsFunctionField.ratFunc Ω
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
    let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv_nc⟩
    let L := PrimeCorrField vnc
    let β : L := PrimeCorrField.rightHom vnc RatFunc.X
    minpoly M β = q ∧ Module.finrank M L = q.natDegree ∧ M⟮β⟯ = ⊤ := by
  dsimp only
  let hRF := IsFunctionField.ratFunc Ω
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
  let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv_nc⟩
  let L := PrimeCorrField vnc
  have hE := isFunctionField_doubleField (K := M) hRF
  have _ : FiniteDimensional M L := v_q.finiteDimensional_residueField hE
  let β : L := PrimeCorrField.rightHom vnc RatFunc.X
  let z : DoubleField Ω M (RatFunc Ω) := e.symm (algebraMap M[X] (RatFunc M) q)
  have hz_aeval : z = Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) q :=
    doubleFieldRatFuncEquiv_symm_algebraMap q
  have hz0 : z ≠ 0 := fun h0 ↦
    RatFunc.algebraMap_ne_zero hq_irr.ne_zero (e.symm.injective (h0.trans (map_zero _).symm))
  have hv_ord : v_q.ord z = 1 := by
    rw [show v_q = (Place.adicOfIrreducible hq_irr).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hq_irr hq_irr, ite_eq_left Associated.rfl]
  have hβ_root : Polynomial.aeval β q = 0 := by
    have hz_lt : v_q.valuation z < 1 :=
      (v_q.valuation_lt_one_iff_ord_pos hz0).mpr (by rw [hv_ord]; omega)
    let iM : M →+* v_q.integers :=
      { toFun := fun m ↦ ⟨algebraMap M _ m, v_q.algebraMap_mem_integers m⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let x₀ : v_q.integers := ⟨includeRightDF Ω M (RatFunc Ω) RatFunc.X, vnc.2 (1 ⊗ₜ[Ω] RatFunc.X)⟩
    have hz_ev : (⟨z, v_q.mem_integers_iff.mpr hz_lt.le⟩ : v_q.integers) =
        Polynomial.eval₂ iM x₀ q := Subtype.ext <| by
      change z = v_q.integers.subtype (Polynomial.eval₂ iM x₀ q)
      rw [Polynomial.hom_eval₂, hz_aeval]; rfl
    have hres_ev := congrArg (IsLocalRing.residue v_q.integers) hz_ev
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr
        (v_q.mem_maximalIdeal_iff_valuation_lt_one.mpr hz_lt),
      Polynomial.hom_eval₂,
      show (IsLocalRing.residue v_q.integers).comp iM = algebraMap M L from RingHom.ext fun _ ↦ rfl,
      show IsLocalRing.residue v_q.integers x₀ = β from by
        change IsLocalRing.residue v_q.integers x₀ = v_q.residueHom vnc.2 (1 ⊗ₜ[Ω] RatFunc.X)
        rw [Place.residueHom_apply]
        exact congrArg _ (Subtype.ext (by
          change includeRightDF Ω M (RatFunc Ω) RatFunc.X =
            algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ _)
          rw [algebraMap_tmul_eq, map_one, one_mul]))] at hres_ev
    rw [Polynomial.aeval_def]; exact hres_ev.symm
  have hmin : minpoly M β = q := (minpoly.eq_of_irreducible_of_monic hq_irr hβ_root hq_monic).symm
  have hvdeg : Module.finrank M L = q.natDegree := by
    change Module.finrank M v_q.ResidueField = q.natDegree
    rw [← Place.degree_eq_finrank v_q,
      show v_q = (Place.adicOfIrreducible hq_irr).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.degree_map, Place.degree_adicOfIrreducible]
  have hβ_top : M⟮β⟯ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hsub : M⟮β⟯.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      change Module.finrank M M⟮β⟯ = Module.finrank M L
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin, hvdeg]
    exact (Submodule.eq_top_iff'.mp hsub) x
  exact ⟨hmin, hvdeg, hβ_top⟩

/-- Gauss valuation of a monic polynomial `q ∈ M[X]` at `constPlace P` and its nonzero reduction
`qBar ∈ Ω[X]` after clearing the minimum valuation `m = min_i P.ord (q.coeff i)`. -/
private theorem ratFunc_poly_gauss_reduction (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    {q : M[X]} (hq_monic : q.Monic) :
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let z := e.symm (algebraMap M[X] (RatFunc M) q)
    ∃ (m : ℤ) (qBar : Polynomial Ω), qBar ≠ 0 ∧
      (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) = m ∧
      ∀ c : Ω, qBar.eval c ≠ 0 →
        q.eval (algebraMap Ω M c) ≠ 0 ∧ P.ord (q.eval (algebraMap Ω M c)) = m := by
  classical
  dsimp only
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let z : DoubleField Ω M (RatFunc Ω) := e.symm (algebraMap M[X] (RatFunc M) q)
  have hz_aeval : z = Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) q :=
    doubleFieldRatFuncEquiv_symm_algebraMap q
  have hz0 : z ≠ 0 := fun h0 ↦
    RatFunc.algebraMap_ne_zero hq_monic.ne_zero (e.symm.injective (h0.trans (map_zero _).symm))
  let supp : Finset ℕ := q.support
  have hsupp_ne : supp.Nonempty := by
    refine ⟨q.natDegree, Polynomial.mem_support_iff.mpr ?_⟩
    rw [← Polynomial.leadingCoeff, hq_monic.leadingCoeff]; exact one_ne_zero
  let m : ℤ := supp.inf' hsupp_ne fun i ↦ P.ord (q.coeff i)
  have hm_le : ∀ i ∈ supp, m ≤ P.ord (q.coeff i) := fun i hi ↦ Finset.inf'_le _ hi
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne fun i ↦ P.ord (q.coeff i)
  obtain ⟨π, hπ⟩ := Place.exists_isUniformizer P
  have hπ1 : P.ord π = 1 := (P.isUniformizer_iff_ord_eq_one).mp hπ
  have hπ0 : π ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hπ1; omega
  let qScaled : M[X] := Polynomial.C (π ^ (-m)) * q
  have hqS_int : ∀ i, qScaled.coeff i ∈ P.integers := fun i ↦ by
    rw [Polynomial.coeff_C_mul]
    rcases eq_or_ne (q.coeff i) 0 with h0 | hne
    · simp [h0]
    · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (zpow_ne_zero _ hπ0) hne,
        P.ord_zpow π (-m), hπ1, mul_one]
      have := hm_le i (Polynomial.mem_support_iff.mpr hne); omega
  let qBar : Polynomial Ω := ∑ i ∈ supp, Polynomial.monomial i
    (evalAtPlace hM P ⟨qScaled.coeff i, hqS_int i⟩)
  have hqBar_ne : qBar ≠ 0 := by
    intro h0
    have hc0 : qBar.coeff i₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hsum_coeff : qBar.coeff i₀ = evalAtPlace hM P ⟨qScaled.coeff i₀, hqS_int i₀⟩ := by
      change (Polynomial.lcoeff Ω i₀) qBar = _
      rw [map_sum, Finset.sum_eq_single_of_mem i₀ hi₀_mem fun i _ hi ↦ by
        change (Polynomial.monomial i _).coeff i₀ = 0
        rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hi.symm]
      change (Polynomial.monomial i₀ _).coeff i₀ = _
      rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_same
    rw [hsum_coeff] at hc0
    have hlt := (evalAtPlace_eq_zero_iff hM P ⟨qScaled.coeff i₀, hqS_int i₀⟩).mp hc0
    have hne : qScaled.coeff i₀ ≠ 0 := by
      rw [Polynomial.coeff_C_mul]
      exact mul_ne_zero (zpow_ne_zero _ hπ0) (Polynomial.mem_support_iff.mp hi₀_mem)
    have hpos := (P.valuation_lt_one_iff_ord_pos hne).mp hlt
    rw [Polynomial.coeff_C_mul, P.ord_mul (zpow_ne_zero _ hπ0)
      (Polynomial.mem_support_iff.mp hi₀_mem), P.ord_zpow π (-m), hπ1, mul_one] at hpos
    omega
  refine ⟨m, qBar, hqBar_ne, ?_, ?_⟩
  · let zS : DoubleField Ω M (RatFunc Ω) := includeLeftDF Ω M (RatFunc Ω) (π ^ (-m)) * z
    have hπL0 : includeLeftDF Ω M (RatFunc Ω) (π ^ (-m)) ≠ 0 :=
      fun h0 ↦ zpow_ne_zero _ hπ0
        ((RingHom.injective (includeLeftDF Ω M (RatFunc Ω)).toRingHom)
          (h0.trans (map_zero _).symm))
    have hzS_ne : zS ≠ 0 := mul_ne_zero hπL0 hz0
    have hzS_eq : zS = ∑ i ∈ supp, includeLeftDF Ω M (RatFunc Ω) (qScaled.coeff i) *
        includeRightDF Ω M (RatFunc Ω) (RatFunc.X ^ i) := by
      rw [show zS = includeLeftDF Ω M (RatFunc Ω) (π ^ (-m)) *
          Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) q from
          congrArg (includeLeftDF Ω M (RatFunc Ω) (π ^ (-m)) * ·) hz_aeval,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, map_mul, mul_assoc, map_pow]; rfl
    have hzS_int : swapDF Ω M (RatFunc Ω) zS ∈ (constPlace (RatFunc Ω) hM P).integers := by
      rw [hzS_eq, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_mul, swapDF_includeLeft, swapDF_includeRight]
      refine mul_mem ?_ ((constPlace (RatFunc Ω) hM P).algebraMap_mem_integers _)
      rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp (hqS_int i)
    have hred_zS : reduceAtP hM P zS = algebraMap (Polynomial Ω) (RatFunc Ω) qBar := by
      rw [hzS_eq, reduceAtP_sum hM P, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hL_int : swapDF Ω M (RatFunc Ω) (includeLeftDF Ω M (RatFunc Ω) (qScaled.coeff i)) ∈
          (constPlace (RatFunc Ω) hM P).integers := by
        rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
        exact P.mem_integers_iff.mp (hqS_int i)
      have hR_int : swapDF Ω M (RatFunc Ω) (includeRightDF Ω M (RatFunc Ω) (RatFunc.X ^ i)) ∈
          (constPlace (RatFunc Ω) hM P).integers := by
        rw [swapDF_includeRight]; exact (constPlace (RatFunc Ω) hM P).algebraMap_mem_integers _
      rw [reduceAtP_mul hM P hL_int hR_int, reduceAtP_includeLeft hM P ⟨_, hqS_int i⟩,
        reduceAtP_includeRight, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]; rfl
    have hzS_ord0 : (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) zS) = 0 := by
      have hred_ne : reduceAtP hM P zS ≠ 0 := by
        rw [hred_zS]; exact RatFunc.algebraMap_ne_zero hqBar_ne
      exact (reduceAtP_ne_zero_iff hM P hzS_int hzS_ne).mp hred_ne
    have h1 : swapDF Ω M (RatFunc Ω) zS =
        includeRightDF Ω (RatFunc Ω) M (π ^ (-m)) * swapDF Ω M (RatFunc Ω) z := by
      rw [map_mul, swapDF_includeLeft]
    have hπR0 : includeRightDF Ω (RatFunc Ω) M (π ^ (-m)) ≠ 0 :=
      fun h0 ↦ zpow_ne_zero _ hπ0
        ((RingHom.injective (includeRightDF Ω (RatFunc Ω) M).toRingHom)
          (h0.trans (map_zero _).symm))
    have hsz0 : swapDF Ω M (RatFunc Ω) z ≠ 0 :=
      fun h0 ↦ hz0 ((swapDF Ω M (RatFunc Ω)).injective (h0.trans (map_zero _).symm))
    rw [h1, (constPlace (RatFunc Ω) hM P).ord_mul hπR0 hsz0,
      constPlace_ord_includeRight, P.ord_zpow π (-m), hπ1, mul_one] at hzS_ord0
    change (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) = m
    omega
  · intro c hc_qBar
    have hqS_ev_mem : qScaled.eval (algebraMap Ω M c) ∈ P.integers := by
      rw [Polynomial.eval_eq_sum_range]
      exact sum_mem fun i _ ↦ mul_mem (hqS_int i) (pow_mem (P.algebraMap_mem_integers c) i)
    have hqS_eval : evalAtPlace hM P ⟨qScaled.eval (algebraMap Ω M c), hqS_ev_mem⟩ =
        qBar.eval c := by
      have hsum : (⟨qScaled.eval (algebraMap Ω M c), hqS_ev_mem⟩ : P.integers) =
          ∑ i ∈ Finset.range (qScaled.natDegree + 1),
            ⟨qScaled.coeff i, hqS_int i⟩ * (algebraMap Ω P.integers c) ^ i := by
        apply Subtype.ext
        change qScaled.eval (algebraMap Ω M c) = _
        rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
      rw [hsum, map_sum,
        show qBar.eval c = ∑ i ∈ supp, (Polynomial.monomial i
            (evalAtPlace hM P ⟨qScaled.coeff i, hqS_int i⟩)).eval c from
          map_sum (Polynomial.evalRingHom c) _ supp]
      have hsub : supp ⊆ Finset.range (qScaled.natDegree + 1) := fun i hi ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hne : qScaled.coeff i ≠ 0 := by
          rw [Polynomial.coeff_C_mul]
          exact mul_ne_zero (zpow_ne_zero _ hπ0) (Polynomial.mem_support_iff.mp hi)
        exact Polynomial.le_natDegree_of_ne_zero hne
      rw [← Finset.sum_subset hsub fun i _ hi ↦ by
        have hc0 : qScaled.coeff i = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.notMem_support_iff.mp hi, mul_zero]
        rw [map_mul, show (⟨qScaled.coeff i, hqS_int i⟩ : P.integers) = 0 from Subtype.ext hc0,
          map_zero, zero_mul]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, evalAtPlace_algebraMap, Polynomial.eval_monomial]
    have hqS_ne : qScaled.eval (algebraMap Ω M c) ≠ 0 := fun h0 ↦ hc_qBar <| by
      rw [← hqS_eval, show (⟨qScaled.eval (algebraMap Ω M c), hqS_ev_mem⟩ : P.integers) = 0 from
        Subtype.ext h0, map_zero]
    have hqS_ord0 : P.ord (qScaled.eval (algebraMap Ω M c)) = 0 := by
      have hval1 : P.valuation (qScaled.eval (algebraMap Ω M c)) = 1 :=
        le_antisymm (P.mem_integers_iff.mp hqS_ev_mem) (not_lt.mp fun hlt ↦ hc_qBar <|
          hqS_eval ▸ (evalAtPlace_eq_zero_iff hM P _).mpr hlt)
      exact ord_eq_zero_of_valuation_eq_one P hqS_ne hval1
    have hrel : qScaled.eval (algebraMap Ω M c) = π ^ (-m) * q.eval (algebraMap Ω M c) := by
      simp [qScaled]
    have hq_ne : q.eval (algebraMap Ω M c) ≠ 0 := fun h0 ↦ hqS_ne (by rw [hrel, h0, mul_zero])
    refine ⟨hq_ne, ?_⟩
    rw [hrel, P.ord_mul (zpow_ne_zero _ hπ0) hq_ne, P.ord_zpow π (-m), hπ1, mul_one] at hqS_ord0
    omega

private theorem ord_algebraMap_sub_eq_min_zero_ord {L : Type u} [Field L] [Algebra Ω L]
    [Algebra M L] [IsScalarTower Ω M L] (hL : IsFunctionField Ω L) (w : Place Ω L)
    (β : L) (c : Ω) (hsub_ne : algebraMap M L (algebraMap Ω M c) - β ≠ 0)
    (hc_β : ∀ hβ : β ∈ w.integers, evalAtPlace hL w ⟨β, hβ⟩ ≠ c) :
    min 0 (w.ord β) = w.ord (algebraMap M L (algebraMap Ω M c) - β) := by
  by_cases hβ : β ∈ w.integers
  · have hβ0 : 0 ≤ w.ord β := w.mem_integers_iff_ord_nonneg.mp hβ
    rw [min_eq_left hβ0]
    have hval1 : w.valuation (algebraMap M L (algebraMap Ω M c) - β) = 1 := by
      have hmem : algebraMap M L (algebraMap Ω M c) - β ∈ w.integers :=
        sub_mem (by rw [← IsScalarTower.algebraMap_apply Ω M L]; exact w.algebraMap_mem_integers c)
          hβ
      refine le_antisymm (w.mem_integers_iff.mp hmem) (not_lt.mp fun hlt ↦ ?_)
      have h0 := (evalAtPlace_eq_zero_iff hL w ⟨_, hmem⟩).mpr hlt
      have hsub : (⟨algebraMap M L (algebraMap Ω M c) - β, hmem⟩ : w.integers) =
          algebraMap Ω w.integers c - ⟨β, hβ⟩ := Subtype.ext <| by
        change algebraMap M L (algebraMap Ω M c) - β = algebraMap Ω L c - β
        rw [← IsScalarTower.algebraMap_apply Ω M L]
      rw [hsub, map_sub, evalAtPlace_algebraMap, sub_eq_zero] at h0
      exact hc_β hβ h0.symm
    exact (ord_eq_zero_of_valuation_eq_one w hsub_ne hval1).symm
  · have hβ_neg : w.ord β < 0 := by
      have := mt w.mem_integers_iff_ord_nonneg.mpr hβ; omega
    have hβ_ne : β ≠ 0 := fun h0 ↦ by rw [h0, w.ord_zero] at hβ_neg; omega
    rw [min_eq_right hβ_neg.le]
    have hc_le : w.valuation (algebraMap M L (algebraMap Ω M c)) ≤ 1 := by
      rw [← IsScalarTower.algebraMap_apply Ω M L]
      exact w.mem_integers_iff.mp (w.algebraMap_mem_integers c)
    have hβ_gt : 1 < w.valuation β := one_lt_valuation_of_ord_neg w hβ_ne hβ_neg
    have hval_eq : w.valuation (algebraMap M L (algebraMap Ω M c) - β) = w.valuation β := by
      rw [show algebraMap M L (algebraMap Ω M c) - β = (-β) + algebraMap M L (algebraMap Ω M c) by
            ring,
        w.valuation.map_add_eq_of_lt_left (by rw [w.valuation.map_neg]; exact hc_le.trans_lt hβ_gt),
        w.valuation.map_neg]
    rw [w.valuation_eq_exp_neg_ord hsub_ne, w.valuation_eq_exp_neg_ord hβ_ne,
      WithZero.exp_inj] at hval_eq
    omega

/-- For a monic irreducible polynomial `q ∈ M[X]` giving a non-constant place `v_q`,
`(constPlace (RatFunc Ω) hM P).ord (swapDF (e.symm q))` equals `∑_{w | P} min 0 (w.ord β)`. -/
private theorem sum_min_zero_ord_eq_constPlace_ord (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    {q : M[X]} (hq_monic : q.Monic) (hq_irr : Irreducible q)
    (hv_nc : Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm
      (Place.adicOfIrreducible hq_irr) ∉ Set.range (constPlace M (IsFunctionField.ratFunc Ω))) :
    let hRF := IsFunctionField.ratFunc Ω
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
    let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv_nc⟩
    have _ : FiniteDimensional M (PrimeCorrField vnc) :=
      v_q.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hRF)
    let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField vnc) Ω M P).toFinset
    let β : PrimeCorrField vnc := PrimeCorrField.rightHom vnc RatFunc.X
    ∑ w ∈ s, min 0 (w.ord β) =
      (constPlace (RatFunc Ω) hM P).ord
        (swapDF Ω M (RatFunc Ω) (e.symm (algebraMap M[X] (RatFunc M) q))) := by
  classical
  intro hRF e v_q vnc _ s β
  have hL : IsFunctionField Ω (PrimeCorrField vnc) := PrimeCorrField.isFunctionField vnc hM hRF
  obtain ⟨hmin, _, hβ_top⟩ := ratFunc_irreducible_beta_setup hq_monic hq_irr hv_nc
  obtain ⟨m, qBar, hqBar_ne, hord_swap, hord_eval⟩ := ratFunc_poly_gauss_reduction hM P hq_monic
  let sInt := s.filter fun w ↦ β ∈ w.integers
  let badVals : Finset Ω :=
    qBar.roots.toFinset ∪ sInt.attach.image fun w ↦
      evalAtPlace hL w.1 ⟨β, (Finset.mem_filter.mp (show w.1 ∈ s.filter _ from w.2)).2⟩
  have hinf : (Set.univ : Set Ω).Infinite := Set.infinite_univ
  obtain ⟨c, _, hc_not⟩ := (hinf.sdiff badVals.finite_toSet).nonempty
  have hc_qBar : qBar.eval c ≠ 0 := fun h0 ↦ hc_not <|
    Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqBar_ne).mpr h0))
  have hc_β : ∀ w ∈ s, ∀ hβ : β ∈ w.integers, evalAtPlace hL w ⟨β, hβ⟩ ≠ c := fun w hw hβ heq ↦
    hc_not <| Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨⟨w, Finset.mem_filter.mpr ⟨hw, hβ⟩⟩, Finset.mem_attach _ _, heq⟩
  obtain ⟨hq_c_ne, hord_eval_m⟩ := hord_eval c hc_qBar
  have hnorm_c : Algebra.norm M (algebraMap M (PrimeCorrField vnc) (algebraMap Ω M c) - β) =
      q.eval (algebraMap Ω M c) := by
    rw [← hmin]; exact norm_sub_eq_eval_minpoly hβ_top (algebraMap Ω M c)
  have hsub_ne : algebraMap M (PrimeCorrField vnc) (algebraMap Ω M c) - β ≠ 0 := fun h0 ↦
    hq_c_ne (by rw [← hnorm_c, h0, Algebra.norm_zero])
  have hord_norm := Place.ord_norm M hM P (Units.mk0 _ hsub_ne)
  rw [Units.val_mk0, hnorm_c, hord_eval_m] at hord_norm
  rw [hord_swap, hord_norm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [relativeDegree_eq_one_of_isAlgClosed hM hL w, Nat.cast_one, one_mul]
  exact ord_algebraMap_sub_eq_min_zero_ord hL w β c hsub_ne (hc_β w hw)

/-- Non-constant infinite-place case (`f^* P = ∞`) of the local intersection formula on
`RatFunc Ω`. -/
private theorem localGraphInter_ratFunc_nonConst_infty (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : RatFunc Ω →ₐ[Ω] M) (P : Place Ω M)
    (hQ_inf : placeRestrictAlgHom (IsFunctionField.ratFunc Ω) hM f P = Place.infty Ω)
    {q : M[X]} (hq_irr : Irreducible q)
    (hv : Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm
      (Place.adicOfIrreducible hq_irr) ∉ Set.range (constPlace M (IsFunctionField.ratFunc Ω))) :
    let hRF := IsFunctionField.ratFunc Ω
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
    let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
    let L := PrimeCorrField vnc
    have _ : FiniteDimensional M L :=
      v_q.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hRF)
    let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
    let β : L := PrimeCorrField.rightHom vnc RatFunc.X
    let r : M := f RatFunc.X
    vnc ≠ graphPlace hM hRF f →
    Module.finrank M L = q.natDegree →
    algebraMap M L r - β ≠ 0 →
    (∑ w ∈ s, primePlaceInter hM hRF f vnc w) -
        q.natDegree • (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P +
        ∑ w ∈ s, min 0 (w.ord β) =
      ∑ w ∈ s, w.ord (algebraMap M L r - β) := by
  classical
  dsimp only
  intro hq_ne_graph hvdeg hsub_ne
  let hRF := IsFunctionField.ratFunc Ω
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
  let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
  let L := PrimeCorrField vnc
  have hL : IsFunctionField Ω L := PrimeCorrField.isFunctionField vnc hM hRF
  have _ : FiniteDimensional M L :=
    v_q.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hRF)
  let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
  let β : L := PrimeCorrField.rightHom vnc RatFunc.X
  let r : M := f RatFunc.X
  let Q := placeRestrictAlgHom hRF hM f P
  have hQ_inf' : Q = Place.infty Ω := hQ_inf
  have hsub_ne' : algebraMap M L r - β ≠ 0 := hsub_ne
  have hr0 : r ≠ 0 := (map_ne_zero f).mpr RatFunc.X_ne_zero
  have hord_r : P.ord r =
      -((algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P) := by
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) M :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hM f
    have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := P) RatFunc.X
    change P.ord r = (Place.ramificationIdx (RatFunc Ω) P : ℤ) * Q.ord RatFunc.X at h1
    have h2 : (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P =
        (Place.ramificationIdx (RatFunc Ω) P : ℤ) := by
      change (Divisor.conorm Ω M (WeilDivisor.ofPoint (Place.infty Ω))).coeff P = _
      rw [Divisor.coeff_conorm, show P.restrict Ω (RatFunc Ω) = Place.infty Ω from hQ_inf',
        WeilDivisor.coeff_ofPoint_self, mul_one]
    rw [h1, hQ_inf', Place.ord_infty, RatFunc.intDegree_X, h2]; ring
  have hPr_neg : P.ord r < 0 := by
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) M :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hM f
    have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := P) RatFunc.X
    change P.ord r = (Place.ramificationIdx (RatFunc Ω) P : ℤ) * Q.ord RatFunc.X at h1
    rw [h1, hQ_inf', Place.ord_infty, RatFunc.intDegree_X]
    have := Place.ramificationIdx_pos (RatFunc Ω) P; omega
  have hdeg_sum : ∑ w ∈ s, (Place.ramificationIdx M w : ℤ) = (q.natDegree : ℤ) := by
    have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
      (k' := Ω) (F' := L) Ω M hM P (s := s) (fun _ ↦ Set.Finite.mem_toFinset _)
    have h1 : ∑ w ∈ s, Place.ramificationIdx M w * Place.relativeDegree Ω M w =
        ∑ w ∈ s, Place.ramificationIdx M w :=
      Finset.sum_congr rfl fun w _ ↦ by rw [relativeDegree_eq_one_of_isAlgClosed hM hL w, mul_one]
    rw [h1, hvdeg] at hfund; exact_mod_cast hfund
  have hterm : ∀ w ∈ s,
      w.ord (algebraMap M L r - β) =
        primePlaceInter hM hRF f vnc w +
          (Place.ramificationIdx M w : ℤ) * P.ord r + min 0 (w.ord β) := fun w hw ↦ by
    have hw_res : placeRestrictAlgHom hM hL (PrimeCorrField.leftHom vnc) w = P :=
      (Set.Finite.mem_toFinset _).mp hw
    have hwr : w.ord (algebraMap M L r) = (Place.ramificationIdx M w : ℤ) * P.ord r := by
      have := Place.ord_algebraMap_restrict (k := Ω) (F := M) (P' := w) r
      rwa [show w.restrict Ω M = P from hw_res] at this
    have hwr_neg : w.ord (algebraMap M L r) < 0 := by
      rw [hwr]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Place.ramificationIdx_pos M w)) hPr_neg
    let Qw := placeRestrictAlgHom hRF hL (PrimeCorrField.rightHom vnc) w
    have hQw_iff : Qw = Place.infty Ω ↔ w.ord β < 0 := by
      let _ := (PrimeCorrField.rightHom vnc).toRingHom.toAlgebra
      have _ : IsScalarTower Ω (RatFunc Ω) L :=
        IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom vnc).commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hRF hL (PrimeCorrField.rightHom vnc)
      have hord := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := w) RatFunc.X
      change w.ord β = (Place.ramificationIdx (RatFunc Ω) w : ℤ) * Qw.ord RatFunc.X at hord
      have he := Place.ramificationIdx_pos (RatFunc Ω) w
      constructor
      · intro hinf; rw [hord, hinf, Place.ord_infty, RatFunc.intDegree_X]; omega
      · intro hneg
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Qw with hinf | ⟨pΩ, hpΩ, hpEq⟩
        · exact hinf
        · exfalso
          have hnn : 0 ≤ Qw.ord RatFunc.X := by
            rw [hpEq, ← RatFunc.algebraMap_X, Place.ord_adicOfIrreducible_algebraMap hpΩ]
            exact Nat.cast_nonneg _
          have he_nn : (0 : ℤ) ≤ (Place.ramificationIdx (RatFunc Ω) w : ℤ) := Nat.cast_nonneg _
          exact hneg.not_ge (hord ▸ mul_nonneg he_nn hnn)
    by_cases hβ_neg : w.ord β < 0
    · have hQw : Qw = Q := (hQw_iff.mpr hβ_neg).trans hQ_inf'.symm
      have hu : Q.ord (RatFunc.X⁻¹ : RatFunc Ω) = 1 := by
        rw [hQ_inf', Place.ord_inv, Place.ord_infty, RatFunc.intDegree_X]; norm_num
      have hpi := primePlaceInter_eq_of_uniformizer hM hRF f hq_ne_graph w
        (by rw [hw_res]; exact hQw) (by rw [hw_res]; exact hu)
      rw [map_inv₀, map_inv₀, map_inv₀] at hpi
      change primePlaceInter hM hRF f vnc w = w.ord (β⁻¹ - (algebraMap M L r)⁻¹) at hpi
      have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, w.ord_zero] at hβ_neg; omega
      have hrL0 : algebraMap M L r ≠ 0 :=
        fun h0 ↦ hr0 ((algebraMap M L).injective (h0.trans (map_zero _).symm))
      have hdiff_inv : β⁻¹ - (algebraMap M L r)⁻¹ =
          (algebraMap M L r - β) / (algebraMap M L r * β) := by field_simp
      rw [hdiff_inv, w.ord_div hsub_ne' (mul_ne_zero hrL0 hβ0), w.ord_mul hrL0 hβ0] at hpi
      rw [hpi, min_eq_right hβ_neg.le, hwr]; ring
    · push Not at hβ_neg
      have hQw_ne : Qw ≠ Q := fun h ↦ hβ_neg.not_gt (hQw_iff.mp (h.trans hQ_inf'))
      rw [primePlaceInter_eq_zero_of_ne hM hRF f vnc w (by rw [hw_res]; exact hQw_ne),
        min_eq_left hβ_neg, zero_add, add_zero, ← hwr]
      have hrL0 : algebraMap M L r ≠ 0 :=
        fun h0 ↦ hr0 ((algebraMap M L).injective (h0.trans (map_zero _).symm))
      have hlt : w.valuation β < w.valuation (algebraMap M L r) :=
        (w.mem_integers_iff.mp (w.mem_integers_iff_ord_nonneg.mpr hβ_neg)).trans_lt
          (one_lt_valuation_of_ord_neg w hrL0 hwr_neg)
      have hval : w.valuation (algebraMap M L r - β) = w.valuation (algebraMap M L r) := by
        rw [sub_eq_add_neg, w.valuation.map_add_eq_of_lt_left (by rwa [w.valuation.map_neg])]
      rw [w.valuation_eq_exp_neg_ord hsub_ne', w.valuation_eq_exp_neg_ord hrL0,
        WithZero.exp_inj] at hval
      omega
  change (∑ w ∈ s, primePlaceInter hM hRF f vnc w) -
      q.natDegree • (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P +
      ∑ w ∈ s, min 0 (w.ord β) = ∑ w ∈ s, w.ord (algebraMap M L r - β)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hdeg_sum, hord_r]
  simp only [nsmul_eq_mul]; ring

/-- Non-constant finite-place case (`f^* P ≠ ∞`) of the local intersection formula on
`RatFunc Ω`. -/
private theorem localGraphInter_ratFunc_nonConst_finite (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : RatFunc Ω →ₐ[Ω] M) (P : Place Ω M)
    (hQ_inf : placeRestrictAlgHom (IsFunctionField.ratFunc Ω) hM f P ≠ Place.infty Ω)
    {q : M[X]} (hq_irr : Irreducible q)
    (hv : Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm
      (Place.adicOfIrreducible hq_irr) ∉ Set.range (constPlace M (IsFunctionField.ratFunc Ω))) :
    let hRF := IsFunctionField.ratFunc Ω
    let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
    let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
    let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
    let L := PrimeCorrField vnc
    have _ : FiniteDimensional M L :=
      v_q.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hRF)
    let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
    let β : L := PrimeCorrField.rightHom vnc RatFunc.X
    let r : M := f RatFunc.X
    vnc ≠ graphPlace hM hRF f →
    algebraMap M L r - β ≠ 0 →
    (∑ w ∈ s, primePlaceInter hM hRF f vnc w) -
        q.natDegree • (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P +
        ∑ w ∈ s, min 0 (w.ord β) =
      ∑ w ∈ s, w.ord (algebraMap M L r - β) := by
  classical
  dsimp only
  intro hq_ne_graph hsub_ne
  let hRF := IsFunctionField.ratFunc Ω
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let v_q := Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
  let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
  let L := PrimeCorrField vnc
  have hL : IsFunctionField Ω L := PrimeCorrField.isFunctionField vnc hM hRF
  have _ : FiniteDimensional M L :=
    v_q.finiteDimensional_residueField (isFunctionField_doubleField (K := M) hRF)
  let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
  let β : L := PrimeCorrField.rightHom vnc RatFunc.X
  let r : M := f RatFunc.X
  let Q := placeRestrictAlgHom hRF hM f P
  have hQ_inf' : Q ≠ Place.infty Ω := hQ_inf
  have hsub_ne' : algebraMap M L r - β ≠ 0 := hsub_ne
  have hconorm0 : (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P = 0 := by
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) M :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hM f
    change (Divisor.conorm Ω M (WeilDivisor.ofPoint (Place.infty Ω))).coeff P = 0
    rw [Divisor.coeff_conorm, show P.restrict Ω (RatFunc Ω) = Q from rfl,
      WeilDivisor.coeff_ofPoint_of_ne hQ_inf', mul_zero]
  have hr_int : r ∈ P.integers := by
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) M :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hM f
    have hQX : (RatFunc.X : RatFunc Ω) ∈ Q.integers := by
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q with hinf | ⟨pΩ, hpΩ, hpEq⟩
      · exact (hQ_inf' hinf).elim
      · rw [hpEq, Place.mem_integers_iff_ord_nonneg, ← RatFunc.algebraMap_X,
          Place.ord_adicOfIrreducible_algebraMap hpΩ]; exact Nat.cast_nonneg _
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := RatFunc Ω) P RatFunc.X).mp hQX
  let c₀ : Ω := evalAtPlace hM P ⟨r, hr_int⟩
  have hQ_eq : Q = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C c₀) := by
    rw [← Place.ord_X_sub_C_pos_iff]
    let _ := f.toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) M :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hM f
    have hord := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := P)
      (RatFunc.X - RatFunc.C c₀)
    have hmap_f : algebraMap (RatFunc Ω) M (RatFunc.X - RatFunc.C c₀) = r - algebraMap Ω M c₀ := by
      change f (RatFunc.X - RatFunc.C c₀) = _
      rw [map_sub]; exact congrArg (r - ·) (f.commutes c₀)
    rw [hmap_f] at hord
    have hne : r - algebraMap Ω M c₀ ≠ 0 := by
      have : f (RatFunc.X - RatFunc.C c₀) ≠ 0 :=
        (map_ne_zero f).mpr (by
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
          exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c₀))
      simpa [map_sub, show f (RatFunc.C c₀) = algebraMap Ω M c₀ from f.commutes c₀] using this
    have hlt : P.valuation (r - algebraMap Ω M c₀) < 1 :=
      (evalAtPlace_eq_zero_iff hM P ⟨r - algebraMap Ω M c₀,
        sub_mem hr_int (P.algebraMap_mem_integers c₀)⟩).mp (by
        rw [show (⟨r - algebraMap Ω M c₀, _⟩ : P.integers) =
          ⟨r, hr_int⟩ - algebraMap Ω P.integers c₀ from Subtype.ext rfl,
          map_sub, evalAtPlace_algebraMap, sub_self])
    have hpos := (P.valuation_lt_one_iff_ord_pos hne).mp hlt
    have _he := Place.ramificationIdx_pos (RatFunc Ω) P
    change P.ord (r - algebraMap Ω M c₀) =
      (Place.ramificationIdx (RatFunc Ω) P : ℤ) * Q.ord (RatFunc.X - RatFunc.C c₀) at hord
    nlinarith
  have hterm : ∀ w ∈ s,
      w.ord (algebraMap M L r - β) = primePlaceInter hM hRF f vnc w + min 0 (w.ord β) := by
    intro w hw
    have hw_res : placeRestrictAlgHom hM hL (PrimeCorrField.leftHom vnc) w = P :=
      (Set.Finite.mem_toFinset _).mp hw
    have hw_res' : w.restrict Ω M = P := hw_res
    have hrL_int : algebraMap M L r ∈ w.integers :=
      (Place.mem_integers_restrict_iff (k := Ω) (F := M) w r).mp (hw_res'.symm ▸ hr_int)
    let Qw := placeRestrictAlgHom hRF hL (PrimeCorrField.rightHom vnc) w
    by_cases hβ : β ∈ w.integers
    · have hβ0 : 0 ≤ w.ord β := w.mem_integers_iff_ord_nonneg.mp hβ
      rw [min_eq_left hβ0, add_zero]
      have hev_r : evalAtPlace hL w ⟨algebraMap M L r, hrL_int⟩ = c₀ :=
        evalAtPlace_algHom_restrict hM hL (PrimeCorrField.leftHom vnc) w hw_res ⟨r, hr_int⟩ hrL_int
      by_cases hQw : Qw = Q
      · have hu : Q.ord (RatFunc.X - RatFunc.C c₀) = 1 := by
          rw [hQ_eq, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
            Place.ord_adicOfIrreducible_algebraMap_irreducible
              (Polynomial.irreducible_X_sub_C c₀) (Polynomial.irreducible_X_sub_C c₀),
            ite_eq_left Associated.rfl]
        have hpi := primePlaceInter_eq_of_uniformizer hM hRF f hq_ne_graph w
          (by rw [hw_res]; exact hQw) (by rw [hw_res]; exact hu)
        have hdiff : PrimeCorrField.rightHom vnc (RatFunc.X - RatFunc.C c₀) -
            PrimeCorrField.leftHom vnc (f (RatFunc.X - RatFunc.C c₀)) =
            -(algebraMap M L r - β) := by
          rw [map_sub, map_sub, map_sub,
            show PrimeCorrField.rightHom vnc (RatFunc.C c₀) = algebraMap Ω L c₀ from
              (PrimeCorrField.rightHom vnc).commutes c₀,
            show f (RatFunc.C c₀) = algebraMap Ω M c₀ from f.commutes c₀,
            (PrimeCorrField.leftHom vnc).commutes c₀]
          change β - algebraMap Ω L c₀ - (algebraMap M L r - algebraMap Ω L c₀) = _
          ring
        rw [hpi, hdiff, w.ord_neg]
      · rw [primePlaceInter_eq_zero_of_ne hM hRF f vnc w (by rw [hw_res]; exact hQw)]
        have hval1 : w.valuation (algebraMap M L r - β) = 1 := by
          refine le_antisymm (w.mem_integers_iff.mp (sub_mem hrL_int hβ)) (not_lt.mp fun hlt ↦ ?_)
          have h0 := (evalAtPlace_eq_zero_iff hL w ⟨_, sub_mem hrL_int hβ⟩).mpr hlt
          rw [show (⟨algebraMap M L r - β, sub_mem hrL_int hβ⟩ : w.integers) =
              ⟨algebraMap M L r, hrL_int⟩ - ⟨β, hβ⟩ from Subtype.ext rfl,
            map_sub, hev_r, sub_eq_zero] at h0
          apply hQw; rw [hQ_eq, ← Place.ord_X_sub_C_pos_iff]
          let _ := (PrimeCorrField.rightHom vnc).toRingHom.toAlgebra
          have _ : IsScalarTower Ω (RatFunc Ω) L :=
            IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom vnc).commutes c).symm
          have _ := finiteDimensional_of_isFunctionField hRF hL (PrimeCorrField.rightHom vnc)
          have hord := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := w)
            (RatFunc.X - RatFunc.C c₀)
          have hmap_r : algebraMap (RatFunc Ω) L (RatFunc.X - RatFunc.C c₀) =
              β - algebraMap Ω L c₀ := by
            change PrimeCorrField.rightHom vnc (RatFunc.X - RatFunc.C c₀) = _
            rw [map_sub]; exact congrArg (β - ·) ((PrimeCorrField.rightHom vnc).commutes c₀)
          rw [hmap_r] at hord
          have hne' : β - algebraMap Ω L c₀ ≠ 0 := by
            have : PrimeCorrField.rightHom vnc (RatFunc.X - RatFunc.C c₀) ≠ 0 :=
              (map_ne_zero (PrimeCorrField.rightHom vnc)).mpr (by
                rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
                exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c₀))
            simpa [map_sub, show PrimeCorrField.rightHom vnc (RatFunc.C c₀) = algebraMap Ω L c₀ from
              (PrimeCorrField.rightHom vnc).commutes c₀] using this
          have hlt' : w.valuation (β - algebraMap Ω L c₀) < 1 :=
            (evalAtPlace_eq_zero_iff hL w ⟨_, sub_mem hβ (w.algebraMap_mem_integers c₀)⟩).mp (by
              rw [show (⟨β - algebraMap Ω L c₀, _⟩ : w.integers) =
                ⟨β, hβ⟩ - algebraMap Ω w.integers c₀ from Subtype.ext rfl,
                map_sub, evalAtPlace_algebraMap, ← h0, sub_self])
          have hpos := (w.valuation_lt_one_iff_ord_pos hne').mp hlt'
          have _he := Place.ramificationIdx_pos (RatFunc Ω) w
          change w.ord (β - algebraMap Ω L c₀) =
            (Place.ramificationIdx (RatFunc Ω) w : ℤ) * Qw.ord (RatFunc.X - RatFunc.C c₀) at hord
          nlinarith
        exact ord_eq_zero_of_valuation_eq_one w hsub_ne' hval1
    · have hβ_neg : w.ord β < 0 := by
        have := mt w.mem_integers_iff_ord_nonneg.mpr hβ; omega
      have hβ_ne : β ≠ 0 := fun h0 ↦ by rw [h0, w.ord_zero] at hβ_neg; omega
      have hQw_ne : Qw ≠ Q := fun hEq ↦ by
        have hQX : (RatFunc.X : RatFunc Ω) ∈ Q.integers := by
          rw [hQ_eq, Place.mem_integers_iff_ord_nonneg, ← RatFunc.algebraMap_X,
            Place.ord_adicOfIrreducible_algebraMap (Polynomial.irreducible_X_sub_C c₀)]
          exact Nat.cast_nonneg _
        let _ := (PrimeCorrField.rightHom vnc).toRingHom.toAlgebra
        have _ : IsScalarTower Ω (RatFunc Ω) L :=
          IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom vnc).commutes c).symm
        have _ := finiteDimensional_of_isFunctionField hRF hL (PrimeCorrField.rightHom vnc)
        have hEq' : w.restrict Ω (RatFunc Ω) = Q := hEq
        exact hβ ((Place.mem_integers_restrict_iff (k := Ω) (F := RatFunc Ω) w RatFunc.X).mp
          (hEq'.symm ▸ hQX))
      rw [primePlaceInter_eq_zero_of_ne hM hRF f vnc w (by rw [hw_res]; exact hQw_ne),
        min_eq_right hβ_neg.le, zero_add]
      have hlt : w.valuation (algebraMap M L r) < w.valuation β :=
        (w.mem_integers_iff.mp hrL_int).trans_lt (one_lt_valuation_of_ord_neg w hβ_ne hβ_neg)
      have hval : w.valuation (algebraMap M L r - β) = w.valuation β := by
        rw [show algebraMap M L r - β = (-β) + algebraMap M L r by ring,
          w.valuation.map_add_eq_of_lt_left (by rwa [w.valuation.map_neg]), w.valuation.map_neg]
      rw [w.valuation_eq_exp_neg_ord hsub_ne', w.valuation_eq_exp_neg_ord hβ_ne,
        WithZero.exp_inj] at hval
      omega
  change (∑ w ∈ s, primePlaceInter hM hRF f vnc w) -
      q.natDegree • (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P +
      ∑ w ∈ s, min 0 (w.ord β) = ∑ w ∈ s, w.ord (algebraMap M L r - β)
  rw [hconorm0, smul_zero, sub_zero, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

/-- Local intersection formula for a single monic irreducible polynomial `q ∈ M[X]` with
`q.eval (f RatFunc.X) ≠ 0`. -/
private theorem localGraphInter_principal_ratFunc_irreducible (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)]
    (f : RatFunc Ω →ₐ[Ω] M) (P : Place Ω M) {q : M[X]} (hq_monic : q.Monic)
    (hq_irr : Irreducible q) (hq_eval : q.eval (f RatFunc.X) ≠ 0) :
    let hRF := IsFunctionField.ratFunc Ω
    let hE := isFunctionField_doubleField (K := M) hRF
    let z := (doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm (algebraMap M[X] (RatFunc M) q)
    have hz0 : z ≠ 0 := fun h0 ↦
      RatFunc.algebraMap_ne_zero hq_irr.ne_zero
        ((doubleFieldRatFuncEquiv (Ω := Ω) (M := M)).symm.injective (h0.trans (map_zero _).symm))
    localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 z hz0)) +
      (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) =
      P.ord (q.eval (f RatFunc.X)) := by
  classical
  dsimp only
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hRF
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let z := e.symm (algebraMap M[X] (RatFunc M) q)
  have hz0 : z ≠ 0 := fun h0 ↦
    RatFunc.algebraMap_ne_zero hq_irr.ne_zero (e.symm.injective (h0.trans (map_zero _).symm))
  let v_q : Place M (DoubleField Ω M (RatFunc Ω)) :=
    Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
  have hdiv_z : Divisor.principal hE (Units.mk0 z hz0) =
      WeilDivisor.ofPoint v_q -
        q.natDegree • WeilDivisor.ofPoint (constPlace M hRF (Place.infty Ω)) := by
    have hmap := (Divisor.domCongr_mapEquiv_principal e.symm (IsFunctionField.ratFunc M) hE
      (Units.mk0 (algebraMap M[X] (RatFunc M) q) (RatFunc.algebraMap_ne_zero hq_irr.ne_zero))).symm
    have hu : Units.map (e.symm : RatFunc M →* DoubleField Ω M (RatFunc Ω))
        (Units.mk0 (algebraMap M[X] (RatFunc M) q) (RatFunc.algebraMap_ne_zero hq_irr.ne_zero)) =
        Units.mk0 z hz0 := Units.ext rfl
    rw [hu, Divisor.principal_irreducible hq_irr, map_sub, map_nsmul,
      WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint,
      place_mapEquiv_infty_eq] at hmap
    exact hmap
  by_cases hv : v_q ∈ Set.range (constPlace M hRF)
  · rcases hv with ⟨Q₀, hQ₀⟩
    have hdeg1 : q.natDegree = 1 := by
      have h1 : v_q.degree = 1 := by rw [← hQ₀, constPlace_degree]
      rw [show v_q = (Place.adicOfIrreducible hq_irr).map e.symm from Place.mapEquiv_apply e.symm _,
        Place.degree_map, Place.degree_adicOfIrreducible] at h1
      exact h1
    have hQ₀_ne : Q₀ ≠ Place.infty Ω := fun hinf ↦
      Place.adicOfIrreducible_ne_infty hq_irr ((Place.mapEquiv e.symm).injective
        (by rw [show Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr) = v_q from rfl,
          ← hQ₀, hinf, place_mapEquiv_infty_eq]))
    have hQX_int : (RatFunc.X : RatFunc Ω) ∈ Q₀.integers := by
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q₀ with hinf | ⟨pΩ, hpΩ, rfl⟩
      · exact (hQ₀_ne hinf).elim
      · rw [Place.mem_integers_iff_ord_nonneg, ← RatFunc.algebraMap_X,
          Place.ord_adicOfIrreducible_algebraMap hpΩ]; exact Nat.cast_nonneg _
    let c : Ω := evalAtPlace hRF Q₀ ⟨RatFunc.X, hQX_int⟩
    let a : M := -q.coeff 0
    have hq_lin : q = Polynomial.X - Polynomial.C a := by
      have hlc : q.coeff 1 = 1 := by
        have := hq_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg1] at this
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le, hlc, map_one, one_mul]
      simp [a, sub_eq_add_neg]
    have ha_eq : a = algebraMap Ω M c := by
      have hv_ord : v_q.ord z = 1 := by
        rw [show v_q = (Place.adicOfIrreducible hq_irr).map e.symm from
            Place.mapEquiv_apply e.symm _,
          Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
          Place.ord_adicOfIrreducible_algebraMap_irreducible hq_irr hq_irr,
          ite_eq_left Associated.rfl]
      have hz_lt : v_q.valuation z < 1 :=
        (v_q.valuation_lt_one_iff_ord_pos hz0).mpr (by rw [hv_ord]; omega)
      have hlt_xc : v_q.valuation (includeRightDF Ω M (RatFunc Ω)
          (RatFunc.X - RatFunc.C c)) < 1 := by
        rw [← hQ₀, constPlace_valuation_includeRight]
        exact (evalAtPlace_eq_zero_iff hRF Q₀ ⟨RatFunc.X - RatFunc.C c,
          sub_mem hQX_int (Q₀.algebraMap_mem_integers c)⟩).mp (by
          rw [show (⟨RatFunc.X - RatFunc.C c, _⟩ : Q₀.integers) =
            ⟨RatFunc.X, hQX_int⟩ - algebraMap Ω Q₀.integers c from Subtype.ext rfl,
            map_sub, evalAtPlace_algebraMap, sub_self])
      have hz_eq_sub : z = includeRightDF Ω M (RatFunc Ω) RatFunc.X - algebraMap M _ a := by
        rw [show z = Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) q from
          doubleFieldRatFuncEquiv_symm_algebraMap q, hq_lin, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
      have hdiff : includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c) - z =
          algebraMap M _ (a - algebraMap Ω M c) := by
        rw [hz_eq_sub, map_sub, map_sub,
          show includeRightDF Ω M (RatFunc Ω) (RatFunc.C c) = algebraMap M _ (algebraMap Ω M c) by
            change includeRightDF Ω M (RatFunc Ω) (algebraMap Ω (RatFunc Ω) c) = _
            rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply Ω M _]]; ring
      by_contra hne
      have hlt : v_q.valuation (algebraMap M _ (a - algebraMap Ω M c)) < 1 :=
        hdiff ▸ v_q.valuation.map_sub_lt hlt_xc hz_lt
      exact hlt.ne (v_q.isTrivialOn.1 _ (sub_ne_zero.mpr hne))
    have hz_eq : z = includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c) := by
      rw [show z = Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) q from
        doubleFieldRatFuncEquiv_symm_algebraMap q, hq_lin, ha_eq, map_sub, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      congr 1
      change algebraMap M _ (algebraMap Ω M c) = includeRightDF Ω M (RatFunc Ω) (algebraMap Ω _ c)
      rw [(includeRightDF Ω M (RatFunc Ω)).commutes c, ← IsScalarTower.algebraMap_apply Ω M _]
    have hxc0 : (RatFunc.X : RatFunc Ω) - RatFunc.C c ≠ 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
    have hswap0 : (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) = 0 := by
      rw [hz_eq, swapDF_includeRight]
      exact (constPlace (RatFunc Ω) hM P).ord_algebraMap _
    have hdiv_cc : Divisor.principal hE (Units.mk0 z hz0) =
        constConorm M hRF (Divisor.principal hRF (Units.mk0 _ hxc0)) := by
      rw [show Units.mk0 z hz0 = Units.map (includeRightDF Ω M (RatFunc Ω) : _ →* _)
        (Units.mk0 _ hxc0) from Units.ext hz_eq, constConorm_principal]
    change localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 z hz0)) +
        (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) = _
    rw [hdiv_cc, localGraphInter_constConorm, algConormDiv_principal, Divisor.coeff_principal,
      Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, hswap0, add_zero, hq_lin, ha_eq,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub,
      show f (RatFunc.C c) = algebraMap Ω M c from f.commutes c]
  · let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
    let L := PrimeCorrField vnc
    have hL : IsFunctionField Ω L := PrimeCorrField.isFunctionField vnc hM hRF
    have _ : FiniteDimensional M L := v_q.finiteDimensional_residueField hE
    let β : L := PrimeCorrField.rightHom vnc RatFunc.X
    let r : M := f RatFunc.X
    have hq_ne_graph : vnc ≠ graphPlace hM hRF f := by
      intro heq
      have h1 : v_q = (graphPlace hM hRF f).1 := congrArg Subtype.val heq
      rw [graphPlace_ratFunc_eq hM f] at h1
      have h2 := (Place.mapEquiv e.symm).injective h1
      have hassoc : Associated q (Polynomial.X - Polynomial.C r) := by
        have hord := congrArg (fun (W : Place M (RatFunc M)) ↦
          W.ord (algebraMap M[X] (RatFunc M) q)) h2
        rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hq_irr hq_irr,
          ite_eq_left Associated.rfl,
          Place.ord_adicOfIrreducible_algebraMap_irreducible
            (Polynomial.irreducible_X_sub_C r) hq_irr] at hord
        by_contra hnot
        rw [ite_eq_right (fun h ↦ hnot h.symm)] at hord; omega
      have hq_eq : q = Polynomial.X - Polynomial.C r :=
        Polynomial.eq_of_monic_of_associated hq_monic (Polynomial.monic_X_sub_C r) hassoc
      exact hq_eval (by rw [hq_eq, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self])
    obtain ⟨hmin, hvdeg, hβ_top⟩ := ratFunc_irreducible_beta_setup hq_monic hq_irr hv
    have hnorm_r : Algebra.norm M (algebraMap M L r - β) = q.eval r := by
      rw [← hmin]; exact norm_sub_eq_eval_minpoly hβ_top r
    have hsub_ne : algebraMap M L r - β ≠ 0 := fun h0 ↦
      hq_eval (by rw [← hnorm_r, h0, Algebra.norm_zero])
    let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
    have hord_norm : P.ord (q.eval r) = ∑ w ∈ s, w.ord (algebraMap M L r - β) := by
      have h1 := Place.ord_norm M hM P (Units.mk0 _ hsub_ne)
      rw [Units.val_mk0, hnorm_r] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [relativeDegree_eq_one_of_isAlgClosed hM hL w, Nat.cast_one, one_mul]
    have hsum_min := sum_min_zero_ord_eq_constPlace_ord hM P hq_monic hq_irr hv
    have hlgi_vq : localGraphInter hM hRF f P (WeilDivisor.ofPoint vnc.1) =
        ∑ w ∈ s, primePlaceInter hM hRF f vnc w := by
      rw [localGraphInter_ofPoint_nonConst]
      have hfin : Finite {w : Place Ω L //
          placeRestrictAlgHom hM hL (PrimeCorrField.leftHom vnc) w = P} :=
        Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P
      let _ : Fintype {w : Place Ω L //
          placeRestrictAlgHom hM hL (PrimeCorrField.leftHom vnc) w = P} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ (Set.Finite.mem_toFinset _).mpr w.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Set.Finite.mem_toFinset _).mp hw⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    change localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 z hz0)) +
        (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) = P.ord (q.eval r)
    rw [hdiv_z, map_sub, map_nsmul, localGraphInter_ofPoint_constPlace]
    change localGraphInter hM hRF f P (WeilDivisor.ofPoint vnc.1) -
        q.natDegree • (algConormDiv hRF hM f (WeilDivisor.ofPoint (Place.infty Ω))).coeff P +
        (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) =
      P.ord (q.eval r)
    rw [hlgi_vq, ← hsum_min, hord_norm]
    by_cases hQ_inf : placeRestrictAlgHom hRF hM f P = Place.infty Ω
    · exact localGraphInter_ratFunc_nonConst_infty hM f P hQ_inf hq_irr hv
        hq_ne_graph hvdeg hsub_ne
    · exact localGraphInter_ratFunc_nonConst_finite hM f P hQ_inf hq_irr hv
        hq_ne_graph hsub_ne

/-- **Rational-field local intersection formula**: for `F = RatFunc Ω`, `f : RatFunc Ω →ₐ[Ω] M`,
`P : Place Ω M`, and `z : (DoubleField Ω M (RatFunc Ω))ˣ` with `(Γ_f).ord z = 0`,
`localGraphInter f P (div z) + (constPlace P).ord (swapDF z) = P.ord (evalAtGraph f z)`. -/
theorem localGraphInter_principal_ratFunc (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)]
    (f : RatFunc Ω →ₐ[Ω] M) (P : Place Ω M)
    (z : (DoubleField Ω M (RatFunc Ω))ˣ)
    (hz : (graphPlace hM (IsFunctionField.ratFunc Ω) f).1.ord
      (z : DoubleField Ω M (RatFunc Ω)) = 0) :
    let hRF := IsFunctionField.ratFunc Ω
    let hE := isFunctionField_doubleField (K := M) hRF
    localGraphInter hM hRF f P (Divisor.principal hE z) +
      (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) z) =
      P.ord (evalAtGraph hM hRF f
        ⟨z, (graphPlace hM hRF f).1.mem_integers_iff_ord_nonneg.mpr hz.ge⟩) := by
  classical
  dsimp only
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hRF
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let Γ := graphPlace hM hRF f
  have hmem_z : (z : DoubleField Ω M (RatFunc Ω)) ∈ Γ.1.integers :=
    Γ.1.mem_integers_iff_ord_nonneg.mpr hz.ge
  have hpoly : ∀ p : M[X], p.eval (f RatFunc.X) ≠ 0 →
      ∃ hp0 : e.symm (algebraMap M[X] (RatFunc M) p) ≠ 0,
      ∃ hpmem : e.symm (algebraMap M[X] (RatFunc M) p) ∈ Γ.1.integers,
        evalAtGraph hM hRF f ⟨_, hpmem⟩ = p.eval (f RatFunc.X) ∧
        localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 _ hp0)) +
          (constPlace (RatFunc Ω) hM P).ord
            (swapDF Ω M (RatFunc Ω) (e.symm (algebraMap M[X] (RatFunc M) p))) =
          P.ord (p.eval (f RatFunc.X)) := by
    intro p hp_ev
    have hp_ne : p ≠ 0 := fun h0 ↦ hp_ev (by rw [h0, Polynomial.eval_zero])
    have hp0 : e.symm (algebraMap M[X] (RatFunc M) p) ≠ 0 := fun h0 ↦
      RatFunc.algebraMap_ne_zero hp_ne (e.symm.injective (h0.trans (map_zero _).symm))
    have haeval : e.symm (algebraMap M[X] (RatFunc M) p) =
        Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) p :=
      doubleFieldRatFuncEquiv_symm_algebraMap p
    have hXmem : includeRightDF Ω M (RatFunc Ω) RatFunc.X ∈ Γ.1.integers := by
      have := Γ.2 ((1 : M) ⊗ₜ[Ω] RatFunc.X)
      rwa [algebraMap_tmul_eq, map_one, one_mul] at this
    have hpmem : e.symm (algebraMap M[X] (RatFunc M) p) ∈ Γ.1.integers := by
      rw [haeval, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def]
      exact mul_mem (Γ.1.algebraMap_mem_integers _) (pow_mem hXmem i)
    have hev : evalAtGraph hM hRF f ⟨_, hpmem⟩ = p.eval (f RatFunc.X) := by
      rw [Polynomial.eval_eq_sum_range]
      have hsub : (⟨e.symm (algebraMap M[X] (RatFunc M) p), hpmem⟩ : Γ.1.integers) =
          ∑ i ∈ Finset.range (p.natDegree + 1),
            ⟨includeLeftDF Ω M (RatFunc Ω) (p.coeff i), Γ.1.algebraMap_mem_integers _⟩ *
              ⟨includeRightDF Ω M (RatFunc Ω) RatFunc.X, hXmem⟩ ^ i := by
        apply Subtype.ext
        change e.symm (algebraMap M[X] (RatFunc M) p) = _
        rw [haeval, Polynomial.aeval_eq_sum_range]
        push_cast
        exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, evalAtGraph_includeLeft, evalAtGraph_includeRight]
    refine ⟨hp0, hpmem, hev, ?_⟩
    let fac := UniqueFactorizationMonoid.normalizedFactors p
    have hfac_prod : Polynomial.C p.leadingCoeff * fac.prod = p := by
      have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hp_ne
      have hmon : fac.prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic _ _ fun q hq ↦
          Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_factor q hq).ne_zero
      obtain ⟨u, hu⟩ := hassoc
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
      have hu_eq : (u : M[X]) = Polynomial.C p.leadingCoeff := by
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
        rw [← hc] at hlc ⊢; rw [Polynomial.leadingCoeff_C] at hlc; rw [hlc]
      calc Polynomial.C p.leadingCoeff * fac.prod = fac.prod * (u : M[X]) := by
            rw [hu_eq, mul_comm]
        _ = p := hu
    have hfac_ev : ∀ q ∈ fac, q.eval (f RatFunc.X) ≠ 0 := fun q hq h0 ↦ hp_ev <| by
      rw [← hfac_prod, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨q, hq, h0⟩), mul_zero]
    have hfac_eq : ∀ s : Multiset M[X],
        (∀ q ∈ s, Irreducible q ∧ q.Monic ∧ q.eval (f RatFunc.X) ≠ 0) →
        ∃ hs0 : e.symm (algebraMap M[X] (RatFunc M) s.prod) ≠ 0,
          localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 _ hs0)) +
            (constPlace (RatFunc Ω) hM P).ord
              (swapDF Ω M (RatFunc Ω) (e.symm (algebraMap M[X] (RatFunc M) s.prod))) =
            P.ord (s.prod.eval (f RatFunc.X)) := by
      intro s; induction s using Multiset.induction_on with
      | empty =>
        intro _
        have h1 : e.symm (algebraMap M[X] (RatFunc M) (0 : Multiset M[X]).prod) = 1 := by
          rw [Multiset.prod_zero, map_one, map_one]
        refine ⟨by rw [h1]; exact one_ne_zero, ?_⟩
        have hu : Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) (0 : Multiset M[X]).prod))
            (by rw [h1]; exact one_ne_zero) = 1 := Units.ext h1
        rw [hu, Divisor.principal_one, map_zero, h1, map_one, Place.ord_one, zero_add,
          Multiset.prod_zero, Polynomial.eval_one, Place.ord_one]
      | cons q s ih =>
        intro hs
        obtain ⟨hq_irr, hq_mon, hq_ev⟩ := hs q (Multiset.mem_cons_self q s)
        obtain ⟨hs0, ih_eq⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        have hq0 : e.symm (algebraMap M[X] (RatFunc M) q) ≠ 0 := fun h0 ↦
          RatFunc.algebraMap_ne_zero hq_irr.ne_zero (e.symm.injective (h0.trans (map_zero _).symm))
        have hprod0 : e.symm (algebraMap M[X] (RatFunc M) (q ::ₘ s).prod) ≠ 0 := by
          rw [Multiset.prod_cons, map_mul, map_mul]; exact mul_ne_zero hq0 hs0
        refine ⟨hprod0, ?_⟩
        have hu : Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) (q ::ₘ s).prod)) hprod0 =
            Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) q)) hq0 *
              Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) s.prod)) hs0 := Units.ext <| by
          simp [Multiset.prod_cons, map_mul]
        have hs_ev : s.prod.eval (f RatFunc.X) ≠ 0 := by
          rw [Polynomial.eval_multiset_prod]
          intro h0
          obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
          exact (hs r (Multiset.mem_cons_of_mem hr)).2.2 hr0
        rw [hu, Divisor.principal_mul, map_add, Multiset.prod_cons, map_mul, map_mul, map_mul,
          (constPlace (RatFunc Ω) hM P).ord_mul ((map_ne_zero _).mpr hq0) ((map_ne_zero _).mpr hs0),
          Polynomial.eval_mul, P.ord_mul hq_ev hs_ev]
        have h1 : localGraphInter hM hRF f P (Divisor.principal hE (Units.mk0 _ hq0)) +
            (constPlace (RatFunc Ω) hM P).ord
              (swapDF Ω M (RatFunc Ω) (e.symm (algebraMap M[X] (RatFunc M) q))) =
            P.ord (q.eval (f RatFunc.X)) :=
          localGraphInter_principal_ratFunc_irreducible hM f P hq_mon hq_irr hq_ev
        omega
    obtain ⟨hfac0, hfac_formula⟩ := hfac_eq fac fun q hq ↦
      ⟨(UniqueFactorizationMonoid.prime_of_normalized_factor q hq).irreducible, by
        have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
        rw [← hnorm]
        exact Polynomial.monic_normalize
          (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).irreducible.ne_zero,
       hfac_ev q hq⟩
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hlcDF0 : includeLeftDF Ω M (RatFunc Ω) p.leadingCoeff ≠ 0 := (map_ne_zero _).mpr hlc0
    have hdecomp : e.symm (algebraMap M[X] (RatFunc M) p) =
        includeLeftDF Ω M (RatFunc Ω) p.leadingCoeff *
          e.symm (algebraMap M[X] (RatFunc M) fac.prod) := by
      conv_lhs => rw [← hfac_prod]
      rw [map_mul, map_mul]; congr 1
      apply e.injective; rw [AlgEquiv.apply_symm_apply, RatFunc.algebraMap_C]
      exact (e.commutes p.leadingCoeff).symm
    have hu : Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) p)) hp0 =
        Units.mk0 (includeLeftDF Ω M (RatFunc Ω) p.leadingCoeff) hlcDF0 *
          Units.mk0 (e.symm (algebraMap M[X] (RatFunc M) fac.prod)) hfac0 := Units.ext hdecomp
    have hdiv_lc : Divisor.principal hE (Units.mk0 _ hlcDF0) = 0 := by
      refine WeilDivisor.ext fun v ↦ ?_
      rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zero]
      exact v.ord_algebraMap _
    have hfac_prod_ev : fac.prod.eval (f RatFunc.X) ≠ 0 := fun h0 ↦ hp_ev <| by
      rw [← hfac_prod, Polynomial.eval_mul, h0, mul_zero]
    have hpeval : P.ord (p.eval (f RatFunc.X)) =
        P.ord p.leadingCoeff + P.ord (fac.prod.eval (f RatFunc.X)) := by
      conv_lhs => rw [← hfac_prod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, P.ord_mul hlc0 hfac_prod_ev]
    rw [hu, Divisor.principal_mul, hdiv_lc, zero_add, hdecomp, map_mul, swapDF_includeLeft,
      (constPlace (RatFunc Ω) hM P).ord_mul ((map_ne_zero _).mpr hlc0) ((map_ne_zero _).mpr hfac0),
      constPlace_ord_includeRight, hpeval]
    omega
  obtain ⟨a₀, b₀, hb₀_nzd, hez⟩ := IsFractionRing.div_surjective (A := M[X]) (e z)
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀_nzd
  have ha₀ : a₀ ≠ 0 := fun h0 ↦
    z.ne_zero (e.injective (by rw [← hez, h0, map_zero, zero_div, map_zero]))
  let pr : M[X] := Polynomial.X - Polynomial.C (f RatFunc.X)
  have hpr : Irreducible pr := Polynomial.irreducible_X_sub_C (f RatFunc.X)
  let k := (Place.adicOfIrreducible hpr).ord (algebraMap M[X] (RatFunc M) b₀)
  have hord_ab : (Place.adicOfIrreducible hpr).ord (algebraMap M[X] (RatFunc M) a₀) = k := by
    have h1 := hz
    rw [graphPlace_ratFunc_eq hM f,
      show Place.mapEquiv e.symm (Place.adicOfIrreducible hpr) =
        (Place.adicOfIrreducible hpr).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, ← hez,
      (Place.adicOfIrreducible hpr).ord_div (RatFunc.algebraMap_ne_zero ha₀)
        (RatFunc.algebraMap_ne_zero hb₀)] at h1
    omega
  have hk_nn : 0 ≤ k := by
    dsimp only [k]; rw [Place.ord_adicOfIrreducible_algebraMap hpr]; exact Nat.cast_nonneg _
  let kN : ℕ := k.toNat
  have hfin_a : FiniteMultiplicity pr a₀ := FiniteMultiplicity.of_prime_left hpr.prime ha₀
  have hfin_b : FiniteMultiplicity pr b₀ := FiniteMultiplicity.of_prime_left hpr.prime hb₀
  have hmul_a : multiplicity pr a₀ = kN := by
    have h1 : (multiplicity pr a₀ : ℤ) = k := by
      have h2 := hord_ab
      rwa [Place.ord_adicOfIrreducible_algebraMap hpr] at h2
    omega
  have hmul_b : multiplicity pr b₀ = kN := by
    have h1 : (multiplicity pr b₀ : ℤ) = k := by
      have h2 : (Place.adicOfIrreducible hpr).ord (algebraMap M[X] (RatFunc M) b₀) = k := rfl
      rwa [Place.ord_adicOfIrreducible_algebraMap hpr] at h2
    omega
  obtain ⟨a, ha_eq⟩ := hmul_a ▸ pow_multiplicity_dvd pr a₀
  obtain ⟨b, hb_eq⟩ := hmul_b ▸ pow_multiplicity_dvd pr b₀
  have ha_ev : a.eval (f RatFunc.X) ≠ 0 := by
    intro h0
    have hdvd : pr ∣ a := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd1 : pr ^ (kN + 1) ∣ a₀ := by
      rw [ha_eq, pow_succ]; exact mul_dvd_mul_left _ hdvd
    have hle := hfin_a.le_multiplicity_of_pow_dvd hdvd1
    omega
  have hb_ev : b.eval (f RatFunc.X) ≠ 0 := by
    intro h0
    have hdvd : pr ∣ b := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd1 : pr ^ (kN + 1) ∣ b₀ := by
      rw [hb_eq, pow_succ]; exact mul_dvd_mul_left _ hdvd
    have hle := hfin_b.le_multiplicity_of_pow_dvd hdvd1
    omega
  obtain ⟨haDF0, ha_mem, ha_eval, ha_form⟩ := hpoly a ha_ev
  obtain ⟨hbDF0, hb_mem, hb_eval, hb_form⟩ := hpoly b hb_ev
  have hz_div : (z : DoubleField Ω M (RatFunc Ω)) =
      e.symm (algebraMap M[X] (RatFunc M) a) / e.symm (algebraMap M[X] (RatFunc M) b) := by
    apply e.injective
    rw [map_div₀, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← hez, ha_eq, hb_eq,
      map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero kN hpr.ne_zero))]
  have hz_unit : z = Units.mk0 _ haDF0 / Units.mk0 _ hbDF0 := Units.ext hz_div
  have hev_z : evalAtGraph hM hRF f ⟨z, hmem_z⟩ = a.eval (f RatFunc.X) / b.eval (f RatFunc.X) := by
    have hmul : (⟨e.symm (algebraMap M[X] (RatFunc M) b), hb_mem⟩ : Γ.1.integers) * ⟨z, hmem_z⟩ =
        ⟨e.symm (algebraMap M[X] (RatFunc M) a), ha_mem⟩ :=
      Subtype.ext (by
        change _ * (z : DoubleField Ω M (RatFunc Ω)) = _
        rw [hz_div, mul_div_cancel₀ _ hbDF0])
    have h1 := congrArg (evalAtGraph hM hRF f) hmul
    rw [map_mul, ha_eval, hb_eval, mul_comm] at h1
    exact eq_div_of_mul_eq hb_ev h1
  have hval_eval : evalAtGraph hM hRF f
      ⟨z, (graphPlace hM hRF f).1.mem_integers_iff_ord_nonneg.mpr hz.ge⟩ =
      a.eval (f RatFunc.X) / b.eval (f RatFunc.X) := hev_z
  rw [hval_eval, P.ord_div ha_ev hb_ev, hz_unit, Divisor.principal_div, map_sub, ← hz_unit,
    hz_div, map_div₀,
    (constPlace (RatFunc Ω) hM P).ord_div ((map_ne_zero _).mpr haDF0) ((map_ne_zero _).mpr hbDF0)]
  omega

end LocalGraphInterRatFunc

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
