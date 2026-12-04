module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpecializationCalculus

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Deuring's Reduction Theorem for Double Function Fields

Over an algebraically closed constant field `Ω` and one-variable algebraic function fields
`M / Ω`, `F / Ω`, this module proves **Deuring's Reduction Theorem**:

* `specDiv_principal_ratFunc`: for `F = RatFunc Ω` and any unit `z` of
  `DoubleField Ω M (RatFunc Ω)` regular and nonvanishing at `constPlace (RatFunc Ω) hM P`,
  `specDiv P (div z) = div (reduceAtP P z)`.
* `specDiv_principal`: the same identity for an arbitrary one-variable function field `F / Ω`,
  obtained by taking the divisor norm along a separating rational projection `RatFunc Ω →ₐ[Ω] F`
  that isolates any prescribed place `Q : Place Ω F`.
* `specDiv_principal_exists`: unconditionally, for any unit `z` of `DoubleField Ω M F`,
  `specDiv P (div z)` is a principal divisor of `F / Ω`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField LaurentSeries Polynomial TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

section DeuringReduction

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

private theorem aeval_X_reduceAtP (hM : IsFunctionField Ω M)
    [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    (q : P.integers[X]) :
    let z := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
      (q.map (algebraMap P.integers M))
    swapDF Ω M (RatFunc Ω) z ∈ (constPlace (RatFunc Ω) hM P).integers ∧
      reduceAtP hM P z = algebraMap (Polynomial Ω) (RatFunc Ω)
        (q.map (evalAtPlace hM P).toRingHom) := by
  have hXint : swapDF Ω M (RatFunc Ω) (includeRightDF Ω M (RatFunc Ω) RatFunc.X) ∈
      (constPlace (RatFunc Ω) hM P).integers := by
    rw [swapDF_includeRight, Place.mem_integers_iff]
    exact le_of_eq ((constPlace (RatFunc Ω) hM P).isTrivialOn.1 RatFunc.X RatFunc.X_ne_zero)
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    exact ⟨by simpa only [Polynomial.map_add, map_add] using add_mem h₁.1 h₂.1,
      by simpa only [Polynomial.map_add, map_add, reduceAtP_add] using congrArg₂ (· + ·) h₁.2 h₂.2⟩
  | monomial n a =>
    have ha_int : swapDF Ω M (RatFunc Ω) (includeLeftDF Ω M (RatFunc Ω) (a : M)) ∈
        (constPlace (RatFunc Ω) hM P).integers := by
      rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp a.2
    have hval : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
        ((Polynomial.monomial n a).map (algebraMap P.integers M)) =
        includeLeftDF Ω M (RatFunc Ω) (a : M) *
          (includeRightDF Ω M (RatFunc Ω) RatFunc.X) ^ n := by
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]; rfl
    refine ⟨by rw [hval, map_mul, map_pow]; exact mul_mem ha_int (pow_mem hXint n), ?_⟩
    rw [hval, reduceAtP_mul hM P ha_int (by rw [map_pow]; exact pow_mem hXint n),
      reduceAtP_includeLeft, show (includeRightDF Ω M (RatFunc Ω) RatFunc.X) ^ n =
        includeRightDF Ω M (RatFunc Ω) (RatFunc.X ^ n) from (map_pow _ _ _).symm,
      reduceAtP_includeRight, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow]; rfl

omit [IsAlgClosed Ω] in
private theorem aeval_X_ne_zero [IsDomain (M ⊗[Ω] RatFunc Ω)] {p : M[X]} (hp : p ≠ 0) :
    Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) p ≠ 0 := by
  rw [← doubleFieldRatFuncEquiv_symm_algebraMap]
  exact (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hp)

private theorem place_mapEquiv_infty_doubleFieldRatFunc [IsDomain (M ⊗[Ω] RatFunc Ω)] :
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

/-- Over an algebraically closed field `Ω`, any element with nonzero order at some place is
transcendental over `Ω`. -/
theorem transcendental_of_place_ord_ne_zero (Q : Place Ω F) {y : F} (hy : Q.ord y ≠ 0) :
    Transcendental Ω y := by
  by_contra hnt
  have hint : IsIntegral Ω y := (not_not.mp hnt).isIntegral
  have hq : (minpoly Ω y).leadingCoeff = 1 := minpoly.monic hint
  have hdeg : (minpoly Ω y).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hint)
  have hev := minpoly.aeval Ω y
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hq, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hev
  rw [hev, ← map_neg] at hy
  by_cases hc : -(minpoly Ω y).coeff 0 = 0
  · rw [hc, map_zero, Q.ord_zero] at hy; exact hy rfl
  · exact hy ((Q.ord_eq_iff_valuation_eq_exp_neg ((map_ne_zero _).mpr hc) (n := 0)).mpr
      (by simpa using Q.isTrivialOn.1 _ hc))

omit [IsAlgClosed Ω] in
private theorem ratFunc_algHom_ext {A : Type u} [Field A] [Algebra Ω A]
    {φ ψ : RatFunc Ω →ₐ[Ω] A} (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ :=
  AlgHom.ext fun x ↦ by
    have hpoly : ∀ p : Polynomial Ω,
        φ (algebraMap (Polynomial Ω) (RatFunc Ω) p) =
          ψ (algebraMap (Polynomial Ω) (RatFunc Ω) p) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_mul,
          map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hX,
          show φ (RatFunc.C r) = algebraMap Ω A r from φ.commutes r,
          show ψ (RatFunc.C r) = algebraMap Ω A r from ψ.commutes r]
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) x
    rw [map_div₀, map_div₀, hpoly a, hpoly b]

private noncomputable def mobiusHom (c : Ω) : RatFunc Ω →ₐ[Ω] RatFunc Ω :=
  have htr : Transcendental Ω ((RatFunc.X - RatFunc.C c)⁻¹ : RatFunc Ω) :=
    transcendental_of_place_ord_ne_zero (Place.infty Ω) <| by
      rw [Place.ord_inv, Place.ord_infty, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C,
        ← map_sub, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]; decide
  IsFractionRing.liftAlgHom
    (g := Polynomial.aeval ((RatFunc.X - RatFunc.C c)⁻¹ : RatFunc Ω))
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp htr))

private theorem mobiusHom_X (c : Ω) :
    mobiusHom c (RatFunc.X : RatFunc Ω) = (RatFunc.X - RatFunc.C c)⁻¹ := by
  rw [mobiusHom]
  change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp

private noncomputable def mobiusInvHom (c : Ω) : RatFunc Ω →ₐ[Ω] RatFunc Ω :=
  have htr : Transcendental Ω (RatFunc.C c + (RatFunc.X : RatFunc Ω)⁻¹) :=
    transcendental_of_place_ord_ne_zero
      (Place.adicOfIrreducible (Polynomial.irreducible_X (R := Ω))) <| by
      let Q₀ := Place.adicOfIrreducible (Polynomial.irreducible_X (R := Ω))
      have hXinv : Q₀.ord (RatFunc.X : RatFunc Ω)⁻¹ = -1 := by
        rw [Q₀.ord_inv, ← RatFunc.algebraMap_X,
          Place.ord_adicOfIrreducible_algebraMap_irreducible
            Polynomial.irreducible_X Polynomial.irreducible_X,
          ite_eq_left Associated.rfl]
      have hv_inv : Q₀.valuation (RatFunc.X : RatFunc Ω)⁻¹ = WithZero.exp 1 := by
        simpa [hXinv] using Q₀.valuation_eq_exp_neg_ord (inv_ne_zero RatFunc.X_ne_zero)
      have hv_c : Q₀.valuation (RatFunc.C c : RatFunc Ω) <
          Q₀.valuation (RatFunc.X : RatFunc Ω)⁻¹ :=
        hv_inv ▸ (Q₀.mem_integers_iff.mp (Q₀.algebraMap_mem_integers c)).trans_lt
          (WithZero.exp_lt_exp.mpr (by omega))
      have hadd_v : Q₀.valuation (RatFunc.C c + (RatFunc.X : RatFunc Ω)⁻¹) = WithZero.exp 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ hv_c, hv_inv]
      have hadd_ne : (RatFunc.C c : RatFunc Ω) + RatFunc.X⁻¹ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hadd_v; exact WithZero.zero_ne_coe hadd_v
      have hord : Q₀.ord (RatFunc.C c + (RatFunc.X : RatFunc Ω)⁻¹) = -1 :=
        (Q₀.ord_eq_iff_valuation_eq_exp_neg hadd_ne (n := -1)).mpr (by simpa using hadd_v)
      rw [hord]; decide
  IsFractionRing.liftAlgHom
    (g := Polynomial.aeval (RatFunc.C c + (RatFunc.X : RatFunc Ω)⁻¹))
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp htr))

private theorem mobiusInvHom_X (c : Ω) :
    mobiusInvHom c (RatFunc.X : RatFunc Ω) = RatFunc.C c + RatFunc.X⁻¹ := by
  rw [mobiusInvHom]
  change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp

private noncomputable def mobiusEquiv (c : Ω) : RatFunc Ω ≃ₐ[Ω] RatFunc Ω :=
  AlgEquiv.ofAlgHom (mobiusHom c) (mobiusInvHom c)
    (ratFunc_algHom_ext <| by
      simp [mobiusHom_X, mobiusInvHom_X, show mobiusHom c (RatFunc.C c) = RatFunc.C c from
        (mobiusHom c).commutes c])
    (ratFunc_algHom_ext <| by
      simp [mobiusHom_X, mobiusInvHom_X, show mobiusInvHom c (RatFunc.C c) = RatFunc.C c from
        (mobiusInvHom c).commutes c])

private theorem mobiusEquiv_X (c : Ω) :
    mobiusEquiv c (RatFunc.X : RatFunc Ω) = (RatFunc.X - RatFunc.C c)⁻¹ :=
  mobiusHom_X c

private theorem principal_prod {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (s : Finset ι) (f : ι → Kˣ) :
    Divisor.principal hK (∏ i ∈ s, f i) = ∑ i ∈ s, Divisor.principal hK (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Divisor.principal_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Divisor.principal_mul, ih, Finset.sum_insert ha]

private theorem principal_pow {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (z : Kˣ) (n : ℕ) :
    Divisor.principal hK (z ^ n) = (n : ℤ) • Divisor.principal hK z := by
  rw [← zpow_natCast, Divisor.principal_zpow]

private theorem specDiv_principal_ratFunc_monic_irr (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    {q : P.integers[X]} (hq_monic : q.Monic)
    (hq_irr : Irreducible (q.map (algebraMap P.integers M)))
    (hz0 : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
      (q.map (algebraMap P.integers M)) ≠ 0)
    (hred0 : reduceAtP hM P (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
      (q.map (algebraMap P.integers M))) ≠ 0) :
    specDiv hM (IsFunctionField.ratFunc Ω) P
      (Divisor.principal (isFunctionField_doubleField (K := M) (IsFunctionField.ratFunc Ω))
        (Units.mk0 (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
          (q.map (algebraMap P.integers M))) hz0)) =
      Divisor.principal (IsFunctionField.ratFunc Ω) (Units.mk0 _ hred0) := by
  classical
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hRF
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let qM := q.map (algebraMap P.integers M)
  let qbar := q.map (evalAtPlace hM P).toRingHom
  let z := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) qM
  have hred_eq : reduceAtP hM P z = algebraMap (Polynomial Ω) (RatFunc Ω) qbar :=
    (aeval_X_reduceAtP hM P q).2
  let v_q : Place M (DoubleField Ω M (RatFunc Ω)) :=
    Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr)
  have hdiv_z : Divisor.principal hE (Units.mk0 z hz0) =
      WeilDivisor.ofPoint v_q - qM.natDegree •
        WeilDivisor.ofPoint (constPlace M hRF (Place.infty Ω)) := by
    have hmap := (Divisor.domCongr_mapEquiv_principal e.symm (IsFunctionField.ratFunc M) hE
      (Units.mk0 (algebraMap M[X] (RatFunc M) qM)
        (RatFunc.algebraMap_ne_zero hq_irr.ne_zero))).symm
    have hu : Units.map (e.symm : RatFunc M →* DoubleField Ω M (RatFunc Ω))
        (Units.mk0 (algebraMap M[X] (RatFunc M) qM) (RatFunc.algebraMap_ne_zero hq_irr.ne_zero)) =
        Units.mk0 z hz0 := Units.ext (doubleFieldRatFuncEquiv_symm_algebraMap qM)
    rw [hu, Divisor.principal_irreducible hq_irr, map_sub, map_nsmul,
      WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint,
      place_mapEquiv_infty_doubleFieldRatFunc] at hmap
    exact hmap
  have hv_ord : v_q.ord z = 1 := by
    have hne : v_q ≠ constPlace M hRF (Place.infty Ω) := fun h ↦ by
      rw [← place_mapEquiv_infty_doubleFieldRatFunc] at h
      exact Place.adicOfIrreducible_ne_infty hq_irr ((Place.mapEquiv e.symm).injective h)
    have hz_ord := congrArg (fun D ↦ D.coeff v_q) hdiv_z
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_nsmul,
      WeilDivisor.coeff_ofPoint_of_ne hne] at hz_ord
    simpa using hz_ord
  by_cases hv : v_q ∈ Set.range (constPlace M hRF)
  · rcases hv with ⟨Q, hQ⟩
    have hdeg1 : qM.natDegree = 1 := by
      have h1 : v_q.degree = 1 := by rw [← hQ, constPlace_degree]
      rw [show v_q = (Place.adicOfIrreducible hq_irr).map e.symm from
        Place.mapEquiv_apply e.symm _, Place.degree_map, Place.degree_adicOfIrreducible] at h1
      exact h1
    have hQne : Q ≠ Place.infty Ω := fun hinf ↦
      Place.adicOfIrreducible_ne_infty hq_irr ((Place.mapEquiv e.symm).injective
        (by rw [show Place.mapEquiv e.symm (Place.adicOfIrreducible hq_irr) = v_q from rfl,
          ← hQ, hinf, place_mapEquiv_infty_doubleFieldRatFunc]))
    have hQX_int : (RatFunc.X : RatFunc Ω) ∈ Q.integers := by
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q with hinf | ⟨pΩ, hpΩ, rfl⟩
      · exact (hQne hinf).elim
      · rw [Place.mem_integers_iff_ord_nonneg, ← RatFunc.algebraMap_X,
          Place.ord_adicOfIrreducible_algebraMap hpΩ]; exact Nat.cast_nonneg _
    let c : Ω := evalAtPlace hRF Q ⟨RatFunc.X, hQX_int⟩
    let a : M := -qM.coeff 0
    have hqM_lin : qM = Polynomial.X - Polynomial.C a := by
      have hlc : qM.coeff 1 = 1 := by
        have := (hq_monic.map (algebraMap P.integers M)).leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg1] at this
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le, hlc, map_one, one_mul]
      simp [a, sub_eq_add_neg]
    have ha_eq : a = algebraMap Ω M c := by
      have hlt_xc : v_q.valuation (includeRightDF Ω M (RatFunc Ω)
          (RatFunc.X - RatFunc.C c)) < 1 := by
        rw [← hQ, constPlace_valuation_includeRight]
        exact (evalAtPlace_eq_zero_iff hRF Q ⟨RatFunc.X - RatFunc.C c,
          sub_mem hQX_int (Q.algebraMap_mem_integers c)⟩).mp
          (by rw [show (⟨RatFunc.X - RatFunc.C c, _⟩ : Q.integers) =
            ⟨RatFunc.X, hQX_int⟩ - algebraMap Ω Q.integers c from Subtype.ext rfl,
            map_sub, evalAtPlace_algebraMap, sub_self])
      have hdiff : includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c) - z =
          algebraMap M _ (a - algebraMap Ω M c) := by
        rw [show z = includeRightDF Ω M (RatFunc Ω) RatFunc.X - algebraMap M _ a by
            simp [z, hqM_lin], map_sub, map_sub,
          show includeRightDF Ω M (RatFunc Ω) (RatFunc.C c) = algebraMap M _ (algebraMap Ω M c) by
            change includeRightDF Ω M (RatFunc Ω) (algebraMap Ω (RatFunc Ω) c) = _
            rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply Ω M _]]; ring
      have hz_lt : v_q.valuation z < 1 :=
        (v_q.valuation_lt_one_iff_ord_pos hz0).mpr (by rw [hv_ord]; omega)
      by_contra hne
      have hlt : v_q.valuation (algebraMap M _ (a - algebraMap Ω M c)) < 1 :=
        hdiff ▸ lt_of_le_of_lt (v_q.valuation.map_sub _ _) (max_lt hlt_xc hz_lt)
      exact hlt.ne (v_q.isTrivialOn.1 _ (sub_ne_zero.mpr hne))
    have hz_eq : z = includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c) := by
      simp only [z, hqM_lin, ha_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      congr 1
      change algebraMap M _ (algebraMap Ω M c) = includeRightDF Ω M (RatFunc Ω) (algebraMap Ω _ c)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply Ω M _]
    have hunit : Units.mk0 z hz0 = Units.map (includeRightDF Ω M (RatFunc Ω) : _ →* _)
        (Units.mk0 (reduceAtP hM P z) hred0) := Units.ext <| by
      rw [Units.coe_map, Units.val_mk0, Units.val_mk0, MonoidHom.coe_ofClass, hz_eq,
        reduceAtP_includeRight]
    rw [hunit]; exact specDiv_principal_includeRight hM hRF P _
  · let vnc : NonConstPlace Ω M (RatFunc Ω) := ⟨v_q, (mem_nonConstPlace_iff hRF v_q).mpr hv⟩
    let L := PrimeCorrField vnc
    have hL : IsFunctionField Ω L := PrimeCorrField.isFunctionField vnc hM hRF
    have _ : FiniteDimensional M L := v_q.finiteDimensional_residueField hE
    let β : L := PrimeCorrField.rightHom vnc RatFunc.X
    have hβ_root : Polynomial.aeval β qM = 0 := by
      have hz_lt : v_q.valuation z < 1 :=
        (v_q.valuation_lt_one_iff_ord_pos hz0).mpr (by rw [hv_ord]; omega)
      let iM : M →+* v_q.integers :=
        { toFun := fun m ↦ ⟨algebraMap M _ m, v_q.algebraMap_mem_integers m⟩
          map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
          map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      let x₀ : v_q.integers :=
        ⟨includeRightDF Ω M (RatFunc Ω) RatFunc.X, vnc.2 (1 ⊗ₜ[Ω] RatFunc.X)⟩
      have hz_ev : (⟨z, v_q.mem_integers_iff.mpr (le_of_lt hz_lt)⟩ : v_q.integers) =
          Polynomial.eval₂ iM x₀ qM := Subtype.ext <| by
        change z = v_q.integers.subtype (Polynomial.eval₂ iM x₀ qM)
        rw [Polynomial.hom_eval₂]; rfl
      have hres_ev := congrArg (IsLocalRing.residue v_q.integers) hz_ev
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr
          (v_q.mem_maximalIdeal_iff_valuation_lt_one.mpr hz_lt),
        Polynomial.hom_eval₂,
        show (IsLocalRing.residue v_q.integers).comp iM = algebraMap M L from
          RingHom.ext fun _ ↦ rfl,
        show IsLocalRing.residue v_q.integers x₀ = β from by
          change IsLocalRing.residue v_q.integers x₀ = v_q.residueHom vnc.2 (1 ⊗ₜ[Ω] RatFunc.X)
          rw [Place.residueHom_apply]
          exact congrArg _ (Subtype.ext (by
            change includeRightDF Ω M (RatFunc Ω) RatFunc.X =
              algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ _)
            rw [algebraMap_tmul_eq, map_one, one_mul]))] at hres_ev
      rw [Polynomial.aeval_def]; exact hres_ev.symm
    have hmin : minpoly M β = qM :=
      (minpoly.eq_of_irreducible_of_monic hq_irr hβ_root (hq_monic.map _)).symm
    have hvdeg : Module.finrank M L = qM.natDegree := by
      change Module.finrank M v_q.ResidueField = qM.natDegree
      rw [← Place.degree_eq_finrank v_q, show v_q = (Place.adicOfIrreducible hq_irr).map e.symm
        from Place.mapEquiv_apply e.symm _, Place.degree_map, Place.degree_adicOfIrreducible]
    have hβ_top : M⟮β⟯ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hsub : M⟮β⟯.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq <| by
        change Module.finrank M M⟮β⟯ = Module.finrank M L
        rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin, hvdeg]
      exact (Submodule.eq_top_iff'.mp hsub) x
    have hfac := map_evalAtPlace_eq_prod_of_monic_minpoly hM P hβ_top hq_monic hmin.symm
    set s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := L) Ω M P).toFinset
    have hdeg_sum : ∑ w ∈ s, Place.ramificationIdx M w = qM.natDegree := by
      have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
        (k' := Ω) (F' := L) Ω M hM P (s := s) (fun _ ↦ Set.Finite.mem_toFinset _)
      have h1 : ∑ w ∈ s, Place.ramificationIdx M w * Place.relativeDegree Ω M w =
          ∑ w ∈ s, Place.ramificationIdx M w :=
        Finset.sum_congr rfl fun w _ ↦ by rw [relativeDegree_eq_one_of_isAlgClosed hM hL w, mul_one]
      rw [h1, hvdeg] at hfund; exact hfund
    rw [hdiv_z, map_sub, map_nsmul, specDiv_ofPoint_constPlace]
    change specDiv hM hRF P (WeilDivisor.ofPoint vnc.1) -
        qM.natDegree • WeilDivisor.ofPoint (Place.infty Ω) = _
    rw [specDiv_ofPoint_nonConst]
    let _ := (PrimeCorrField.rightHom vnc).toRingHom.toAlgebra
    have _ : IsScalarTower Ω (RatFunc Ω) L :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom vnc).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hRF hL (PrimeCorrField.rightHom vnc)
    have hspec : specDivPrime hM hRF vnc (WeilDivisor.ofPoint P) =
        ∑ w ∈ s, (Place.ramificationIdx M w : ℤ) •
          WeilDivisor.ofPoint (w.restrict Ω (RatFunc Ω)) := by
      change Divisor.norm (RatFunc Ω) (Divisor.conorm Ω L (WeilDivisor.ofPoint P)) = _
      rw [Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
      change Divisor.norm (RatFunc Ω) (∑ w ∈ s, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [map_zsmul, Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hRF hL w,
          Nat.cast_one, one_zsmul]
    have hβ_int : ∀ w ∈ s, β ∈ w.integers := fun w hw ↦
      (Place.isIntegral_iff_forall_restrict_eq_mem_integers hL P).mp ⟨q, hq_monic, by
        rw [show algebraMap P.integers L = (algebraMap M L).comp (algebraMap P.integers M) from rfl,
          ← Polynomial.eval₂_map]
        change Polynomial.eval₂ (algebraMap M L) β qM = 0
        rw [← hmin, ← Polynomial.aeval_def, minpoly.aeval]⟩ w
        ((Set.Finite.mem_toFinset _).mp hw)
    have hdiv_qbar : Divisor.principal hRF (Units.mk0 (reduceAtP hM P z) hred0) =
        ∑ w ∈ s.attach, (Place.ramificationIdx M w.1 : ℤ) •
          (WeilDivisor.ofPoint (w.1.restrict Ω (RatFunc Ω)) -
            WeilDivisor.ofPoint (Place.infty Ω)) := by
      have hne_xc : ∀ a : Ω, (RatFunc.X : RatFunc Ω) - RatFunc.C a ≠ 0 := fun a ↦ by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
      have hu_eq : Units.mk0 (reduceAtP hM P z) hred0 =
          ∏ w ∈ s.attach,
            (Units.mk0 (RatFunc.X - RatFunc.C (evalAtPlace hL w.1 ⟨β, hβ_int w.1 w.2⟩))
              (hne_xc _)) ^ Place.ramificationIdx M w.1 := Units.ext <| by
        rw [Units.val_mk0, hred_eq]
        dsimp only [qbar]
        rw [hfac, map_prod, Units.coe_prod]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [map_pow, Units.val_pow_eq_pow_val, Units.val_mk0, map_sub, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
      rw [hu_eq, principal_prod]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      let a := evalAtPlace hL w.1 ⟨β, hβ_int w.1 w.2⟩
      have hres_eq : w.1.restrict Ω (RatFunc Ω) =
          Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
        rw [← Place.ord_X_sub_C_pos_iff]
        have hβa : PrimeCorrField.rightHom vnc (RatFunc.X - RatFunc.C a) =
            β - algebraMap Ω L a := by
          rw [map_sub]; congr 1
          exact (PrimeCorrField.rightHom vnc).commutes a
        have hord := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := w.1)
          (RatFunc.X - RatFunc.C a)
        have hne : β - algebraMap Ω L a ≠ 0 := hβa ▸ (map_ne_zero _).mpr (hne_xc a)
        have hlt : w.1.valuation (β - algebraMap Ω L a) < 1 :=
          (evalAtPlace_eq_zero_iff hL w.1 ⟨β - algebraMap Ω L a,
            sub_mem (hβ_int w.1 w.2) (w.1.algebraMap_mem_integers a)⟩).mp (by
            rw [show (⟨β - algebraMap Ω L a, _⟩ : w.1.integers) =
              ⟨β, hβ_int w.1 w.2⟩ - algebraMap Ω w.1.integers a from Subtype.ext rfl,
              map_sub, evalAtPlace_algebraMap, sub_self])
        have hpos := (w.1.valuation_lt_one_iff_ord_pos hne).mp hlt
        have _he := Place.ramificationIdx_pos (RatFunc Ω) w.1
        change w.1.ord (PrimeCorrField.rightHom vnc (RatFunc.X - RatFunc.C a)) =
          (Place.ramificationIdx (RatFunc Ω) w.1 : ℤ) * _ at hord
        rw [hβa] at hord
        nlinarith
      rw [principal_pow]
      congr 1
      have hpirr := Divisor.principal_irreducible (Polynomial.irreducible_X_sub_C a)
      rw [Polynomial.natDegree_X_sub_C, one_smul] at hpirr
      rw [hres_eq, ← hpirr]
      exact congrArg (Divisor.principal hRF) (Units.ext (by
        rw [Units.val_mk0, Units.val_mk0, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]))
    rw [hspec, hdiv_qbar, Finset.sum_attach s (f := fun w ↦
      (Place.ramificationIdx M w : ℤ) •
        (WeilDivisor.ofPoint (w.restrict Ω (RatFunc Ω)) - WeilDivisor.ofPoint (Place.infty Ω)))]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hdeg_sum, natCast_zsmul]

private theorem isUnit_of_reverse {R : Type*} [Field R] {a : R[X]} (ha0 : a.coeff 0 ≠ 0)
    (hu : IsUnit a.reverse) : IsUnit a := by
  have hd : a.natDegree = 0 := by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rwa [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr ha0),
      Nat.sub_zero] at this
  exact Polynomial.isUnit_iff_degree_eq_zero.mpr
    ((Polynomial.degree_eq_iff_natDegree_eq (fun h ↦ ha0 (by simp [h]))).mpr hd)

private theorem specDiv_principal_ratFunc_prim_irr (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    {g : P.integers[X]} (hg_bar : g.map (evalAtPlace hM P).toRingHom ≠ 0)
    (hg_irr : Irreducible (g.map (algebraMap P.integers M)))
    (hz0 : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
      (g.map (algebraMap P.integers M)) ≠ 0)
    (hred0 : reduceAtP hM P (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
      (g.map (algebraMap P.integers M))) ≠ 0) :
    specDiv hM (IsFunctionField.ratFunc Ω) P
      (Divisor.principal (isFunctionField_doubleField (K := M) (IsFunctionField.ratFunc Ω))
        (Units.mk0 _ hz0)) =
      Divisor.principal (IsFunctionField.ratFunc Ω) (Units.mk0 _ hred0) := by
  classical
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hRF
  let gbar := g.map (evalAtPlace hM P).toRingHom
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset gbar.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_bar, Polynomial.IsRoot] at hc₀
  let h : P.integers[X] := g.comp (Polynomial.X + Polynomial.C (algebraMap Ω P.integers c₀))
  have h0_eval : evalAtPlace hM P (h.coeff 0) = gbar.eval c₀ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    conv_rhs => rw [← evalAtPlace_algebraMap hM P c₀]
    exact (Polynomial.eval_map_apply (evalAtPlace hM P).toRingHom _).symm
  have h0_ne : h.coeff 0 ≠ 0 := fun h0 ↦ hc₀ (by rw [← h0_eval, h0, map_zero])
  have h0_val1 : P.valuation (h.coeff 0 : M) = 1 :=
    valuation_eq_one_of_evalAtPlace_ne_zero hM P (h0_eval.symm ▸ hc₀)
  have h0_Mne : (h.coeff 0 : M) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at h0_val1; exact zero_ne_one h0_val1
  let uinv : P.integers := ⟨(h.coeff 0 : M)⁻¹,
    P.mem_integers_iff.mpr (by rw [map_inv₀, h0_val1, inv_one])⟩
  have hu_inv : uinv * h.coeff 0 = 1 := Subtype.ext (inv_mul_cancel₀ h0_Mne)
  let q : P.integers[X] := Polynomial.C uinv * h.reverse
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0_ne)]
    exact hu_inv
  let hM_p := h.map (algebraMap P.integers M)
  have hM_eq : hM_p = (g.map (algebraMap P.integers M)).comp
      (Polynomial.X + Polynomial.C (algebraMap Ω M c₀)) := by simp [hM_p, h, Polynomial.map_comp]
  have hM_irr : Irreducible hM_p := by
    let eShift : M[X] ≃+* M[X] :=
      { toFun := fun p ↦ p.comp (Polynomial.X + Polynomial.C (algebraMap Ω M c₀))
        invFun := fun p ↦ p.comp (Polynomial.X - Polynomial.C (algebraMap Ω M c₀))
        left_inv := fun p ↦ by dsimp only; rw [Polynomial.comp_assoc]; simp
        right_inv := fun p ↦ by dsimp only; rw [Polynomial.comp_assoc]; simp
        map_mul' := fun _ _ ↦ Polynomial.mul_comp _ _ _
        map_add' := fun _ _ ↦ Polynomial.add_comp }
    exact hM_eq ▸ (MulEquiv.irreducible_iff eShift.toMulEquiv).mpr hg_irr
  have hM_c0 : hM_p.coeff 0 ≠ 0 := by rw [Polynomial.coeff_map]; exact h0_Mne
  have hM_rev_deg : hM_p.reverse.natDegree = hM_p.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hM_c0),
      Nat.sub_zero]
  have hM_rev_rev : hM_p.reverse.reverse = hM_p := by
    ext n; rw [Polynomial.coeff_reverse, hM_rev_deg, Polynomial.coeff_reverse]
    by_cases hn : n ≤ hM_p.natDegree
    · rw [Polynomial.revAt_invol]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn), Polynomial.revAt_invol,
        Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn)]
  have hM_rev_irr : Irreducible hM_p.reverse :=
    ⟨fun hu ↦ hM_irr.not_isUnit (isUnit_of_reverse hM_c0 hu), fun a b hab ↦ by
      have hcab : a.coeff 0 * b.coeff 0 ≠ 0 := by
        rw [← Polynomial.mul_coeff_zero, ← hab, Polynomial.coeff_zero_reverse]
        exact Polynomial.leadingCoeff_ne_zero.mpr hM_irr.ne_zero
      rcases hM_irr.isUnit_or_isUnit
          (by rw [← Polynomial.reverse_mul_of_domain, ← hab, hM_rev_rev]) with ha | hb
      · exact Or.inl (isUnit_of_reverse (left_ne_zero_of_mul hcab) ha)
      · exact Or.inr (isUnit_of_reverse (right_ne_zero_of_mul hcab) hb)⟩
  have hqM_eq : q.map (algebraMap P.integers M) = Polynomial.C (uinv : M) * hM_p.reverse := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.reverse, Polynomial.reverse,
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective h, Polynomial.reflect_map]
    rfl
  have hq_irr : Irreducible (q.map (algebraMap P.integers M)) := by
    rw [hqM_eq]
    exact (associated_unit_mul_left hM_p.reverse _
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero h0_Mne)))).irreducible_iff.mpr
      hM_rev_irr
  let z_q := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
    (q.map (algebraMap P.integers M))
  have hz_q0 : z_q ≠ 0 := aeval_X_ne_zero hq_irr.ne_zero
  have hred_q0 : reduceAtP hM P z_q ≠ 0 := by
    rw [(aeval_X_reduceAtP hM P q).2]; exact RatFunc.algebraMap_ne_zero (hq_monic.map _).ne_zero
  have hspec_q := specDiv_principal_ratFunc_monic_irr hM P hq_monic hq_irr hz_q0 hred_q0
  let τ : RatFunc Ω ≃ₐ[Ω] RatFunc Ω := mobiusEquiv c₀
  let z_τ := doubleMapRight (M := M) τ.toAlgHom z_q
  have hz_τ0 : z_τ ≠ 0 := (map_ne_zero _).mpr hz_q0
  have hred_τ0 : reduceAtP hM P z_τ ≠ 0 := by
    rw [reduceAtP_doubleMapRight]; exact (map_ne_zero _).mpr hred_q0
  have hspec_τ : specDiv hM hRF P (Divisor.principal hE (Units.mk0 z_τ hz_τ0)) =
      Divisor.principal hRF (Units.mk0 (reduceAtP hM P z_τ) hred_τ0) := by
    have hnorm := specDiv_norm_doubleMapRight hM hRF hRF P τ.toAlgHom
      (Divisor.principal hE (Units.mk0 z_τ hz_τ0))
    have hleft : algNormDiv hE hE (doubleMapRight (M := M) τ.toAlgHom)
        (Divisor.principal hE (Units.mk0 z_τ hz_τ0)) =
        Divisor.principal hE (Units.mk0 z_q hz_q0) :=
      (algNormDiv_algEquiv_principal hE hE (doubleMapRightEquiv (M := M) τ) _).trans
        (congrArg (Divisor.principal hE) (Units.ext (AlgEquiv.symm_apply_apply _ z_q)))
    rw [hleft, hspec_q] at hnorm
    have happ := congrArg (algNormDiv hRF hRF τ.symm.toAlgHom) hnorm
    rw [← algNormDiv_comp, show τ.toAlgHom.comp τ.symm.toAlgHom = AlgHom.id Ω (RatFunc Ω) from
        AlgEquiv.comp_symm τ, algNormDiv_id, algNormDiv_algEquiv_principal] at happ
    refine happ.trans (congrArg (Divisor.principal hRF) (Units.ext ?_))
    change τ (reduceAtP hM P z_q) = reduceAtP hM P (doubleMapRight (M := M) τ.toAlgHom z_q)
    exact (reduceAtP_doubleMapRight hM P τ.toAlgHom z_q).symm
  let z := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
    (g.map (algebraMap P.integers M))
  have hXc_ne : (RatFunc.X : RatFunc Ω) - RatFunc.C c₀ ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c₀)
  let xDF : DoubleField Ω M (RatFunc Ω) :=
    includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c₀)
  have hxDF0 : xDF ≠ 0 := (map_ne_zero _).mpr hXc_ne
  let _ : Invertible xDF := invertibleOfNonzero hxDF0
  have hz_fac : z = includeLeftDF Ω M (RatFunc Ω) (h.coeff 0 : M) * xDF ^ hM_p.natDegree * z_τ := by
    have hzt_eq : z_τ = includeLeftDF Ω M (RatFunc Ω) (uinv : M) *
        Polynomial.eval₂ (algebraMap M _) (⅟xDF) hM_p.reverse := by
      have h1 : z_τ = Polynomial.aeval (doubleMapRight (M := M) τ.toAlgHom
          (includeRightDF Ω M (RatFunc Ω) RatFunc.X)) (q.map (algebraMap P.integers M)) :=
        (Polynomial.aeval_algHom_apply (doubleMapRight (M := M) τ.toAlgHom) _ _).symm
      rw [h1, doubleMapRight_includeRight, show τ.toAlgHom RatFunc.X =
          (RatFunc.X - RatFunc.C c₀)⁻¹ from mobiusEquiv_X c₀, map_inv₀, ← invOf_eq_inv xDF,
        hqM_eq, map_mul, Polynomial.aeval_C, Polynomial.aeval_def]; rfl
    have hev_h : Polynomial.eval₂ (algebraMap M (DoubleField Ω M (RatFunc Ω))) xDF hM_p = z := by
      rw [← Polynomial.aeval_def, hM_eq, Polynomial.aeval_comp]
      have hx_add : Polynomial.aeval xDF (Polynomial.X + Polynomial.C (algebraMap Ω M c₀)) =
          includeRightDF Ω M (RatFunc Ω) RatFunc.X := by
        rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
        change includeRightDF Ω M (RatFunc Ω) (RatFunc.X - RatFunc.C c₀) +
          algebraMap M _ (algebraMap Ω M c₀) = _
        rw [map_sub, ← IsScalarTower.algebraMap_apply Ω M _,
          show algebraMap Ω (DoubleField Ω M (RatFunc Ω)) c₀ =
            includeRightDF Ω M (RatFunc Ω) (RatFunc.C c₀) from
            ((includeRightDF Ω M (RatFunc Ω)).commutes c₀).symm]; ring
      rw [hx_add]
    have hu_mul : includeLeftDF Ω M (RatFunc Ω) (h.coeff 0 : M) *
        includeLeftDF Ω M (RatFunc Ω) (uinv : M) = 1 := by
      rw [← map_mul, show (h.coeff 0 : M) * (uinv : M) = 1 from mul_inv_cancel₀ h0_Mne, map_one]
    rw [hzt_eq, ← hev_h, ← Polynomial.eval₂_reverse_mul_pow (algebraMap M _) xDF hM_p]
    calc _ = 1 * (Polynomial.eval₂ (algebraMap M _) (⅟xDF) hM_p.reverse * xDF ^ hM_p.natDegree) :=
            (one_mul _).symm
      _ = (includeLeftDF Ω M (RatFunc Ω) (h.coeff 0 : M) *
            includeLeftDF Ω M (RatFunc Ω) (uinv : M)) *
            (Polynomial.eval₂ (algebraMap M _) (⅟xDF) hM_p.reverse * xDF ^ hM_p.natDegree) := by
          rw [hu_mul]
      _ = _ := by ring
  have hu_int : swapDF Ω M (RatFunc Ω) (includeLeftDF Ω M (RatFunc Ω) (h.coeff 0 : M)) ∈
      (constPlace (RatFunc Ω) hM P).integers := by
    rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
    exact h0_val1.le
  have hx_int : swapDF Ω M (RatFunc Ω) (xDF ^ hM_p.natDegree) ∈
      (constPlace (RatFunc Ω) hM P).integers := by
    rw [map_pow, swapDF_includeRight]
    exact pow_mem ((constPlace (RatFunc Ω) hM P).mem_integers_iff.mpr
      (le_of_eq ((constPlace (RatFunc Ω) hM P).isTrivialOn.1 _ hXc_ne))) _
  have hz_τ_int : swapDF Ω M (RatFunc Ω) z_τ ∈ (constPlace (RatFunc Ω) hM P).integers := by
    rw [Place.mem_integers_iff, constPlace_valuation_swapDF,
      _root_.LaurentSeries.valuation_le_one_iff]
    intro n hn
    rw [doubleToLaurentAt_doubleMapRight, HahnSeries.mapRingHom_apply, HahnSeries.map_coeff,
      doubleToLaurentAt_coeff_lt_zero hM P (aeval_X_reduceAtP hM P q).1 hn, map_zero]
  have hred_fac : reduceAtP hM P z = algebraMap Ω (RatFunc Ω) (evalAtPlace hM P (h.coeff 0)) *
      (RatFunc.X - RatFunc.C c₀) ^ hM_p.natDegree * reduceAtP hM P z_τ := by
    rw [hz_fac, reduceAtP_mul hM P (by rw [map_mul]; exact mul_mem hu_int hx_int) hz_τ_int,
      reduceAtP_mul hM P hu_int hx_int, reduceAtP_includeLeft,
      show xDF ^ hM_p.natDegree = includeRightDF Ω M (RatFunc Ω)
        ((RatFunc.X - RatFunc.C c₀) ^ hM_p.natDegree) from (map_pow _ _ _).symm,
      reduceAtP_includeRight]
  have hunit_z : Units.mk0 z hz0 =
      Units.mk0 (algebraMap M _ (h.coeff 0 : M)) ((map_ne_zero _).mpr h0_Mne) *
      Units.map (includeRightDF Ω M (RatFunc Ω) : _ →* _)
        (Units.mk0 ((RatFunc.X - RatFunc.C c₀) ^ hM_p.natDegree) (pow_ne_zero _ hXc_ne)) *
      Units.mk0 z_τ hz_τ0 := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.coe_map, Units.val_mk0,
      MonoidHom.coe_ofClass, map_pow]; exact hz_fac
  have hunit_r : Units.mk0 (reduceAtP hM P z) hred0 =
      Units.mk0 (algebraMap Ω (RatFunc Ω) (evalAtPlace hM P (h.coeff 0)))
        ((map_ne_zero _).mpr (by rw [h0_eval]; exact hc₀)) *
      Units.mk0 ((RatFunc.X - RatFunc.C c₀) ^ hM_p.natDegree) (pow_ne_zero _ hXc_ne) *
      Units.mk0 (reduceAtP hM P z_τ) hred_τ0 := Units.ext hred_fac
  rw [hunit_z, hunit_r, Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_mul,
    Divisor.principal_mul, map_add, map_add, principal_algebraMap_eq_zero hE h0_Mne,
    principal_algebraMap_eq_zero hRF (h0_eval.symm ▸ hc₀), map_zero,
    specDiv_principal_includeRight, hspec_τ]

private theorem exists_primitive_poly_factor (hM : IsFunctionField Ω M) (P : Place Ω M)
    {p : M[X]} (hp : p ≠ 0) :
    ∃ (c : M) (p₀ : P.integers[X]), c ≠ 0 ∧ p₀.map (evalAtPlace hM P).toRingHom ≠ 0 ∧
      p = Polynomial.C c * p₀.map (algebraMap P.integers M) := by
  classical
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image p.support
    (fun i ↦ P.valuation (p.coeff i)) (Polynomial.support_nonempty.mpr hp)
  have hc0 : p.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
  have hmem : ∀ i, (p.coeff k)⁻¹ * p.coeff i ∈ P.integers := fun i ↦ by
    rw [Place.mem_integers_iff, map_mul, map_inv₀]
    by_cases hi : i ∈ p.support
    · exact (inv_mul_le_one₀
        (pos_iff_ne_zero.mpr (by rw [map_ne_zero]; exact hc0))).mpr (hk_max i hi)
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero, mul_zero]; exact zero_le_one
  let p₀ : P.integers[X] :=
    ∑ i ∈ p.support, Polynomial.monomial i ⟨(p.coeff k)⁻¹ * p.coeff i, hmem i⟩
  have hp₀_coeff : ∀ i, p₀.coeff i =
      if i ∈ p.support then ⟨(p.coeff k)⁻¹ * p.coeff i, hmem i⟩ else 0 := fun i ↦ by
    change (Polynomial.lcoeff P.integers i) p₀ = _
    rw [map_sum]
    by_cases hi : i ∈ p.support
    · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
          change (Polynomial.monomial j _).coeff i = 0
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hji.symm]
      change (Polynomial.monomial i _).coeff i = _
      rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_same
    · rw [ite_eq_right hi, Finset.sum_eq_zero fun j hj ↦ by
          change (Polynomial.monomial j _).coeff i = 0
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun h : i = j ↦ hi (h ▸ hj)]
  refine ⟨p.coeff k, p₀, hc0, ?_, ?_⟩
  · intro h0
    have hck := congrArg (fun r : Polynomial Ω ↦ r.coeff k) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map, hp₀_coeff k, ite_eq_left hk_mem,
      show (⟨(p.coeff k)⁻¹ * p.coeff k, hmem k⟩ : P.integers) = 1 from
        Subtype.ext (inv_mul_cancel₀ hc0), map_one] at hck
    exact one_ne_zero hck
  · ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hp₀_coeff i]
    split_ifs with hi
    · exact (mul_inv_cancel_left₀ hc0 (p.coeff i)).symm
    · rw [map_zero, mul_zero, Polynomial.notMem_support_iff.mp hi]

private theorem specDiv_principal_ratFunc_poly (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M) :
    ∀ (n : ℕ) (f : P.integers[X]), f.natDegree ≤ n → f.map (evalAtPlace hM P).toRingHom ≠ 0 →
      ∀ (hz0 : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
          (f.map (algebraMap P.integers M)) ≠ 0)
        (hred0 : reduceAtP hM P (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
          (f.map (algebraMap P.integers M))) ≠ 0),
        specDiv hM (IsFunctionField.ratFunc Ω) P
          (Divisor.principal (isFunctionField_doubleField (K := M) (IsFunctionField.ratFunc Ω))
            (Units.mk0 _ hz0)) =
          Divisor.principal (IsFunctionField.ratFunc Ω) (Units.mk0 _ hred0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hdeg hfbar hz0 hred0
    let hRF := IsFunctionField.ratFunc Ω
    let hE := isFunctionField_doubleField (K := M) hRF
    let fM := f.map (algebraMap P.integers M)
    have hfM_deg : fM.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective f
    have hfM0 : fM ≠ 0 := fun h0 ↦ hfbar <| by
      have hf0 : f = 0 := Polynomial.map_injective _ Subtype.val_injective (by simpa [fM] using h0)
      simp [hf0]
    by_cases hdeg0 : f.natDegree = 0
    · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hcbar : evalAtPlace hM P (f.coeff 0) ≠ 0 := fun h0 ↦ hfbar <| by
        rw [hfC, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, map_zero]
      have hc0 : (f.coeff 0 : M) ≠ 0 := fun h0 ↦
        hcbar (by rw [show f.coeff 0 = 0 from Subtype.ext h0, map_zero])
      have hfM_C : fM = Polynomial.C (f.coeff 0 : M) := by
        dsimp only [fM]; conv_lhs => rw [hfC]
        rw [Polynomial.map_C]; rfl
      have hz_eq : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) fM =
          algebraMap M _ (f.coeff 0 : M) := by rw [hfM_C, Polynomial.aeval_C]
      have hL : Units.mk0 (Polynomial.aeval _ fM) hz0 =
          Units.mk0 (algebraMap M _ (f.coeff 0 : M)) ((map_ne_zero _).mpr hc0) := Units.ext hz_eq
      have hR : Units.mk0 (reduceAtP hM P (Polynomial.aeval _ fM)) hred0 =
          Units.mk0 (algebraMap Ω (RatFunc Ω) (evalAtPlace hM P (f.coeff 0)))
            ((map_ne_zero _).mpr hcbar) := Units.ext <| by
        rw [Units.val_mk0, Units.val_mk0, hz_eq]; exact reduceAtP_includeLeft hM P (f.coeff 0)
      rw [hL, hR, principal_algebraMap_eq_zero hE hc0, principal_algebraMap_eq_zero hRF hcbar,
        map_zero]
    · by_cases hirr : Irreducible fM
      · exact specDiv_principal_ratFunc_prim_irr hM P hfbar hirr hz0 hred0
      · have hnotu : ¬ IsUnit fM := fun hu ↦
          hdeg0 (hfM_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
        obtain ⟨g₁, g₂, hfac, hnu₁, hnu₂⟩ :
            ∃ g₁ g₂ : M[X], fM = g₁ * g₂ ∧ ¬ IsUnit g₁ ∧ ¬ IsUnit g₂ := by
          by_contra h; push Not at h
          exact hirr ⟨hnotu, fun a b hab ↦ by_contra fun hn ↦
            by push Not at hn; exact hn.2 (h a b hab hn.1)⟩
        have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hfM0 (by rw [hfac, h0, zero_mul])
        have hg₂0 : g₂ ≠ 0 := fun h0 ↦ hfM0 (by rw [hfac, h0, mul_zero])
        have hg₁_pos : 0 < g₁.natDegree := Nat.pos_of_ne_zero fun h0 ↦
          hnu₁ (Polynomial.isUnit_iff_degree_eq_zero.mpr
            ((Polynomial.degree_eq_iff_natDegree_eq hg₁0).mpr h0))
        have hg₂_pos : 0 < g₂.natDegree := Nat.pos_of_ne_zero fun h0 ↦
          hnu₂ (Polynomial.isUnit_iff_degree_eq_zero.mpr
            ((Polynomial.degree_eq_iff_natDegree_eq hg₂0).mpr h0))
        obtain ⟨c₁, p₁, hc₁0, hp₁bar, rfl⟩ := exists_primitive_poly_factor hM P hg₁0
        obtain ⟨c₂, p₂, hc₂0, hp₂bar, rfl⟩ := exists_primitive_poly_factor hM P hg₂0
        have hp₁M0 : p₁.map (algebraMap P.integers M) ≠ 0 := fun h0 ↦ hg₁0 (by simp [h0])
        have hp₂M0 : p₂.map (algebraMap P.integers M) ≠ 0 := fun h0 ↦ hg₂0 (by simp [h0])
        have hd₁ : p₁.natDegree =
            (Polynomial.C c₁ * p₁.map (algebraMap P.integers M)).natDegree := by
          rw [Polynomial.natDegree_C_mul hc₁0,
            Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
        have hd₂ : p₂.natDegree =
            (Polynomial.C c₂ * p₂.map (algebraMap P.integers M)).natDegree := by
          rw [Polynomial.natDegree_C_mul hc₂0,
            Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
        have hsum_deg : p₁.natDegree + p₂.natDegree = f.natDegree := by
          rw [hd₁, hd₂, ← Polynomial.natDegree_mul hg₁0 hg₂0, ← hfac, hfM_deg]
        have hfM_eq : fM = Polynomial.C (c₁ * c₂) * (p₁ * p₂).map (algebraMap P.integers M) := by
          rw [hfac, Polynomial.map_mul, map_mul]; ring
        have hval_c : P.valuation (c₁ * c₂) = 1 := by
          have hp12_bar : (p₁ * p₂).map (evalAtPlace hM P).toRingHom ≠ 0 := by
            rw [Polynomial.map_mul]; exact mul_ne_zero hp₁bar hp₂bar
          have hle1 : P.valuation (c₁ * c₂) ≤ 1 := by
            obtain ⟨k, hk⟩ : ∃ k, ((p₁ * p₂).map (evalAtPlace hM P).toRingHom).coeff k ≠ 0 := by
              by_contra h; push Not at h
              exact hp12_bar (by ext k; simpa using h k)
            rw [Polynomial.coeff_map] at hk
            have hv1 := valuation_eq_one_of_evalAtPlace_ne_zero hM P hk
            have hck := congrArg (fun r : M[X] ↦ P.valuation (r.coeff k)) hfM_eq
            dsimp only [fM] at hck
            rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_mul] at hck
            change P.valuation ((f.coeff k : P.integers) : M) =
              P.valuation (c₁ * c₂) * P.valuation (((p₁ * p₂).coeff k : P.integers) : M) at hck
            rw [hv1, mul_one] at hck
            rw [← hck]; exact P.mem_integers_iff.mp (f.coeff k).2
          have hge1 : 1 ≤ P.valuation (c₁ * c₂) := by
            obtain ⟨k, hk⟩ : ∃ k, (f.map (evalAtPlace hM P).toRingHom).coeff k ≠ 0 := by
              by_contra h; push Not at h
              exact hfbar (by ext k; simpa using h k)
            rw [Polynomial.coeff_map] at hk
            have hv1 := valuation_eq_one_of_evalAtPlace_ne_zero hM P hk
            have hck := congrArg (fun r : M[X] ↦ P.valuation (r.coeff k)) hfM_eq
            dsimp only [fM] at hck
            rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_mul] at hck
            change P.valuation ((f.coeff k : P.integers) : M) =
              P.valuation (c₁ * c₂) * P.valuation (((p₁ * p₂).coeff k : P.integers) : M) at hck
            rw [hv1] at hck
            calc (1 : WithZero (Multiplicative ℤ))
                = P.valuation (c₁ * c₂) *
                    P.valuation (((p₁ * p₂).coeff k : P.integers) : M) := hck
              _ ≤ P.valuation (c₁ * c₂) * 1 :=
                  mul_le_mul_of_nonneg_left (P.mem_integers_iff.mp ((p₁ * p₂).coeff k).2) zero_le
              _ = P.valuation (c₁ * c₂) := mul_one _
          exact le_antisymm hle1 hge1
        let c : P.integers := ⟨c₁ * c₂, P.mem_integers_iff.mpr hval_c.le⟩
        have hc_bar : evalAtPlace hM P c ≠ 0 := fun h0 ↦
          hval_c.not_lt ((evalAtPlace_eq_zero_iff hM P c).mp h0)
        let z₁ := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
          (p₁.map (algebraMap P.integers M))
        let z₂ := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
          (p₂.map (algebraMap P.integers M))
        have hz₁0 : z₁ ≠ 0 := aeval_X_ne_zero hp₁M0
        have hz₂0 : z₂ ≠ 0 := aeval_X_ne_zero hp₂M0
        have hred₁0 : reduceAtP hM P z₁ ≠ 0 := by
          rw [(aeval_X_reduceAtP hM P p₁).2]; exact RatFunc.algebraMap_ne_zero hp₁bar
        have hred₂0 : reduceAtP hM P z₂ ≠ 0 := by
          rw [(aeval_X_reduceAtP hM P p₂).2]; exact RatFunc.algebraMap_ne_zero hp₂bar
        have hz_eq : Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) fM =
            algebraMap M _ (c : M) * (z₁ * z₂) := by
          simp only [hfM_eq, Polynomial.map_mul, map_mul, Polynomial.aeval_C]
          rw [← map_mul]
        have hc_int : swapDF Ω M (RatFunc Ω) (algebraMap M _ (c : M)) ∈
            (constPlace (RatFunc Ω) hM P).integers := by
          change swapDF Ω M (RatFunc Ω) (includeLeftDF Ω M (RatFunc Ω) (c : M)) ∈ _
          rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
          exact hval_c.le
        have hz12_int : swapDF Ω M (RatFunc Ω) (z₁ * z₂) ∈
            (constPlace (RatFunc Ω) hM P).integers := by
          rw [map_mul]
          exact mul_mem (aeval_X_reduceAtP hM P p₁).1 (aeval_X_reduceAtP hM P p₂).1
        have hred_eq : reduceAtP hM P
            (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) fM) =
            algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c) *
              (reduceAtP hM P z₁ * reduceAtP hM P z₂) := by
          rw [hz_eq, reduceAtP_mul hM P hc_int hz12_int,
            show reduceAtP hM P (algebraMap M _ (c : M)) =
              algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c) from reduceAtP_includeLeft hM P c,
            reduceAtP_mul hM P (aeval_X_reduceAtP hM P p₁).1 (aeval_X_reduceAtP hM P p₂).1]
        have huL : Units.mk0 (Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X) fM) hz0 =
            Units.mk0 (algebraMap M _ (c : M)) ((map_ne_zero _).mpr (mul_ne_zero hc₁0 hc₂0)) *
            (Units.mk0 z₁ hz₁0 * Units.mk0 z₂ hz₂0) := Units.ext hz_eq
        have huR : Units.mk0 (reduceAtP hM P (Polynomial.aeval _ fM)) hred0 =
            Units.mk0 (algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c)) ((map_ne_zero _).mpr hc_bar) *
            (Units.mk0 (reduceAtP hM P z₁) hred₁0 * Units.mk0 (reduceAtP hM P z₂) hred₂0) :=
          Units.ext hred_eq
        rw [huL, huR, Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_mul,
          Divisor.principal_mul, map_add, map_add,
          principal_algebraMap_eq_zero hE (mul_ne_zero hc₁0 hc₂0),
          principal_algebraMap_eq_zero hRF hc_bar, map_zero,
          ih p₁.natDegree (by omega) p₁ le_rfl hp₁bar hz₁0 hred₁0,
          ih p₂.natDegree (by omega) p₂ le_rfl hp₂bar hz₂0 hred₂0]

/-- **Deuring's Reduction Theorem for `RatFunc Ω`**. -/
theorem specDiv_principal_ratFunc (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] [IsDomain (RatFunc Ω ⊗[Ω] M)] (P : Place Ω M)
    (z : DoubleField Ω M (RatFunc Ω)) (hz0 : z ≠ 0)
    (hz : swapDF Ω M (RatFunc Ω) z ∈ (constPlace (RatFunc Ω) hM P).integers)
    (hred0 : reduceAtP hM P z ≠ 0) :
    specDiv hM (IsFunctionField.ratFunc Ω) P
      (Divisor.principal (isFunctionField_doubleField (K := M) (IsFunctionField.ratFunc Ω))
        (Units.mk0 z hz0)) =
      Divisor.principal (IsFunctionField.ratFunc Ω) (Units.mk0 (reduceAtP hM P z) hred0) := by
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hRF
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  obtain ⟨a, b, hb_nz, hab⟩ := IsFractionRing.div_surjective (A := M[X]) (e z)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nz
  have ha0 : a ≠ 0 := fun h0 ↦ hz0 (e.injective <| by
    rw [← hab, h0, map_zero, zero_div, map_zero])
  obtain ⟨ca, a₀, hca0, ha₀bar, rfl⟩ := exists_primitive_poly_factor hM P ha0
  obtain ⟨cb, b₀, hcb0, hb₀bar, rfl⟩ := exists_primitive_poly_factor hM P hb0
  let za := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
    (a₀.map (algebraMap P.integers M))
  let zb := Polynomial.aeval (includeRightDF Ω M (RatFunc Ω) RatFunc.X)
    (b₀.map (algebraMap P.integers M))
  have hza0 : za ≠ 0 := aeval_X_ne_zero fun h0 ↦ ha0 (by simp [h0])
  have hzb0 : zb ≠ 0 := aeval_X_ne_zero fun h0 ↦ hb0 (by simp [h0])
  have hreda0 : reduceAtP hM P za ≠ 0 := by
    rw [(aeval_X_reduceAtP hM P a₀).2]; exact RatFunc.algebraMap_ne_zero ha₀bar
  have hredb0 : reduceAtP hM P zb ≠ 0 := by
    rw [(aeval_X_reduceAtP hM P b₀).2]; exact RatFunc.algebraMap_ne_zero hb₀bar
  have hz_eq : z * zb = algebraMap M _ (ca / cb) * za := by
    have h1 := congrArg e.symm hab
    rw [AlgEquiv.symm_apply_apply, map_div₀, doubleFieldRatFuncEquiv_symm_algebraMap,
      doubleFieldRatFuncEquiv_symm_algebraMap, map_mul, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_C] at h1
    have hcbDF : algebraMap M (DoubleField Ω M (RatFunc Ω)) cb ≠ 0 := (map_ne_zero _).mpr hcb0
    have hdiv := (eq_div_iff (mul_ne_zero hcbDF hzb0)).mp h1.symm
    rw [map_div₀]
    calc z * zb = (algebraMap M _ cb)⁻¹ * (z * (algebraMap M _ cb * zb)) := by
          rw [mul_left_comm z, ← mul_assoc, inv_mul_cancel₀ hcbDF, one_mul]
      _ = (algebraMap M _ cb)⁻¹ * (algebraMap M _ ca * za) := by rw [hdiv]
      _ = algebraMap M _ ca / algebraMap M _ cb * za := by rw [div_eq_mul_inv]; ring
  have hord_c : P.ord (ca / cb) = 0 := by
    have h1 := congrArg (fun u ↦ (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) u)) hz_eq
    rw [map_mul, map_mul,
      Place.ord_mul _ ((map_ne_zero _).mpr hz0) ((map_ne_zero _).mpr hzb0),
      Place.ord_mul _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr (div_ne_zero hca0 hcb0)))
        ((map_ne_zero _).mpr hza0),
      (reduceAtP_ne_zero_iff hM P hz hz0).mp hred0,
      (reduceAtP_ne_zero_iff hM P (aeval_X_reduceAtP hM P b₀).1 hzb0).mp hredb0,
      (reduceAtP_ne_zero_iff hM P (aeval_X_reduceAtP hM P a₀).1 hza0).mp hreda0,
      show swapDF Ω M (RatFunc Ω) (algebraMap M _ (ca / cb)) =
        includeRightDF Ω (RatFunc Ω) M (ca / cb) from swapDF_includeLeft Ω M (RatFunc Ω) _,
      constPlace_ord_includeRight] at h1
    omega
  let c : P.integers := ⟨ca / cb, P.mem_integers_iff_ord_nonneg.mpr hord_c.ge⟩
  have hc_bar : evalAtPlace hM P c ≠ 0 := fun h0 ↦ by
    have hv1 : P.valuation (c : M) = 1 := by
      have h := (P.ord_eq_iff_valuation_eq_exp_neg (div_ne_zero hca0 hcb0) (n := 0)).mp hord_c
      rwa [neg_zero, WithZero.exp_zero] at h
    exact ((evalAtPlace_eq_zero_iff hM P c).mp h0).ne hv1
  have hc_int : swapDF Ω M (RatFunc Ω) (algebraMap M _ (c : M)) ∈
      (constPlace (RatFunc Ω) hM P).integers := by
    change swapDF Ω M (RatFunc Ω) (includeLeftDF Ω M (RatFunc Ω) (c : M)) ∈ _
    rw [swapDF_includeLeft, Place.mem_integers_iff_ord_nonneg, constPlace_ord_includeRight]
    exact hord_c.ge
  have hred_eq : reduceAtP hM P z * reduceAtP hM P zb =
      algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c) * reduceAtP hM P za := by
    have h1 := congrArg (reduceAtP hM P) hz_eq
    rw [reduceAtP_mul hM P hz (aeval_X_reduceAtP hM P b₀).1,
      reduceAtP_mul hM P hc_int (aeval_X_reduceAtP hM P a₀).1] at h1
    simpa only [show reduceAtP hM P (algebraMap M _ (c : M)) =
      algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c) from reduceAtP_includeLeft hM P c] using h1
  have hdiv_eq : specDiv hM hRF P (Divisor.principal hE (Units.mk0 z hz0)) +
      specDiv hM hRF P (Divisor.principal hE (Units.mk0 zb hzb0)) =
      Divisor.principal hRF (Units.mk0 (reduceAtP hM P z) hred0) +
      Divisor.principal hRF (Units.mk0 (reduceAtP hM P zb) hredb0) := by
    have huL : Units.mk0 z hz0 * Units.mk0 zb hzb0 =
        Units.mk0 (algebraMap M _ (c : M)) ((map_ne_zero _).mpr (div_ne_zero hca0 hcb0)) *
        Units.mk0 za hza0 := Units.ext hz_eq
    have huR : Units.mk0 (reduceAtP hM P z) hred0 * Units.mk0 (reduceAtP hM P zb) hredb0 =
        Units.mk0 (algebraMap Ω (RatFunc Ω) (evalAtPlace hM P c)) ((map_ne_zero _).mpr hc_bar) *
        Units.mk0 (reduceAtP hM P za) hreda0 := Units.ext hred_eq
    rw [← map_add, ← Divisor.principal_mul, huL, Divisor.principal_mul, map_add,
      principal_algebraMap_eq_zero hE (div_ne_zero hca0 hcb0), map_zero,
      specDiv_principal_ratFunc_poly hM P a₀.natDegree a₀ le_rfl ha₀bar hza0 hreda0,
      ← Divisor.principal_mul, huR, Divisor.principal_mul, principal_algebraMap_eq_zero hRF hc_bar]
  rw [specDiv_principal_ratFunc_poly hM P b₀.natDegree b₀ le_rfl hb₀bar hzb0 hredb0] at hdiv_eq
  exact add_right_cancel hdiv_eq

/-- **Deuring's Reduction Theorem**: for any nonzero `z : DoubleField Ω M F` regular and
nonvanishing at `constPlace F hM P`, `specDiv P (div z) = div (reduceAtP P z)`. -/
theorem specDiv_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M)
    (z : DoubleField Ω M F) (hz0 : z ≠ 0) (hz : swapDF Ω M F z ∈ (constPlace F hM P).integers)
    (hred0 : reduceAtP hM P z ≠ 0) :
    specDiv hM hF P
      (Divisor.principal (isFunctionField_doubleField (K := M) hF) (Units.mk0 z hz0)) =
      Divisor.principal hF (Units.mk0 (reduceAtP hM P z) hred0) := by
  classical
  have _ : IsDomain (M ⊗[Ω] RatFunc Ω) :=
    isDomain_tensorProduct_of_isAlgClosed (K := M) (IsFunctionField.ratFunc Ω)
  have _ : IsDomain (RatFunc Ω ⊗[Ω] M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := RatFunc Ω) hM
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hF
  let hERF := isFunctionField_doubleField (K := M) hRF
  let D₁ := specDiv hM hF P (Divisor.principal hE (Units.mk0 z hz0))
  let D₂ := Divisor.principal hF (Units.mk0 (reduceAtP hM P z) hred0)
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨y, hyQ, hyS⟩ := Q.exists_ord_eq_one_and_forall_mem_ord_eq_zero (D₁.support ∪ D₂.support)
  have hy_tr : Transcendental Ω y := transcendental_of_place_ord_ne_zero Q (by omega)
  let φ : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval y)
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hy_tr))
  have hφX : φ RatFunc.X = y := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = y
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hRF hF φ
  let Q₀ : Place Ω (RatFunc Ω) := Q.restrict Ω (RatFunc Ω)
  have hQ₀_ne : ∀ Q' ∈ D₁.support ∪ D₂.support, Q' ≠ Q → Q'.restrict Ω (RatFunc Ω) ≠ Q₀ := by
    intro Q' hQ' hne heq
    have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := Q) RatFunc.X
    have h2 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := Q') RatFunc.X
    change Q.ord (φ RatFunc.X) = (Place.ramificationIdx (RatFunc Ω) Q : ℤ) * Q₀.ord RatFunc.X at h1
    change Q'.ord (φ RatFunc.X) = (Place.ramificationIdx (RatFunc Ω) Q' : ℤ) *
      (Q'.restrict Ω (RatFunc Ω)).ord RatFunc.X at h2
    rw [hφX, hyQ] at h1; rw [hφX, hyS Q' hQ' hne, heq] at h2
    have _he1 := Place.ramificationIdx_pos (RatFunc Ω) Q
    have he2 := Place.ramificationIdx_pos (RatFunc Ω) Q'
    nlinarith
  have hcoeff_norm : ∀ D : Divisor Ω F, D.support ⊆ D₁.support ∪ D₂.support →
      (algNormDiv hRF hF φ D).coeff Q₀ = D.coeff Q := fun D hsub ↦ by
    change (Divisor.norm (RatFunc Ω) D).coeff Q₀ = D.coeff Q
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
    rw [map_sum]
    change (∑ Q' ∈ D.support, Divisor.norm (RatFunc Ω) (D.coeff Q' • WeilDivisor.ofPoint Q')) Q₀ =
      D.coeff Q
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ Q' ∈ D.support,
        (Divisor.norm (RatFunc Ω) (D.coeff Q' • WeilDivisor.ofPoint Q')) Q₀ =
          if Q' = Q then D.coeff Q else 0 := fun Q' hQ' ↦ by
      change (Divisor.norm (RatFunc Ω) (D.coeff Q' • WeilDivisor.ofPoint Q')).coeff Q₀ = _
      rw [map_zsmul, Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hRF hF Q',
        Nat.cast_one, one_zsmul, WeilDivisor.coeff_zsmul]
      split_ifs with heq
      · subst heq; rw [WeilDivisor.coeff_ofPoint_self, mul_one]
      · rw [WeilDivisor.coeff_ofPoint_of_ne (hQ₀_ne Q' (hsub hQ') heq).symm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  have hnorm_eq : algNormDiv hRF hF φ D₁ = algNormDiv hRF hF φ D₂ := by
    let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hERF hE (doubleMapRight (M := M) φ)
    have hnr := reduceAtP_norm_doubleMapRight hM hRF hF P φ hz
    let zn := Algebra.norm (DoubleField Ω M (RatFunc Ω)) z
    have hzn0 : zn ≠ 0 := (Algebra.norm_ne_zero_iff (R := DoubleField Ω M (RatFunc Ω))).mpr hz0
    have hred_n0 : reduceAtP hM P zn ≠ 0 := by
      rw [hnr.2]; exact (Algebra.norm_ne_zero_iff (R := RatFunc Ω)).mpr hred0
    rw [show algNormDiv hRF hF φ D₁ = specDiv hM hRF P (algNormDiv hERF hE (doubleMapRight φ)
        (Divisor.principal hE (Units.mk0 z hz0))) from specDiv_norm_doubleMapRight hM hRF hF P φ _]
    have hnp₁ : algNormDiv hERF hE (doubleMapRight φ) (Divisor.principal hE (Units.mk0 z hz0)) =
        Divisor.principal hERF (Units.mk0 zn hzn0) :=
      (Divisor.norm_principal (DoubleField Ω M (RatFunc Ω)) hERF hE (Units.mk0 z hz0)).trans
        (congrArg (Divisor.principal hERF) (Units.ext (by
          rw [Algebra.coe_normUnits, Units.val_mk0, Units.val_mk0])))
    have hnp₂ : algNormDiv hRF hF φ D₂ =
        Divisor.principal hRF
          (Algebra.normUnits (RatFunc Ω) (Units.mk0 (reduceAtP hM P z) hred0)) :=
      Divisor.norm_principal (RatFunc Ω) hRF hF _
    rw [hnp₁, hnp₂, specDiv_principal_ratFunc hM P zn hzn0 hnr.1 hred_n0]
    exact congrArg (Divisor.principal hRF) (Units.ext (by
      rw [Units.val_mk0, Algebra.coe_normUnits, Units.val_mk0]; exact hnr.2))
  rw [← hcoeff_norm D₁ Finset.subset_union_left, ← hcoeff_norm D₂ Finset.subset_union_right,
    hnorm_eq]

/-- **Unconditional Deuring Reduction**: for any nonzero `z : DoubleField Ω M F` and any place `P`
of `M / Ω`, `specDiv hM hF P (Divisor.principal _ (Units.mk0 z hz0))` is principal in `F / Ω`. -/
theorem specDiv_principal_exists (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M)
    (z : DoubleField Ω M F) (hz0 : z ≠ 0) :
    ∃ u : Fˣ, specDiv hM hF P
      (Divisor.principal (isFunctionField_doubleField (K := M) hF) (Units.mk0 z hz0)) =
      Divisor.principal hF u := by
  obtain ⟨t, ht0, ht1⟩ := P.exists_ne_zero_ord_eq 1
  let m : ℤ := (constPlace F hM P).ord (swapDF Ω M F z)
  let c : DoubleField Ω M F := algebraMap M _ (t ^ (-m))
  have hc0 : c ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero (-m) ht0)
  let z' : DoubleField Ω M F := c * z
  have hz'0 : z' ≠ 0 := mul_ne_zero hc0 hz0
  have hord0 : (constPlace F hM P).ord (swapDF Ω M F z') = 0 := by
    rw [show z' = c * z from rfl, map_mul,
      Place.ord_mul _ ((map_ne_zero _).mpr hc0) ((map_ne_zero _).mpr hz0)]
    change (constPlace F hM P).ord (swapDF Ω M F (includeLeftDF Ω M F (t ^ (-m)))) + m = 0
    rw [swapDF_includeLeft, constPlace_ord_includeRight, P.ord_zpow, ht1]; omega
  have hz' : swapDF Ω M F z' ∈ (constPlace F hM P).integers :=
    (constPlace F hM P).mem_integers_iff_ord_nonneg.mpr hord0.ge
  have hred0 : reduceAtP hM P z' ≠ 0 := (reduceAtP_ne_zero_iff hM P hz' hz'0).mpr hord0
  refine ⟨Units.mk0 (reduceAtP hM P z') hred0, ?_⟩
  rw [← zero_add (Divisor.principal _ (Units.mk0 z hz0)),
    ← principal_algebraMap_eq_zero (isFunctionField_doubleField (K := M) hF)
      (zpow_ne_zero (-m) ht0),
    ← Divisor.principal_mul,
    show Units.mk0 c hc0 * Units.mk0 z hz0 = Units.mk0 z' hz'0 from Units.ext rfl]
  exact specDiv_principal hM hF P z' hz'0 hz' hred0

/-- Bilinear divisor action sending `D` and `ofPoint P` to `specDiv hM hF P D`. -/
@[expose] noncomputable def divAction (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] :
    Divisor M (DoubleField Ω M F) →+ (Divisor Ω M →+ Divisor Ω F) where
  toFun D := Finsupp.liftAddHom fun P : Place Ω M ↦
    { toFun := fun n ↦ n • specDiv hM hF P D, map_zero' := zero_zsmul _,
      map_add' := fun _ _ ↦ add_zsmul _ _ _ }
  map_zero' := AddMonoidHom.ext fun A ↦ by
    induction A using Finsupp.induction_linear with
    | zero | add _ _ _ _ | single _ _ => simp
  map_add' D₁ D₂ := AddMonoidHom.ext fun A ↦ by
    induction A using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, AddMonoidHom.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
    | single P n =>
      simp only [AddMonoidHom.add_apply, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, smul_add]

@[simp]
theorem divAction_ofPoint (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) (P : Place Ω M) :
    divAction hM hF D (WeilDivisor.ofPoint P) = specDiv hM hF P D := by
  rw [← one_zsmul (WeilDivisor.ofPoint P), ← WeilDivisor.single_eq_zsmul_ofPoint, divAction]; simp

@[simp]
theorem divAction_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (C : Divisor Ω F) (A : Divisor Ω M) :
    divAction hM hF (constConorm M hF C) A = Divisor.degree A • C := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, add_zsmul]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, divAction_ofPoint, specDiv_constConorm,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, place_degree_eq_one hM P, Nat.cast_one, mul_one]

@[simp]
theorem divAction_ofPoint_nonConst (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (v : NonConstPlace Ω M F) (A : Divisor Ω M) :
    divAction hM hF (WeilDivisor.ofPoint v.1) A = specDivPrime hM hF v A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, divAction_ofPoint,
      specDiv_ofPoint_nonConst]

theorem degree_divAction (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) (A : Divisor Ω M) :
    Divisor.degree (divAction hM hF D A) = Divisor.degree D * Divisor.degree A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, Divisor.degree_zsmul, Divisor.degree_zsmul,
      divAction_ofPoint, degree_specDiv, Divisor.degree_ofPoint, place_degree_eq_one hM P,
      Nat.cast_one, mul_one, mul_comm]

theorem divAction_principal_left (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) (f : Mˣ) :
    ∃ u : Fˣ, Divisor.principal hF u = divAction hM hF D (Divisor.principal hM f) := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
    exact ⟨u₁ * u₂, by rw [map_add, AddMonoidHom.add_apply, ← hu₁, ← hu₂, Divisor.principal_mul]⟩
  | single v n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, AddMonoidHom.zsmul_apply]
    by_cases hv : v ∈ Set.range (constPlace M hF)
    · rcases hv with ⟨Q, rfl⟩
      rw [← constConorm_ofPoint, divAction_constConorm, Divisor.degree_principal, zero_zsmul,
        zsmul_zero]; exact ⟨1, Divisor.principal_one hF⟩
    · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      change ∃ u : Fˣ, Divisor.principal hF u =
        n • divAction hM hF (WeilDivisor.ofPoint vnc.1) (Divisor.principal hM f)
      rw [divAction_ofPoint_nonConst]
      obtain ⟨u, hu⟩ := spanDivisorHom_principal hM hF (PrimeCorrField.isFunctionField vnc hM hF)
        (PrimeCorrField.leftHom vnc) (PrimeCorrField.rightHom vnc) f
      exact ⟨u ^ n, by rw [specDivPrime_def, hu, Divisor.principal_zpow]⟩

theorem divAction_principal_right (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (z : (DoubleField Ω M F)ˣ) (A : Divisor Ω M) :
    ∃ u : Fˣ, Divisor.principal hF u =
      divAction hM hF (Divisor.principal (isFunctionField_doubleField (K := M) hF) z) A := by
  induction A using Finsupp.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
    exact ⟨u₁ * u₂, by rw [map_add, ← hu₁, ← hu₂, Divisor.principal_mul]⟩
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, divAction_ofPoint]
    obtain ⟨u, hu⟩ := specDiv_principal_exists hM hF P (z : DoubleField Ω M F) z.ne_zero
    rw [show Units.mk0 (z : DoubleField Ω M F) z.ne_zero = z from Units.ext rfl] at hu
    exact ⟨u ^ n, by rw [hu, Divisor.principal_zpow]⟩

end DeuringReduction

/-! ### 4. Right-Factor Conorm Commutation with Specialization -/

section SpecDivConorm

variable {Ω M F₁ F₂ : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F₁] [Field F₂]
  [Algebra Ω M] [Algebra Ω F₁] [Algebra Ω F₂]

omit [IsAlgClosed Ω] in
theorem isPurelyInseparable_doubleMapRight [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    (φ : F₁ →ₐ[Ω] F₂) (hpi : @IsPurelyInseparable F₁ F₂ _ _ φ.toRingHom.toAlgebra) :
    @IsPurelyInseparable (DoubleField Ω M F₁) (DoubleField Ω M F₂) _ _
      (doubleMapRight (M := M) φ).toRingHom.toAlgebra := by
  let _ := φ.toRingHom.toAlgebra
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  let q := ringExpChar F₁
  have _ : ExpChar F₁ q := ringExpChar.expChar F₁
  have _ : ExpChar F₂ q := expChar_of_injective_ringHom φ.injective q
  have _ : ExpChar (DoubleField Ω M F₁) q :=
    expChar_of_injective_ringHom (includeRightDF Ω M F₁).injective q
  have _ : ExpChar (DoubleField Ω M F₂) q :=
    expChar_of_injective_ringHom (includeRightDF Ω M F₂).injective q
  rw [isPurelyInseparable_iff_pow_mem _ q]
  have hten : ∀ u : M ⊗[Ω] F₂, ∃ n : ℕ,
      (algebraMap (M ⊗[Ω] F₂) (DoubleField Ω M F₂) u) ^ q ^ n ∈
        Set.range (doubleMapRight (M := M) φ) := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul m f =>
      obtain ⟨n, x, hx⟩ := (isPurelyInseparable_iff_pow_mem F₁ q).mp hpi f
      refine ⟨n, algebraMap (M ⊗[Ω] F₁) (DoubleField Ω M F₁) ((m ^ (q ^ n)) ⊗ₜ[Ω] x), ?_⟩
      rw [doubleMapRight_algebraMap_tmul, algebraMap_tmul_eq, algebraMap_tmul_eq, mul_pow,
        ← map_pow, ← map_pow]; exact congrArg (_ * includeRightDF Ω M F₂ ·) hx
    | add u₁ u₂ h₁ h₂ =>
      obtain ⟨n₁, z₁, hz₁⟩ := h₁; obtain ⟨n₂, z₂, hz₂⟩ := h₂
      refine ⟨max n₁ n₂, z₁ ^ q ^ (max n₁ n₂ - n₁) + z₂ ^ q ^ (max n₁ n₂ - n₂), ?_⟩
      rw [map_add, map_pow, map_pow, map_add, add_pow_expChar_pow, hz₁, hz₂, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add, Nat.add_sub_of_le (le_max_left _ _),
        Nat.add_sub_of_le (le_max_right _ _)]
  intro z
  induction z using Localization.induction_on with
  | H pair =>
    rcases pair with ⟨a, b⟩
    obtain ⟨n₁, z₁, hz₁⟩ := hten a; obtain ⟨n₂, z₂, hz₂⟩ := hten b
    refine ⟨max n₁ n₂, z₁ ^ q ^ (max n₁ n₂ - n₁) / z₂ ^ q ^ (max n₁ n₂ - n₂), ?_⟩
    change doubleMapRight φ _ = (Localization.mk a b) ^ q ^ max n₁ n₂
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, div_pow, map_div₀, map_pow, map_pow,
      hz₁, hz₂, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le (le_max_left _ _),
      Nat.add_sub_of_le (le_max_right _ _)]

private theorem conorm_norm_of_isPurelyInseparable_aux {K E E' : Type*} [Field K] [Field E]
    [Field E'] [Algebra K E] [Algebra K E'] [Algebra E E'] [IsScalarTower K E E']
    [FiniteDimensional E E'] [IsPurelyInseparable E E'] (hE : IsFunctionField K E)
    (D' : Divisor K E') :
    Divisor.conorm K E' (Divisor.norm E D') = Module.finrank E E' • D' := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_conorm, WeilDivisor.coeff_nsmul, Divisor.coeff_norm]
  by_cases hQ : Q ∈ D'.support
  · have hflt : {P' ∈ D'.support | P'.restrict K E = Q.restrict K E} = {Q} := by
      ext P'; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hr⟩ ↦ Place.restrict_injective_of_isPurelyInseparable K E hr,
        by rintro rfl; exact ⟨hQ, rfl⟩⟩
    rw [hflt, Finset.sum_singleton, ← mul_assoc, ← Nat.cast_mul,
      Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable K E hE Q]
  · have hflt : {P' ∈ D'.support | P'.restrict K E = Q.restrict K E} = ∅ := by
      ext P'; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hm hr ↦ hQ (Place.restrict_injective_of_isPurelyInseparable K E hr ▸ hm)
    rw [hflt, Finset.sum_empty, mul_zero, WeilDivisor.mem_support_iff.not_left.mp hQ, mul_zero]

private theorem algNormDiv_algEquiv_eq_smul {K E : Type u} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) (σ : E ≃ₐ[K] E) (D : Divisor K E) :
    algNormDiv hE hE σ.toAlgHom D = σ⁻¹ • D := by
  let _ := σ.toAlgHom.toRingHom.toAlgebra
  have _ : @IsScalarTower K E E _ (σ.toAlgHom.toRingHom.toAlgebra.toSMul) _ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (σ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hE hE σ.toAlgHom
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, smul_comm]; congr 1
    change Divisor.norm E (WeilDivisor.ofPoint Q) = σ⁻¹ • WeilDivisor.ofPoint Q
    rw [Divisor.norm_ofPoint]
    have hres : Q.restrict K E = σ⁻¹ • Q := Place.eq_of_integers_le fun x hx ↦ by
      rw [Place.mem_integers_restrict_iff] at hx
      rw [Place.mem_integers_iff, Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
      exact Q.mem_integers_iff.mp hx
    have hrel : Place.relativeDegree K E Q = 1 := by
      have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree K E Q
      rw [hres, Place.degree_smul] at hdeg
      have _ := Q.finiteDimensional_residueField hE
      have hpos : 0 < Q.degree := by rw [Place.degree_eq_finrank]; exact Module.finrank_pos
      exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hdeg.symm)
    rw [hres, hrel, Nat.cast_one, one_zsmul, WeilDivisor.smul_ofPoint]

private theorem specDiv_smul_doubleMapRightEquiv (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) [IsDomain (M ⊗[Ω] F₁)] (P : Place Ω M)
    (σ : F₁ ≃ₐ[Ω] F₁) (D : Divisor M (DoubleField Ω M F₁)) :
    specDiv hM hF₁ P (doubleMapRightEquiv (M := M) σ • D) = σ • specDiv hM hF₁ P D := by
  have h1 := specDiv_norm_doubleMapRight hM hF₁ hF₁ P σ.symm.toAlgHom D
  have hdm : doubleMapRight (M := M) σ.symm.toAlgHom =
      (doubleMapRightEquiv (M := M) σ).symm.toAlgHom := rfl
  rw [algNormDiv_algEquiv_eq_smul hF₁ σ.symm, hdm,
    algNormDiv_algEquiv_eq_smul (isFunctionField_doubleField hF₁)
      (doubleMapRightEquiv (M := M) σ).symm] at h1
  exact h1.symm

private theorem specDiv_conorm_doubleMapRight_of_isPurelyInseparable (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] M)] (P : Place Ω M)
    (φ : F₁ →ₐ[Ω] F₂) (hpi : @IsPurelyInseparable F₁ F₂ _ _ φ.toRingHom.toAlgebra)
    (D : Divisor M (DoubleField Ω M F₁)) :
    algConormDiv hF₁ hF₂ φ (specDiv hM hF₁ P D) =
      specDiv hM hF₂ P (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  have _ : IsPurelyInseparable F₁ F₂ := hpi
  let hE₁ := isFunctionField_doubleField (K := M) hF₁
  let hE₂ := isFunctionField_doubleField (K := M) hF₂
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hE₁ hE₂ (doubleMapRight (M := M) φ)
  have _ : IsPurelyInseparable (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
    isPurelyInseparable_doubleMapRight φ hpi
  have h1 := congrArg (algConormDiv hF₁ hF₂ φ)
    (specDiv_norm_doubleMapRight hM hF₁ hF₂ P φ (algConormDiv hE₁ hE₂ (doubleMapRight φ) D))
  rw [algNormDiv_algConormDiv, finrank_doubleMapRight hM hF₁ hF₂ φ, map_zsmul, map_zsmul] at h1
  have hL : algConormDiv hF₁ hF₂ φ (algNormDiv hF₁ hF₂ φ
      (specDiv hM hF₂ P (algConormDiv hE₁ hE₂ (doubleMapRight φ) D))) =
      (algFinrank φ : ℤ) • specDiv hM hF₂ P (algConormDiv hE₁ hE₂ (doubleMapRight φ) D) := by
    change Divisor.conorm Ω F₂ (Divisor.norm F₁ _) = (Module.finrank F₁ F₂ : ℤ) • _
    rw [conorm_norm_of_isPurelyInseparable_aux hF₁, natCast_zsmul]
  rw [hL] at h1
  have hd : (algFinrank φ : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F₁) (M := F₂)).ne'
  exact (smul_right_injective (Divisor Ω F₂) hd h1).symm

private theorem specDiv_conorm_doubleMapRight_of_isGalois (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] M)] (P : Place Ω M)
    (φ : F₁ →ₐ[Ω] F₂) (hgal : @IsGalois F₁ _ F₂ _ φ.toRingHom.toAlgebra)
    (D : Divisor M (DoubleField Ω M F₁)) :
    algConormDiv hF₁ hF₂ φ (specDiv hM hF₁ P D) =
      specDiv hM hF₂ P (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
  classical
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  have _ : IsGalois F₁ F₂ := hgal
  let hE₁ := isFunctionField_doubleField (K := M) hF₁
  let hE₂ := isFunctionField_doubleField (K := M) hF₂
  let _ := (doubleMapRight (M := M) φ).toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M F₁) (DoubleField Ω M F₂) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((doubleMapRight (M := M) φ).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hE₁ hE₂ (doubleMapRight (M := M) φ)
  let X : Divisor Ω F₂ := specDiv hM hF₂ P (algConormDiv hE₁ hE₂ (doubleMapRight φ) D)
  have hinv : ∀ σ : F₂ ≃ₐ[F₁] F₂, σ • X = X := fun σ ↦ by
    let σΩ : F₂ ≃ₐ[Ω] F₂ := σ.restrictScalars Ω
    have hσ_eq : σ • X = σΩ • X := rfl
    rw [hσ_eq, ← specDiv_smul_doubleMapRightEquiv hM hF₂ P σΩ]; congr 1
    refine WeilDivisor.ext fun v ↦ ?_
    rw [WeilDivisor.coeff_smul]
    change (Divisor.conorm M (DoubleField Ω M F₂) D).coeff _ =
      (Divisor.conorm M (DoubleField Ω M F₂) D).coeff v
    rw [Divisor.coeff_conorm, Divisor.coeff_conorm]
    let τ : DoubleField Ω M F₂ ≃ₐ[DoubleField Ω M F₁] DoubleField Ω M F₂ :=
      { doubleMapRightEquiv (M := M) σΩ with
        commutes' := fun z ↦ by
          change doubleMapRight (M := M) σΩ.toAlgHom (doubleMapRight (M := M) φ z) =
            doubleMapRight (M := M) φ z
          rw [← AlgHom.comp_apply, ← doubleMapRight_comp]
          have hσφ : σΩ.toAlgHom.comp φ = φ := AlgHom.ext fun x ↦ σ.commutes x
          rw [hσφ] }
    have hv_eq : (doubleMapRightEquiv (M := M) σΩ)⁻¹ • v = τ⁻¹ • v := rfl
    rw [hv_eq, Place.restrict_smul, Place.ramificationIdx_smul]
  have hcon_norm : algConormDiv hF₁ hF₂ φ (algNormDiv hF₁ hF₂ φ X) = (algFinrank φ : ℤ) • X := by
    refine WeilDivisor.ext fun Q ↦ ?_
    change (Divisor.conorm Ω F₂ (Divisor.norm F₁ X)).coeff Q =
      (Module.finrank F₁ F₂ : ℤ) * X.coeff Q
    rw [Divisor.coeff_conorm, Divisor.coeff_norm_eq_sum_fibre]
    let s := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := F₂) Ω F₁ (Q.restrict Ω F₁)).toFinset
    have hterm : ∀ Q' ∈ s, (Place.relativeDegree Ω F₁ Q' : ℤ) * X.coeff Q' = X.coeff Q := by
      intro Q' hQ'
      rw [relativeDegree_eq_one_of_isAlgClosed hF₁ hF₂ Q', Nat.cast_one, one_mul]
      obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq ((Set.Finite.mem_toFinset _).mp hQ')
      have hc := congrArg (fun E ↦ E.coeff Q) (hinv σ)
      rw [WeilDivisor.coeff_smul] at hc
      have hQ'eq : σ⁻¹ • Q = Q' := by rw [← hσ, inv_smul_smul]
      rwa [hQ'eq] at hc
    change (Place.ramificationIdx F₁ Q : ℤ) * ∑ Q' ∈ s,
        (Place.relativeDegree Ω F₁ Q' : ℤ) * X.coeff Q' = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Ω) (F := F₁) Q
    rw [relativeDegree_eq_one_of_isAlgClosed hF₁ hF₂ Q, mul_one,
      Set.ncard_eq_toFinset_card _ (Place.finite_setOf_restrict_eq Ω F₁ (Q.restrict Ω F₁))] at hfund
    exact_mod_cast (mul_comm _ _).trans hfund
  have h1 := congrArg (algConormDiv hF₁ hF₂ φ)
    (specDiv_norm_doubleMapRight hM hF₁ hF₂ P φ (algConormDiv hE₁ hE₂ (doubleMapRight φ) D))
  rw [algNormDiv_algConormDiv, finrank_doubleMapRight hM hF₁ hF₂ φ, map_zsmul, map_zsmul] at h1
  change algConormDiv hF₁ hF₂ φ (algNormDiv hF₁ hF₂ φ X) = _ at h1
  rw [hcon_norm] at h1
  have hd : (algFinrank φ : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F₁) (M := F₂)).ne'
  exact (smul_right_injective (Divisor Ω F₂) hd h1).symm

/-- **Specialization commutes with right-factor conorm** along any finite `φ : F₁ → F₂`. -/
theorem specDiv_conorm_doubleMapRight (hM : IsFunctionField Ω M)
    (hF₁ : IsFunctionField Ω F₁) (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)]
    [IsDomain (M ⊗[Ω] F₂)] [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] M)] (P : Place Ω M)
    (φ : F₁ →ₐ[Ω] F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    algConormDiv hF₁ hF₂ φ (specDiv hM hF₁ P D) =
      specDiv hM hF₂ P (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hF₂) (doubleMapRight (M := M) φ) D) := by
  let _ := φ.toRingHom.toAlgebra
  have _ : IsScalarTower Ω F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF₁ hF₂ φ
  let S : Type u := separableClosure F₁ F₂
  have _ : IsScalarTower Ω S F₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hS : IsFunctionField Ω S := hF₁.finite_extension
  have _ : IsDomain (M ⊗[Ω] S) := isDomain_tensorProduct_of_isAlgClosed (K := M) hS
  have _ : IsDomain (S ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := S) hM
  let φ_sep : F₁ →ₐ[Ω] S := IsScalarTower.toAlgHom Ω F₁ S
  let φ_pi : S →ₐ[Ω] F₂ := IsScalarTower.toAlgHom Ω S F₂
  have hcomp : φ_pi.comp φ_sep = φ := AlgHom.ext fun _ ↦ rfl
  have hsep_case : algConormDiv hF₁ hS φ_sep (specDiv hM hF₁ P D) =
      specDiv hM hS P (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
        (isFunctionField_doubleField (K := M) hS) (doubleMapRight (M := M) φ_sep) D) := by
    let A : Type u := AlgebraicClosure S
    let Nsub : IntermediateField F₁ A := IntermediateField.normalClosure F₁ S A
    let N : Type u := Nsub
    have _ : IsScalarTower Ω S N := IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (by
        change algebraMap Ω A c = algebraMap S A (algebraMap Ω S c)
        rw [IsScalarTower.algebraMap_apply Ω F₁ A, IsScalarTower.algebraMap_apply Ω F₁ S,
          IsScalarTower.algebraMap_apply F₁ S A])
    have _ : Normal F₁ N := normalClosure.normal F₁ S A
    have hle_sep : Nsub ≤ separableClosure F₁ A :=
      normalClosure_le_iff.mpr fun f ↦ by
        rintro _ ⟨s, rfl⟩
        rw [mem_separableClosure_iff]
        change (minpoly F₁ (f s)).Separable
        rw [minpoly.algHom_eq f f.injective]
        exact Algebra.IsSeparable.isSeparable F₁ s
    have _ : Algebra.IsSeparable F₁ N := ⟨fun x ↦ by
      have hx : (minpoly F₁ (x : A)).Separable := mem_separableClosure_iff.mp (hle_sep x.2)
      change (minpoly F₁ x).Separable
      rwa [← minpoly.algHom_eq (IsScalarTower.toAlgHom F₁ N A) (algebraMap N A).injective]⟩
    have _ : IsGalois F₁ N := ⟨⟩
    have _ : Normal S N := Normal.tower_top_of_normal F₁ S N
    have _ : Algebra.IsSeparable S N := Algebra.isSeparable_tower_top_of_isSeparable F₁ S N
    have _ : IsGalois S N := ⟨⟩
    have hN : IsFunctionField Ω N := hF₁.finite_extension
    have _ : IsDomain (M ⊗[Ω] N) := isDomain_tensorProduct_of_isAlgClosed (K := M) hN
    have _ : IsDomain (N ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := N) hM
    let ψ₁ : F₁ →ₐ[Ω] N := IsScalarTower.toAlgHom Ω F₁ N
    let ψ₂ : S →ₐ[Ω] N := IsScalarTower.toAlgHom Ω S N
    have hψ : ψ₂.comp φ_sep = ψ₁ := AlgHom.ext fun _ ↦ Subtype.ext rfl
    have hgal1 : @IsGalois F₁ _ N _ ψ₁.toRingHom.toAlgebra := by
      have ha : ψ₁.toRingHom.toAlgebra = (inferInstance : Algebra F₁ N) :=
        Algebra.algebra_ext _ _ fun _ ↦ rfl
      rw [ha]; infer_instance
    have hgal2 : @IsGalois S _ N _ ψ₂.toRingHom.toAlgebra := by
      have ha : ψ₂.toRingHom.toAlgebra = (inferInstance : Algebra S N) :=
        Algebra.algebra_ext _ _ fun _ ↦ rfl
      rw [ha]; infer_instance
    have hinj : Function.Injective (algConormDiv hS hN ψ₂) := by
      let _ := ψ₂.toRingHom.toAlgebra
      have _ : IsScalarTower Ω S N := IsScalarTower.of_algebraMap_eq fun c ↦ (ψ₂.commutes c).symm
      have _ := finiteDimensional_of_isFunctionField hS hN ψ₂
      exact Divisor.conorm_injective Ω N hN
    apply hinj
    rw [← algConormDiv_comp hF₁ hS hN φ_sep ψ₂, hψ,
      specDiv_conorm_doubleMapRight_of_isGalois hM hF₁ hN P ψ₁ hgal1 D,
      specDiv_conorm_doubleMapRight_of_isGalois hM hS hN P ψ₂ hgal2 _,
      ← algConormDiv_comp (isFunctionField_doubleField hF₁) (isFunctionField_doubleField hS)
        (isFunctionField_doubleField hN), ← doubleMapRight_comp, hψ]
  have hpi_inst : @IsPurelyInseparable S F₂ _ _ φ_pi.toRingHom.toAlgebra := by
    have ha : φ_pi.toRingHom.toAlgebra = (inferInstance : Algebra S F₂) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    rw [ha]; infer_instance
  rw [← hcomp, algConormDiv_comp hF₁ hS hF₂ φ_sep φ_pi, hsep_case,
    specDiv_conorm_doubleMapRight_of_isPurelyInseparable hM hS hF₂ P φ_pi hpi_inst _,
    ← algConormDiv_comp (isFunctionField_doubleField hF₁) (isFunctionField_doubleField hS)
      (isFunctionField_doubleField hF₂), ← doubleMapRight_comp]

end SpecDivConorm

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
