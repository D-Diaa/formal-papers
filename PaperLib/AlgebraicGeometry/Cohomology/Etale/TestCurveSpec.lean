/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteBaseChange

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DeuringReduction
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGraphInter
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteLeftPullback
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Constant-Field Specialization for Double Function Fields

Over algebraically closed fields `k → K'` and a one-variable algebraic function field `M / k`,
this module develops the local uniformizer and finite-subfield descent tools needed to specialize
divisor linear equivalences from `DoubleField k K' M` back to `M / k` via Deuring's reduction
theorem and Roquette's graph-correspondence calculus:

1. **Separating uniformizers at point places** (`pointPlace_ord_sub_eq_one`): for any
   `f : M →ₐ[k] K'` and separating element `t ∈ M`, `1 ⊗ t - f t ⊗ 1` has order `1` at
   `pointPlace hM f`.
2. **Algebraic specialization of divisor relations** (`exists_specDiv_of_doubleField_eq`): given
   `constConorm K' hM D_k + [pointPlace hM ψ] = ℓ • B' + div z'` in `DoubleField k K' M` with
   `K'` algebraic over `ψ(M)`, descends to a finite extension `N / M` inside `K'` via local order
   conservation and applies `DeuringReduction.specDiv` at a place of `N` over any prescribed place
   `R₀` of `M` to obtain `D_k + [R₀] = ℓ • B_k + div u` in `Divisor k M`.

## References

* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer, 2009.
-/

public section

noncomputable section

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
open scoped BigOperators IntermediateField Polynomial TensorProduct WithZero

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

section PointPlaceUniformizer

variable {k K' M : Type u} [Field k] [IsAlgClosed k] [Field K'] [IsAlgClosed K'] [Algebra k K']
  [Field M] [Algebra k M]

private theorem pointPlace_ratFunc_eq [IsDomain (K' ⊗[k] RatFunc k)] (f : RatFunc k →ₐ[k] K') :
    pointPlace (IsFunctionField.ratFunc k) f =
      Place.mapEquiv (doubleFieldRatFuncEquiv (Ω := k) (M := K')).symm
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (f RatFunc.X))) := by
  let hRF := IsFunctionField.ratFunc k
  let e := doubleFieldRatFuncEquiv (Ω := k) (M := K')
  let p : K'[X] := Polynomial.X - Polynomial.C (f RatFunc.X)
  have hp : Irreducible p := Polynomial.irreducible_X_sub_C (f RatFunc.X)
  let w : Place K' (DoubleField k K' (RatFunc k)) :=
    Place.mapEquiv e.symm (Place.adicOfIrreducible hp)
  have hw_ord : w.ord (includeRightDF k K' (RatFunc k) RatFunc.X -
      includeLeftDF k K' (RatFunc k) (f RatFunc.X)) = 1 := by
    rw [show w = (Place.adicOfIrreducible hp).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, map_sub, doubleFieldRatFuncEquiv_includeRight_X,
      show e (includeLeftDF k K' (RatFunc k) (f RatFunc.X)) = RatFunc.C (f RatFunc.X) from
        e.commutes (f RatFunc.X),
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hp hp, ite_eq_left Associated.rfl]
  have hw_lt : w.valuation (includeRightDF k K' (RatFunc k) RatFunc.X -
      includeLeftDF k K' (RatFunc k) (f RatFunc.X)) < 1 :=
    (w.valuation_lt_one_iff_ord_pos (fun h0 ↦ by rw [h0, w.ord_zero] at hw_ord; omega)).mpr
      (by omega)
  have hw_nc : w ∉ Set.range (constPlace K' hRF) := by
    rintro ⟨Q, hQ⟩
    have hX : w.valuation (includeRightDF k K' (RatFunc k) RatFunc.X) ≤ 1 := by
      have hL : w.valuation (includeLeftDF k K' (RatFunc k) (f RatFunc.X)) ≤ 1 :=
        w.mem_integers_iff.mp (w.algebraMap_mem_integers _)
      have htri := w.valuation.map_add_le_max'
        (includeRightDF k K' (RatFunc k) RatFunc.X - includeLeftDF k K' (RatFunc k) (f RatFunc.X))
        (includeLeftDF k K' (RatFunc k) (f RatFunc.X))
      rw [sub_add_cancel] at htri; exact htri.trans (max_le hw_lt.le hL)
    have hQX : (RatFunc.X : RatFunc k) ∈ Q.integers := by
      rw [Q.mem_integers_iff, ← constPlace_valuation_includeRight (K := K') hRF Q, hQ]; exact hX
    let c : k := evalAtPlace hRF Q ⟨RatFunc.X, hQX⟩
    have hXc : w.valuation (includeRightDF k K' (RatFunc k) (RatFunc.X - RatFunc.C c)) < 1 := by
      rw [← hQ, constPlace_valuation_includeRight]
      exact (evalAtPlace_eq_zero_iff hRF Q ⟨RatFunc.X - RatFunc.C c,
        sub_mem hQX (Q.algebraMap_mem_integers c)⟩).mp (by
        rw [show (⟨RatFunc.X - RatFunc.C c, _⟩ : Q.integers) =
          ⟨RatFunc.X, hQX⟩ - algebraMap k Q.integers c from Subtype.ext rfl, map_sub,
          evalAtPlace_algebraMap, sub_self])
    have hdiff : includeLeftDF k K' (RatFunc k) (f RatFunc.X - algebraMap k K' c) =
        includeRightDF k K' (RatFunc k) (RatFunc.X - RatFunc.C c) -
          (includeRightDF k K' (RatFunc k) RatFunc.X -
            includeLeftDF k K' (RatFunc k) (f RatFunc.X)) := by
      rw [map_sub, map_sub, show includeRightDF k K' (RatFunc k) (RatFunc.C c) =
        includeLeftDF k K' (RatFunc k) (algebraMap k K' c) from
        ((includeRightDF k K' (RatFunc k)).commutes c).trans
          ((includeLeftDF k K' (RatFunc k)).commutes c).symm]; ring
    have hlt : w.valuation
        (includeLeftDF k K' (RatFunc k) (f RatFunc.X - algebraMap k K' c)) < 1 := by
      rw [hdiff]; exact w.valuation.map_sub_lt hXc hw_lt
    have hzero : f RatFunc.X - algebraMap k K' c = 0 := by
      by_contra hne; exact hlt.ne (w.isTrivialOn.1 _ hne)
    have htr : Transcendental k (f RatFunc.X) := by
      let _ := f.toRingHom.toAlgebra
      have _ : IsScalarTower k (RatFunc k) K' :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
      exact (transcendental_algebraMap_iff f.injective).mpr (RatFunc.transcendental_X (K := k))
    exact htr (by rw [sub_eq_zero.mp hzero]; exact isAlgebraic_algebraMap c)
  symm
  refine eq_pointPlace_of_evalAtPlace_eq hRF f w hw_nc fun x ↦ ?_
  have hmem_all : ∀ q : RatFunc k, includeRightDF k K' (RatFunc k) q ∈ w.integers := fun q ↦ by
    have h := (mem_nonConstPlace_iff hRF w).mpr hw_nc ((1 : K') ⊗ₜ[k] q)
    rwa [algebraMap_tmul_eq, map_one, one_mul] at h
  have hXeq : evalAtPlace (isFunctionField_doubleField (K := K') hRF) w
      ⟨includeRightDF k K' (RatFunc k) RatFunc.X, hmem_all RatFunc.X⟩ = f RatFunc.X := by
    have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K') hRF) w
      (⟨includeRightDF k K' (RatFunc k) RatFunc.X, hmem_all RatFunc.X⟩ -
        ⟨includeLeftDF k K' (RatFunc k) (f RatFunc.X), w.algebraMap_mem_integers _⟩)).mpr hw_lt
    rw [map_sub, show (⟨includeLeftDF k K' (RatFunc k) (f RatFunc.X), _⟩ : w.integers) =
      algebraMap K' _ (f RatFunc.X) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
    exact h0
  let evR : RatFunc k →ₐ[k] K' :=
    { toRingHom := (evalAtPlace (isFunctionField_doubleField (K := K') hRF) w).toRingHom.comp
        ((includeRightDF k K' (RatFunc k)).toRingHom.codRestrict w.integers hmem_all)
      commutes' := fun c ↦ by
        change evalAtPlace (isFunctionField_doubleField (K := K') hRF) w
          ⟨includeRightDF k K' (RatFunc k) (algebraMap k (RatFunc k) c), hmem_all _⟩ =
            algebraMap k K' c
        have hsub : (⟨includeRightDF k K' (RatFunc k) (algebraMap k (RatFunc k) c),
            hmem_all _⟩ : w.integers) = algebraMap K' w.integers (algebraMap k K' c) :=
          Subtype.ext (((includeRightDF k K' (RatFunc k)).commutes c).trans
            (IsScalarTower.algebraMap_apply k K' (DoubleField k K' (RatFunc k)) c))
        rw [hsub, evalAtPlace_algebraMap] }
  change evR x = f x
  have hpoly : ∀ q : k[X], evR (algebraMap k[X] (RatFunc k) q) =
      f (algebraMap k[X] (RatFunc k) q) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        show evR RatFunc.X = f RatFunc.X from hXeq,
        show evR (RatFunc.C r) = algebraMap k K' r from evR.commutes r,
        show f (RatFunc.C r) = algebraMap k K' r from f.commutes r]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) x
  rw [map_div₀, map_div₀, hpoly a, hpoly b]

/-- For any algebraically closed extension `K' / k`, any `f : M →ₐ[k] K'`, and any separating
element `t ∈ M`, `1 ⊗ t - f t ⊗ 1` has order `1` at `pointPlace hM f`. -/
theorem pointPlace_ord_sub_eq_one (hM : IsFunctionField k M) [IsDomain (K' ⊗[k] M)]
    (f : M →ₐ[k] K') {t : M} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ M] :
    (pointPlace hM f).ord
      (includeRightDF k K' M t - includeLeftDF k K' M (f t)) = 1 := by
  have _ : IsDomain (K' ⊗[k] RatFunc k) :=
    isDomain_tensorProduct_of_isAlgClosed (K := K') (IsFunctionField.ratFunc k)
  let hRF := IsFunctionField.ratFunc k
  let ι : RatFunc k →ₐ[k] M := IsFractionRing.liftAlgHom (g := Polynomial.aeval t)
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp ht))
  have hιX : ι RatFunc.X = t := by
    change IsFractionRing.liftAlgHom _ (algebraMap k[X] (RatFunc k) Polynomial.X) = t
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let f₀ : RatFunc k →ₐ[k] K' := f.comp ι
  let α : DoubleField k K' (RatFunc k) →ₐ[K'] DoubleField k K' M := doubleMapRight (M := K') ι
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower K' (DoubleField k K' (RatFunc k)) (DoubleField k K' M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (α.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField (K := K') hRF)
    (isFunctionField_doubleField (K := K') hM) α
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower k (RatFunc k) M :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hRF hM ι
  have hsep_ι : Algebra.IsSeparable (RatFunc k) M := by
    have hfr : ι.fieldRange = k⟮t⟯ := by
      apply le_antisymm
      · rintro _ ⟨q, rfl⟩
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) q
        rw [map_div₀]
        have hp : ∀ r : k[X], ι (algebraMap k[X] (RatFunc k) r) ∈ k⟮t⟯ := fun r ↦ by
          change IsFractionRing.liftAlgHom _ _ ∈ _
          rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
          induction r using Polynomial.induction_on' with
          | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
              Polynomial.aeval_X]
            exact mul_mem (IntermediateField.algebraMap_mem _ c)
              (pow_mem (IntermediateField.mem_adjoin_simple_self _ t) n)
        exact div_mem (hp a) (hp b)
      · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨RatFunc.X, hιX⟩
    let eRF : RatFunc k ≃ₐ[k] k⟮t⟯ :=
      (AlgEquiv.ofInjectiveField ι).trans (IntermediateField.equivOfEq hfr)
    exact Algebra.IsSeparable.of_equiv_equiv eRF.symm.toRingEquiv (RingEquiv.refl M)
      (RingHom.ext fun z ↦ by
        obtain ⟨q, rfl⟩ := eRF.surjective z
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
          AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]; rfl)
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc k) M
  have hgen : (DoubleField k K' (RatFunc k))⟮includeRightDF k K' M y⟯ = ⊤ := by
    let Ky := (DoubleField k K' (RatFunc k))⟮includeRightDF k K' M y⟯
    have hright : ∀ x : M, includeRightDF k K' M x ∈ Ky := by
      let L : IntermediateField (RatFunc k) M :=
        { carrier := {x : M | includeRightDF k K' M x ∈ Ky}
          add_mem' := fun hx₁ hx₂ ↦ by simp only [Set.mem_ofPred_eq, map_add]; exact add_mem hx₁ hx₂
          zero_mem' := by simp
          mul_mem' := fun hx₁ hx₂ ↦ by simp only [Set.mem_ofPred_eq, map_mul]; exact mul_mem hx₁ hx₂
          one_mem' := by simp
          inv_mem' := fun _ hx ↦ by simp only [Set.mem_ofPred_eq, map_inv₀]; exact inv_mem hx
          algebraMap_mem' := fun q ↦ by
            change includeRightDF k K' M (ι q) ∈ Ky
            rw [← doubleMapRight_includeRight (M := K') ι q]
            exact IntermediateField.algebraMap_mem Ky (includeRightDF k K' (RatFunc k) q) }
      have hle : (RatFunc k)⟮y⟯ ≤ L := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl
        exact IntermediateField.mem_adjoin_simple_self _ _
      exact fun x ↦ hle (hy ▸ trivial)
    rw [eq_top_iff]; intro z _
    have hsub : ∀ r : K' ⊗[k] M, algebraMap (K' ⊗[k] M) (DoubleField k K' M) r ∈ Ky := fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul m x =>
        rw [algebraMap_tmul_eq]
        have hm : algebraMap K' (DoubleField k K' M) m ∈ Ky := by
          rw [← α.commutes m]
          exact IntermediateField.algebraMap_mem _ (algebraMap K' (DoubleField k K' (RatFunc k)) m)
        exact mul_mem hm (hright x)
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := K' ⊗[k] M) z
    exact div_mem (hsub a) (hsub b)
  let P := pointPlace hM f
  have hres : P.restrict K' (DoubleField k K' (RatFunc k)) = pointPlace hRF f₀ := by
    let v0 := P.restrict K' (DoubleField k K' (RatFunc k))
    have hv0_int : ∀ r : K' ⊗[k] RatFunc k, algebraMap (K' ⊗[k] RatFunc k) _ r ∈ v0.integers :=
      fun r ↦ by
        rw [Place.mem_integers_restrict_iff]
        change α (algebraMap (K' ⊗[k] RatFunc k) _ r) ∈ P.integers
        induction r using TensorProduct.inductionOn with
        | tmul m q => rw [doubleMapRight_algebraMap_tmul]; exact pointPlace_integers_tensor hM f _
        | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
    have hv0_nc : v0 ∉ Set.range (constPlace K' hRF) := (mem_nonConstPlace_iff hRF v0).mp hv0_int
    refine eq_pointPlace_of_evalAtPlace_eq hRF f₀ v0 hv0_nc fun q ↦ ?_
    have hlt_up : P.valuation (α (includeRightDF k K' (RatFunc k) q -
        includeLeftDF k K' (RatFunc k) (f₀ q))) < 1 := by
      rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
      exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K') hM) P
        (⟨includeRightDF k K' M (ι q), includeRightDF_mem_integers_pointPlace hM f (ι q)⟩ -
          ⟨includeLeftDF k K' M (f₀ q), P.algebraMap_mem_integers _⟩)).mp (by
        rw [map_sub, evalAtPlace_pointPlace_includeRight,
          show (⟨includeLeftDF k K' M (f₀ q), _⟩ : P.integers) = algebraMap K' _ (f₀ q) from rfl,
          evalAtPlace_algebraMap]; exact sub_self _)
    have h1 : v0.valuation (includeRightDF k K' (RatFunc k) q -
        includeLeftDF k K' (RatFunc k) (f₀ q)) < 1 := by
      have hval := Place.valuation_algebraMap_restrict (k := K')
        (F := DoubleField k K' (RatFunc k)) (P' := P)
        (includeRightDF k K' (RatFunc k) q - includeLeftDF k K' (RatFunc k) (f₀ q))
      change P.valuation (α _) = v0.valuation _ ^ _ at hval
      rw [hval] at hlt_up
      by_contra hge; push Not at hge; exact hlt_up.not_ge (one_le_pow₀ hge)
    have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K') hRF) v0
      (⟨includeRightDF k K' (RatFunc k) q, by
          have := hv0_int ((1 : K') ⊗ₜ[k] q); rwa [algebraMap_tmul_eq, map_one, one_mul] at this⟩ -
        ⟨includeLeftDF k K' (RatFunc k) (f₀ q), v0.algebraMap_mem_integers _⟩)).mpr h1
    rw [map_sub, show (⟨includeLeftDF k K' (RatFunc k) (f₀ q), _⟩ : v0.integers) =
      algebraMap K' _ (f₀ q) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
    exact h0
  have hram1 : Place.ramificationIdx (DoubleField k K' (RatFunc k)) P = 1 := by
    let p : (RatFunc k)[X] := minpoly (RatFunc k) y
    let pE : (DoubleField k K' (RatFunc k))[X] :=
      p.map (includeRightDF k K' (RatFunc k)).toRingHom
    have hcoeff : ∀ i, pE.coeff i ∈ (P.restrict K' (DoubleField k K' (RatFunc k))).integers :=
      fun i ↦ by
        rw [hres, Polynomial.coeff_map]
        exact includeRightDF_mem_integers_pointPlace hRF f₀ (p.coeff i)
    have hcomm : α.toRingHom.comp (includeRightDF k K' (RatFunc k)).toRingHom =
        (includeRightDF k K' M).toRingHom.comp (algebraMap (RatFunc k) M) :=
      RingHom.ext fun q ↦ doubleMapRight_includeRight (M := K') ι q
    have hpE_aeval : Polynomial.aeval (includeRightDF k K' M y) pE = 0 := by
      have h1 := congrArg (includeRightDF k K' M) (minpoly.aeval (RatFunc k) y)
      rw [map_zero] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h1]
      change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF k K' (RatFunc k)).toRingHom) _ _ = _
      rw [hcomm]
      exact (Polynomial.hom_eval₂ p (algebraMap (RatFunc k) M)
        (includeRightDF k K' M).toRingHom y).symm
    have hp'_ne : Polynomial.aeval y (Polynomial.derivative p) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable (RatFunc k) y).aeval_derivative_ne_zero (minpoly.aeval _ _)
    have hpE'_eq : Polynomial.aeval (includeRightDF k K' M y) (Polynomial.derivative pE) =
        includeRightDF k K' M (Polynomial.aeval y (Polynomial.derivative p)) := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF k K' (RatFunc k)).toRingHom) _ _ = _
      rw [hcomm]
      exact (Polynomial.hom_eval₂ (Polynomial.derivative p) (algebraMap (RatFunc k) M)
        (includeRightDF k K' M).toRingHom y).symm
    have hval1 : P.valuation
        (Polynomial.aeval (includeRightDF k K' M y) (Polynomial.derivative pE)) = 1 := by
      rw [hpE'_eq]
      exact valuation_eq_one_of_evalAtPlace_ne_zero (isFunctionField_doubleField (K := K') hM) P
        (x := ⟨includeRightDF k K' M (Polynomial.aeval y (Polynomial.derivative p)),
          includeRightDF_mem_integers_pointPlace hM f _⟩)
        (by rw [evalAtPlace_pointPlace_includeRight]; exact (map_ne_zero f).mpr hp'_ne)
    have _ : Algebra.IsSeparable (DoubleField k K' (RatFunc k)) (DoubleField k K' M) := by
      have hmin : Polynomial.Separable p := Algebra.IsSeparable.isSeparable (RatFunc k) y
      have hy_sep : IsSeparable (DoubleField k K' (RatFunc k)) (includeRightDF k K' M y) :=
        (hmin.map (f := (includeRightDF k K' (RatFunc k)).toRingHom)).of_dvd
          (minpoly.dvd _ _ hpE_aeval)
      rw [← separableClosure.eq_top_iff, eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro _ rfl; exact hy_sep
    have hdiff0 := Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one
      (k := K') (F := DoubleField k K' (RatFunc k)) (P' := P)
      hgen ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := RatFunc k) y)).map _)
      hcoeff hpE_aeval hval1
    have hle := Place.ramificationIdx_le_differentExponent_add_one
      K' (DoubleField k K' (RatFunc k)) P
    have hpos := Place.ramificationIdx_pos (DoubleField k K' (RatFunc k)) P
    omega
  have hord_base : (pointPlace hRF f₀).ord
      (includeRightDF k K' (RatFunc k) RatFunc.X -
        includeLeftDF k K' (RatFunc k) (f₀ RatFunc.X)) = 1 := by
    rw [pointPlace_ratFunc_eq f₀]
    let e := doubleFieldRatFuncEquiv (Ω := k) (M := K')
    let p : K'[X] := Polynomial.X - Polynomial.C (f₀ RatFunc.X)
    have hp : Irreducible p := Polynomial.irreducible_X_sub_C (f₀ RatFunc.X)
    rw [show Place.mapEquiv e.symm (Place.adicOfIrreducible hp) =
      (Place.adicOfIrreducible hp).map e.symm from Place.mapEquiv_apply e.symm _,
      Place.ord_map, AlgEquiv.symm_symm, map_sub, doubleFieldRatFuncEquiv_includeRight_X,
      show e (includeLeftDF k K' (RatFunc k) (f₀ RatFunc.X)) = RatFunc.C (f₀ RatFunc.X) from
        e.commutes (f₀ RatFunc.X),
      ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hp hp, ite_eq_left Associated.rfl]
  have hord_up := Place.ord_algebraMap_restrict (k := K') (F := DoubleField k K' (RatFunc k))
    (P' := P)
    (includeRightDF k K' (RatFunc k) RatFunc.X - includeLeftDF k K' (RatFunc k) (f₀ RatFunc.X))
  rw [hres, hram1, Nat.cast_one, one_mul, hord_base] at hord_up
  have hmap_eq : algebraMap (DoubleField k K' (RatFunc k)) (DoubleField k K' M)
      (includeRightDF k K' (RatFunc k) RatFunc.X -
        includeLeftDF k K' (RatFunc k) (f₀ RatFunc.X)) =
      includeRightDF k K' M t - includeLeftDF k K' M (f t) := by
    change α _ = _
    rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, includeLeftDF_apply,
      α.commutes, hιX]
    simp only [f₀, AlgHom.comp_apply, hιX]
  rwa [hmap_eq] at hord_up

end PointPlaceUniformizer

section LocalOrderConservation

variable {k N K' M : Type u} [Field k] [IsAlgClosed k] [Field N] [Algebra k N]
  [Field K'] [Algebra k K'] [Field M] [Algebra k M]

private theorem valuation_constBaseMap_constPlace (hM : IsFunctionField k M)
    [IsDomain (N ⊗[k] M)] [IsDomain (K' ⊗[k] M)] (ι : N →ₐ[k] K') (R : Place k M)
    (w : DoubleField k N M) :
    (constPlace K' hM R).valuation (constBaseMap (F := M) ι w) =
      (constPlace N hM R).valuation w := by
  let Q := constPlace K' hM R
  let α := constBaseMap (F := M) ι
  let v : Valuation (DoubleField k N M) ℤᵐ⁰ := Q.valuation.comap α.toRingHom
  obtain ⟨u, hu0, hu1⟩ := R.exists_ne_zero_ord_eq 1
  have hu_val : R.valuation u = WithZero.exp (-1) := by
    simpa [hu1] using R.valuation_eq_exp_neg_ord hu0
  have hv_surj : Function.Surjective v := by
    intro g
    cases g using WithZero.cases_on with
    | zero => exact ⟨0, map_zero v⟩
    | coe z =>
      refine ⟨includeRightDF k N M (u ^ (-z.toAdd)), ?_⟩
      change Q.valuation (α (includeRightDF k N M (u ^ (-z.toAdd)))) = WithZero.exp z.toAdd
      rw [constBaseMap_includeRight, constPlace_valuation_includeRight, map_zpow₀, hu_val,
        ← WithZero.exp_zsmul, smul_eq_mul]; simp
  have hv_triv : v.IsTrivialOn N := ⟨fun n hn ↦ by
    change Q.valuation (α (includeLeftDF k N M n)) = 1
    rw [constBaseMap_includeLeft]
    exact Q.isTrivialOn.1 (ι n) ((map_ne_zero ι).mpr hn)⟩
  let P' : Place N (DoubleField k N M) := ⟨v, hv_surj, hv_triv⟩
  have hnot_int : includeRightDF k N M u⁻¹ ∉ P'.integers := by
    rw [Place.mem_integers_iff]
    change ¬ Q.valuation (α (includeRightDF k N M u⁻¹)) ≤ 1
    rw [constBaseMap_includeRight, constPlace_valuation_includeRight, map_inv₀, hu_val,
      ← WithZero.exp_neg, neg_neg, show (1 : ℤᵐ⁰) = WithZero.exp 0 from rfl, WithZero.exp_le_exp]
    omega
  obtain ⟨R', hR'⟩ := exists_constPlace_eq_of_not_mem_integers hM hnot_int
  have hReq : R' = R := Place.ext (Valuation.ext fun x ↦ by
    rw [← constPlace_valuation_includeRight (K := N) hM R' x, ← hR']
    change Q.valuation (α (includeRightDF k N M x)) = R.valuation x
    rw [constBaseMap_includeRight, constPlace_valuation_includeRight])
  rw [hReq] at hR'
  exact congrArg (fun P : Place N (DoubleField k N M) ↦ P.valuation w) hR'

omit [IsAlgClosed k] in
private theorem ord_constBaseMap_eq_zero_iff [IsDomain (N ⊗[k] M)] [IsDomain (K' ⊗[k] M)]
    (ι : N →ₐ[k] K') (P : Place N (DoubleField k N M)) (Q : Place K' (DoubleField k K' M))
    (hint : ∀ w, w ∈ P.integers → constBaseMap (F := M) ι w ∈ Q.integers)
    (hlt : ∀ w, P.valuation w < 1 → Q.valuation (constBaseMap (F := M) ι w) < 1)
    {w : DoubleField k N M} (hw : w ≠ 0) :
    Q.ord (constBaseMap (F := M) ι w) = 0 ↔ P.ord w = 0 := by
  have hw' : constBaseMap (F := M) ι w ≠ 0 := (map_ne_zero _).mpr hw
  have hiff : ∀ z : DoubleField k N M, z ≠ 0 →
      (Q.ord (constBaseMap (F := M) ι z) = 0 ↔ P.ord z = 0) := fun z hz ↦ by
    constructor
    · intro hQ0
      by_contra hP0
      rcases lt_or_gt_of_ne hP0 with hneg | hpos
      · have hinv_lt : P.valuation z⁻¹ < 1 :=
          (P.valuation_lt_one_iff_ord_pos (inv_ne_zero hz)).mpr (by rw [P.ord_inv]; omega)
        have hQlt := hlt z⁻¹ hinv_lt
        rw [map_inv₀] at hQlt
        have hQ1 : Q.valuation (constBaseMap (F := M) ι z)⁻¹ = 1 := by
          rw [map_inv₀, (Q.ord_eq_iff_valuation_eq_exp_neg ((map_ne_zero _).mpr hz)).mp hQ0]
          simp
        exact hQlt.ne hQ1
      · have hPlt : P.valuation z < 1 := (P.valuation_lt_one_iff_ord_pos hz).mpr hpos
        have hQlt := hlt z hPlt
        have hQ1 : Q.valuation (constBaseMap (F := M) ι z) = 1 := by
          simpa using (Q.ord_eq_iff_valuation_eq_exp_neg ((map_ne_zero _).mpr hz)).mp hQ0
        exact hQlt.ne hQ1
    · intro hP0
      have hz1 : z ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hP0.ge
      have hz2 : z⁻¹ ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_inv]; omega)
      have hQ1 : 0 ≤ Q.ord (constBaseMap (F := M) ι z) :=
        Q.mem_integers_iff_ord_nonneg.mp (hint z hz1)
      have hQ2 : 0 ≤ Q.ord (constBaseMap (F := M) ι z)⁻¹ := by
        rw [← map_inv₀]; exact Q.mem_integers_iff_ord_nonneg.mp (hint z⁻¹ hz2)
      rw [Q.ord_inv] at hQ2; omega
  exact hiff w hw

omit [IsAlgClosed k] in
private theorem ord_constBaseMap_eq_of_local_dom [IsDomain (N ⊗[k] M)] [IsDomain (K' ⊗[k] M)]
    (ι : N →ₐ[k] K') (P : Place N (DoubleField k N M)) (Q : Place K' (DoubleField k K' M))
    (hint : ∀ w, w ∈ P.integers → constBaseMap (F := M) ι w ∈ Q.integers)
    (hlt : ∀ w, P.valuation w < 1 → Q.valuation (constBaseMap (F := M) ι w) < 1)
    {t : DoubleField k N M} (htP : P.ord t = 1) (htQ : Q.ord (constBaseMap (F := M) ι t) = 1)
    (w : DoubleField k N M) :
    Q.ord (constBaseMap (F := M) ι w) = P.ord w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have ht0 : t ≠ 0 := fun h ↦ by rw [h, P.ord_zero] at htP; omega
  let n : ℤ := P.ord w
  let v : DoubleField k N M := w * t ^ (-n)
  have hv0 : v ≠ 0 := mul_ne_zero hw (zpow_ne_zero (-n) ht0)
  have hvP : P.ord v = 0 := by
    rw [show v = w * t ^ (-n) from rfl, P.ord_mul hw (zpow_ne_zero _ ht0), P.ord_zpow, htP]
    omega
  have hvQ : Q.ord (constBaseMap (F := M) ι v) = 0 :=
    (ord_constBaseMap_eq_zero_iff ι P Q hint hlt hv0).mpr hvP
  have hw_eq : w = v * t ^ n := by
    dsimp only [v]; rw [mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hw_eq]
  rw [map_mul, map_zpow₀, Q.ord_mul ((map_ne_zero _).mpr hv0)
    (zpow_ne_zero _ ((map_ne_zero _).mpr ht0)), hvQ, zero_add, Q.ord_zpow, htQ, mul_one]

private theorem local_dom_ofPrime_pointPlace [IsAlgClosed K'] (hM : IsFunctionField k M)
    [IsDomain (N ⊗[k] M)] [IsDomain (K' ⊗[k] M)] (ι : N →ₐ[k] K') (φ : M →ₐ[k] K')
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (N ⊗[k] M))
    (hcomap : 𝔭.asIdeal = (RingHom.ker (pointEvalHom φ).toRingHom).comap
      (Algebra.TensorProduct.map ι (AlgHom.id k M)).toRingHom) :
    let _ : IsDedekindDomain (N ⊗[k] M) := isDedekindDomain_tensorProduct hM
    let P := Place.ofPrime N (DoubleField k N M) 𝔭
    let Q := pointPlace hM φ
    (∀ w, w ∈ P.integers → constBaseMap (F := M) ι w ∈ Q.integers) ∧
      (∀ w, P.valuation w < 1 → Q.valuation (constBaseMap (F := M) ι w) < 1) := by
  let _ : IsDedekindDomain (N ⊗[k] M) := isDedekindDomain_tensorProduct hM
  let _ : IsDedekindDomain (K' ⊗[k] M) := isDedekindDomain_tensorProduct hM
  let P := Place.ofPrime N (DoubleField k N M) 𝔭
  let Q := pointPlace hM φ
  let fT : (N ⊗[k] M) →ₐ[k] (K' ⊗[k] M) := Algebra.TensorProduct.map ι (AlgHom.id k M)
  let 𝔮 : IsDedekindDomain.HeightOneSpectrum (K' ⊗[k] M) :=
    ⟨RingHom.ker (pointEvalHom φ).toRingHom, (ker_pointEvalHom_isMaximal φ).isPrime,
      ker_pointEvalHom_ne_bot hM φ⟩
  have hα_alg : ∀ r : N ⊗[k] M,
      constBaseMap (F := M) ι (algebraMap (N ⊗[k] M) (DoubleField k N M) r) =
        algebraMap (K' ⊗[k] M) (DoubleField k K' M) (fT r) := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul n x => exact constBaseMap_algebraMap_tmul ι n x
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hQ_eq : Q = Place.ofPrime K' (DoubleField k K' M) 𝔮 := by
    let 𝔮' : IsDedekindDomain.HeightOneSpectrum (K' ⊗[k] M) :=
      Q.center (pointPlace_integers_tensor hM φ)
    have hle : 𝔮.asIdeal ≤ 𝔮'.asIdeal := fun r hr ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · exact zero_mem _
      · rw [Place.mem_center_asIdeal_iff_ord_pos Q (pointPlace_integers_tensor hM φ) hr0]
        refine (Q.valuation_lt_one_iff_ord_pos fun h0 ↦ hr0
          (IsFractionRing.injective (K' ⊗[k] M) (DoubleField k K' M)
            (h0.trans (map_zero _).symm))).mp ?_
        have hlt : ∀ s : K' ⊗[k] M, pointEvalHom φ s = 0 →
            Q.valuation (algebraMap (K' ⊗[k] M) (DoubleField k K' M) s) < 1 := fun s hs ↦ by
          have hev : ∀ u : K' ⊗[k] M,
              evalAtPlace (isFunctionField_doubleField (K := K') hM) Q
                ⟨algebraMap (K' ⊗[k] M) (DoubleField k K' M) u,
                  pointPlace_integers_tensor hM φ u⟩ = pointEvalHom φ u := fun u ↦ by
            induction u using TensorProduct.inductionOn with
            | tmul a x =>
              have hsub : (⟨algebraMap (K' ⊗[k] M) (DoubleField k K' M) (a ⊗ₜ[k] x),
                  pointPlace_integers_tensor hM φ (a ⊗ₜ[k] x)⟩ : Q.integers) =
                  algebraMap K' Q.integers a *
                    ⟨includeRightDF k K' M x, includeRightDF_mem_integers_pointPlace hM φ x⟩ :=
                Subtype.ext (algebraMap_tmul_eq k K' M a x)
              rw [hsub, map_mul, evalAtPlace_algebraMap, evalAtPlace_pointPlace_includeRight,
                pointEvalHom_tmul]
            | add u₁ u₂ h₁ h₂ =>
              have hsub : (⟨algebraMap (K' ⊗[k] M) (DoubleField k K' M) (u₁ + u₂),
                  pointPlace_integers_tensor hM φ (u₁ + u₂)⟩ : Q.integers) =
                  ⟨algebraMap (K' ⊗[k] M) _ u₁, pointPlace_integers_tensor hM φ u₁⟩ +
                    ⟨algebraMap (K' ⊗[k] M) _ u₂, pointPlace_integers_tensor hM φ u₂⟩ :=
                Subtype.ext (map_add _ _ _)
              rw [hsub, map_add, map_add, h₁, h₂]
          exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K') hM) Q
            ⟨algebraMap (K' ⊗[k] M) (DoubleField k K' M) s,
              pointPlace_integers_tensor hM φ s⟩).mp ((hev s).trans hs)
        exact hlt r hr
    have heq : 𝔮 = 𝔮' := IsDedekindDomain.HeightOneSpectrum.ext
      ((ker_pointEvalHom_isMaximal φ).eq_of_le 𝔮'.isPrime.ne_top hle)
    rw [heq]; exact (Place.ofPrime_center K' (DoubleField k K' M) Q _).symm
  have hval_b : ∀ b : N ⊗[k] M, b ∉ 𝔭.asIdeal →
      Q.valuation (algebraMap (K' ⊗[k] M) (DoubleField k K' M) (fT b)) = 1 := fun b hb ↦ by
    have hnot : fT b ∉ 𝔮.asIdeal := fun hm ↦ hb (hcomap ▸ hm)
    have hle : Q.valuation (algebraMap (K' ⊗[k] M) (DoubleField k K' M) (fT b)) ≤ 1 :=
      Q.mem_integers_iff.mp (pointPlace_integers_tensor hM φ (fT b))
    refine le_antisymm hle (not_lt.mp fun hlt ↦ hnot ?_)
    rw [hQ_eq] at hlt
    exact (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := K') (F := DoubleField k K' M)
      (p := 𝔮)).mp hlt
  have hdiv_rep : ∀ w ∈ P.integers, ∃ (a b : N ⊗[k] M), b ∉ 𝔭.asIdeal ∧
      w = algebraMap (N ⊗[k] M) (DoubleField k N M) a /
        algebraMap (N ⊗[k] M) (DoubleField k N M) b := fun w hw ↦ by
    have hw' : w ∈ 𝔭.valuationSubringAtPrime (DoubleField k N M) := by
      rwa [Place.integers_ofPrime N (DoubleField k N M) 𝔭] at hw
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl
      (⟨w, hw'⟩ : 𝔭.valuationSubringAtPrime (DoubleField k N M))
    dsimp only at hab
    have hb0 : algebraMap (N ⊗[k] M) (DoubleField k N M) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (N ⊗[k] M) (DoubleField k N M))).mpr
        fun h0 ↦ hb (h0 ▸ zero_mem _)
    have hmul : w * algebraMap (N ⊗[k] M) (DoubleField k N M) b =
        algebraMap (N ⊗[k] M) (DoubleField k N M) a := by
      have h1 := congrArg (algebraMap (𝔭.valuationSubringAtPrime (DoubleField k N M))
        (DoubleField k N M)) (IsLocalization.mk'_spec'
          (𝔭.valuationSubringAtPrime (DoubleField k N M)) a ⟨b, hb⟩)
      rw [hab, map_mul, ← IsScalarTower.algebraMap_apply (N ⊗[k] M)
        (𝔭.valuationSubringAtPrime (DoubleField k N M)) (DoubleField k N M)] at h1
      exact (mul_comm _ _).trans h1
    exact ⟨a, b, hb, eq_div_of_mul_eq hb0 hmul⟩
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := hdiv_rep w hw
    rw [Place.mem_integers_iff, map_div₀, hα_alg a, hα_alg b, map_div₀, hval_b b hb, div_one]
    exact Q.mem_integers_iff.mp (pointPlace_integers_tensor hM φ (fT a))
  · obtain ⟨a, b, hb, rfl⟩ := hdiv_rep w (P.mem_integers_iff.mpr hw.le)
    have hPb : P.valuation (algebraMap (N ⊗[k] M) (DoubleField k N M) b) = 1 :=
      le_antisymm (P.mem_integers_iff.mp (Place.algebraMap_mem_integers_ofPrime N _ 𝔭 b))
        (not_lt.mp fun hlt ↦ hb ((Place.valuation_ofPrime_algebraMap_lt_one_iff (k := N)
          (F := DoubleField k N M) (p := 𝔭)).mp hlt))
    have hPa : P.valuation (algebraMap (N ⊗[k] M) (DoubleField k N M) a) < 1 := by
      rwa [map_div₀, hPb, div_one] at hw
    have ha_mem : a ∈ 𝔭.asIdeal :=
      (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := N) (F := DoubleField k N M)
        (p := 𝔭)).mp hPa
    have hfa_mem : fT a ∈ 𝔮.asIdeal := by rw [hcomap] at ha_mem; exact ha_mem
    change Q.valuation _ < 1
    rw [map_div₀, hα_alg a, hα_alg b, map_div₀, hval_b b hb, div_one, hQ_eq]
    exact (Place.valuation_ofPrime_algebraMap_lt_one_iff (k := K') (F := DoubleField k K' M)
      (p := 𝔮)).mpr hfa_mem

private theorem graphPlace_eq_ofPrime (hN : IsFunctionField k N) (hM : IsFunctionField k M)
    [IsDomain (N ⊗[k] M)] (ρ : M →ₐ[k] N) :
    let _ : IsDedekindDomain (N ⊗[k] M) := isDedekindDomain_tensorProduct hM
    (graphPlace hN hM ρ).1 = Place.ofPrime N (DoubleField k N M)
      ⟨RingHom.ker (pointEvalHom ρ).toRingHom, (ker_pointEvalHom_isMaximal ρ).isPrime,
        ker_pointEvalHom_ne_bot hM ρ⟩ := by
  let _ : IsDedekindDomain (N ⊗[k] M) := isDedekindDomain_tensorProduct hM
  let Γ := graphPlace hN hM ρ
  let 𝔮 : IsDedekindDomain.HeightOneSpectrum (N ⊗[k] M) := Γ.1.center Γ.2
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum (N ⊗[k] M) :=
    ⟨RingHom.ker (pointEvalHom ρ).toRingHom, (ker_pointEvalHom_isMaximal ρ).isPrime,
      ker_pointEvalHom_ne_bot hM ρ⟩
  have hev : ∀ r : N ⊗[k] M,
      evalAtGraph hN hM ρ ⟨algebraMap (N ⊗[k] M) (DoubleField k N M) r, Γ.2 r⟩ =
        pointEvalHom ρ r := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul n x => rw [evalAtGraph_algebraMap_tmul, pointEvalHom_tmul]
    | add r₁ r₂ h₁ h₂ =>
      have hsub : (⟨algebraMap (N ⊗[k] M) (DoubleField k N M) (r₁ + r₂), Γ.2 (r₁ + r₂)⟩ :
          Γ.1.integers) =
          ⟨algebraMap (N ⊗[k] M) _ r₁, Γ.2 r₁⟩ + ⟨algebraMap (N ⊗[k] M) _ r₂, Γ.2 r₂⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [hsub, map_add, map_add, h₁, h₂]
  have hle : 𝔭.asIdeal ≤ 𝔮.asIdeal := fun r hr ↦ by
    have hlt := (evalAtGraph_eq_zero_iff hN hM ρ _).mp ((hev r).trans hr)
    rcases eq_or_ne r 0 with rfl | hr0
    · exact zero_mem _
    · rw [Place.mem_center_asIdeal_iff_ord_pos Γ.1 Γ.2 hr0]
      exact (Γ.1.valuation_lt_one_iff_ord_pos fun h0 ↦ hr0
        (IsFractionRing.injective (N ⊗[k] M) (DoubleField k N M) (h0.trans (map_zero _).symm))).mp
        hlt
  have heq : 𝔭 = 𝔮 := IsDedekindDomain.HeightOneSpectrum.ext
    ((ker_pointEvalHom_isMaximal ρ).eq_of_le 𝔮.isPrime.ne_top hle)
  rw [← Place.ofPrime_center N (DoubleField k N M) Γ.1 Γ.2]
  exact congrArg (Place.ofPrime N (DoubleField k N M)) heq.symm

end LocalOrderConservation

section SpecializationStep

variable {k K' M : Type u} [Field k] [IsAlgClosed k] [Field K'] [IsAlgClosed K'] [Algebra k K']
  [Field M] [Algebra k M]

private theorem exists_algHom_of_nonConstPlace (hM : IsFunctionField k M) [IsDomain (K' ⊗[k] M)]
    {Q : Place K' (DoubleField k K' M)} (hQ : Q ∉ Set.range (constPlace K' hM)) :
    ∃ φ : M →ₐ[k] K', Q = pointPlace hM φ := by
  have hmem : ∀ x : M, includeRightDF k K' M x ∈ Q.integers := fun x ↦ by
    have h := (mem_nonConstPlace_iff hM Q).mpr hQ ((1 : K') ⊗ₜ[k] x)
    rwa [algebraMap_tmul_eq, map_one, one_mul] at h
  let φ : M →ₐ[k] K' :=
    { toRingHom := (evalAtPlace (isFunctionField_doubleField (K := K') hM) Q).toRingHom.comp
        ((includeRightDF k K' M).toRingHom.codRestrict Q.integers hmem)
      commutes' := fun c ↦ by
        change evalAtPlace (isFunctionField_doubleField (K := K') hM) Q
          ⟨includeRightDF k K' M (algebraMap k M c), hmem _⟩ = algebraMap k K' c
        have hsub : (⟨includeRightDF k K' M (algebraMap k M c), hmem _⟩ : Q.integers) =
            algebraMap K' Q.integers (algebraMap k K' c) :=
          Subtype.ext (((includeRightDF k K' M).commutes c).trans
            (IsScalarTower.algebraMap_apply k K' (DoubleField k K' M) c))
        rw [hsub, evalAtPlace_algebraMap] }
  exact ⟨φ, eq_pointPlace_of_evalAtPlace_eq hM φ Q hQ fun _ ↦ rfl⟩

/-- Core descent and Deuring specialization step once the finite intermediate function field
`N / k` and all finite lifts (`numN`, `denN`, `ρQ`) have been constructed. -/
private theorem exists_specDiv_of_doubleField_eq_aux {N : Type u} [Field N] [Algebra k N]
    (hM : IsFunctionField k M) (hN : IsFunctionField k N)
    [IsDomain (K' ⊗[k] M)] [IsDomain (N ⊗[k] M)] [IsDomain (M ⊗[k] N)]
    (ψ : M →ₐ[k] K') (ι : N →ₐ[k] K') (ι_M : M →ₐ[k] N) (hι_comp : ι.comp ι_M = ψ)
    (sM : M) (hsM_tr : Transcendental k sM) [Algebra.IsSeparable k⟮sM⟯ M]
    (ℓ : ℕ) (D_k : Divisor k M) (B' : Divisor K' (DoubleField k K' M))
    (z' : (DoubleField k K' M)ˣ) (R₀ : Place k M)
    (hEq : constConorm K' hM D_k + WeilDivisor.ofPoint (pointPlace hM ψ) =
      ℓ • B' + Divisor.principal (isFunctionField_doubleField (K := K') hM) z')
    (num den : K' ⊗[k] M)
    (hdiv_z : algebraMap (K' ⊗[k] M) (DoubleField k K' M) num /
      algebraMap (K' ⊗[k] M) (DoubleField k K' M) den = z'.1)
    (numN denN : N ⊗[k] M)
    (hnumN : Algebra.TensorProduct.map ι (AlgHom.id k M) numN = num)
    (hdenN : Algebra.TensorProduct.map ι (AlgHom.id k M) denN = den)
    (ncSupp : Finset (Place K' (DoubleField k K' M)))
    (hncSupp : ∀ Q, Q ∈ ncSupp ↔ Q ∈ B'.support ∧ Q ∉ Set.range (constPlace K' hM))
    (φQ : ncSupp → M →ₐ[k] K')
    (hφQ : ∀ Q, Q.1 = pointPlace hM (φQ Q))
    (ρQ : ncSupp → M →ₐ[k] N)
    (hι_ρQ : ∀ Q, ι.comp (ρQ Q) = φQ Q) :
    ∃ (B_k : Divisor k M) (u : Mˣ),
      D_k + WeilDivisor.ofPoint R₀ = ℓ • B_k + Divisor.principal hM u := by
  classical
  let α : DoubleField k N M →ₐ[k] DoubleField k K' M := constBaseMap (F := M) ι
  have hα_ten : ∀ r : N ⊗[k] M,
      α (algebraMap (N ⊗[k] M) (DoubleField k N M) r) =
        algebraMap (K' ⊗[k] M) (DoubleField k K' M)
          (Algebra.TensorProduct.map ι (AlgHom.id k M) r) := fun r ↦ by
    induction r using TensorProduct.inductionOn with
    | tmul n x => exact constBaseMap_algebraMap_tmul ι n x
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  let zN_val : DoubleField k N M :=
    algebraMap (N ⊗[k] M) (DoubleField k N M) numN /
      algebraMap (N ⊗[k] M) (DoubleField k N M) denN
  have hα_zN : α zN_val = z'.1 := by
    dsimp only [zN_val]
    rw [map_div₀, hα_ten numN, hα_ten denN, hnumN, hdenN, hdiv_z]
  have hzN_ne : zN_val ≠ 0 := fun h0 ↦ z'.ne_zero (by rw [← hα_zN, h0, map_zero])
  let zN : (DoubleField k N M)ˣ := Units.mk0 zN_val hzN_ne
  let B_N : Divisor N (DoubleField k N M) :=
    ∑ Q ∈ B'.support.attach, B'.coeff Q.1 •
      if hQ : Q.1 ∈ Set.range (constPlace K' hM) then
        WeilDivisor.ofPoint (constPlace N hM hQ.choose)
      else
        WeilDivisor.ofPoint (graphPlace hN hM (ρQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQ⟩⟩)).1
  -- Helper: compute `B_N.coeff` at constant places and graph places.
  have hcoeff_sum : ∀ {ι' : Type u} (s : Finset ι')
      (f : ι' → Divisor N (DoubleField k N M)) (P : Place N (DoubleField k N M)),
      (∑ i ∈ s, f i).coeff P = ∑ i ∈ s, (f i).coeff P := fun s f P ↦ by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]; rfl
  have hpt_inj : ∀ {f₁ f₂ : M →ₐ[k] K'},
      pointPlace hM f₁ = pointPlace hM f₂ → f₁ = f₂ := fun {f₁ f₂} h ↦ AlgHom.ext fun x ↦ by
    have hlt : (pointPlace hM f₂).valuation
        (includeRightDF k K' M x - includeLeftDF k K' M (f₁ x)) < 1 := by
      rw [← h]
      exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField hM) (pointPlace hM f₁)
        (⟨includeRightDF k K' M x, includeRightDF_mem_integers_pointPlace hM f₁ x⟩ -
          ⟨includeLeftDF k K' M (f₁ x), (pointPlace hM f₁).algebraMap_mem_integers _⟩)).mp
        (by rw [map_sub, evalAtPlace_pointPlace_includeRight,
              show (⟨includeLeftDF k K' M (f₁ x), _⟩ : (pointPlace hM f₁).integers) =
                algebraMap K' _ (f₁ x) from rfl, evalAtPlace_algebraMap, sub_self])
    have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField hM) (pointPlace hM f₂)
      (⟨includeRightDF k K' M x, includeRightDF_mem_integers_pointPlace hM f₂ x⟩ -
        ⟨includeLeftDF k K' M (f₁ x), (pointPlace hM f₂).algebraMap_mem_integers _⟩)).mpr hlt
    rw [map_sub, evalAtPlace_pointPlace_includeRight,
      show (⟨includeLeftDF k K' M (f₁ x), _⟩ : (pointPlace hM f₂).integers) =
        algebraMap K' _ (f₁ x) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
    exact h0.symm
  have hBN_const : ∀ R : Place k M, B_N.coeff (constPlace N hM R) =
      B'.coeff (constPlace K' hM R) := fun R ↦ by
    dsimp only [B_N]; rw [hcoeff_sum]
    by_cases hR : constPlace K' hM R ∈ B'.support
    · rw [Finset.sum_eq_single ⟨constPlace K' hM R, hR⟩]
      · have hmem : constPlace K' hM R ∈ Set.range (constPlace K' hM) := ⟨R, rfl⟩
        simp only [hmem, ↓reduceDIte, WeilDivisor.coeff_zsmul]
        rw [constPlace_injective hM hmem.choose_spec, WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro Q _ hne
        rw [WeilDivisor.coeff_zsmul]
        by_cases hQc : Q.1 ∈ Set.range (constPlace K' hM)
        · simp only [hQc, ↓reduceDIte]
          have hneR : constPlace N hM R ≠ constPlace N hM hQc.choose := fun h ↦
            hne (Subtype.ext (hQc.choose_spec.symm.trans
              (congrArg (constPlace K' hM) (constPlace_injective hM h).symm)))
          rw [WeilDivisor.coeff_ofPoint_of_ne hneR, mul_zero]
        · simp only [hQc, ↓reduceDIte]
          let gQ := graphPlace hN hM (ρQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩)
          have hneG : constPlace N hM R ≠ gQ.1 := fun h ↦
            (mem_nonConstPlace_iff hM gQ.1).mp gQ.2 ⟨R, h⟩
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hR).symm
      · intro Q _; rw [WeilDivisor.coeff_zsmul]
        by_cases hQc : Q.1 ∈ Set.range (constPlace K' hM)
        · simp only [hQc, ↓reduceDIte]
          have hneR : constPlace N hM R ≠ constPlace N hM hQc.choose := fun h ↦
            hR ((congrArg (constPlace K' hM) (constPlace_injective hM h)).trans
              hQc.choose_spec ▸ Q.2)
          rw [WeilDivisor.coeff_ofPoint_of_ne hneR, mul_zero]
        · simp only [hQc, ↓reduceDIte]
          let gQ := graphPlace hN hM (ρQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩)
          have hneG : constPlace N hM R ≠ gQ.1 := fun h ↦
            (mem_nonConstPlace_iff hM gQ.1).mp gQ.2 ⟨R, h⟩
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
  have hBN_graph : ∀ (ρ : M →ₐ[k] N),
      B_N.coeff (graphPlace hN hM ρ).1 = B'.coeff (pointPlace hM (ι.comp ρ)) := fun ρ ↦ by
    dsimp only [B_N]; rw [hcoeff_sum]
    have hρ_inj : ∀ {ρ₁ ρ₂ : M →ₐ[k] N},
        (graphPlace hN hM ρ₁).1 = (graphPlace hN hM ρ₂).1 → ρ₁ = ρ₂ := fun {ρ₁ ρ₂} h ↦ by
      have h1 : graphPlace hN hM ρ₁ = graphPlace hN hM ρ₂ := Subtype.ext h
      have h2 := (graphPlace_eq_iff hN hM ρ₂ (graphPlace hN hM ρ₁)).mp h1
      ext x
      have hx := (graphPlace_eq_iff hN hM ρ₁ (graphPlace hN hM ρ₁)).mp rfl
      exact (PrimeCorrField.leftHom (graphPlace hN hM ρ₁)).injective
        ((AlgHom.congr_fun hx x).symm.trans (AlgHom.congr_fun h2 x))
    by_cases hP : pointPlace hM (ι.comp ρ) ∈ B'.support
    · rw [Finset.sum_eq_single ⟨pointPlace hM (ι.comp ρ), hP⟩]
      · have hnc : pointPlace hM (ι.comp ρ) ∉ Set.range (constPlace K' hM) :=
          pointPlace_not_mem_range_constPlace hM _
        simp only [hnc, ↓reduceDIte, WeilDivisor.coeff_zsmul]
        have hρeq : ρQ ⟨pointPlace hM (ι.comp ρ), (hncSupp _).mpr ⟨hP, hnc⟩⟩ = ρ :=
          AlgHom.ext fun x ↦ ι.injective <| by
            have := hpt_inj (hφQ ⟨pointPlace hM (ι.comp ρ), (hncSupp _).mpr ⟨hP, hnc⟩⟩)
            exact (AlgHom.congr_fun (hι_ρQ _) x).trans (AlgHom.congr_fun this.symm x)
        rw [hρeq, WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro Q _ hne
        rw [WeilDivisor.coeff_zsmul]
        by_cases hQc : Q.1 ∈ Set.range (constPlace K' hM)
        · simp only [hQc, ↓reduceDIte]
          have hneG : (graphPlace hN hM ρ).1 ≠ constPlace N hM hQc.choose := fun h ↦
            (mem_nonConstPlace_iff hM (graphPlace hN hM ρ).1).mp (graphPlace hN hM ρ).2
              ⟨hQc.choose, h.symm⟩
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
        · simp only [hQc, ↓reduceDIte]
          have hneG : (graphPlace hN hM ρ).1 ≠
              (graphPlace hN hM (ρQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩)).1 := fun h ↦
            hne (Subtype.ext <| (hφQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩).trans <| by
              rw [← hι_ρQ, ← hρ_inj h])
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hP).symm
      · intro Q _; rw [WeilDivisor.coeff_zsmul]
        by_cases hQc : Q.1 ∈ Set.range (constPlace K' hM)
        · simp only [hQc, ↓reduceDIte]
          have hneG : (graphPlace hN hM ρ).1 ≠ constPlace N hM hQc.choose := fun h ↦
            (mem_nonConstPlace_iff hM (graphPlace hN hM ρ).1).mp (graphPlace hN hM ρ).2
              ⟨hQc.choose, h.symm⟩
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
        · simp only [hQc, ↓reduceDIte]
          have hneG : (graphPlace hN hM ρ).1 ≠
              (graphPlace hN hM (ρQ ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩)).1 := fun h ↦
            hP ((by rw [← hρ_inj h.symm, hι_ρQ, ← hφQ] : pointPlace hM (ι.comp ρ) = Q.1) ▸ Q.2)
          rw [WeilDivisor.coeff_ofPoint_of_ne hneG, mul_zero]
  -- Step 5: Verify the descended divisor identity place-by-place in `DoubleField k N M`.
  have hEq_N : constConorm N hM D_k + WeilDivisor.ofPoint (graphPlace hN hM ι_M).1 =
      ℓ • B_N + Divisor.principal (isFunctionField_doubleField (K := N) hM) zN := by
    refine WeilDivisor.ext fun P ↦ ?_
    have hcoeff_K' := fun Q : Place K' (DoubleField k K' M) ↦
      congrArg (fun E : Divisor K' (DoubleField k K' M) ↦ E.coeff Q) hEq
    by_cases hPc : P ∈ Set.range (constPlace N hM)
    · rcases hPc with ⟨R, rfl⟩
      have hord : (constPlace N hM R).ord zN.1 = (constPlace K' hM R).ord z'.1 := by
        change (constPlace N hM R).ord zN_val = (constPlace K' hM R).ord z'.1
        rw [← hα_zN, Place.ord_def, Place.ord_def, valuation_constBaseMap_constPlace hM ι R zN_val]
      have hspec := hcoeff_K' (constPlace K' hM R)
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, Divisor.coeff_principal,
        coeff_constConorm_constPlace] at hspec ⊢
      have hne1 : constPlace N hM R ≠ (graphPlace hN hM ι_M).1 := fun h ↦
        (mem_nonConstPlace_iff hM (graphPlace hN hM ι_M).1).mp (graphPlace hN hM ι_M).2 ⟨R, h⟩
      have hne2 : constPlace K' hM R ≠ pointPlace hM ψ := fun h ↦
        pointPlace_not_mem_range_constPlace hM ψ ⟨R, h⟩
      rw [WeilDivisor.coeff_ofPoint_of_ne hne1, add_zero, hBN_const R, hord]
      rw [WeilDivisor.coeff_ofPoint_of_ne hne2, add_zero] at hspec
      exact hspec
    · -- Non-constant place `P`: check if `P` is one of the graph places or a generic prime.
      let _ : IsDedekindDomain (N ⊗[k] M) := isDedekindDomain_tensorProduct hM
      have hP_int : ∀ r : N ⊗[k] M, algebraMap (N ⊗[k] M) (DoubleField k N M) r ∈ P.integers :=
        (mem_nonConstPlace_iff hM P).mpr hPc
      let 𝔭 : IsDedekindDomain.HeightOneSpectrum (N ⊗[k] M) := P.center hP_int
      have hP_eq : P = Place.ofPrime N (DoubleField k N M) 𝔭 :=
        (Place.ofPrime_center N (DoubleField k N M) P hP_int).symm
      have _ : FiniteDimensional N P.ResidueField :=
        P.finiteDimensional_residueField (isFunctionField_doubleField (K := N) hM)
      have _ : Algebra.IsAlgebraic N P.ResidueField := Algebra.IsAlgebraic.of_finite N _
      let _ : Algebra N K' := ι.toRingHom.toAlgebra
      obtain ⟨σP⟩ : Nonempty (P.ResidueField →ₐ[N] K') :=
        ⟨IsAlgClosed.lift (R := N) (S := P.ResidueField) (M := K')⟩
      let φP : M →ₐ[k] K' :=
        { toRingHom := σP.toRingHom.comp ((P.residueHom hP_int).toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := k) (A := N) (B := M)).toRingHom)
          commutes' := fun c ↦ by
            change σP (P.residueHom hP_int ((1 : N) ⊗ₜ[k] algebraMap k M c)) = algebraMap k K' c
            have htm : (1 : N) ⊗ₜ[k] algebraMap k M c =
                algebraMap N (N ⊗[k] M) (algebraMap k N c) := by
              change (1 : N) ⊗ₜ[k] algebraMap k M c = algebraMap k N c ⊗ₜ[k] (1 : M)
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            rw [htm, (P.residueHom hP_int).commutes (algebraMap k N c),
              σP.commutes (algebraMap k N c)]
            exact ι.commutes c }
      have hcomap_P : 𝔭.asIdeal = (RingHom.ker (pointEvalHom φP).toRingHom).comap
          (Algebra.TensorProduct.map ι (AlgHom.id k M)).toRingHom := by
        have hcomp_ev : ∀ r : N ⊗[k] M,
            pointEvalHom φP (Algebra.TensorProduct.map ι (AlgHom.id k M) r) =
              σP (P.residueHom hP_int r) := fun r ↦ by
          induction r using TensorProduct.inductionOn with
          | tmul n x =>
            rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, pointEvalHom_tmul]
            have hr : P.residueHom hP_int (n ⊗ₜ[k] x) =
                algebraMap N P.ResidueField n * P.residueHom hP_int ((1 : N) ⊗ₜ[k] x) := by
              rw [show n ⊗ₜ[k] x = (n ⊗ₜ[k] (1 : M)) * ((1 : N) ⊗ₜ[k] x) by simp, map_mul]
              exact congrArg (· * _) ((P.residueHom hP_int).commutes n)
            rw [hr, map_mul, σP.commutes n]
            change ι n * _ = ι n * _; rfl
          | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        ext r
        change r ∈ 𝔭.asIdeal ↔ pointEvalHom φP (Algebra.TensorProduct.map ι (AlgHom.id k M) r) = 0
        rw [hcomp_ev r, map_eq_zero_iff σP σP.injective, Place.residueHom_apply,
          IsLocalRing.residue_eq_zero_iff, Place.mem_maximalIdeal_iff_valuation_lt_one]
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [zero_mem]
        · rw [P.valuation_lt_one_iff_ord_pos fun h0 ↦ hr0
            (IsFractionRing.injective (N ⊗[k] M) (DoubleField k N M) (h0.trans (map_zero _).symm)),
            Place.mem_center_asIdeal_iff_ord_pos P hP_int hr0]
      have hdom := local_dom_ofPrime_pointPlace hM ι φP 𝔭 hcomap_P
      dsimp only at hdom
      rw [← hP_eq] at hdom
      let QP := pointPlace hM φP
      have hgraph_case : ∀ ρ : M →ₐ[k] N, P = (graphPlace hN hM ρ).1 →
          (constConorm N hM D_k + WeilDivisor.ofPoint (graphPlace hN hM ι_M).1).coeff P =
            (ℓ • B_N + Divisor.principal (isFunctionField_doubleField (K := N) hM) zN).coeff P :=
        fun ρ hPρ ↦ by
          have hcomap_ρ : (graphPlace hN hM ρ).1 =
              Place.ofPrime N (DoubleField k N M)
                ⟨RingHom.ker (pointEvalHom ρ).toRingHom, (ker_pointEvalHom_isMaximal ρ).isPrime,
                  ker_pointEvalHom_ne_bot hM ρ⟩ := graphPlace_eq_ofPrime hN hM ρ
          have hdom_ρ := local_dom_ofPrime_pointPlace hM ι (ι.comp ρ)
            ⟨RingHom.ker (pointEvalHom ρ).toRingHom, (ker_pointEvalHom_isMaximal ρ).isPrime,
              ker_pointEvalHom_ne_bot hM ρ⟩ (by
              ext r
              change pointEvalHom ρ r = 0 ↔
                pointEvalHom (ι.comp ρ) (Algebra.TensorProduct.map ι (AlgHom.id k M) r) = 0
              have hev : ∀ s : N ⊗[k] M,
                  pointEvalHom (ι.comp ρ) (Algebra.TensorProduct.map ι (AlgHom.id k M) s) =
                    ι (pointEvalHom ρ s) := fun s ↦ by
                induction s using TensorProduct.inductionOn with
                | tmul n x => simp
                | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
              rw [hev r, map_eq_zero_iff ι ι.injective])
          dsimp only at hdom_ρ
          rw [← hcomap_ρ, ← hPρ] at hdom_ρ
          let tP : DoubleField k N M :=
            includeRightDF k N M sM - includeLeftDF k N M (ρ sM)
          have htP : P.ord tP = 1 := hPρ ▸ graphPlace_ord_sub_eq_one hN hM ρ hsM_tr
          have htQ : (pointPlace hM (ι.comp ρ)).ord (α tP) = 1 := by
            have hαt : α tP = includeRightDF k K' M sM - includeLeftDF k K' M ((ι.comp ρ) sM) := by
              dsimp only [α, tP]; rw [map_sub, constBaseMap_includeRight, constBaseMap_includeLeft]
              rfl
            rw [hαt]; exact pointPlace_ord_sub_eq_one hM (ι.comp ρ) hsM_tr
          have hord := ord_constBaseMap_eq_of_local_dom ι P (pointPlace hM (ι.comp ρ))
            hdom_ρ.1 hdom_ρ.2 htP htQ zN_val
          have hspec := hcoeff_K' (pointPlace hM (ι.comp ρ))
          simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, Divisor.coeff_principal,
            coeff_constConorm_of_not_mem_range _ _ hPc,
            coeff_constConorm_of_not_mem_range _ _ (pointPlace_not_mem_range_constPlace hM _),
            zero_add] at hspec ⊢
          rw [show zN.1 = zN_val from rfl, ← hord, hα_zN, hPρ, hBN_graph ρ]
          have hpt_eq : (graphPlace hN hM ρ).1 = (graphPlace hN hM ι_M).1 ↔
              pointPlace hM (ι.comp ρ) = pointPlace hM ψ := by
            constructor
            · intro heq
              have hρ_eq : ρ = ι_M := by
                have h1 : graphPlace hN hM ρ = graphPlace hN hM ι_M := Subtype.ext heq
                have h2 := (graphPlace_eq_iff hN hM ι_M (graphPlace hN hM ρ)).mp h1
                have hx := (graphPlace_eq_iff hN hM ρ (graphPlace hN hM ρ)).mp rfl
                ext x; exact (PrimeCorrField.leftHom (graphPlace hN hM ρ)).injective
                  ((AlgHom.congr_fun hx x).symm.trans (AlgHom.congr_fun h2 x))
              rw [hρ_eq, hι_comp]
            · intro heq
              have hρ_eq : ρ = ι_M := AlgHom.ext fun x ↦ ι.injective <| by
                have h := hpt_inj (heq.trans (congrArg (pointPlace hM) hι_comp.symm))
                exact AlgHom.congr_fun h x
              rw [hρ_eq]
          by_cases hρi : (graphPlace hN hM ρ).1 = (graphPlace hN hM ι_M).1
          · have hq := hpt_eq.mp hρi
            rw [hρi, WeilDivisor.coeff_ofPoint_self]
            rw [hq, WeilDivisor.coeff_ofPoint_self] at hspec; rw [hq]; exact hspec
          · rw [WeilDivisor.coeff_ofPoint_of_ne hρi]
            rw [WeilDivisor.coeff_ofPoint_of_ne (mt hpt_eq.mpr hρi)] at hspec; exact hspec
      by_cases hP_ι : P = (graphPlace hN hM ι_M).1
      · exact hgraph_case ι_M hP_ι
      · by_cases hP_B : ∃ Q : ncSupp, P = (graphPlace hN hM (ρQ Q)).1
        · rcases hP_B with ⟨Q, hPQ⟩; exact hgraph_case (ρQ Q) hPQ
        · -- `P` is outside all supports, and so is `QP = pointPlace hM φP`.
          push Not at hP_B
          have hQP_ne_ψ : QP ≠ pointPlace hM ψ := fun heq ↦ hP_ι <| by
            have hφ_eq : φP = ι.comp ι_M :=
              hpt_inj (heq.trans (congrArg (pointPlace hM) hι_comp.symm))
            rw [hP_eq, graphPlace_eq_ofPrime hN hM ι_M]
            congr 1; apply IsDedekindDomain.HeightOneSpectrum.ext
            rw [hcomap_P, hφ_eq]; ext r
            change pointEvalHom (ι.comp ι_M) (Algebra.TensorProduct.map ι (AlgHom.id k M) r) = 0 ↔
              pointEvalHom ι_M r = 0
            have hev : ∀ s : N ⊗[k] M,
                pointEvalHom (ι.comp ι_M) (Algebra.TensorProduct.map ι (AlgHom.id k M) s) =
                  ι (pointEvalHom ι_M s) := fun s ↦ by
              induction s using TensorProduct.inductionOn with
              | tmul n x => simp
              | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
            rw [hev r, map_eq_zero_iff ι ι.injective]
          have hQP_notB : QP ∉ B'.support := fun hmem ↦ by
            let Q₀ : ncSupp := ⟨QP, (hncSupp QP).mpr
              ⟨hmem, pointPlace_not_mem_range_constPlace hM φP⟩⟩
            apply hP_B Q₀
            have hφ_eq : φP = ι.comp (ρQ Q₀) :=
              (hpt_inj (hφQ Q₀)).trans (hι_ρQ Q₀).symm
            rw [hP_eq, graphPlace_eq_ofPrime hN hM (ρQ Q₀)]
            congr 1; apply IsDedekindDomain.HeightOneSpectrum.ext
            rw [hcomap_P, hφ_eq]; ext r
            change pointEvalHom (ι.comp (ρQ Q₀))
              (Algebra.TensorProduct.map ι (AlgHom.id k M) r) = 0 ↔ pointEvalHom (ρQ Q₀) r = 0
            have hev : ∀ s : N ⊗[k] M,
                pointEvalHom (ι.comp (ρQ Q₀)) (Algebra.TensorProduct.map ι (AlgHom.id k M) s) =
                  ι (pointEvalHom (ρQ Q₀) s) := fun s ↦ by
              induction s using TensorProduct.inductionOn with
              | tmul n x => simp
              | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
            rw [hev r, map_eq_zero_iff ι ι.injective]
          have hspec := hcoeff_K' QP
          have hnot_range_QP : QP ∉ Set.range (constPlace K' hM) :=
            pointPlace_not_mem_range_constPlace hM φP
          simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, Divisor.coeff_principal,
            coeff_constConorm_of_not_mem_range _ _ hnot_range_QP,
            WeilDivisor.coeff_ofPoint_of_ne hQP_ne_ψ, add_zero,
            show B'.coeff QP = 0 from Finsupp.notMem_support_iff.mp hQP_notB, mul_zero,
            zero_add] at hspec
          have hP_ord0 : P.ord zN_val = 0 :=
            (ord_constBaseMap_eq_zero_iff ι P QP hdom.1 hdom.2 hzN_ne).mp
              (by rw [hα_zN]; exact hspec.symm)
          have hBN0 : B_N.coeff P = 0 := by
            dsimp only [B_N]; rw [hcoeff_sum]
            refine Finset.sum_eq_zero fun Q _ ↦ ?_
            rw [WeilDivisor.coeff_zsmul]
            by_cases hQc : Q.1 ∈ Set.range (constPlace K' hM)
            · simp only [hQc, ↓reduceDIte]
              rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hPc ⟨hQc.choose, h.symm⟩), mul_zero]
            · simp only [hQc, ↓reduceDIte]
              rw [WeilDivisor.coeff_ofPoint_of_ne (hP_B ⟨Q.1, (hncSupp Q.1).mpr ⟨Q.2, hQc⟩⟩),
                mul_zero]
          simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, Divisor.coeff_principal,
            coeff_constConorm_of_not_mem_range _ _ hPc, WeilDivisor.coeff_ofPoint_of_ne hP_ι,
            hBN0, show zN.1 = zN_val from rfl, hP_ord0, mul_zero, add_zero]
  -- Step 6: Apply Deuring's reduction `specDiv hN hM v` at a place `v : Place k N` over `R₀`.
  let _ : Algebra M N := ι_M.toRingHom.toAlgebra
  have _ : IsScalarTower k M N := IsScalarTower.of_algebraMap_eq fun c ↦ (ι_M.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hN ι_M
  obtain ⟨v, hv⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) hM hN R₀
  have hspec_eq := congrArg (specDiv hN hM v) hEq_N
  rw [map_add, map_add, map_nsmul, specDiv_constConorm, specDiv_ofPoint_graphPlace] at hspec_eq
  have hv' : placeRestrictAlgHom hM hN ι_M v = R₀ := hv
  rw [hv'] at hspec_eq
  obtain ⟨u, hu⟩ := specDiv_principal_exists hN hM v zN.1 zN.ne_zero
  rw [show Units.mk0 zN.1 zN.ne_zero = zN from Units.ext rfl] at hu
  rw [hu] at hspec_eq
  exact ⟨specDiv hN hM v B_N, u, hspec_eq⟩

/-- **Algebraic specialization step on double function fields**: given algebraically closed fields
`k → K'`, a one-variable function field `M / k`, an embedding `ψ : M →ₐ[k] K'` with `K'` algebraic
over `ψ(M)`, and a divisor identity
`constConorm K' hM D_k + [pointPlace hM ψ] = ℓ • B' + div z'` in `DoubleField k K' M`,
for every place `R₀ : Place k M` there exist `B_k : Divisor k M` and `u : Mˣ` with
`D_k + [R₀] = ℓ • B_k + div u`. -/
theorem exists_specDiv_of_doubleField_eq (hM : IsFunctionField k M) [IsDomain (K' ⊗[k] M)]
    (ψ : M →ₐ[k] K') (halg : Algebra.IsAlgebraic ψ.fieldRange K') (ℓ : ℕ)
    (D_k : Divisor k M) (B' : Divisor K' (DoubleField k K' M))
    (z' : (DoubleField k K' M)ˣ) (R₀ : Place k M)
    (hEq : constConorm K' hM D_k + WeilDivisor.ofPoint (pointPlace hM ψ) =
      ℓ • B' + Divisor.principal (isFunctionField_doubleField (K := K') hM) z') :
    ∃ (B_k : Divisor k M) (u : Mˣ),
      D_k + WeilDivisor.ofPoint R₀ = ℓ • B_k + Divisor.principal hM u := by
  classical
  obtain ⟨num, den, _, hdiv_z⟩ := IsFractionRing.div_surjective (A := K' ⊗[k] M) z'.1
  let eM := Module.Basis.ofVectorSpace k M
  obtain ⟨cNum, hcNum⟩ := exists_finsupp_tmul_basis (M := K') eM num
  obtain ⟨cDen, hcDen⟩ := exists_finsupp_tmul_basis (M := K') eM den
  obtain ⟨sM, hsM_tr, hsM_sep⟩ := hM.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ : Algebra.IsSeparable k⟮sM⟯ M := hsM_sep
  let _ : FiniteDimensional k⟮sM⟯ M := hM.finiteDimensional_adjoin hsM_tr
  let bM := Module.finBasis k⟮sM⟯ M
  let ncSupp : Finset (Place K' (DoubleField k K' M)) :=
    B'.support.filter fun Q ↦ Q ∉ Set.range (constPlace K' hM)
  have hnc_hom : ∀ Q : ncSupp, ∃ φ : M →ₐ[k] K', Q.1 = pointPlace hM φ := fun Q ↦
    exists_algHom_of_nonConstPlace hM (Finset.mem_filter.mp Q.2).2
  choose φQ hφQ using hnc_hom
  let T : Finset K' :=
    (cNum.support.image cNum) ∪ (cDen.support.image cDen) ∪
      ncSupp.attach.biUnion fun Q ↦
        insert (φQ Q sM) (Finset.univ.image fun i ↦ φQ Q (bM i))
  let Nsub0 : IntermediateField ψ.fieldRange K' :=
    IntermediateField.adjoin ψ.fieldRange (T : Set K')
  let Nsub : IntermediateField k K' := Nsub0.restrictScalars k
  have _ : FiniteDimensional ψ.fieldRange Nsub0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ (halg.isAlgebraic x).isIntegral
  let eψ : M ≃ₐ[k] ψ.fieldRange := AlgEquiv.ofInjectiveField ψ
  let ι_M : M →ₐ[k] Nsub :=
    { toRingHom := ψ.toRingHom.codRestrict Nsub.toSubring fun x ↦
        IntermediateField.algebraMap_mem Nsub0 ⟨ψ x, x, rfl⟩
      commutes' := fun c ↦ Subtype.ext (ψ.commutes c) }
  let ι : Nsub →ₐ[k] K' := Nsub.val
  have hι_comp : ι.comp ι_M = ψ := AlgHom.ext fun _ ↦ rfl
  have hN : IsFunctionField k Nsub := by
    let _ : Algebra M Nsub := ι_M.toRingHom.toAlgebra
    have _ : IsScalarTower k M Nsub := IsScalarTower.of_algebraMap_eq fun c ↦ (ι_M.commutes c).symm
    have _ : FiniteDimensional M Nsub := by
      let b0 := Module.finBasis ψ.fieldRange Nsub0
      let g : (Fin (Module.finrank ψ.fieldRange Nsub0) → M) →ₗ[M] Nsub :=
        { toFun := fun v ↦ ∑ i, ι_M (v i) * ⟨(b0 i).1, (b0 i).2⟩
          map_add' := fun v w ↦ by
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
            change ∑ i, ι_M a * ι_M (v i) * _ = ι_M a * ∑ i, ι_M (v i) * _
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ }
      refine Module.Finite.of_surjective g fun x ↦ ?_
      let x0 : Nsub0 := ⟨x.1, x.2⟩
      refine ⟨fun i ↦ eψ.symm (b0.repr x0 i), Subtype.ext ?_⟩
      have hx0 := congrArg Nsub0.val (b0.sum_repr x0)
      rw [map_sum Nsub0.val] at hx0
      change Nsub.val (∑ i, ι_M (eψ.symm (b0.repr x0 i)) * ⟨(b0 i).1, (b0 i).2⟩) = Nsub0.val x0
      rw [← hx0, map_sum Nsub.val]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ψ (eψ.symm (b0.repr x0 i)) * (b0 i).1 = (b0.repr x0 i).1 * (b0 i).1
      have heq : ψ (eψ.symm (b0.repr x0 i)) = (b0.repr x0 i).1 :=
        congrArg Subtype.val (eψ.apply_symm_apply (b0.repr x0 i))
      rw [heq]
    exact hM.finite_extension
  have _ : IsDomain (Nsub ⊗[k] M) := isDomain_tensorProduct_of_isAlgClosed (K := Nsub) hM
  have _ : IsDomain (M ⊗[k] Nsub) := isDomain_tensorProduct_of_isAlgClosed (K := M) hN
  have hmemN_T : ∀ a ∈ T, a ∈ Nsub := fun a ha ↦ IntermediateField.subset_adjoin _ _ ha
  have hlift_ten : ∀ (c : _ →₀ K'), (∀ i ∈ c.support, c i ∈ Nsub) →
      ∃ r : Nsub ⊗[k] M, Algebra.TensorProduct.map ι (AlgHom.id k M) r =
        c.sum fun i a ↦ a ⊗ₜ[k] eM i := fun c hc ↦ by
    refine ⟨∑ i ∈ c.support.attach, (⟨c i.1, hc i.1 i.2⟩ : Nsub) ⊗ₜ[k] eM i.1, ?_⟩
    rw [map_sum, Finsupp.sum]
    conv_rhs => rw [← Finset.sum_attach c.support]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  obtain ⟨numN, hnumN⟩ := hlift_ten cNum fun i hi ↦ hmemN_T (cNum i) <|
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem cNum hi))
  obtain ⟨denN, hdenN⟩ := hlift_ten cDen fun i hi ↦ hmemN_T (cDen i) <|
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem cDen hi))
  have hφQ_mem : ∀ (Q : ncSupp) (x : M), φQ Q x ∈ Nsub := fun Q x ↦ by
    have hsM_in : φQ Q sM ∈ Nsub := hmemN_T (φQ Q sM) <| Finset.mem_union_right _ <|
      Finset.mem_biUnion.mpr ⟨Q, Finset.mem_attach _ Q, Finset.mem_insert_self _ _⟩
    have hbM_in : ∀ i, φQ Q (bM i) ∈ Nsub := fun i ↦ hmemN_T (φQ Q (bM i)) <|
      Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨Q, Finset.mem_attach _ Q,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    have hbase : ∀ c : k⟮sM⟯, φQ Q (c : M) ∈ Nsub := fun c ↦ by
      have hsub : k⟮sM⟯ ≤ IntermediateField.comap (φQ Q) Nsub := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hsM_in
      exact hsub c.2
    rw [← bM.sum_repr x, map_sum]
    refine sum_mem fun i _ ↦ ?_
    change φQ Q ((bM.repr x i : M) * bM i) ∈ Nsub
    rw [map_mul]; exact mul_mem (hbase (bM.repr x i)) (hbM_in i)
  let ρQ (Q : ncSupp) : M →ₐ[k] Nsub :=
    { toRingHom := (φQ Q).toRingHom.codRestrict Nsub.toSubring (hφQ_mem Q)
      commutes' := fun c ↦ Subtype.ext ((φQ Q).commutes c) }
  have hι_ρQ : ∀ Q : ncSupp, ι.comp (ρQ Q) = φQ Q := fun _ ↦ AlgHom.ext fun _ ↦ rfl
  exact exists_specDiv_of_doubleField_eq_aux hM hN ψ ι ι_M hι_comp sM hsM_tr ℓ D_k B' z' R₀ hEq
    num den hdiv_z numN denN (hnumN.trans hcNum.symm) (hdenN.trans hcDen.symm)
    ncSupp (fun _ ↦ Finset.mem_filter) φQ hφQ ρQ hι_ρQ

end SpecializationStep

end PaperLib.AlgebraicGeometry.Cohomology.Etale
