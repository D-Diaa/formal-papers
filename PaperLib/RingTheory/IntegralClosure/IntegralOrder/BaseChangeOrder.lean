module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import PaperLib.RingTheory.IntegralOrder.Matrix
import PaperLib.RingTheory.IntegralOrder.RightOrder
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Norm-One Units, Local–Global Equality, and Maximal Order Base Change

Local–global criteria for units, lattices, and maximal orders in central simple algebras over
Dedekind domains and `ℚ` (proved under standard Lean axioms):

## Main definitions
* `PaperLib.IntegralOrder.adicCompletionTensorAlgEquiv`: canonical
  `(v.adicCompletionIntegers K)`-algebra isomorphism
  `(v.adicCompletionIntegers K) ⊗[R] B ≃ₐ[v.adicCompletionIntegers K] (v.adicCompletion K) ⊗[K] B`.
* `PaperLib.IntegralOrder.localBaseChangeOrder`: the local base-change order
  `Λ_v ⊆ (v.adicCompletion K) ⊗[K] B` over `v.adicCompletionIntegers K`.

## Main results
* `PaperLib.IntegralOrder.isUnit_of_mem_order_of_reducedNorm_one`: an element of an `R`-order over
  an integrally closed domain `R` with reduced norm `1` is a unit of the order.
* `PaperLib.IntegralOrder.eq_of_baseChange_eq_rat`: local–global equality of `𝓞 ℚ`-submodules
  from equality of completed base changes at all finite places.
* `PaperLib.IntegralOrder.isOrder_localBaseChangeOrder`,
  `PaperLib.IntegralOrder.isMaximalOrder_localBaseChangeOrder`,
  `PaperLib.IntegralOrder.isMaximalOrder_baseChange_rat`: completion preserves orders and maximal
  orders.

## References
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §§11, 18.
-/

public section

open Polynomial Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped TensorProduct ValuativeRel IsLocalRing Pointwise

namespace PaperLib.IntegralOrder

/-! ### Part 1: Norm-one units in orders over integrally closed domains -/

section NormOneUnits

private theorem isIntegral_coeff_prod_X_sub_C {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (s : Multiset F) (hs : ∀ r ∈ s, IsIntegral R r) (k : ℕ) :
    IsIntegral R ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff k) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons a s ih =>
    have ha : IsIntegral R a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ r ∈ s, IsIntegral R r := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    have h1 : IsIntegral R (if k = 0 then (0 : F) else
        (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff (k - 1)) := by
      split_ifs
      · exact isIntegral_zero
      · exact ih hs' (k - 1)
    have h2 : IsIntegral R (a * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff k) :=
      ha.mul (ih hs' k)
    rcases k with _ | k
    · simpa using h2.neg
    · simpa using h1.sub h2

/-- Over any integrally closed domain `R` with fraction field `E` and any finite-dimensional
central simple `E`-algebra `B`, an element `y` of an `R`-order `Λ` satisfying
`reducedNorm E B y = 1` is a unit of `Λ`. -/
theorem isUnit_of_mem_order_of_reducedNorm_one
    {R E B : Type*} [CommRing R] [IsIntegrallyClosed R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [Ring B] [Algebra E B] [Algebra R B] [IsScalarTower R E B]
    [Algebra.IsCentral E B] [IsSimpleRing B] [FiniteDimensional E B]
    {Λ : Subalgebra R B} (hΛ : TauCeti.IntegralOrder.IsOrder E Λ)
    {y : B} (hy : y ∈ Λ) (hnorm : TauCeti.Algebra.reducedNorm E B y = 1) :
    IsUnit (⟨y, hy⟩ : Λ) := by
  obtain ⟨g, hg_mon, hgy⟩ := hΛ.isIntegral hy
  let p : E[X] := reducedCharpoly E y
  have hp_mon : p.Monic := TauCeti.Algebra.monic_reducedCharpoly E y
  have hmp_dvd_g : minpoly E y ∣ g.map (algebraMap R E) := by
    refine minpoly.dvd E y ?_
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hgy]
  let F := p.SplittingField
  have hp_splits : (p.map (algebraMap E F)).Splits := Polynomial.SplittingField.splits p
  have hp_prod : p.map (algebraMap E F) =
      ((p.map (algebraMap E F)).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have h1 := hp_splits.eq_prod_roots
    rw [(hp_mon.map (algebraMap E F)).leadingCoeff, map_one, one_mul] at h1
    exact h1
  have hroots_int : ∀ r ∈ (p.map (algebraMap E F)).roots, IsIntegral R r := by
    intro r hr
    have hr_p : (p.map (algebraMap E F)).IsRoot r :=
      (Polynomial.mem_roots (hp_mon.map (algebraMap E F)).ne_zero).mp hr
    have hr_mp : ((minpoly E y).map (algebraMap E F)).IsRoot r :=
      (TauCeti.Algebra.isRoot_reducedCharpoly_iff_isRoot_minpoly E y r).mp hr_p
    obtain ⟨q, hq⟩ := hmp_dvd_g
    have hr_g : ((g.map (algebraMap R E)).map (algebraMap E F)).IsRoot r := by
      rw [hq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hr_mp, zero_mul]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R E F] at hr_g
    exact ⟨g, hg_mon, by rw [Polynomial.eval₂_eq_eval_map]; exact hr_g⟩
  have hcoeff_mem : ∀ k : ℕ, ∃ c : R, algebraMap R E c = p.coeff k := by
    intro k
    have hk_F : IsIntegral R (algebraMap E F (p.coeff k)) := by
      rw [← Polynomial.coeff_map, hp_prod]
      exact isIntegral_coeff_prod_X_sub_C _ hroots_int k
    have hk_E : IsIntegral R (p.coeff k) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R E F)
        (algebraMap E F).injective).mp hk_F
    exact IsIntegrallyClosed.isIntegral_iff.mp hk_E
  choose c hc using hcoeff_mem
  let pR : R[X] := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hpR_map : pR.map (algebraMap R E) = p := by
    ext k
    rw [Polynomial.coeff_map]
    have hcoeff_pR : pR.coeff k = if k ∈ Finset.range (p.natDegree + 1) then c k else 0 := by
      dsimp only [pR]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [hcoeff_pR]
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · simp only [hk, ↓reduceIte]; exact hc k
    · simp only [hk, ↓reduceIte, map_zero]
      rw [Finset.mem_range] at hk
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hpR0 : pR.coeff 0 = (-1 : R) ^ TauCeti.Algebra.deg E B := by
    apply IsFractionRing.injective R E
    rw [← Polynomial.coeff_map, hpR_map, map_pow, map_neg, map_one]
    simp [p, hnorm]
  let yΛ : Λ := ⟨y, hy⟩
  have hpy : Polynomial.aeval yΛ pR = 0 := by
    apply Subtype.ext
    have h1 : Λ.val (Polynomial.aeval yΛ pR) = Polynomial.aeval y pR := by
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    have h2 : Polynomial.aeval y pR = Polynomial.aeval y p := by
      rw [← hpR_map, Polynomial.aeval_map_algebraMap]
    change Λ.val (Polynomial.aeval yΛ pR) = 0
    rw [h1, h2]
    exact TauCeti.Algebra.aeval_self_reducedCharpoly E y
  have hpR_decomp : pR = Polynomial.C (pR.coeff 0) + Polynomial.X * pR.divX :=
    (Polynomial.X_mul_divX_add pR).symm.trans (add_comm _ _)
  have heval : algebraMap R Λ (pR.coeff 0) + yΛ * Polynomial.aeval yΛ pR.divX = 0 := by
    have h1 := congrArg (Polynomial.aeval yΛ) hpR_decomp
    simpa only [hpy, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h1.symm
  have hy_mul : yΛ * Polynomial.aeval yΛ pR.divX = -algebraMap R Λ (pR.coeff 0) :=
    eq_neg_of_add_eq_zero_right heval
  have hcomm : yΛ * Polynomial.aeval yΛ pR.divX = Polynomial.aeval yΛ pR.divX * yΛ := by
    have h1 : Polynomial.aeval yΛ (Polynomial.X * pR.divX) =
        Polynomial.aeval yΛ (pR.divX * Polynomial.X) := by rw [mul_comm]
    simpa only [map_mul, Polynomial.aeval_X] using h1
  let s : R := -((-1 : R) ^ TauCeti.Algebra.deg E B)
  let invΛ : Λ := algebraMap R Λ s * Polynomial.aeval yΛ pR.divX
  have hs_mul : s * pR.coeff 0 = -1 := by
    rw [hpR0]
    dsimp only [s]
    rw [neg_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hmul_r : yΛ * invΛ = 1 := by
    dsimp only [invΛ]
    rw [← mul_assoc, ← Algebra.commutes s yΛ, mul_assoc, hy_mul, mul_neg, ← map_mul, hs_mul,
      map_neg, map_one, neg_neg]
  have hmul_l : invΛ * yΛ = 1 := by
    dsimp only [invΛ]
    rw [mul_assoc, ← hcomm, hy_mul, mul_neg, ← map_mul, hs_mul, map_neg, map_one, neg_neg]
  exact isUnit_iff_exists.mpr ⟨invΛ, hmul_r, hmul_l⟩

end NormOneUnits

/-! ### Part 2: Local–global equality of `𝓞 ℚ`-submodules and base change of maximal orders -/

section LocalGlobalOrders

private theorem not_isField_ringOfIntegers_rat : ¬ IsField (𝓞 ℚ) := by
  intro hf
  have h2ne : (2 : 𝓞 ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg Rat.ringOfIntegersEquiv h
    norm_num at h1
  obtain ⟨u, hu⟩ := hf.mul_inv_cancel h2ne
  have h1 := congrArg Rat.ringOfIntegersEquiv hu
  simp only [map_mul, map_ofNat, map_one] at h1
  omega

/-- Local–global equality of `𝓞 ℚ`-submodules: if two `𝓞 ℚ`-submodules `I` and `J` of an
`𝓞 ℚ`-module `A` have equal base changes to `v.adicCompletionIntegers ℚ` at every finite place `v`
of `ℚ`, then `I = J`. -/
theorem eq_of_baseChange_eq_rat
    {A : Type*} [AddCommGroup A] [Module (𝓞 ℚ) A]
    {I J : Submodule (𝓞 ℚ) A}
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Submodule.baseChange (v.adicCompletionIntegers ℚ) I =
        Submodule.baseChange (v.adicCompletionIntegers ℚ) J) :
    I = J :=
  (TauCeti.eq_iff_forall_baseChange_adicCompletionIntegers_eq ℚ
    not_isField_ringOfIntegers_rat).mpr h

section CompletionTensorBridge

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable {B : Type*} [Ring B] [Algebra R B] [Algebra K B] [IsScalarTower R K B]

private noncomputable def adicCompletionTensorToFun
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (v.adicCompletionIntegers K) ⊗[R] B →ₐ[v.adicCompletionIntegers K]
      (v.adicCompletion K) ⊗[K] B :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := K) (S := v.adicCompletion K) (A := v.adicCompletion K)
      (B := B)).restrictScalars (v.adicCompletionIntegers K) |>.comp
      (IsScalarTower.toAlgHom (v.adicCompletionIntegers K)
        (v.adicCompletionIntegers K) (v.adicCompletion K)))
    ((Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K)
      (B := B)).restrictScalars R)
    (fun c b ↦ by
      change Commute (((c : v.adicCompletion K)) ⊗ₜ[K] (1 : B))
        ((1 : v.adicCompletion K) ⊗ₜ[K] b)
      rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, mul_one])

private noncomputable def adicCompletionTensorInvFun
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (v.adicCompletion K) ⊗[K] B →ₐ[v.adicCompletionIntegers K]
      (v.adicCompletionIntegers K) ⊗[R] B := by
  let incl : K →+* (v.adicCompletionIntegers K) ⊗[R] B :=
    (Algebra.TensorProduct.includeRight (R := R) (A := v.adicCompletionIntegers K)
      (B := B)).toRingHom.comp (algebraMap K B)
  let _ : Module K ((v.adicCompletionIntegers K) ⊗[R] B) :=
    { smul := fun k x ↦ incl k * x
      one_smul := fun x ↦ by change incl 1 * x = x; rw [map_one, one_mul]
      mul_smul := fun k₁ k₂ x ↦ by
        change incl (k₁ * k₂) * x = incl k₁ * (incl k₂ * x); rw [map_mul, mul_assoc]
      smul_zero := fun k ↦ mul_zero _
      smul_add := fun k x y ↦ mul_add _ _ _
      add_smul := fun k₁ k₂ x ↦ by
        change incl (k₁ + k₂) * x = incl k₁ * x + incl k₂ * x; rw [map_add, add_mul]
      zero_smul := fun x ↦ by change incl 0 * x = 0; rw [map_zero, zero_mul] }
  let _ : Algebra K ((v.adicCompletionIntegers K) ⊗[R] B) :=
    Algebra.ofModule
      (h₁ := fun k x y ↦ by
        change (incl k * x) * y = incl k * (x * y)
        rw [mul_assoc])
      (h₂ := fun k x y ↦ by
        change x * (incl k * y) = incl k * (x * y)
        have hcomm_incl : ∀ z : (v.adicCompletionIntegers K) ⊗[R] B, incl k * z = z * incl k := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul c b =>
            change ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] algebraMap K B k) * (c ⊗ₜ[R] b) =
              (c ⊗ₜ[R] b) * ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] algebraMap K B k)
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, mul_one, Algebra.commutes]
          | add z₁ z₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
        rw [← mul_assoc, ← hcomm_incl x, mul_assoc])
  let f1 : v.adicCompletion K →ₐ[K] (v.adicCompletionIntegers K) ⊗[R] B :=
    { toRingHom :=
        (Algebra.TensorProduct.map (AlgHom.id R (v.adicCompletionIntegers K))
          (IsScalarTower.toAlgHom R K B)).toRingHom.comp
          (v.adicCompletionIntegersTensorEquiv K).symm.toRingHom
      commutes' := fun k ↦ by
        have hk : (v.adicCompletionIntegersTensorEquiv K).symm (algebraMap K _ k) =
            (1 : v.adicCompletionIntegers K) ⊗ₜ[R] k := by
          apply (v.adicCompletionIntegersTensorEquiv K).injective
          simp [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersTensorEquiv_tmul]
        change (Algebra.TensorProduct.map (AlgHom.id R _) (IsScalarTower.toAlgHom R K B))
          ((v.adicCompletionIntegersTensorEquiv K).symm (algebraMap K _ k)) = incl k * 1
        rw [hk, mul_one]
        simp [incl] }
  let f2 : B →ₐ[K] (v.adicCompletionIntegers K) ⊗[R] B :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := v.adicCompletionIntegers K)
        (B := B)).toRingHom
      commutes' := fun k ↦ by
        change incl k = incl k * 1
        rw [mul_one] }
  have hcomm : ∀ x y, Commute (f1 x) (f2 y) := by
    intro x y
    obtain ⟨t, rfl⟩ := (v.adicCompletionIntegersTensorEquiv K).surjective x
    change Commute
      ((Algebra.TensorProduct.map (AlgHom.id R _) (IsScalarTower.toAlgHom R K B))
        ((v.adicCompletionIntegersTensorEquiv K).symm
          ((v.adicCompletionIntegersTensorEquiv K) t)))
      ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] y)
    rw [AlgEquiv.symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | tmul c k =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom']
      rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add]
      exact ih₁.add_left ih₂
  let g : (v.adicCompletion K) ⊗[K] B →ₐ[K] (v.adicCompletionIntegers K) ⊗[R] B :=
    Algebra.TensorProduct.lift f1 f2 hcomm
  refine { toRingHom := g.toRingHom, commutes' := fun c ↦ ?_ }
  change g (((c : v.adicCompletion K)) ⊗ₜ[K] (1 : B)) = c ⊗ₜ[R] (1 : B)
  simp only [g, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  change (Algebra.TensorProduct.map (AlgHom.id R _) (IsScalarTower.toAlgHom R K B))
    ((v.adicCompletionIntegersTensorEquiv K).symm (c : v.adicCompletion K)) = c ⊗ₜ[R] (1 : B)
  have hc : (v.adicCompletionIntegersTensorEquiv K).symm (c : v.adicCompletion K) =
      c ⊗ₜ[R] (1 : K) := by
    apply (v.adicCompletionIntegersTensorEquiv K).injective
    simp [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersTensorEquiv_tmul]
  rw [hc]
  simp

private theorem adicCompletionTensorToFun_tmul
    (v : IsDedekindDomain.HeightOneSpectrum R) (c : v.adicCompletionIntegers K) (b : B) :
    adicCompletionTensorToFun K v (c ⊗ₜ[R] b) = (c : v.adicCompletion K) ⊗ₜ[K] b := by
  simp [adicCompletionTensorToFun, Algebra.TensorProduct.tmul_mul_tmul]

private theorem adicCompletionTensorInvFun_tmul_equiv
    (v : IsDedekindDomain.HeightOneSpectrum R) (c : v.adicCompletionIntegers K) (k : K) (b : B) :
    adicCompletionTensorInvFun K v
      ((v.adicCompletionIntegersTensorEquiv K (c ⊗ₜ[R] k)) ⊗ₜ[K] b) =
      c ⊗ₜ[R] (algebraMap K B k * b) := by
  change (Algebra.TensorProduct.map (AlgHom.id R _) (IsScalarTower.toAlgHom R K B))
      ((v.adicCompletionIntegersTensorEquiv K).symm
        (v.adicCompletionIntegersTensorEquiv K (c ⊗ₜ[R] k))) *
      ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] b) = c ⊗ₜ[R] (algebraMap K B k * b)
  rw [AlgEquiv.symm_apply_apply]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Canonical `(v.adicCompletionIntegers K)`-algebra isomorphism identifying
`(v.adicCompletionIntegers K) ⊗[R] B` with `(v.adicCompletion K) ⊗[K] B` via
`c ⊗ₜ b ↦ (c : v.adicCompletion K) ⊗ₜ b`. -/
noncomputable def adicCompletionTensorAlgEquiv
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (v.adicCompletionIntegers K) ⊗[R] B ≃ₐ[v.adicCompletionIntegers K]
      (v.adicCompletion K) ⊗[K] B :=
  AlgEquiv.ofAlgHom (adicCompletionTensorToFun K v) (adicCompletionTensorInvFun K v)
    (AlgHom.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x b =>
        obtain ⟨t, rfl⟩ := (v.adicCompletionIntegersTensorEquiv K).surjective x
        induction t using TensorProduct.inductionOn with
        | tmul c k =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply]
          rw [adicCompletionTensorInvFun_tmul_equiv, adicCompletionTensorToFun_tmul,
            IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersTensorEquiv_tmul,
            ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_comm]
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [map_add, TensorProduct.add_tmul] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂]
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂])
    (AlgHom.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c b =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, adicCompletionTensorToFun_tmul]
        have hc : (c : v.adicCompletion K) =
            v.adicCompletionIntegersTensorEquiv K (c ⊗ₜ[R] (1 : K)) := by
          simp [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersTensorEquiv_tmul]
        rw [hc, adicCompletionTensorInvFun_tmul_equiv, map_one, one_mul]
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂])

/-- Explicit formula for `adicCompletionTensorAlgEquiv` on elementary tensors. -/
@[simp]
theorem adicCompletionTensorAlgEquiv_tmul
    (v : IsDedekindDomain.HeightOneSpectrum R) (c : v.adicCompletionIntegers K) (b : B) :
    adicCompletionTensorAlgEquiv K v (c ⊗ₜ[R] b) = (c : v.adicCompletion K) ⊗ₜ[K] b :=
  adicCompletionTensorToFun_tmul K v c b

/-- Explicit formula for the inverse of `adicCompletionTensorAlgEquiv` on integral elementary
tensors. -/
@[simp]
theorem adicCompletionTensorAlgEquiv_symm_tmul
    (v : IsDedekindDomain.HeightOneSpectrum R) (c : v.adicCompletionIntegers K) (b : B) :
    (adicCompletionTensorAlgEquiv K v).symm ((c : v.adicCompletion K) ⊗ₜ[K] b) = c ⊗ₜ[R] b := by
  apply (adicCompletionTensorAlgEquiv K v).injective
  simp

/-- The local base-change order `Λ_v ⊆ (v.adicCompletion K) ⊗[K] B` over
`v.adicCompletionIntegers K`, obtained by transporting `Subalgebra.baseChange` along
`adicCompletionTensorAlgEquiv`.

Note: at `K = ℚ`, the ambient tensor product uses
`HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v`, which is propositionally equal to but
not definitionally equal to `DivisionRing.toRatAlgebra`. Callers writing
`(v.adicCompletion ℚ) ⊗[ℚ] A` alongside `localBaseChangeOrder ℚ v Λ` should use
`attribute [local instance low] DivisionRing.toRatAlgebra` or a local `instAlgebraAdicCompletion`
instance. -/
noncomputable def localBaseChangeOrder
    (v : IsDedekindDomain.HeightOneSpectrum R) (Λ : Subalgebra R B) :
    Subalgebra (v.adicCompletionIntegers K) ((v.adicCompletion K) ⊗[K] B) :=
  (Subalgebra.baseChange (v.adicCompletionIntegers K) Λ).map
    (adicCompletionTensorAlgEquiv K v).toAlgHom

/-- Membership in `localBaseChangeOrder` characterized via `adicCompletionTensorAlgEquiv`. -/
theorem mem_localBaseChangeOrder_iff
    (v : IsDedekindDomain.HeightOneSpectrum R) (Λ : Subalgebra R B)
    (y : (v.adicCompletion K) ⊗[K] B) :
    y ∈ localBaseChangeOrder K v Λ ↔
      (adicCompletionTensorAlgEquiv K v).symm y ∈
        Subalgebra.baseChange (v.adicCompletionIntegers K) Λ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hx
    exact ⟨(adicCompletionTensorAlgEquiv K v).symm y, hx, by simp⟩

/-- Membership of an elementary tensor `1 ⊗ₜ x` in `localBaseChangeOrder`. -/
@[simp]
theorem tmul_mem_localBaseChangeOrder_iff
    (v : IsDedekindDomain.HeightOneSpectrum R) (Λ : Subalgebra R B) (x : B) :
    ((1 : v.adicCompletion K) ⊗ₜ[K] x) ∈ localBaseChangeOrder K v Λ ↔
      ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) ∈
        Subalgebra.baseChange (v.adicCompletionIntegers K) Λ := by
  rw [mem_localBaseChangeOrder_iff]
  have h1 : (1 : v.adicCompletion K) = ((1 : v.adicCompletionIntegers K) : v.adicCompletion K) :=
    rfl
  rw [h1, adicCompletionTensorAlgEquiv_symm_tmul]

/-- Congruence membership of `(1 ⊗ₜ x) - 1` modulo `I • localBaseChangeOrder` matches
`I • Subalgebra.baseChange`. -/
theorem tmul_sub_one_mem_pow_smul_localBaseChangeOrder_iff
    (v : IsDedekindDomain.HeightOneSpectrum R) (Λ : Subalgebra R B)
    (I : Ideal (v.adicCompletionIntegers K)) (x : B) :
    ((1 : v.adicCompletion K) ⊗ₜ[K] x) - 1 ∈
        I • Subalgebra.toSubmodule (localBaseChangeOrder K v Λ) ↔
      ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) - 1 ∈
        I • Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers K) Λ) := by
  let e := (adicCompletionTensorAlgEquiv K (B := B) v).toLinearEquiv
  have hsub : Subalgebra.toSubmodule (localBaseChangeOrder K v Λ) =
      (Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers K) Λ)).map
        e.toLinearMap := by
    ext y
    rw [Subalgebra.mem_toSubmodule, mem_localBaseChangeOrder_iff, Submodule.mem_map]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, by simp⟩,
      fun ⟨z, hz, hze⟩ ↦ by simpa [← hze, e] using hz⟩
  have hmap_smul : (I • Subalgebra.toSubmodule
        (Subalgebra.baseChange (v.adicCompletionIntegers K) Λ)).map e.toLinearMap =
      I • Subalgebra.toSubmodule (localBaseChangeOrder K v Λ) := by
    rw [Submodule.map_smul'' (R := v.adicCompletionIntegers K) (f := e.toLinearMap) I, ← hsub]
  rw [← hmap_smul]
  have heq : ((1 : v.adicCompletion K) ⊗ₜ[K] x) - 1 =
      e (((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) - 1) := by
    have h1 : (1 : v.adicCompletion K) = ((1 : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      rfl
    simp only [e, AlgEquiv.toLinearEquiv_apply, map_sub, map_one,
      adicCompletionTensorAlgEquiv_tmul, h1]
  rw [heq]
  exact ⟨fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩

/-- Completion base change preserves orders: if `Λ` is an `R`-order in `B`, then
`localBaseChangeOrder K v Λ` is a `(v.adicCompletionIntegers K)`-order in
`(v.adicCompletion K) ⊗[K] B`. -/
theorem isOrder_localBaseChangeOrder
    (v : IsDedekindDomain.HeightOneSpectrum R) {Λ : Subalgebra R B}
    (hΛ : TauCeti.IntegralOrder.IsOrder K Λ) :
    TauCeti.IntegralOrder.IsOrder (v.adicCompletion K) (localBaseChangeOrder K v Λ) := by
  classical
  rw [TauCeti.IntegralOrder.isOrder_iff]
  refine ⟨?_, ?_⟩
  · have : Module.Finite R Λ := hΛ.finite
    have hfg : (Submodule.baseChange (v.adicCompletionIntegers K) Λ.toSubmodule).FG := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Λ)
      rw [Submodule.baseChange_eq_span]
      refine ⟨s.image (fun a : Λ ↦ (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (a : B)), ?_⟩
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨a, _, rfl⟩
        exact Submodule.subset_span ⟨(a : B), a.prop, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨b, hb, rfl⟩
        have hb' : (⟨b, hb⟩ : Λ) ∈ Submodule.span R (s : Set Λ) := hs.symm ▸ Submodule.mem_top
        have hgen : ∀ a : Λ, a ∈ Submodule.span R (s : Set Λ) →
            (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (a : B) ∈
              Submodule.span (v.adicCompletionIntegers K)
                (s.image (fun x : Λ ↦ (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (x : B)) :
                  Set ((v.adicCompletionIntegers K) ⊗[R] B)) := by
          intro a ha
          induction ha using Submodule.span_induction with
          | mem x hx =>
            exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          | zero => simp
          | add x₁ x₂ _ _ ih₁ ih₂ =>
            simpa [TensorProduct.tmul_add] using Submodule.add_mem _ ih₁ ih₂
          | smul r x _ ih =>
            have hsm : (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (r • (x : B)) =
                (algebraMap R (v.adicCompletionIntegers K) r) •
                  ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] (x : B)) := by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
                smul_eq_mul, mul_one]
            rw [show (↑(r • x) : B) = r • (x : B) from rfl, hsm]
            exact Submodule.smul_mem _ _ ih
        exact hgen ⟨b, hb⟩ hb'
    have hfg' : (Subalgebra.toSubmodule (localBaseChangeOrder K v Λ)).FG := by
      have hmap : Subalgebra.toSubmodule (localBaseChangeOrder K v Λ) =
          (Submodule.baseChange (v.adicCompletionIntegers K) Λ.toSubmodule).map
            (adicCompletionTensorAlgEquiv K v).toLinearMap := by
        ext y
        rw [Subalgebra.mem_toSubmodule, mem_localBaseChangeOrder_iff, Submodule.mem_map]
        constructor
        · intro hy
          exact ⟨(adicCompletionTensorAlgEquiv K v).symm y,
            (Subalgebra.toSubmodule_baseChange (v.adicCompletionIntegers K) Λ) ▸ hy, by simp⟩
        · rintro ⟨x, hx, rfl⟩
          rw [← Subalgebra.toSubmodule_baseChange] at hx
          simpa using hx
      rw [hmap]
      exact hfg.map _
    exact Module.Finite.iff_fg.mpr hfg'
  · rw [eq_top_iff]
    intro y _
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ =>
      exact Submodule.add_mem _ (ih₁ Submodule.mem_top) (ih₂ Submodule.mem_top)
    | tmul c b =>
      have hb : b ∈ Submodule.span K (Λ : Set B) := hΛ.span_eq_top.symm ▸ Submodule.mem_top
      have hspan : ∀ x : B, x ∈ Submodule.span K (Λ : Set B) →
          c ⊗ₜ[K] x ∈ Submodule.span (v.adicCompletion K) (localBaseChangeOrder K v Λ : Set _) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem z hz =>
          have hmem : (1 : v.adicCompletion K) ⊗ₜ[K] z ∈ localBaseChangeOrder K v Λ := by
            rw [tmul_mem_localBaseChangeOrder_iff]
            exact Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hz
          rw [show c ⊗ₜ[K] z = c • ((1 : v.adicCompletion K) ⊗ₜ[K] z) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
          exact Submodule.smul_mem _ c (Submodule.subset_span hmem)
        | zero => simp
        | add z₁ z₂ _ _ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ ih₁ ih₂
        | smul k z _ ih =>
          rw [TensorProduct.tmul_smul, ← algebraMap_smul (v.adicCompletion K) k (c ⊗ₜ[K] z)]
          exact Submodule.smul_mem _ (algebraMap K (v.adicCompletion K) k) ih
      exact hspan b hb

/-- Completion preserves maximal orders over any non-field Dedekind domain `R`: if `Λ` is a
maximal `R`-order in a `K`-algebra `B`, then `localBaseChangeOrder K v Λ` is a maximal
`(v.adicCompletionIntegers K)`-order in `(v.adicCompletion K) ⊗[K] B` at every height-one prime
`v` of `R`. -/
theorem isMaximalOrder_localBaseChangeOrder
    (hR : ¬ IsField R)
    {Λ : Subalgebra R B} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder K Λ)
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.IntegralOrder.IsMaximalOrder (v.adicCompletion K) (localBaseChangeOrder K v Λ) := by
  classical
  refine ⟨isOrder_localBaseChangeOrder K v hΛ.isOrder, ?_⟩
  intro Γv hΓv hle
  let φ := adicCompletionTensorAlgEquiv K (B := B) v
  let Γv' : Subalgebra (v.adicCompletionIntegers K) ((v.adicCompletionIntegers K) ⊗[R] B) :=
    Γv.map φ.symm.toAlgHom
  have hle' : Subalgebra.baseChange (v.adicCompletionIntegers K) Λ ≤ Γv' := by
    intro z hz
    exact ⟨φ z, hle ⟨z, hz, rfl⟩, by simp⟩
  let L : ∀ w : HeightOneSpectrum R,
      Submodule (w.adicCompletionIntegers K) ((w.adicCompletionIntegers K) ⊗[R] B) :=
    fun w ↦ if hw : w = v then hw ▸ Γv'.toSubmodule
      else (Subalgebra.baseChange (w.adicCompletionIntegers K) Λ).toSubmodule
  let M : Submodule R B := TauCeti.glueCompletions K L
  have hone_M : (1 : B) ∈ M := by
    rw [TauCeti.mem_glueCompletions]
    intro w
    by_cases hw : w = v
    · subst hw
      simp only [L, ↓reduceDIte, Subalgebra.mem_toSubmodule]
      exact Γv'.one_mem
    · simp only [L, hw, ↓reduceDIte, Subalgebra.mem_toSubmodule]
      exact (Subalgebra.baseChange (w.adicCompletionIntegers K) Λ).one_mem
  let Γ : Subalgebra R B :=
    { carrier := (M : Set B)
      add_mem' := fun hx hy ↦ M.add_mem hx hy
      zero_mem' := M.zero_mem
      one_mem' := hone_M
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem r hone_M
      mul_mem' := fun {x y} hx hy ↦ by
        change x * y ∈ M
        change x ∈ M at hx; change y ∈ M at hy
        rw [TauCeti.mem_glueCompletions] at hx hy ⊢
        intro w
        specialize hx w; specialize hy w
        have htmul : (1 : w.adicCompletionIntegers K) ⊗ₜ[R] (x * y) =
            ((1 : w.adicCompletionIntegers K) ⊗ₜ[R] x) *
              ((1 : w.adicCompletionIntegers K) ⊗ₜ[R] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [htmul]
        by_cases hw : w = v
        · subst hw
          simp only [L, ↓reduceDIte, Subalgebra.mem_toSubmodule] at hx hy ⊢
          exact Γv'.mul_mem hx hy
        · simp only [L, hw, ↓reduceDIte, Subalgebra.mem_toSubmodule] at hx hy ⊢
          exact (Subalgebra.baseChange (w.adicCompletionIntegers K) Λ).mul_mem hx hy }
  have hΛleΓ : Λ ≤ Γ := by
    intro x hx
    change x ∈ M
    rw [TauCeti.mem_glueCompletions]
    intro w
    by_cases hw : w = v
    · subst hw
      simp only [L, ↓reduceDIte, Subalgebra.mem_toSubmodule]
      exact hle' (Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hx)
    · simp only [L, hw, ↓reduceDIte, Subalgebra.mem_toSubmodule]
      exact Submodule.tmul_mem_baseChange_of_mem (p := Λ.toSubmodule) 1 hx
  obtain ⟨π, hπ_mem, hπ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let πK : v.adicCompletion K := algebraMap R (v.adicCompletion K) π
  have hπ_lt : Valued.v πK < 1 := by
    have h1 : π ∈ v.asIdeal ^ 1 := by simpa using hπ_mem
    have h2 := (v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).mp h1
    exact lt_of_le_of_lt h2 (WithZero.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0))
  have hπ_ne_K : πK ≠ 0 := by
    intro h0
    apply hπ_ne
    have h1 : algebraMap K (v.adicCompletion K) (algebraMap R K π) = 0 := by
      rwa [← IsScalarTower.algebraMap_apply R K (v.adicCompletion K)]
    exact IsFractionRing.injective R K ((algebraMap K (v.adicCompletion K)).injective
      (by simpa using h1))
  have hclear_elem : ∀ y : (v.adicCompletion K) ⊗[K] B,
      ∃ m : ℕ, (algebraMap R (v.adicCompletionIntegers K) (π ^ m)) • y ∈
        localBaseChangeOrder K v Λ := by
    intro y
    have hy : y ∈ Submodule.span (v.adicCompletion K)
        (localBaseChangeOrder K v Λ : Set ((v.adicCompletion K) ⊗[K] B)) :=
      (isOrder_localBaseChangeOrder K v hΛ.isOrder).span_eq_top.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁⟩ := ih₁
      obtain ⟨m₂, hm₂⟩ := ih₂
      refine ⟨max m₁ m₂, ?_⟩
      rw [smul_add]
      refine (localBaseChangeOrder K v Λ).add_mem ?_ ?_
      · have hsplit : π ^ max m₁ m₂ = π ^ (max m₁ m₂ - m₁) * π ^ m₁ := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
        rw [hsplit, map_mul, mul_smul]
        exact Subalgebra.smul_mem _ hm₁ _
      · have hsplit : π ^ max m₁ m₂ = π ^ (max m₁ m₂ - m₂) * π ^ m₂ := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
        rw [hsplit, map_mul, mul_smul]
        exact Subalgebra.smul_mem _ hm₂ _
    | smul c x _ ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, Valued.v (πK ^ m₂ * c) ≤ 1 := by
        by_cases hc : c = 0
        · exact ⟨0, by simp [hc]⟩
        · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp
            ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion K))).mpr hπ_ne_K)
          obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.mp
            ((Valuation.ne_zero_iff (Valued.v (R := v.adicCompletion K))).mpr hc)
          have ha_lt : Multiplicative.toAdd a < 0 := by
            rw [← ha] at hπ_lt
            exact WithZero.coe_lt_coe.mp hπ_lt
          refine ⟨(Multiplicative.toAdd b).toNat, ?_⟩
          rw [map_mul, map_pow, ← ha, ← hb, ← WithZero.coe_pow, ← WithZero.coe_mul]
          change (↑(a ^ (Multiplicative.toAdd b).toNat * b) : WithZero (Multiplicative ℤ)) ≤
            ↑(1 : Multiplicative ℤ)
          rw [WithZero.coe_le_coe]
          change ((Multiplicative.toAdd b).toNat : ℤ) * Multiplicative.toAdd a +
            Multiplicative.toAdd b ≤ 0
          have hb_le : Multiplicative.toAdd b ≤ ((Multiplicative.toAdd b).toNat : ℤ) := by omega
          nlinarith
      refine ⟨m₂ + m₁, ?_⟩
      have hsc : (algebraMap R (v.adicCompletionIntegers K) (π ^ (m₂ + m₁))) • (c • x) =
          (⟨πK ^ m₂ * c, hm₂⟩ : v.adicCompletionIntegers K) •
            ((algebraMap R (v.adicCompletionIntegers K) (π ^ m₁)) • x) := by
        rw [pow_add, map_mul, mul_smul, smul_comm _ c]
        rw [← algebraMap_smul (v.adicCompletion K)
            (algebraMap R (v.adicCompletionIntegers K) (π ^ m₂)),
          ← algebraMap_smul (v.adicCompletion K) (⟨πK ^ m₂ * c, hm₂⟩ : v.adicCompletionIntegers K),
          smul_smul]
        congr 1
        change (algebraMap R (v.adicCompletion K) (π ^ m₂)) * c = πK ^ m₂ * c
        rw [map_pow]
      rw [hsc]
      exact Subalgebra.smul_mem _ hm₁ _
  have : Module.Finite (v.adicCompletionIntegers K) Γv := hΓv.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := v.adicCompletionIntegers K) (M := Γv)
  choose ms hms using fun g : Γv ↦ hclear_elem (g : (v.adicCompletion K) ⊗[K] B)
  let m : ℕ := s.sup ms
  have hm_clear : ∀ y ∈ Γv, (algebraMap R (v.adicCompletionIntegers K) (π ^ m)) • y ∈
      localBaseChangeOrder K v Λ := by
    intro y hy
    have hgen : ∀ g : Γv, g ∈ Submodule.span (v.adicCompletionIntegers K) (s : Set Γv) →
        (algebraMap R (v.adicCompletionIntegers K) (π ^ m)) •
            (g : (v.adicCompletion K) ⊗[K] B) ∈
          localBaseChangeOrder K v Λ := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        have hle_m : ms g ≤ m := Finset.le_sup hg
        have hsplit : π ^ m = π ^ (m - ms g) * π ^ (ms g) := by
          rw [← pow_add, Nat.sub_add_cancel hle_m]
        rw [hsplit, map_mul, mul_smul]
        exact Subalgebra.smul_mem _ (hms g) _
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        change (algebraMap R (v.adicCompletionIntegers K) (π ^ m)) •
            ((g₁ : (v.adicCompletion K) ⊗[K] B) + (g₂ : (v.adicCompletion K) ⊗[K] B)) ∈ _
        rw [smul_add]
        exact (localBaseChangeOrder K v Λ).add_mem ih₁ ih₂
      | smul r g _ ih =>
        change (algebraMap R (v.adicCompletionIntegers K) (π ^ m)) •
            (r • (g : (v.adicCompletion K) ⊗[K] B)) ∈ _
        rw [smul_comm]
        exact Subalgebra.smul_mem _ ih r
    exact hgen ⟨y, hy⟩ (hs.symm ▸ Submodule.mem_top)
  have hΓ_clear : ∀ x ∈ Γ, (π ^ m) • x ∈ Λ := by
    intro x hx
    have hxM : x ∈ M := hx
    rw [TauCeti.mem_glueCompletions] at hxM
    rw [← Subalgebra.mem_toSubmodule,
      ← TauCeti.glueCompletions_baseChange (K := K) hR Λ.toSubmodule,
      TauCeti.mem_glueCompletions]
    intro w
    have hsm : (1 : w.adicCompletionIntegers K) ⊗ₜ[R] ((π ^ m) • x) =
        (algebraMap R (w.adicCompletionIntegers K) (π ^ m)) •
          ((1 : w.adicCompletionIntegers K) ⊗ₜ[R] x) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
        smul_eq_mul, mul_one]
    rw [hsm]
    specialize hxM w
    by_cases hw : w = v
    · subst hw
      simp only [L, ↓reduceDIte, Subalgebra.mem_toSubmodule] at hxM
      obtain ⟨y, hy, hφy⟩ := hxM
      have hclear := hm_clear y hy
      rw [mem_localBaseChangeOrder_iff] at hclear
      rw [← Subalgebra.toSubmodule_baseChange, Subalgebra.mem_toSubmodule]
      have hφy' : (adicCompletionTensorAlgEquiv K (B := B) w).symm y =
          (1 : w.adicCompletionIntegers K) ⊗ₜ[R] x := hφy
      rw [← hφy']
      simpa only [map_smul] using hclear
    · simp only [L, hw, ↓reduceDIte, Subalgebra.mem_toSubmodule] at hxM
      rw [← Subalgebra.toSubmodule_baseChange, Subalgebra.mem_toSubmodule]
      exact Subalgebra.smul_mem _ hxM _
  have : Module.Finite R Λ := hΛ.isOrder.finite
  have : IsNoetherian R Λ := isNoetherian_of_isNoetherianRing_of_finite R Λ
  have : Module.Finite R Γ := by
    let f : Γ →ₗ[R] Λ :=
      { toFun := fun x ↦ ⟨(π ^ m) • (x : B), hΓ_clear x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun r x ↦ Subtype.ext (smul_comm _ _ _) }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have h1 : (π ^ m) • (x : B) = (π ^ m) • (y : B) := congrArg Subtype.val hxy
      have hne : (algebraMap R K (π ^ m)) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero m (fun h0 ↦ hπ_ne (IsFractionRing.injective R K (by simpa using h0)))
      rw [← algebraMap_smul K (π ^ m) (x : B), ← algebraMap_smul K (π ^ m) (y : B)] at h1
      exact smul_right_injective B hne h1
    exact Module.Finite.of_injective f hf_inj
  have hΓ_order : TauCeti.IntegralOrder.IsOrder K Γ := hΛ.isOrder.of_le hΛleΓ
  have hΓ_eq : Γ = Λ := le_antisymm (hΛ.eq_of_le hΓ_order hΛleΓ ▸ le_rfl) hΛleΓ
  have hspan_glue : Submodule.span K (M : Set B) = ⊤ := hΓ_order.span_eq_top
  have hbase := TauCeti.baseChange_glueCompletions (K := K) (L := L) hspan_glue v
  simp only [L, ↓reduceDIte] at hbase
  intro y hy
  have hy' : φ.symm y ∈ Γv'.toSubmodule := ⟨y, hy, rfl⟩
  rw [← hbase] at hy'
  have hMeq : M = Λ.toSubmodule := congrArg Subalgebra.toSubmodule hΓ_eq
  rw [show TauCeti.glueCompletions K L = M from rfl, hMeq] at hy'
  exact (mem_localBaseChangeOrder_iff K v Λ y).mpr hy'

end CompletionTensorBridge

/-- Completion preserves maximal orders over `𝓞 ℚ`: if `Λ` is a maximal `𝓞 ℚ`-order in a
`ℚ`-algebra `A`, then `localBaseChangeOrder ℚ v Λ` is a maximal `(v.adicCompletionIntegers ℚ)`-order
in `(v.adicCompletion ℚ) ⊗[ℚ] A` at every finite place `v`.

Note: at `K = ℚ`, `localBaseChangeOrder ℚ v Λ` uses
`HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v`, which is propositionally equal to but
not definitionally equal to `DivisionRing.toRatAlgebra`. Callers writing
`(v.adicCompletion ℚ) ⊗[ℚ] A` alongside `localBaseChangeOrder ℚ v Λ` should use
`attribute [local instance low] DivisionRing.toRatAlgebra` or a local `instAlgebraAdicCompletion`
instance. -/
theorem isMaximalOrder_baseChange_rat
    {A : Type*} [Ring A] [Algebra ℚ A]
    {Λ : Subalgebra (𝓞 ℚ) A} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    TauCeti.IntegralOrder.IsMaximalOrder (v.adicCompletion ℚ) (localBaseChangeOrder ℚ v Λ) :=
  isMaximalOrder_localBaseChangeOrder ℚ not_isField_ringOfIntegers_rat hΛ v

end LocalGlobalOrders

end PaperLib.IntegralOrder
