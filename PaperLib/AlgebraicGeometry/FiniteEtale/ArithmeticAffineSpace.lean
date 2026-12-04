module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ExactBaseChange

import PaperLib.AlgebraicGeometry.FiniteEtale.RatFuncDescent
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.RingTheory.Etale.Discriminant
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Triviality of the Étale Fundamental Group of `Spec ℤ` and Arithmetic Affine Spaces `𝔸ⁿ_ℤ`

Unconditional proof under standard Lean axioms that `Spec ℤ` and every arithmetic affine space
`𝔸ⁿ_ℤ = Spec ℤ[t₁, …, tₙ]` (`n : ℕ`) have trivial étale fundamental group:

1. **Minkowski's theorem for `Spec ℤ`** (`bijective_algebraMap_of_etale_domain_int`): every finite
   étale integral domain `B` over `ℤ` has fraction field `K` a number field with `B ≃ₐ[ℤ] 𝓞 K`,
   unit discriminant by `TauCeti.Algebra.etale_iff_isUnit_discr`, hence `[K : ℚ] = 1` by
   `NumberField.abs_discr_gt_two`, so `ℤ → B` is bijective.
2. **Affine line `𝔸¹_K` in characteristic zero**
   (`bijective_algebraMap_of_etale_domain_polynomial_of_isAlgClosed`): over an algebraically closed
   field `K` of characteristic zero, every finite étale domain `B` over `K[X]` has fraction field
   `F / K(X)` unramified at all finite places and automatically tamely ramified at `∞`; the
   Riemann–Hurwitz formula `TauCeti.hurwitz_genus_formula_ratFunc` yields
   `-2 ≤ 2g - 2 = -d - r_∞ ≤ -d - 1`, forcing `d = 1` and bijectivity of `K[X] → B`.
3. **Polynomial-ring descent** (`bijective_algebraMap_of_etale_domain_polynomial`): if `R` is an
   integrally closed domain of characteristic zero admitting no nontrivial finite étale domain
   extensions, then neither does `Polynomial R`. Base change to `Ω[X]` (`Ω = AlgebraicClosure
   (FractionRing R)`) and Step 2 embed `B ↪ Ω[X]`; constant-field descent in `RatFunc Ω / RatFunc
   (FractionRing R)` (`exists_constant_subextension_of_separable_ratFunc`) together with
   coefficientwise integrality identifies `B ≃ₐ[R[X]] A₀[X]` for `A₀ = integralClosure R L₀`;
   specialization at `X = 0` shows `A₀` is finite étale over `R`, whence `A₀ = R` and `B = R[X]`.
4. **Arithmetic affine spaces `𝔸ⁿ_ℤ`** (`bijective_algebraMap_of_etale_domain_mvPolynomialInt`,
   `isIso_of_isConnected_specMvPolynomialInt`, `subsingleton_aut_fiber_specMvPolynomialInt`,
   `autFiberSpecMvPolynomialIntContinuousMulEquivPUnit`, `isIso_of_isConnected_specInt`,
   `subsingleton_aut_fiber_specInt`, `integralClosure_mvPolynomialInt_eq_bot`): induction on
   `n : ℕ` via `MvPolynomial.finSuccEquiv` and connected-spectrum idempotent triviality imply every
   connected finite étale covering of `Spec ℤ[t₁, …, tₙ]` (and in particular `Spec ℤ`) is an
   isomorphism, so `π₁(Spec ℤ[t₁, …, tₙ], s)` is trivial.

## Main declarations

* `AlgebraicGeometry.FiniteEtale.bijective_algebraMap_of_etale_domain_int`
* `AlgebraicGeometry.FiniteEtale.bijective_algebraMap_of_etale_domain_polynomial_of_isAlgClosed`
* `AlgebraicGeometry.FiniteEtale.bijective_algebraMap_of_etale_domain_polynomial`
* `AlgebraicGeometry.FiniteEtale.bijective_algebraMap_of_etale_domain_mvPolynomialInt`
* `AlgebraicGeometry.FiniteEtale.isIso_of_isConnected_specMvPolynomialInt`
* `AlgebraicGeometry.FiniteEtale.subsingleton_aut_fiber_specMvPolynomialInt`
* `AlgebraicGeometry.FiniteEtale.autFiberSpecMvPolynomialIntContinuousMulEquivPUnit`
* `AlgebraicGeometry.FiniteEtale.isIso_of_isConnected_specInt`
* `AlgebraicGeometry.FiniteEtale.subsingleton_aut_fiber_specInt`
* `AlgebraicGeometry.FiniteEtale.integralClosure_mvPolynomialInt_eq_bot`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open TauCeti TauCeti.FiniteEtaleScheme
open scoped TensorProduct NumberField nonZeroDivisors

universe u

namespace AlgebraicGeometry.FiniteEtale

/-! ### 0. Shared Algebraic Helpers -/

section Helpers

private lemma finiteDimensional_of_isFractionRing_of_moduleFinite
    {R S K L : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [Algebra S L] [Algebra R L] [Algebra K L]
    [IsScalarTower R S L] [IsScalarTower R K L] [IsFractionRing R K] [IsFractionRing S L]
    [Module.IsTorsionFree R S] [Module.Finite R S] :
    FiniteDimensional K L := by
  obtain ⟨_, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  exact Module.finite_def.mpr <|
    (span_eq_top_localization_localization K R⁰ L hs) ▸ Submodule.fg_span (Set.toFinite _)

private noncomputable def algEquivIntegralClosure
    {R B : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] :
    B ≃ₐ[R] integralClosure R (FractionRing B) := by
  have : IsIntegrallyClosed B := TauCeti.Algebra.Etale.isIntegrallyClosed R B
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  let toIC : B →ₐ[R] integralClosure R (FractionRing B) :=
    (IsScalarTower.toAlgHom R B (FractionRing B)).codRestrict (integralClosure R (FractionRing B))
      fun b ↦ (Algebra.IsIntegral.isIntegral (R := R) b).map (IsScalarTower.toAlgHom R B _)
  refine AlgEquiv.ofBijective toIC ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · exact IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val hxy)
  · have hxB : _root_.IsIntegral B (x : FractionRing B) := x.2.tower_top
    obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp ‹IsIntegrallyClosed B› hxB
    exact ⟨b, Subtype.ext hb⟩

private lemma bijective_algebraMap_of_finrank_eq_one
    {R B K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    [Field K] [Field L] [Algebra R K] [Algebra B L] [Algebra R L] [Algebra K L]
    [IsScalarTower R B L] [IsScalarTower R K L] [IsFractionRing R K] [IsFractionRing B L]
    [FiniteDimensional K L] (hfin : Module.finrank K L = 1) :
    Function.Bijective (algebraMap R B) := by
  have hinj : Function.Injective (algebraMap R B) := FaithfulSMul.algebraMap_injective R B
  refine ⟨hinj, fun b ↦ ?_⟩
  have hKL_surj : Function.Surjective (algebraMap K L) := by
    have h1 : Module.finrank K (Algebra.linearMap K L).range = 1 := by
      rw [LinearMap.finrank_range_of_inj (algebraMap K L).injective, Module.finrank_self]
    have htop : (Algebra.linearMap K L).range = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h1.trans hfin.symm)
    intro y
    have hy : y ∈ (Algebra.linearMap K L).range := by rw [htop]; trivial
    exact hy
  obtain ⟨k, hk⟩ := hKL_surj (algebraMap B L b)
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hb_int : _root_.IsIntegral R (algebraMap B L b) :=
    (Algebra.IsIntegral.isIntegral (R := R) b).map (IsScalarTower.toAlgHom R B L)
  have hk_int : _root_.IsIntegral R k := by
    obtain ⟨P, hPmon, hPeval⟩ := hb_int
    refine ⟨P, hPmon, ?_⟩
    apply (algebraMap K L).injective
    rw [map_zero]
    have hhom := Polynomial.hom_eval₂ P (algebraMap R K) (algebraMap K L) k
    have heq : (algebraMap K L).comp (algebraMap R K) = algebraMap R L :=
      (IsScalarTower.algebraMap_eq R K L).symm
    rw [heq, hk] at hhom
    exact hhom.trans hPeval
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed R› hk_int
  refine ⟨r, IsFractionRing.injective B L ?_⟩
  rw [← IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply R K L, hr, hk]

private lemma injective_algHom_of_isIntegral_domain
    {R B S : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [CommRing S]
    [Algebra R B] [Algebra.IsIntegral R B] [Algebra R S]
    (φ : B →ₐ[R] S) (hRS : Function.Injective (algebraMap R S)) :
    Function.Injective φ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  let P_set : Set ℕ :=
    {n | ∃ p : Polynomial R, p ≠ 0 ∧ p.natDegree = n ∧ Polynomial.aeval b p = 0}
  have hne : P_set.Nonempty := by
    obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    exact ⟨p.natDegree, p, hp_mon.ne_zero, rfl, hp_eval⟩
  let n₀ := Nat.find hne
  obtain ⟨p, hp0, hpdeg, hpeval⟩ := Nat.find_spec hne
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
    have hqeval : Polynomial.aeval b q = 0 := by
      rw [map_mul, Polynomial.aeval_X] at hpeval
      exact (mul_eq_zero.mp hpeval).resolve_left hb0
    have hqdeg : q.natDegree < n₀ := by
      have h1 : (Polynomial.X * q).natDegree = q.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X, add_comm]
      omega
    exact Nat.find_min hne hqdeg ⟨q, hq0, rfl, hqeval⟩
  have hφ_eval : Polynomial.eval₂ (algebraMap R S) (φ b) p = 0 := by
    have h1 := Polynomial.hom_eval₂ p (algebraMap R B) φ.toRingHom b
    have h2 : φ.toRingHom.comp (algebraMap R B) = algebraMap R S := by
      ext r; exact φ.commutes r
    rw [h2] at h1
    change Polynomial.eval₂ (algebraMap R B) b p = 0 at hpeval
    rw [hpeval, map_zero] at h1
    exact h1.symm
  rw [hb, Polynomial.eval₂_at_zero] at hφ_eval
  exact hc0 (hRS (hφ_eval.trans (map_zero _).symm))

/-- The canonical `R`-algebra equivalence `R[X] / ⟨X⟩ ≃ₐ[R] R` sending `p mod X ↦ p(0)`. -/
private noncomputable def polynomialQuotientSpanXEquiv (R : Type u) [CommRing R] :
    (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R)}) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R)})
      (Polynomial.aeval (0 : R)) fun _ hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp)
    ((Ideal.Quotient.mkₐ R _).comp (Polynomial.CAlgHom (R := R)))
    (by ext)
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      change Ideal.Quotient.mk _ (Polynomial.C (Polynomial.aeval (0 : R) Polynomial.X)) =
        Ideal.Quotient.mk _ Polynomial.X
      rw [Polynomial.aeval_X, map_zero, ← sub_zero (Polynomial.X : Polynomial R)]
      exact (Ideal.Quotient.eq.mpr (by
        rw [zero_sub, neg_mem_iff]; exact Ideal.subset_span rfl)).trans (by simp))

private lemma polynomialQuotientSpanXEquiv_mk {R : Type u} [CommRing R] (p : Polynomial R) :
    polynomialQuotientSpanXEquiv R (Ideal.Quotient.mk _ p) = p.eval 0 := by
  change Polynomial.aeval (0 : R) p = p.eval 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self,
    RingHom.id_apply, Polynomial.coeff_zero_eq_eval_zero]

/-- Transfer finite étaleness and finiteness from `Polynomial A` over `Polynomial R` down to `A`
over `R` by specializing `X ↦ 0` via the quotient `R[X] / ⟨X⟩`. -/
private lemma finite_and_etale_of_polynomial_map
    {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra (Polynomial R) B]
    [Module.Finite (Polynomial R) B] [Algebra.Etale (Polynomial R) B]
    (eB : B ≃+* Polynomial A)
    (heB : ∀ p : Polynomial R, eB (algebraMap (Polynomial R) B p) = p.map (algebraMap R A)) :
    Module.Finite R A ∧ Algebra.Etale R A := by
  let I : Ideal (Polynomial R) := Ideal.span {(Polynomial.X : Polynomial R)}
  let R₀ := Polynomial R ⧸ I
  let eR₀ : R₀ ≃ₐ[R] R := polynomialQuotientSpanXEquiv R
  have heR₀_mk : ∀ p : Polynomial R, eR₀ (Ideal.Quotient.mk I p) = p.eval 0 :=
    polynomialQuotientSpanXEquiv_mk
  let T := R₀ ⊗[Polynomial R] B
  have : Module.Finite R₀ T := inferInstance
  have : Algebra.Etale R₀ T := inferInstance
  let _ : Algebra (Polynomial R) A :=
    ((algebraMap R A).comp (Polynomial.evalRingHom (0 : R))).toAlgebra
  have hcomm_eval : ∀ p : Polynomial R,
      (p.map (algebraMap R A)).eval 0 = algebraMap R A (p.eval 0) := fun p ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  let evB : B →ₐ[Polynomial R] A :=
    { (Polynomial.evalRingHom (0 : A)).comp eB.toRingHom with
      commutes' := fun p ↦ by
        change (eB (algebraMap (Polynomial R) B p)).eval 0 = algebraMap R A (p.eval 0)
        rw [heB p, hcomm_eval p] }
  let algR₀A : R₀ →ₐ[Polynomial R] A :=
    { (algebraMap R A).comp eR₀.toRingHom with
      commutes' := fun p ↦ by
        change algebraMap R A (eR₀ (Ideal.Quotient.mk I p)) = algebraMap R A (p.eval 0)
        rw [heR₀_mk p] }
  let fwd : T →ₐ[Polynomial R] A :=
    Algebra.TensorProduct.lift algR₀A evB (fun _ _ ↦ mul_comm _ _)
  let bwd : A →+* T :=
    { toFun := fun a ↦ (1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C a)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun a b ↦ by
        rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, map_zero, TensorProduct.tmul_zero]
      map_add' := fun a b ↦ by rw [map_add, map_add, TensorProduct.tmul_add] }
  have hleft : ∀ a : A, fwd (bwd a) = a := fun a ↦ by
    have h1 := Algebra.TensorProduct.lift_tmul algR₀A evB (fun _ _ ↦ mul_comm _ _)
      (1 : R₀) (eB.symm (Polynomial.C a))
    change fwd ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C a)) = a
    rw [h1, map_one, one_mul]
    change (eB (eB.symm (Polynomial.C a))).eval 0 = a
    rw [eB.apply_symm_apply, Polynomial.eval_C]
  have hright : ∀ z : T, bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hX_R₀ : algebraMap (Polynomial R) R₀ Polynomial.X = 0 := by
        change Ideal.Quotient.mk I Polynomial.X = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hX_tmul : (1 : R₀) ⊗ₜ[Polynomial R] eB.symm Polynomial.X = 0 := by
        have h1 : eB.symm Polynomial.X = algebraMap (Polynomial R) B Polynomial.X := by
          apply eB.injective; rw [eB.apply_symm_apply, heB, Polynomial.map_X]
        rw [h1, ← mul_one (algebraMap (Polynomial R) B Polynomial.X), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul]
        change (algebraMap (Polynomial R) R₀ Polynomial.X * 1) ⊗ₜ[Polynomial R] (1 : B) = 0
        rw [hX_R₀, zero_mul, TensorProduct.zero_tmul]
      have hqX : ∀ q : Polynomial A,
          (1 : R₀) ⊗ₜ[Polynomial R] eB.symm (q * Polynomial.X) = 0 := fun q ↦ by
        have h1 : ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm (q * Polynomial.X) : T) =
            ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm q) *
              ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm Polynomial.X) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
        rw [h1, hX_tmul, mul_zero]
      have hb_eq : (1 : R₀) ⊗ₜ[Polynomial R] b =
          (1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C ((eB b).eval 0)) := by
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr
          (show (eB b - Polynomial.C ((eB b).eval 0)).coeff 0 = 0 by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero,
              sub_self])
        have hsplit : eB b = Polynomial.C ((eB b).eval 0) + q * Polynomial.X := by
          have hsub := sub_add_cancel (eB b) (Polynomial.C ((eB b).eval 0))
          rw [hq, mul_comm] at hsub
          exact hsub.symm.trans (add_comm _ _)
        have hb' : b = eB.symm (Polynomial.C ((eB b).eval 0)) + eB.symm (q * Polynomial.X) := by
          apply eB.injective
          rw [map_add, eB.apply_symm_apply, eB.apply_symm_apply]
          exact hsplit
        conv_lhs => rw [hb']
        rw [TensorProduct.tmul_add, hqX q, add_zero]
      have hr_eq : Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] (1 : B) =
          (1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C (algebraMap R A (p.eval 0))) := by
        have hp_mk : Ideal.Quotient.mk I p =
            algebraMap (Polynomial R) R₀ (Polynomial.C (p.eval 0)) := by
          change Ideal.Quotient.mk I p = Ideal.Quotient.mk I (Polynomial.C (p.eval 0))
          rw [Ideal.Quotient.eq]
          exact Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero,
              sub_self]))
        have h2 : algebraMap (Polynomial R) B (Polynomial.C (p.eval 0)) =
            eB.symm (Polynomial.C (algebraMap R A (p.eval 0))) := by
          apply eB.injective; rw [eB.apply_symm_apply, heB, Polynomial.map_C]
        rw [hp_mk, ← mul_one (algebraMap (Polynomial R) R₀ (Polynomial.C (p.eval 0))),
          ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, h2]
      have hfwd : fwd (Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] b) =
          algebraMap R A (p.eval 0) * (eB b).eval 0 := by
        have h1 := Algebra.TensorProduct.lift_tmul algR₀A evB (fun _ _ ↦ mul_comm _ _)
          (Ideal.Quotient.mk I p) b
        change fwd (Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] b) = _
        rw [h1]
        change algebraMap R A (eR₀ (Ideal.Quotient.mk I p)) * (eB b).eval 0 = _
        rw [heR₀_mk p]
      rw [hfwd]
      change (1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C (algebraMap R A (p.eval 0) *
        (eB b).eval 0)) = Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] b
      rw [map_mul, map_mul]
      calc (1 : R₀) ⊗ₜ[Polynomial R]
              (eB.symm (Polynomial.C (algebraMap R A (p.eval 0))) *
                eB.symm (Polynomial.C ((eB b).eval 0)))
          = ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C (algebraMap R A (p.eval 0)))) *
              ((1 : R₀) ⊗ₜ[Polynomial R] eB.symm (Polynomial.C ((eB b).eval 0))) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        _ = (Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] (1 : B)) * ((1 : R₀) ⊗ₜ[Polynomial R] b) := by
              rw [← hr_eq, ← hb_eq]
        _ = Ideal.Quotient.mk I p ⊗ₜ[Polynomial R] b := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  let eTA : T ≃+* A := RingEquiv.ofBijective fwd.toRingHom
    (Function.bijective_iff_has_inverse.mpr ⟨bwd, hright, hleft⟩)
  have : Module.Finite R R₀ :=
    Module.Finite.of_surjective eR₀.symm.toLinearEquiv.toLinearMap eR₀.symm.surjective
  have : Algebra.Etale R R₀ := Algebra.Etale.of_equiv eR₀.symm
  have : Module.Finite R T := Module.Finite.trans R₀ T
  have : Algebra.Etale R T := Algebra.Etale.comp R R₀ T
  let eTA_alg : T ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f := eTA) fun r ↦ by
    change fwd (algebraMap R R₀ r ⊗ₜ[Polynomial R] (1 : B)) = algebraMap R A r
    have h1 := Algebra.TensorProduct.lift_tmul algR₀A evB (fun _ _ ↦ mul_comm _ _)
      (algebraMap R R₀ r) (1 : B)
    rw [h1, map_one, mul_one]
    change algebraMap R A (eR₀ (algebraMap R R₀ r)) = algebraMap R A r
    rw [eR₀.commutes]; rfl
  exact ⟨Module.Finite.of_surjective eTA_alg.toLinearEquiv.toLinearMap eTA_alg.surjective,
    Algebra.Etale.of_equiv eTA_alg⟩

private lemma bijective_algebraMap_of_ringEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂)
    (hR₂ : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra R₂ B]
      [Module.Finite R₂ B] [Algebra.Etale R₂ B], Function.Bijective (algebraMap R₂ B))
    {B : Type u} [CommRing B] [IsDomain B] [Algebra R₁ B]
    [Module.Finite R₁ B] [Algebra.Etale R₁ B] :
    Function.Bijective (algebraMap R₁ B) := by
  let _ : Algebra R₂ R₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra R₂ B := ((algebraMap R₁ B).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower R₂ R₁ B := .of_algebraMap_eq fun _ ↦ rfl
  let eAlg : R₂ ≃ₐ[R₂] R₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ ↦ rfl
  have : Module.Finite R₂ R₁ := Module.Finite.of_surjective eAlg.toLinearEquiv.toLinearMap
    eAlg.surjective
  have : Module.Finite R₂ B := Module.Finite.trans R₁ B
  have : Algebra.Etale R₂ R₁ := Algebra.Etale.of_equiv eAlg
  have : Algebra.Etale R₂ B := Algebra.Etale.comp R₂ R₁ B
  have hbij : Function.Bijective (algebraMap R₂ B) := hR₂ B
  have hcomp : algebraMap R₁ B = (algebraMap R₂ B).comp e.toRingHom := by
    ext r; change algebraMap R₁ B r = algebraMap R₁ B (e.symm (e r)); rw [e.symm_apply_apply]
  rw [hcomp]
  exact hbij.comp e.bijective

private lemma isFractionRing_polynomial_ratFunc {R : Type u} [CommRing R] [IsDomain R] :
    let E := FractionRing R
    let _ : Algebra (Polynomial R) (RatFunc E) :=
      ((algebraMap (Polynomial E) (RatFunc E)).comp
        (Polynomial.mapRingHom (algebraMap R E))).toAlgebra
    IsFractionRing (Polynomial R) (RatFunc E) := by
  let E := FractionRing R
  let f : Polynomial R →+* RatFunc E :=
    (algebraMap (Polynomial E) (RatFunc E)).comp (Polynomial.mapRingHom (algebraMap R E))
  let _ : Algebra (Polynomial R) (RatFunc E) := f.toAlgebra
  have hf_inj : Function.Injective f :=
    (IsFractionRing.injective (Polynomial E) (RatFunc E)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective R E))
  have hclear : ∀ p : Polynomial E, ∃ (c : R), c ≠ 0 ∧
      ∃ p₀ : Polynomial R, Polynomial.C (algebraMap R E c) * p = p₀.map (algebraMap R E) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁, q₁, hq₁⟩ := ih₁
      obtain ⟨c₂, hc₂, q₂, hq₂⟩ := ih₂
      refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂,
        Polynomial.C c₂ * q₁ + Polynomial.C c₁ * q₂, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, ← hq₁, ← hq₂, map_mul, Polynomial.C_mul]
      ring
    | monomial n a =>
      obtain ⟨⟨r, ⟨c, hc⟩⟩, hrc⟩ := IsLocalization.surj R⁰ a
      refine ⟨c, nonZeroDivisors.ne_zero hc, Polynomial.monomial n r, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm, hrc]
  refine ⟨fun x ↦ isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff f hf_inj).mpr (nonZeroDivisors.ne_zero x.2)),
    fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by simp [hf_inj hxy]⟩⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial E) z
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨c₁, hc₁, p₀, hp₀⟩ := hclear p
  obtain ⟨c₂, hc₂, q₀, hq₀⟩ := hclear q
  have hq'0 : Polynomial.C c₁ * q₀ ≠ 0 := by
    intro h0
    have hmap0 : (Polynomial.C c₁ * q₀).map (algebraMap R E) = 0 := by rw [h0, Polynomial.map_zero]
    rw [Polynomial.map_mul, Polynomial.map_C, ← hq₀, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
      at hmap0
    have hCne : Polynomial.C (algebraMap R E (c₁ * c₂)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr (mul_ne_zero hc₁ hc₂))
    exact hq0 ((mul_eq_zero.mp hmap0).resolve_left hCne)
  refine ⟨⟨Polynomial.C c₂ * p₀, ⟨Polynomial.C c₁ * q₀, mem_nonZeroDivisors_of_ne_zero hq'0⟩⟩, ?_⟩
  change algebraMap (Polynomial E) (RatFunc E) p / algebraMap (Polynomial E) (RatFunc E) q *
      f (Polynomial.C c₁ * q₀) = f (Polynomial.C c₂ * p₀)
  have hq_alg : algebraMap (Polynomial E) (RatFunc E) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) (RatFunc E))).mpr hq0
  rw [div_mul_eq_mul_div, div_eq_iff hq_alg]
  change algebraMap (Polynomial E) (RatFunc E) p *
      algebraMap (Polynomial E) (RatFunc E) ((Polynomial.C c₁ * q₀).map (algebraMap R E)) =
    algebraMap (Polynomial E) (RatFunc E) ((Polynomial.C c₂ * p₀).map (algebraMap R E)) *
      algebraMap (Polynomial E) (RatFunc E) q
  rw [← map_mul, ← map_mul]
  congr 1
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hp₀, ← hq₀]
  ring

end Helpers

/-! ### 1. Minkowski's Theorem for `Spec ℤ` -/

section MinkowskiSpecInt

/-- **Minkowski's theorem for `Spec ℤ`**: every finite étale integral domain `B` over `ℤ` is
trivial, i.e., `algebraMap ℤ B : ℤ → B` is bijective. -/
theorem bijective_algebraMap_of_etale_domain_int {B : Type u} [CommRing B] [IsDomain B]
    [Module.Finite ℤ B] [Algebra.Etale ℤ B] :
    Function.Bijective (algebraMap ℤ B) := by
  have : Module.IsTorsionFree ℤ B := inferInstance
  have hinj : Function.Injective (algebraMap ℤ B) := FaithfulSMul.algebraMap_injective ℤ B
  let K := FractionRing B
  have : CharZero K := by
    refine ⟨fun a b hab ↦ ?_⟩
    have h1 : algebraMap B K (algebraMap ℤ B (a : ℤ)) =
        algebraMap B K (algebraMap ℤ B (b : ℤ)) := by
      rw [eq_intCast, eq_intCast, map_intCast, map_intCast, Int.cast_natCast, Int.cast_natCast]
      exact hab
    exact Int.ofNat.inj (hinj (IsFractionRing.injective B K h1))
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := K) fun z ↦
    RingHom.congr_fun
      (RingHom.ext_int (algebraMap ℤ K) ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))) z
  have hfdK : FiniteDimensional ℚ K :=
    finiteDimensional_of_isFractionRing_of_moduleFinite (R := ℤ) (S := B) (K := ℚ) (L := K)
  have : NumberField K := ⟨⟩
  have : IsIntegrallyClosed B := TauCeti.Algebra.Etale.isIntegrallyClosed ℤ B
  have : Algebra.IsIntegral ℤ B := Algebra.IsIntegral.of_finite ℤ B
  let toOK_ring : B →+* 𝓞 K :=
    { toFun := fun b ↦ ⟨algebraMap B K b, by
        obtain ⟨P, hPmon, hPeval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) b
        refine ⟨P, hPmon, ?_⟩
        have h1 := Polynomial.hom_eval₂ P (algebraMap ℤ B) (algebraMap B K) b
        have h2 : (algebraMap B K).comp (algebraMap ℤ B) = Int.castRingHom K :=
          RingHom.ext_int _ _
        rw [h2] at h1
        change Polynomial.eval₂ (algebraMap ℤ B) b P = 0 at hPeval
        rw [hPeval, map_zero] at h1
        exact h1.symm⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  have htoOK_bij : Function.Bijective toOK_ring :=
    ⟨fun x y hxy ↦ IsFractionRing.injective B K (congrArg Subtype.val hxy),
     fun x ↦ by
      have hxB : _root_.IsIntegral B (x : K) := by
        obtain ⟨P, hPmon, hPeval⟩ := x.2
        refine ⟨P.map (algebraMap ℤ B), hPmon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have h2 : (algebraMap B K).comp (algebraMap ℤ B) = Int.castRingHom K := RingHom.ext_int _ _
        rw [h2]
        exact hPeval
      obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed B› hxB
      exact ⟨b, Subtype.ext hb⟩⟩
  let eOK : B ≃ₐ[ℤ] 𝓞 K := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective toOK_ring htoOK_bij)
    (fun z ↦ by rw [eq_intCast, eq_intCast, map_intCast])
  have : Algebra.Etale ℤ (𝓞 K) := Algebra.Etale.of_equiv eOK
  have hunit : IsUnit (NumberField.discr K) :=
    (TauCeti.Algebra.etale_iff_isUnit_discr (NumberField.RingOfIntegers.basis K)).mp ‹_›
  have habs : |NumberField.discr K| = 1 := Int.isUnit_iff_abs_eq.mp hunit
  have hfinrank : Module.finrank ℚ K = 1 := by
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    by_contra hne
    have hmink := NumberField.abs_discr_gt_two (K := K) (by omega)
    omega
  exact bijective_algebraMap_of_finrank_eq_one (R := ℤ) (B := B) (K := ℚ) (L := K) hfinrank

end MinkowskiSpecInt

/-! ### 2. Affine Line `𝔸¹_K` in Characteristic Zero -/

section AffineLineCharZero

private lemma differentExponent_eq_zero_of_etale_polynomial (K : Type u) [Field K]
    (F : Type u) [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Algebra (Polynomial K) F] [IsScalarTower (Polynomial K) (RatFunc K) F]
    [Algebra.Etale (Polynomial K) (integralClosure (Polynomial K) F)]
    (Q : TauCeti.Place K F) (hQinf : Q.restrict K (RatFunc K) ≠ TauCeti.Place.infty K) :
    TauCeti.Place.differentExponent K (RatFunc K) Q = 0 := by
  let P := Q.restrict K (RatFunc K)
  let B₀ := integralClosure (Polynomial K) F
  have : IsFractionRing B₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc K) F
  have : IsDedekindDomain B₀ := integralClosure.isDedekindDomain (Polynomial K) (RatFunc K) F
  have hX_mem : (RatFunc.X : RatFunc K) ∈ P.integers := by
    by_contra hnot
    exact hQinf (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
  have hPoly_mem : ∀ r : Polynomial K, algebraMap (Polynomial K) (RatFunc K) r ∈ P.integers := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add]; exact add_mem ihp ihq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      exact mul_mem (P.algebraMap_mem_integers a) (pow_mem hX_mem n)
  have hsub : ∀ r : Polynomial K, algebraMap (Polynomial K) F r ∈ Q.integers := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) F,
      Q.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K)]
    exact mul_nonneg (Nat.cast_nonneg _) (P.mem_integers_iff_ord_nonneg.mp (hPoly_mem r))
  have hB₀_mem : ∀ b : B₀, algebraMap B₀ F b ∈ Q.integers := fun b ↦ by
    let _ : Algebra (Polynomial K) Q.integers :=
      ((algebraMap (Polynomial K) F).codRestrict Q.integers.toSubring hsub).toAlgebra
    have : IsScalarTower (Polynomial K) Q.integers F := .of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed Q.integers)
      b.2.tower_top
    change (b : F) ∈ Q.integers; rw [← hy]; exact y.2
  let q := Q.center hB₀_mem
  let _ : Algebra (Polynomial K) Q.integers :=
    ((algebraMap (Polynomial K) F).codRestrict Q.integers.toSubring hsub).toAlgebra
  let _ : Algebra B₀ Q.integers :=
    ((algebraMap B₀ F).codRestrict Q.integers.toSubring hB₀_mem).toAlgebra
  have : IsScalarTower (Polynomial K) B₀ Q.integers := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  let eQ : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F q ≃ₐ[B₀] Q.integers :=
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.subringCongr
        (congrArg ValuationSubring.toSubring (Q.valuationSubringAtPrime_eq_integers hB₀_mem)))
      fun _ ↦ Subtype.ext rfl
  have : IsLocalization q.asIdeal.primeCompl Q.integers :=
    IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl eQ
  have : Algebra.FormallyUnramified B₀ Q.integers :=
    Algebra.FormallyUnramified.of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallyUnramified (Polynomial K) Q.integers :=
    Algebra.FormallyUnramified.comp (Polynomial K) B₀ Q.integers
  let _ : Algebra (Polynomial K) P.integers :=
    ((algebraMap (Polynomial K) (RatFunc K)).codRestrict P.integers.toSubring hPoly_mem).toAlgebra
  have : IsScalarTower (Polynomial K) P.integers Q.integers :=
    .of_algebraMap_eq fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply (Polynomial K)
      (RatFunc K) F r)
  have hfu_PQ : Algebra.FormallyUnramified P.integers Q.integers :=
    Algebra.FormallyUnramified.of_restrictScalars (Polynomial K) P.integers Q.integers
  exact (TauCeti.Place.differentExponent_eq_zero_iff_formallyUnramified K (RatFunc K) Q).mpr hfu_PQ

/-- **Affine line `𝔸¹_K` in characteristic zero**: over an algebraically closed field `K` of
characteristic zero, every finite étale integral domain `B` over `K[X]` is trivial, i.e.,
`algebraMap (Polynomial K) B` is bijective. -/
theorem bijective_algebraMap_of_etale_domain_polynomial_of_isAlgClosed
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Algebra.Etale (Polynomial K) B] :
    Function.Bijective (algebraMap (Polynomial K) B) := by
  classical
  have : Module.IsTorsionFree (Polynomial K) B := inferInstance
  have hinj : Function.Injective (algebraMap (Polynomial K) B) :=
    FaithfulSMul.algebraMap_injective (Polynomial K) B
  let F := FractionRing B
  have hinjF : Function.Injective (algebraMap (Polynomial K) F) :=
    (IsFractionRing.injective B F).comp hinj
  let _ : Algebra (RatFunc K) F := (IsFractionRing.lift hinjF).toAlgebra
  have : IsScalarTower (Polynomial K) (RatFunc K) F := .of_algebraMap_eq fun r ↦
    (IsFractionRing.lift_algebraMap hinjF r).symm
  let _ : Algebra K F := ((algebraMap (RatFunc K) F).comp (algebraMap K (RatFunc K))).toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional (RatFunc K) F :=
    finiteDimensional_of_isFractionRing_of_moduleFinite
      (R := Polynomial K) (S := B) (K := RatFunc K) (L := F)
  have : CharZero (RatFunc K) := ⟨fun a b hab ↦
    Nat.cast_injective ((algebraMap K (RatFunc K)).injective
      (by simpa only [map_natCast] using hab))⟩
  have : Algebra.IsSeparable (RatFunc K) F := inferInstance
  have : Algebra.Etale (Polynomial K) (integralClosure (Polynomial K) F) :=
    Algebra.Etale.of_equiv (algEquivIntegralClosure (R := Polynomial K) (B := B))
  have hF : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  have hex : IsIntegrallyClosedIn K F := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  let Pinf : TauCeti.Place K (RatFunc K) := TauCeti.Place.infty K
  have hall_tame : ∀ Q : TauCeti.Place K F, TauCeti.Place.IsTame K (RatFunc K) Q := fun Q ↦
    (TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K (RatFunc K) Q
      (TauCeti.IsFunctionField.ratFunc K) 0).mpr (by
        simp [(TauCeti.Place.ramificationIdx_pos (RatFunc K) Q).ne'])
  let d := Module.finrank (RatFunc K) F
  have hd_pos : 0 < d := Module.finrank_pos
  have hdeg_eq_one : ∀ Q : TauCeti.Place K F, Q.degree = 1 := fun Q ↦
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hreldeg_eq_one : ∀ Q : TauCeti.Place K F,
      TauCeti.Place.relativeDegree K (RatFunc K) Q = 1 := fun Q ↦ by
    have h1 := TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
      K (RatFunc K) Q
    rw [Module.finrank_self, one_mul, hdeg_eq_one Q,
      (Q.restrict K (RatFunc K)).degree_eq_one_of_isAlgClosed_of_isFunctionField
        (TauCeti.IsFunctionField.ratFunc K), mul_one] at h1
    exact h1.symm
  let sinf : Finset (TauCeti.Place K F) :=
    (TauCeti.Place.finite_setOf_restrict_eq K (RatFunc K) Pinf).toFinset
  have hsinf_mem : ∀ Q : TauCeti.Place K F, Q ∈ sinf ↔ Q.restrict K (RatFunc K) = Pinf :=
    fun Q ↦ by simp [sinf]
  have hsuminf : ∑ Q ∈ sinf, TauCeti.Place.ramificationIdx (RatFunc K) Q = d := by
    have h := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
      K (RatFunc K) Pinf hsinf_mem
    simpa only [hreldeg_eq_one, mul_one] using h
  have hdiff_eq : TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K) =
      TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) :=
    ((TauCeti.Divisor.tameDifferent_eq_different_iff K F (TauCeti.IsFunctionField.ratFunc K)).mpr
      hall_tame).symm
  have hdeg_diff : TauCeti.Divisor.degree
      (TauCeti.Divisor.different K F (TauCeti.IsFunctionField.ratFunc K)) =
      (d : ℤ) - sinf.card := by
    rw [hdiff_eq, TauCeti.Divisor.degree_eq_sum_support]
    have hsub : (TauCeti.Divisor.tameDifferent K F
        (TauCeti.IsFunctionField.ratFunc K)).support ⊆ sinf := by
      intro Q hQ
      rw [Finsupp.mem_support_iff] at hQ
      have hcoeff : (TauCeti.Divisor.tameDifferent K F
          (TauCeti.IsFunctionField.ratFunc K)) Q =
          (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) - 1 :=
        TauCeti.Divisor.coeff_tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) Q
      rw [hcoeff] at hQ
      by_contra hnot
      rw [hsinf_mem] at hnot
      have hd0 := differentExponent_eq_zero_of_etale_polynomial K F Q hnot
      have hle := TauCeti.Place.ramificationIdx_le_differentExponent_add_one K (RatFunc K) Q
      have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc K) Q
      omega
    rw [Finset.sum_subset hsub fun Q _ hQ ↦ by rw [Finsupp.notMem_support_iff.mp hQ, zero_mul]]
    have hterm : ∀ Q : TauCeti.Place K F,
        (TauCeti.Divisor.tameDifferent K F (TauCeti.IsFunctionField.ratFunc K)) Q * (Q.degree : ℤ) =
          (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) - 1 := fun Q ↦ by
      rw [hdeg_eq_one Q, Nat.cast_one, mul_one]
      exact TauCeti.Divisor.coeff_tameDifferent K F (TauCeti.IsFunctionField.ratFunc K) Q
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcastinf : ∑ Q ∈ sinf, (TauCeti.Place.ramificationIdx (RatFunc K) Q : ℤ) = (d : ℤ) := by
      exact_mod_cast hsuminf
    rw [hcastinf]
  have hhurwitz := TauCeti.hurwitz_genus_formula_ratFunc (k := K) (F := F) hex
  rw [hdeg_diff] at hhurwitz
  have hsinf_pos : 1 ≤ sinf.card := by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
      (TauCeti.IsFunctionField.ratFunc K) hF Pinf
    exact Finset.card_pos.mpr ⟨Q, (hsinf_mem Q).mpr hQ⟩
  exact bijective_algebraMap_of_finrank_eq_one
    (R := Polynomial K) (B := B) (K := RatFunc K) (L := F) (by omega)

end AffineLineCharZero

/-! ### 3. Polynomial-Ring Descent Over Normal Characteristic-Zero Domains -/

section PolynomialDescent

private lemma inv_mem_of_finite_subalgebra_poly {E F : Type u} [Field E] [Field F] [Algebra E F]
    (S : Subalgebra E F) [Module.Finite E S] {x : F} (hx : x ∈ S) : x⁻¹ ∈ S := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact zero_mem S
  · have hfield : IsField S :=
      isField_of_isIntegral_of_isField' (R := E) (S := S) (Field.toIsField E)
    obtain ⟨y, hy⟩ :=
      hfield.mul_inv_cancel (fun (h : (⟨x, hx⟩ : S) = 0) ↦ hx0 (congrArg Subtype.val h))
    have heq : (y : F) = x⁻¹ := by
      have := congrArg (x⁻¹ * ·) (congrArg Subtype.val hy)
      simpa [← mul_assoc, inv_mul_cancel₀ hx0] using this
    rw [← heq]; exact y.2

/-- Base-changing a finite étale integral domain `B` over `R[X]` (`R` a char-0 domain) to `Ω[X]`
and applying the algebraically closed affine-line theorem yields a compatible `B →+* Ω[X]`. -/
private lemma exists_ringHom_polynomial_algebraicClosure
    {R B : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [IsDomain B] [Algebra (Polynomial R) B]
    [Module.Finite (Polynomial R) B] [Algebra.Etale (Polynomial R) B] :
    ∃ φ : B →+* Polynomial (AlgebraicClosure (FractionRing R)),
      φ.comp (algebraMap (Polynomial R) B) =
        Polynomial.mapRingHom ((algebraMap (FractionRing R)
          (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R))) := by
  let E := FractionRing R
  let Ω := AlgebraicClosure E
  have : CharZero E := ⟨fun a b hab ↦
    Nat.cast_injective (IsFractionRing.injective R E (by simpa only [map_natCast] using hab))⟩
  have : CharZero Ω := ⟨fun a b hab ↦
    Nat.cast_injective ((algebraMap E Ω).injective (by simpa only [map_natCast] using hab))⟩
  let toΩ : R →+* Ω := (algebraMap E Ω).comp (algebraMap R E)
  let polyToΩ : Polynomial R →+* Polynomial Ω := Polynomial.mapRingHom toΩ
  have hpolyToΩ_inj : Function.Injective polyToΩ :=
    Polynomial.map_injective toΩ ((algebraMap E Ω).injective.comp (IsFractionRing.injective R E))
  let _ : Algebra (Polynomial R) (Polynomial Ω) := polyToΩ.toAlgebra
  let B_Ω := Polynomial Ω ⊗[Polynomial R] B
  have hBΩ_nontriv : Nontrivial (RatFunc Ω ⊗[Polynomial Ω] B_Ω) := by
    have hinj1 : Function.Injective
        (Algebra.TensorProduct.includeRight : B →ₐ[Polynomial R] B_Ω) := by
      have h1 := Module.Flat.rTensor_preserves_injective_linearMap
        (M := B) (Algebra.linearMap (Polynomial R) (Polynomial Ω)) hpolyToΩ_inj
      intro x y hxy
      have h2 := h1 (show (LinearMap.rTensor B (Algebra.linearMap (Polynomial R) (Polynomial Ω)))
          ((1 : Polynomial R) ⊗ₜ[Polynomial R] x) =
          (LinearMap.rTensor B (Algebra.linearMap (Polynomial R) (Polynomial Ω)))
          ((1 : Polynomial R) ⊗ₜ[Polynomial R] y) by
        simpa [Algebra.TensorProduct.includeRight_apply] using hxy)
      simpa using congrArg (TensorProduct.lid (Polynomial R) B) h2
    have hinj2 : Function.Injective
        (Algebra.TensorProduct.includeRight : B_Ω →ₐ[Polynomial Ω] RatFunc Ω ⊗[Polynomial Ω] B_Ω) :=
      Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective (Polynomial Ω) _)
    exact Function.Injective.nontrivial (hinj2.comp hinj1)
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (RatFunc Ω ⊗[Polynomial Ω] B_Ω)
  let L := (RatFunc Ω ⊗[Polynomial Ω] B_Ω) ⧸ 𝔪
  let _ : Field L := Ideal.Quotient.field 𝔪
  let χΩ : RatFunc Ω ⊗[Polynomial Ω] B_Ω →ₐ[RatFunc Ω] L := Ideal.Quotient.mkₐ (RatFunc Ω) 𝔪
  have hχΩ_surj : Function.Surjective χΩ := Ideal.Quotient.mk_surjective
  have : Algebra.FormallyEtale (RatFunc Ω) (RatFunc Ω ⊗[Polynomial Ω] B_Ω) := inferInstance
  have : Algebra.EssFiniteType (RatFunc Ω) (RatFunc Ω ⊗[Polynomial Ω] B_Ω) := inferInstance
  have : FiniteDimensional (RatFunc Ω) L := Module.Finite.of_surjective χΩ.toLinearMap hχΩ_surj
  have : Algebra.IsSeparable (RatFunc Ω) L := inferInstance
  have : IsIntegrallyClosedIn (Polynomial Ω) (RatFunc Ω) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (RatFunc Ω)).mp inferInstance
  let C := integralClosure (Polynomial Ω) L
  have : Algebra.Etale (Polynomial Ω) C := AlgHom.etale_integralClosure_of_surjective χΩ hχΩ_surj
  have hC_eq : C = ((χΩ.restrictScalars (Polynomial Ω)).comp
      Algebra.TensorProduct.includeRight).range :=
    AlgHom.integralClosure_eq_range_of_surjective χΩ hχΩ_surj
  let qBΩ : B_Ω →ₐ[Polynomial Ω] C :=
    (Subalgebra.equivOfEq _ _ hC_eq.symm).toAlgHom.comp
      ((χΩ.restrictScalars (Polynomial Ω)).comp Algebra.TensorProduct.includeRight).rangeRestrict
  have : Module.Finite (Polynomial Ω) C := Module.Finite.of_surjective qBΩ.toLinearMap
    ((Subalgebra.equivOfEq _ _ hC_eq.symm).surjective.comp
      ((χΩ.restrictScalars (Polynomial Ω)).comp
        Algebra.TensorProduct.includeRight).rangeRestrict_surjective)
  let eC : Polynomial Ω ≃ₐ[Polynomial Ω] C := AlgEquiv.ofBijective (Algebra.ofId _ _)
    (bijective_algebraMap_of_etale_domain_polynomial_of_isAlgClosed (K := Ω) (B := C))
  let φ : B →ₐ[Polynomial R] Polynomial Ω :=
    ((eC.symm.toAlgHom.comp qBΩ).restrictScalars (Polynomial R)).comp
      Algebra.TensorProduct.includeRight
  exact ⟨φ.toRingHom, RingHom.ext fun p ↦ φ.commutes p⟩

/-- Every polynomial over `integralClosure R L₀` maps into `integralClosure (Polynomial R) F₂`. -/
private lemma isIntegral_map_polynomial_integralClosure
    {R : Type u} [CommRing R] [IsDomain R]
    [Algebra (RatFunc (FractionRing R)) (RatFunc (AlgebraicClosure (FractionRing R)))]
    (F₂ : IntermediateField (RatFunc (FractionRing R))
      (RatFunc (AlgebraicClosure (FractionRing R))))
    [Algebra (Polynomial R) F₂]
    (hPR_F₂ : ∀ p : Polynomial R,
      (algebraMap (Polynomial R) F₂ p : RatFunc (AlgebraicClosure (FractionRing R))) =
        algebraMap (Polynomial (AlgebraicClosure (FractionRing R)))
          (RatFunc (AlgebraicClosure (FractionRing R)))
          (p.map ((algebraMap (FractionRing R)
            (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R)))))
    (L₀ : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)))
    (hF₂_eq_L₀ : (F₂ : Set (RatFunc (AlgebraicClosure (FractionRing R)))) =
      Set.range (ratFuncMapRingHom L₀.val.toRingHom))
    [Algebra R L₀]
    (hRL₀ : ∀ r : R, L₀.val (algebraMap R L₀ r) =
      algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))
        (algebraMap R (FractionRing R) r))
    (p : Polynomial (integralClosure R L₀))
    (hp : algebraMap (Polynomial (AlgebraicClosure (FractionRing R)))
      (RatFunc (AlgebraicClosure (FractionRing R)))
      (p.map (L₀.val.toRingHom.comp (Subalgebra.val (integralClosure R L₀)).toRingHom)) ∈
      (F₂ : Set (RatFunc (AlgebraicClosure (FractionRing R))))) :
    _root_.IsIntegral (Polynomial R)
      (⟨algebraMap (Polynomial (AlgebraicClosure (FractionRing R)))
        (RatFunc (AlgebraicClosure (FractionRing R)))
        (p.map (L₀.val.toRingHom.comp (Subalgebra.val (integralClosure R L₀)).toRingHom)),
        hp⟩ : F₂) := by
  let Ω := AlgebraicClosure (FractionRing R)
  let A₀ := integralClosure R L₀
  let toΩ_A₀ : A₀ →+* Ω := L₀.val.toRingHom.comp (Subalgebra.val A₀).toRingHom
  have hpolyA₀_mem : ∀ q : Polynomial A₀,
      algebraMap (Polynomial Ω) (RatFunc Ω) (q.map toΩ_A₀) ∈ (F₂ : Set (RatFunc Ω)) := fun q ↦ by
    rw [hF₂_eq_L₀]
    refine ⟨algebraMap (Polynomial L₀) (RatFunc L₀) (q.map (Subalgebra.val A₀).toRingHom), ?_⟩
    rw [ratFuncMapRingHom_algebraMap_poly, Polynomial.map_map]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hadd : (⟨algebraMap (Polynomial Ω) (RatFunc Ω) ((p₁ + p₂).map toΩ_A₀), hp⟩ : F₂) =
        ⟨algebraMap (Polynomial Ω) (RatFunc Ω) (p₁.map toΩ_A₀), hpolyA₀_mem p₁⟩ +
        ⟨algebraMap (Polynomial Ω) (RatFunc Ω) (p₂.map toΩ_A₀), hpolyA₀_mem p₂⟩ := by
      apply Subtype.ext
      change algebraMap (Polynomial Ω) (RatFunc Ω) ((p₁ + p₂).map toΩ_A₀) = _
      rw [Polynomial.map_add, map_add]; rfl
    rw [hadd]; exact (ih₁ (hpolyA₀_mem p₁)).add (ih₂ (hpolyA₀_mem p₂))
  | monomial n a =>
    have hC_mem : algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C (toΩ_A₀ a)) ∈
        (F₂ : Set (RatFunc Ω)) := by
      have h := hpolyA₀_mem (Polynomial.C a); rwa [Polynomial.map_C] at h
    have hmul : (⟨algebraMap (Polynomial Ω) (RatFunc Ω)
          ((Polynomial.monomial n a).map toΩ_A₀), hp⟩ : F₂) =
        ⟨algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C (toΩ_A₀ a)), hC_mem⟩ *
        algebraMap (Polynomial R) F₂ (Polynomial.X ^ n) := by
      apply Subtype.ext
      change algebraMap (Polynomial Ω) (RatFunc Ω) ((Polynomial.monomial n a).map toΩ_A₀) =
        algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C (toΩ_A₀ a)) *
          (algebraMap (Polynomial R) F₂ (Polynomial.X ^ n) : RatFunc Ω)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, hPR_F₂, Polynomial.map_pow,
        Polynomial.map_X]
    rw [hmul]
    refine IsIntegral.mul ?_ isIntegral_algebraMap
    obtain ⟨P, hPmon, hPeval⟩ := a.2
    refine ⟨P.map Polynomial.C, hPmon.map _, ?_⟩
    apply Subtype.ext
    rw [show (0 : F₂).1 = 0 from rfl, Polynomial.eval₂_map]
    have hhom1 := Polynomial.hom_eval₂ P (algebraMap R L₀)
      ((RatFunc.C : Ω →+* RatFunc Ω).comp L₀.val.toRingHom) a.1
    have hpe : Polynomial.eval₂ (algebraMap R L₀) a.1 P = 0 := hPeval
    rw [hpe, map_zero] at hhom1
    have hhom2 := Polynomial.hom_eval₂ P ((algebraMap (Polynomial R) F₂).comp Polynomial.C)
      F₂.val.toRingHom
      ⟨algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C (toΩ_A₀ a)), hC_mem⟩
    have heq_f : F₂.val.toRingHom.comp ((algebraMap (Polynomial R) F₂).comp Polynomial.C) =
        ((RatFunc.C : Ω →+* RatFunc Ω).comp L₀.val.toRingHom).comp (algebraMap R L₀) := by
      ext r
      change (algebraMap (Polynomial R) F₂ (Polynomial.C r) : RatFunc Ω) =
        RatFunc.C (L₀.val (algebraMap R L₀ r))
      rw [hPR_F₂, Polynomial.map_C, RatFunc.algebraMap_C, hRL₀ r]; rfl
    have hC : F₂.val.toRingHom
          ⟨algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C (toΩ_A₀ a)), hC_mem⟩ =
        ((RatFunc.C : Ω →+* RatFunc Ω).comp L₀.val.toRingHom) a.1 :=
      RatFunc.algebraMap_C (toΩ_A₀ a)
    rw [heq_f, hC] at hhom2
    exact hhom2.trans hhom1.symm

/-- Given `B ≃ₐ[R[X]] integralClosure R[X] F₂` with `F₂ = RatFunc L₀ ⊆ RatFunc Ω` and `φ : B → Ω[X]`
compatible with `F₂`, identify `B ≃+* Polynomial (integralClosure R L₀)` over `R[X]`. -/
private lemma exists_ringEquiv_polynomial_integralClosure
    {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra (Polynomial R) B]
    [Algebra.IsIntegral (Polynomial R) B]
    (φ : B →+* Polynomial (AlgebraicClosure (FractionRing R)))
    (hφ_comm : φ.comp (algebraMap (Polynomial R) B) =
      Polynomial.mapRingHom ((algebraMap (FractionRing R)
        (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R))))
    [Algebra (RatFunc (FractionRing R)) (RatFunc (AlgebraicClosure (FractionRing R)))]
    (F₂ : IntermediateField (RatFunc (FractionRing R))
      (RatFunc (AlgebraicClosure (FractionRing R))))
    [Algebra (Polynomial R) F₂]
    (hPR_F₂ : ∀ p : Polynomial R,
      (algebraMap (Polynomial R) F₂ p : RatFunc (AlgebraicClosure (FractionRing R))) =
        algebraMap (Polynomial (AlgebraicClosure (FractionRing R)))
          (RatFunc (AlgebraicClosure (FractionRing R)))
          (p.map ((algebraMap (FractionRing R)
            (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R)))))
    (eB_IC : B ≃ₐ[Polynomial R] integralClosure (Polynomial R) F₂)
    (heB_val : ∀ b : B, (eB_IC b : RatFunc (AlgebraicClosure (FractionRing R))) =
      algebraMap (Polynomial (AlgebraicClosure (FractionRing R)))
        (RatFunc (AlgebraicClosure (FractionRing R))) (φ b))
    (L₀ : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)))
    (hF₂_eq_L₀ : (F₂ : Set (RatFunc (AlgebraicClosure (FractionRing R)))) =
      Set.range (ratFuncMapRingHom L₀.val.toRingHom)) :
    let _ : Algebra R L₀ :=
      ((algebraMap (FractionRing R) L₀).comp (algebraMap R (FractionRing R))).toAlgebra
    ∃ e : B ≃+* Polynomial (integralClosure R L₀),
      ∀ p : Polynomial R, e (algebraMap (Polynomial R) B p) =
        p.map (algebraMap R (integralClosure R L₀)) := by
  classical
  let E := FractionRing R
  let Ω := AlgebraicClosure E
  let toΩ : R →+* Ω := (algebraMap E Ω).comp (algebraMap R E)
  let _ : Algebra R L₀ := ((algebraMap E L₀).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L₀ := .of_algebraMap_eq fun _ ↦ rfl
  let A₀ := integralClosure R L₀
  let toΩ_A₀ : A₀ →+* Ω := L₀.val.toRingHom.comp (Subalgebra.val A₀).toRingHom
  have htoΩ_A₀_inj : Function.Injective toΩ_A₀ := L₀.val.injective.comp Subtype.val_injective
  have hpolyA₀_mem : ∀ p : Polynomial A₀,
      algebraMap (Polynomial Ω) (RatFunc Ω) (p.map toΩ_A₀) ∈ (F₂ : Set (RatFunc Ω)) := fun p ↦ by
    rw [hF₂_eq_L₀]
    refine ⟨algebraMap (Polynomial L₀) (RatFunc L₀) (p.map (Subalgebra.val A₀).toRingHom), ?_⟩
    rw [ratFuncMapRingHom_algebraMap_poly, Polynomial.map_map]
  have hpolyA₀_int : ∀ p : Polynomial A₀,
      _root_.IsIntegral (Polynomial R) (⟨algebraMap (Polynomial Ω) (RatFunc Ω) (p.map toΩ_A₀),
        hpolyA₀_mem p⟩ : F₂) := fun p ↦
    isIntegral_map_polynomial_integralClosure F₂ hPR_F₂ L₀ hF₂_eq_L₀ (fun _ ↦ rfl) p
      (hpolyA₀_mem p)
  let toIC : Polynomial A₀ →+* integralClosure (Polynomial R) F₂ :=
    { toFun := fun p ↦ ⟨⟨algebraMap (Polynomial Ω) (RatFunc Ω) (p.map toΩ_A₀), hpolyA₀_mem p⟩,
        hpolyA₀_int p⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        change algebraMap (Polynomial Ω) (RatFunc Ω) ((1 : Polynomial A₀).map toΩ_A₀) = 1
        rw [Polynomial.map_one, map_one]
      map_mul' := fun x y ↦ by
        apply Subtype.ext; apply Subtype.ext
        change algebraMap (Polynomial Ω) (RatFunc Ω) ((x * y).map toΩ_A₀) = _
        rw [Polynomial.map_mul, map_mul]; rfl
      map_zero' := by
        apply Subtype.ext; apply Subtype.ext
        change algebraMap (Polynomial Ω) (RatFunc Ω) ((0 : Polynomial A₀).map toΩ_A₀) = 0
        rw [Polynomial.map_zero, map_zero]
      map_add' := fun x y ↦ by
        apply Subtype.ext; apply Subtype.ext
        change algebraMap (Polynomial Ω) (RatFunc Ω) ((x + y).map toΩ_A₀) = _
        rw [Polynomial.map_add, map_add]; rfl }
  have htoIC_inj : Function.Injective toIC := fun x y hxy ↦
    Polynomial.map_injective toΩ_A₀ htoΩ_A₀_inj
      (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)
        (congrArg (fun z : integralClosure (Polynomial R) F₂ ↦ (z.1 : RatFunc Ω)) hxy))
  have htoIC_surj : Function.Surjective toIC := by
    intro y
    obtain ⟨b, hb⟩ := eB_IC.surjective y
    have hy_val : (y.1 : RatFunc Ω) = algebraMap (Polynomial Ω) (RatFunc Ω) (φ b) := by
      rw [← hb]; exact heB_val b
    have hcoeff_L₀ : ∀ k : ℕ, (φ b).coeff k ∈ L₀ := fun k ↦ by
      have hb_range : laurentToRatFunc Ω (φ b).toLaurent ∈
          (ratFuncMapRingHom L₀.val.toRingHom).range := by
        rw [laurentToRatFunc_toLaurent, ← hy_val]
        change (y.1 : RatFunc Ω) ∈ Set.range (ratFuncMapRingHom L₀.val.toRingHom)
        rw [← hF₂_eq_L₀]; exact y.1.2
      have h1 := coeff_mem_of_laurentToRatFunc_mem_ratFunc L₀ (φ b).toLaurent hb_range (k : ℤ)
      rwa [coeff_toLaurent_ofNat] at h1
    have hcoeff_int : ∀ k : ℕ, _root_.IsIntegral R (⟨(φ b).coeff k, hcoeff_L₀ k⟩ : L₀) := fun k ↦ by
      have hcoeff_Ω : let _ : Algebra R Ω := toΩ.toAlgebra
          _root_.IsIntegral R ((φ b).coeff k) := by
        let _ : Algebra R Ω := toΩ.toAlgebra
        let _ : Algebra (Polynomial R) (Polynomial Ω) := Polynomial.algebra R Ω
        have hφb_int : _root_.IsIntegral (Polynomial R) (φ b) := by
          obtain ⟨P, hPmon, hPeval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial R) b
          refine ⟨P, hPmon, ?_⟩
          have h1 := Polynomial.hom_eval₂ P (algebraMap (Polynomial R) B) φ b
          have halg_eq : φ.comp (algebraMap (Polynomial R) B) =
              algebraMap (Polynomial R) (Polynomial Ω) := hφ_comm
          rw [halg_eq] at h1
          change Polynomial.eval₂ (algebraMap (Polynomial R) B) b P = 0 at hPeval
          rw [hPeval, map_zero] at h1
          exact h1.symm
        exact (Polynomial.isIntegral_iff_isIntegral_coeff (R := R) (S := Ω) (f := φ b)).mp
          hφb_int k
      obtain ⟨P, hPmon, hPeval⟩ := hcoeff_Ω
      refine ⟨P, hPmon, ?_⟩
      apply L₀.val.injective
      rw [map_zero]
      have hhom := Polynomial.hom_eval₂ P (algebraMap R L₀) L₀.val.toRingHom
        ⟨(φ b).coeff k, hcoeff_L₀ k⟩
      have hmap : L₀.val.toRingHom.comp (algebraMap R L₀) = toΩ := by ext r; rfl
      rw [hmap] at hhom
      exact hhom.trans hPeval
    let coeffA₀ : ℕ → A₀ := fun k ↦ ⟨⟨(φ b).coeff k, hcoeff_L₀ k⟩, hcoeff_int k⟩
    let p : Polynomial A₀ := ∑ k ∈ (φ b).support, Polynomial.monomial k (coeffA₀ k)
    refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
    change algebraMap (Polynomial Ω) (RatFunc Ω) (p.map toΩ_A₀) = (y.1 : RatFunc Ω)
    rw [hy_val]
    apply congrArg (algebraMap (Polynomial Ω) (RatFunc Ω))
    ext k
    rw [Polynomial.coeff_map]
    have hcoeff_p : p.coeff k = if k ∈ (φ b).support then coeffA₀ k else 0 := by
      change (Polynomial.lcoeff A₀ k) p = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq']
    rw [hcoeff_p]
    split_ifs with hk
    · rfl
    · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hk).symm
  let eB_polyA₀ : B ≃+* Polynomial A₀ :=
    eB_IC.toRingEquiv.trans (RingEquiv.ofBijective toIC ⟨htoIC_inj, htoIC_surj⟩).symm
  refine ⟨eB_polyA₀, fun p ↦ ?_⟩
  apply htoIC_inj
  have h1 : toIC (eB_polyA₀ (algebraMap (Polynomial R) B p)) =
      eB_IC (algebraMap (Polynomial R) B p) :=
    (RingEquiv.ofBijective toIC ⟨htoIC_inj, htoIC_surj⟩).apply_symm_apply _
  rw [h1, eB_IC.commutes]
  apply Subtype.ext; apply Subtype.ext
  change (algebraMap (Polynomial R) F₂ p : RatFunc Ω) =
    algebraMap (Polynomial Ω) (RatFunc Ω) ((p.map (algebraMap R A₀)).map toΩ_A₀)
  rw [hPR_F₂, Polynomial.map_map]; rfl

/-- **Polynomial-ring descent**: if `R` is an integrally closed domain of characteristic zero such
that every finite étale integral domain over `R` is trivial, then every finite étale integral
domain over `Polynomial R` is also trivial. -/
theorem bijective_algebraMap_of_etale_domain_polynomial
    {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
    (hR : ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra R A]
      [Module.Finite R A] [Algebra.Etale R A], Function.Bijective (algebraMap R A))
    {B : Type u} [CommRing B] [IsDomain B] [Algebra (Polynomial R) B]
    [Module.Finite (Polynomial R) B] [Algebra.Etale (Polynomial R) B] :
    Function.Bijective (algebraMap (Polynomial R) B) := by
  classical
  let E := FractionRing R
  let Ω := AlgebraicClosure E
  have : CharZero E := ⟨fun a b hab ↦
    Nat.cast_injective (IsFractionRing.injective R E (by simpa only [map_natCast] using hab))⟩
  have : CharZero (RatFunc E) := ⟨fun a b hab ↦
    Nat.cast_injective ((algebraMap E (RatFunc E)).injective
      (by simpa only [map_natCast] using hab))⟩
  let toΩ : R →+* Ω := (algebraMap E Ω).comp (algebraMap R E)
  let polyToΩ : Polynomial R →+* Polynomial Ω := Polynomial.mapRingHom toΩ
  have hpolyToΩ_inj : Function.Injective polyToΩ :=
    Polynomial.map_injective toΩ ((algebraMap E Ω).injective.comp (IsFractionRing.injective R E))
  obtain ⟨φ, hφ_comm⟩ := exists_ringHom_polynomial_algebraicClosure (R := R) (B := B)
  have : Algebra.IsIntegral (Polynomial R) B := Algebra.IsIntegral.of_finite (Polynomial R) B
  have hφ_inj : Function.Injective φ := by
    let _ : Algebra (Polynomial R) (Polynomial Ω) := polyToΩ.toAlgebra
    let φAlg : B →ₐ[Polynomial R] Polynomial Ω :=
      { φ with commutes' := fun p ↦ RingHom.congr_fun hφ_comm p }
    exact injective_algHom_of_isIntegral_domain φAlg hpolyToΩ_inj
  let polyToRatE : Polynomial R →+* RatFunc E :=
    (algebraMap (Polynomial E) (RatFunc E)).comp (Polynomial.mapRingHom (algebraMap R E))
  let _ : Algebra (Polynomial R) (RatFunc E) := polyToRatE.toAlgebra
  have : IsFractionRing (Polynomial R) (RatFunc E) := isFractionRing_polynomial_ratFunc (R := R)
  have : IsIntegrallyClosedIn (Polynomial R) (RatFunc E) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (RatFunc E)).mp inferInstance
  let _ : Algebra (RatFunc E) (RatFunc Ω) := (ratFuncMapRingHom (algebraMap E Ω)).toAlgebra
  let _ : Algebra (Polynomial R) (RatFunc Ω) :=
    ((algebraMap (Polynomial Ω) (RatFunc Ω)).comp polyToΩ).toAlgebra
  have : IsScalarTower (Polynomial R) (RatFunc E) (RatFunc Ω) := .of_algebraMap_eq fun p ↦ by
    change algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.map toΩ p) =
      ratFuncMapRingHom (algebraMap E Ω)
        (algebraMap (Polynomial E) (RatFunc E) (Polynomial.map (algebraMap R E) p))
    rw [ratFuncMapRingHom_algebraMap_poly, Polynomial.map_map]
  let φ_RF : B →ₐ[Polynomial R] RatFunc Ω :=
    { (algebraMap (Polynomial Ω) (RatFunc Ω)).comp φ with
      commutes' := fun p ↦ by
        have h1 : φ (algebraMap (Polynomial R) B p) = polyToΩ p := RingHom.congr_fun hφ_comm p
        change algebraMap (Polynomial Ω) (RatFunc Ω) (φ (algebraMap (Polynomial R) B p)) = _
        rw [h1]; rfl }
  let χE : RatFunc E ⊗[Polynomial R] B →ₐ[RatFunc E] RatFunc Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId (RatFunc E) (RatFunc Ω)) φ_RF
      (fun _ _ ↦ mul_comm _ _)
  have : Module.Finite (RatFunc E) χE.range :=
    Module.Finite.of_surjective χE.rangeRestrict.toLinearMap χE.rangeRestrict_surjective
  let F₂ : IntermediateField (RatFunc E) (RatFunc Ω) :=
    { χE.range with inv_mem' := fun {x} hx ↦ inv_mem_of_finite_subalgebra_poly χE.range hx }
  let χ₂ : RatFunc E ⊗[Polynomial R] B →ₐ[RatFunc E] F₂ :=
    χE.codRestrict F₂.toSubalgebra fun z ↦ ⟨z, rfl⟩
  have hχ₂_surj : Function.Surjective χ₂ := by rintro ⟨_, ⟨z, rfl⟩⟩; exact ⟨z, rfl⟩
  have hF₂_fd : FiniteDimensional (RatFunc E) F₂ :=
    Module.Finite.of_surjective χ₂.toLinearMap hχ₂_surj
  have hF₂_sep : Algebra.IsSeparable (RatFunc E) F₂ := inferInstance
  obtain ⟨L₀, _, _, hF₂_eq_L₀⟩ :=
    exists_constant_subextension_of_separable_ratFunc E F₂ hF₂_fd hF₂_sep
  let _ : Algebra (Polynomial R) F₂ :=
    ((algebraMap (RatFunc E) F₂).comp (algebraMap (Polynomial R) (RatFunc E))).toAlgebra
  have : IsScalarTower (Polynomial R) (RatFunc E) F₂ := .of_algebraMap_eq fun _ ↦ rfl
  let ψB : B →ₐ[Polynomial R] F₂ :=
    (χ₂.restrictScalars (Polynomial R)).comp Algebra.TensorProduct.includeRight
  have hψB_val : ∀ b : B, (ψB b : RatFunc Ω) = algebraMap (Polynomial Ω) (RatFunc Ω) (φ b) :=
    fun b ↦ by
      change algebraMap (RatFunc E) (RatFunc Ω) 1 * φ_RF b = _; rw [map_one, one_mul]; rfl
  have hψB_inj : Function.Injective ψB := fun x y hxy ↦
    hφ_inj (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω) <| by
      rw [← hψB_val x, ← hψB_val y, congrArg Subtype.val hxy])
  let eB_IC : B ≃ₐ[Polynomial R] integralClosure (Polynomial R) F₂ :=
    (AlgEquiv.ofInjective ψB hψB_inj).trans
      (Subalgebra.equivOfEq _ _ (AlgHom.integralClosure_eq_range_of_surjective χ₂ hχ₂_surj).symm)
  have hPR_F₂ : ∀ p : Polynomial R,
      (algebraMap (Polynomial R) F₂ p : RatFunc Ω) =
        algebraMap (Polynomial Ω) (RatFunc Ω) (p.map toΩ) := fun p ↦
    (IsScalarTower.algebraMap_apply (Polynomial R) (RatFunc E) (RatFunc Ω) p).symm
  let _ : Algebra R L₀ := ((algebraMap E L₀).comp (algebraMap R E)).toAlgebra
  let A₀ := integralClosure R L₀
  obtain ⟨eB_polyA₀, heB_polyA₀⟩ :=
    exists_ringEquiv_polynomial_integralClosure φ hφ_comm F₂ hPR_F₂ eB_IC hψB_val L₀ hF₂_eq_L₀
  obtain ⟨hA₀_fin, hA₀_et⟩ := finite_and_etale_of_polynomial_map eB_polyA₀ heB_polyA₀
  have hA₀_bij : Function.Bijective (algebraMap R A₀) := hR A₀
  have hmap_bij : Function.Bijective (Polynomial.mapRingHom (algebraMap R A₀)) :=
    ⟨Polynomial.map_injective _ hA₀_bij.1, fun q ↦ by
      let eRA₀ : R ≃+* A₀ := RingEquiv.ofBijective (algebraMap R A₀) hA₀_bij
      refine ⟨q.map eRA₀.symm.toRingHom, ?_⟩
      change (q.map eRA₀.symm.toRingHom).map eRA₀.toRingHom = q
      rw [Polynomial.map_map]; simp⟩
  have hcomp : algebraMap (Polynomial R) B =
      eB_polyA₀.symm.toRingHom.comp (Polynomial.mapRingHom (algebraMap R A₀)) := by
    apply RingHom.ext; intro p
    apply eB_polyA₀.injective
    rw [heB_polyA₀]
    change p.map (algebraMap R A₀) = eB_polyA₀ (eB_polyA₀.symm (p.map (algebraMap R A₀)))
    rw [eB_polyA₀.apply_symm_apply]
  rw [hcomp]
  exact eB_polyA₀.symm.bijective.comp hmap_bij

end PolynomialDescent

/-! ### 4. Arithmetic Affine Spaces `𝔸ⁿ_ℤ` and Triviality of `π₁` -/

section ArithmeticAffineSpaces

/-- `MvPolynomial (Fin n) ℤ` is integrally closed in its fraction field. -/
theorem integralClosure_mvPolynomialInt_eq_bot (n : ℕ) :
    integralClosure (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ)) = ⊥ :=
  IsIntegrallyClosed.integralClosure_eq_bot (R := MvPolynomial (Fin n) ℤ)
    (FractionRing (MvPolynomial (Fin n) ℤ))

/-- Every finite étale integral domain over `MvPolynomial (Fin n) ℤ` is trivial, i.e.,
`algebraMap (MvPolynomial (Fin n) ℤ) B` is bijective. -/
theorem bijective_algebraMap_of_etale_domain_mvPolynomialInt :
    ∀ (n : ℕ) {B : Type} [CommRing B] [IsDomain B] [Algebra (MvPolynomial (Fin n) ℤ) B]
      [Module.Finite (MvPolynomial (Fin n) ℤ) B] [Algebra.Etale (MvPolynomial (Fin n) ℤ) B],
      Function.Bijective (algebraMap (MvPolynomial (Fin n) ℤ) B)
  | 0, B, _, _, _, _, _ =>
    bijective_algebraMap_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toRingEquiv
      (by
        intro A _ _ hAlg _ _
        obtain rfl : hAlg = Ring.toIntAlgebra A :=
          Algebra.algebra_ext _ _ fun z ↦ RingHom.congr_fun (RingHom.ext_int _ _) z
        exact bijective_algebraMap_of_etale_domain_int (B := A))
  | n + 1, B, _, _, _, _, _ => by
    have : CharZero (MvPolynomial (Fin n) ℤ) := ⟨fun a b hab ↦ by
      have h1 : MvPolynomial.C (a : ℤ) = (MvPolynomial.C (b : ℤ) : MvPolynomial (Fin n) ℤ) := by
        rw [map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ),
          map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ)]
        exact hab
      exact Nat.cast_injective (MvPolynomial.C_injective (Fin n) ℤ h1)⟩
    exact bijective_algebraMap_of_ringEquiv (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
      (by
        intro A _ _ _ _ _
        exact bijective_algebraMap_of_etale_domain_polynomial
          (by intro C _ _ _ _ _; exact bijective_algebraMap_of_etale_domain_mvPolynomialInt n))

/-- If `B` is a finite étale algebra over an integrally closed domain `R` whose prime spectrum is
connected, then `B` is an integral domain. -/
private lemma isDomain_of_etale_connectedSpace {R B : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    [ConnectedSpace (PrimeSpectrum B)] :
    IsDomain B := by
  have : Nontrivial B := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact IsEmpty.false (Classical.arbitrary (PrimeSpectrum B))
  have hSpec_surj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    let f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
    have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    have : Etale f :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have hclopen : IsClopen (Set.range f) :=
      ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
    exact ⟨Set.range_eq_univ.mp (hclopen.eq_univ ⟨f (Classical.arbitrary _), _, rfl⟩)⟩
  let K := FractionRing R
  have hKB_nontriv : Nontrivial (K ⊗[R] B) := by
    have hinj : Function.Injective (algebraMap R B) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      obtain ⟨q, hq⟩ := hSpec_surj.1 ⟨⊥, Ideal.isPrime_bot⟩
      have hmem : r ∈ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R).asIdeal := by
        rw [← hq]; change algebraMap R B r ∈ q.asIdeal; rw [hr]; exact q.asIdeal.zero_mem
      exact hr0 (Ideal.mem_bot.mp hmem)
    have hinjK : Function.Injective (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] B) := by
      have h1 := Module.Flat.lTensor_preserves_injective_linearMap
        (M := K) (Algebra.linearMap R B) hinj
      intro x y hxy
      have h2 := h1 (show (LinearMap.lTensor K (Algebra.linearMap R B)) (x ⊗ₜ 1) =
          (LinearMap.lTensor K (Algebra.linearMap R B)) (y ⊗ₜ 1) by
        simpa [Algebra.TensorProduct.includeLeft_apply] using hxy)
      simpa using congrArg (TensorProduct.rid R K) h2
    exact Function.Injective.nontrivial hinjK
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (K ⊗[R] B)
  let F := (K ⊗[R] B) ⧸ 𝔪
  let _ : Field F := Ideal.Quotient.field 𝔪
  let χ : K ⊗[R] B →ₐ[K] F := Ideal.Quotient.mkₐ K 𝔪
  have hχ_surj : Function.Surjective χ := Ideal.Quotient.mk_surjective
  have : Algebra.FormallyEtale K (K ⊗[R] B) := inferInstance
  have : Algebra.EssFiniteType K (K ⊗[R] B) := inferInstance
  have : Algebra.IsSeparable K F := inferInstance
  have : FiniteDimensional K F := Module.Finite.of_surjective χ.toLinearMap hχ_surj
  have : IsIntegrallyClosedIn R K := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹_›
  have hB₀_eq : integralClosure R F =
      ((χ.restrictScalars R).comp Algebra.TensorProduct.includeRight).range :=
    AlgHom.integralClosure_eq_range_of_surjective χ hχ_surj
  let ψ : B →ₐ[R] F := (χ.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let ψ₀ : B →ₐ[R] integralClosure R F :=
    (Subalgebra.equivOfEq _ _ hB₀_eq.symm).toAlgHom.comp ψ.rangeRestrict
  have hψ₀_surj : Function.Surjective ψ₀ :=
    (Subalgebra.equivOfEq _ _ hB₀_eq.symm).surjective.comp ψ.rangeRestrict_surjective
  have hinj_inc : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  obtain ⟨e₀, he₀, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker χ)
  have heint : _root_.IsIntegral R (1 - e₀) :=
    ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)),
      by simp [pow_two, he₀.one_sub.eq]⟩
  obtain ⟨e, he⟩ := heint.exists_includeRight_eq
  have he' : IsIdempotentElem e :=
    isIdempotentElem_iff.mpr <| hinj_inc <| by rw [map_mul, he, he₀.one_sub.eq]
  have h1e : Algebra.TensorProduct.includeRight (1 - e) = e₀ := by
    rw [map_sub, he, map_one, sub_sub_cancel]
  have hker_eq : RingHom.ker ψ₀.toRingHom = Ideal.span {1 - e} := by
    ext b
    have hmem_iff : b ∈ RingHom.ker ψ₀.toRingHom ↔ b ∈ RingHom.ker ψ.toRingHom := by
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ₀,
        AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.equivOfEq_apply, Subtype.ext_iff,
        ZeroMemClass.coe_zero]
      rfl
    rw [hmem_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change (χ.restrictScalars R) (Algebra.TensorProduct.includeRight b) = 0 ↔
      b ∈ Ideal.span {1 - e}
    rw [AlgHom.restrictScalars_apply, ← RingHom.mem_ker, hker,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨b, hinj_inc ?_⟩
      rw [map_mul, h1e, ← hw, mul_assoc, he₀.eq]
    · rintro ⟨w, rfl⟩
      exact ⟨Algebra.TensorProduct.includeRight w, by rw [← h1e, map_mul]⟩
  rcases he'.one_sub.eq_zero_or_eq_one_of_preconnectedSpace with h0 | h1
  · have hψ₀_inj : Function.Injective ψ₀.toRingHom := by
      rw [RingHom.injective_iff_ker_eq_bot, hker_eq, h0, Ideal.span_singleton_eq_bot]
    exact (RingEquiv.ofBijective ψ₀.toRingHom ⟨hψ₀_inj, hψ₀_surj⟩).toMulEquiv.isDomain
      (integralClosure R F)
  · exfalso
    have h1_ker : (1 : B) ∈ RingHom.ker ψ₀.toRingHom := by
      rw [hker_eq, h1]; exact Ideal.subset_span rfl
    rw [RingHom.mem_ker, map_one] at h1_ker
    exact one_ne_zero h1_ker

private lemma isIso_of_isConnected_spec {R : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R]
    (hR : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra R B]
      [Module.Finite R B] [Algebra.Etale R B], Function.Bijective (algebraMap R B))
    (Y : FiniteEtaleScheme (Spec (.of R))) [PreGaloisCategory.IsConnected Y] :
    IsIso Y.obj.hom := by
  have : IsAffine Y.obj.left := isAffine_of_isAffineHom Y.obj.hom
  let B : Type u := Γ(Y.obj.left, ⊤)
  let eY : Y.obj.left ≅ Spec (.of B) := Y.obj.left.isoSpec
  let φ : R →+* B := ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.obj.hom.appTop).hom
  let _ : Algebra R B := φ.toAlgebra
  have hSpec_eq : eY.inv ≫ Y.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [Iso.inv_comp_eq]
    have h1 : eY.hom ≫ Spec.map Y.obj.hom.appTop = Y.obj.hom ≫ (Spec (.of R)).isoSpec.hom :=
      Scheme.isoSpec_hom_naturality Y.obj.hom
    have h2 : (Spec (.of R)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv =
        𝟙 (Spec (.of R)) := by
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc Y.obj.hom = Y.obj.hom ≫ 𝟙 (Spec (.of R)) := (Category.comp_id _).symm
      _ = Y.obj.hom ≫ (Spec (.of R)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
          rw [h2]
      _ = (eY.hom ≫ Spec.map Y.obj.hom.appTop) ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
          rw [← Category.assoc, ← h1]
      _ = eY.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.obj.hom.appTop) := by
          rw [Category.assoc, ← Spec.map_comp]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [← hSpec_eq]; infer_instance
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    rw [← hSpec_eq]; infer_instance
  have : Module.Finite R B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp ‹_›)
  have : Algebra.Etale R B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ‹_›)
  have hconnY : ConnectedSpace Y.obj.left := connectedSpace_of_isConnected Y
  have hconnB : ConnectedSpace (PrimeSpectrum B) :=
    (Scheme.homeoOfIso eY).connectedSpace_iff.mp hconnY
  have : IsDomain B := isDomain_of_etale_connectedSpace (R := R) (B := B)
  let eRB : R ≃+* B := RingEquiv.ofBijective (algebraMap R B) (hR B)
  have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    have heq : Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        (Scheme.Spec.mapIso eRB.toCommRingCatIso.op).hom := rfl
    rw [heq]; infer_instance
  have h1 : Y.obj.hom = eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← hSpec_eq, Iso.hom_inv_id_assoc]
  rw [h1]; infer_instance

private lemma subsingleton_aut_fiber_of_forall_isConnected_isIso {S : Scheme.{u}} [ConnectedSpace S]
    (hS : ∀ Y : FiniteEtaleScheme S, PreGaloisCategory.IsConnected Y → IsIso Y.obj.hom)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    Subsingleton (Aut (TauCeti.FiniteEtaleScheme.fiber s)) := by
  have hmap1 : mapAutFiber (𝟙 S) (Category.comp_id s) = 1 := by
    rw [mapAutFiber_eq_one_iff_forall_isConnected_isSplitTrivial]
    intro X hX
    have : IsIso X.obj.hom := hS X hX
    have hsplitX : PreGaloisCategory.IsSplitTrivial X :=
      (PreGaloisCategory.isSplitTrivial_iff_isTerminal X).mpr ⟨isTerminalOfIsIsoHom X⟩
    exact (PreGaloisCategory.isSplitTrivial_congr (pullbackId.app X)).mpr hsplitX
  rw [mapAutFiber_id] at hmap1
  refine ⟨fun σ τ ↦ ?_⟩
  have hσ : σ = 1 := by
    simpa using congrArg (fun f : Aut (fiber s) →ₜ* Aut (fiber s) ↦ f σ) hmap1
  have hτ : τ = 1 := by
    simpa using congrArg (fun f : Aut (fiber s) →ₜ* Aut (fiber s) ↦ f τ) hmap1
  rw [hσ, hτ]

/-- Every connected finite étale scheme over `Spec ℤ[t₁, …, tₙ]` is isomorphic to the base. -/
theorem isIso_of_isConnected_specMvPolynomialInt (n : ℕ)
    (Y : FiniteEtaleScheme (Spec (.of (MvPolynomial (Fin n) ℤ))))
    [PreGaloisCategory.IsConnected Y] :
    IsIso Y.obj.hom :=
  isIso_of_isConnected_spec
    (by intro B _ _ _ _ _; exact bijective_algebraMap_of_etale_domain_mvPolynomialInt n) Y

/-- The étale fundamental group of `𝔸ⁿ_ℤ = Spec ℤ[t₁, …, tₙ]` is trivial at every geometric point
`s`. -/
theorem subsingleton_aut_fiber_specMvPolynomialInt (n : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin n) ℤ))) :
    Subsingleton (Aut (TauCeti.FiniteEtaleScheme.fiber s)) :=
  subsingleton_aut_fiber_of_forall_isConnected_isIso
    (fun Y _ ↦ isIso_of_isConnected_specMvPolynomialInt n Y) s

/-- The étale fundamental group of `𝔸ⁿ_ℤ = Spec ℤ[t₁, …, tₙ]` is topologically isomorphic to the
trivial group `Multiplicative PUnit`. -/
noncomputable def autFiberSpecMvPolynomialIntContinuousMulEquivPUnit (n : ℕ) {Ω : Type}
    [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin n) ℤ))) :
    Aut (TauCeti.FiniteEtaleScheme.fiber s) ≃ₜ* Multiplicative PUnit := by
  have : Subsingleton (Aut (TauCeti.FiniteEtaleScheme.fiber s)) :=
    subsingleton_aut_fiber_specMvPolynomialInt n s
  exact
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun x ↦ Subsingleton.elim 1 x
      right_inv := fun y ↦ Subsingleton.elim 1 y
      map_mul' := fun _ _ ↦ (mul_one 1).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

@[simp]
theorem autFiberSpecMvPolynomialIntContinuousMulEquivPUnit_apply (n : ℕ) {Ω : Type}
    [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin n) ℤ)))
    (σ : Aut (TauCeti.FiniteEtaleScheme.fiber s)) :
    autFiberSpecMvPolynomialIntContinuousMulEquivPUnit n s σ = 1 :=
  Subsingleton.elim _ 1

@[simp]
theorem autFiberSpecMvPolynomialIntContinuousMulEquivPUnit_symm_apply (n : ℕ) {Ω : Type}
    [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin n) ℤ)))
    (u : Multiplicative PUnit) :
    (autFiberSpecMvPolynomialIntContinuousMulEquivPUnit n s).symm u = 1 :=
  @Subsingleton.elim _ (subsingleton_aut_fiber_specMvPolynomialInt n s) _ 1

/-- Every connected finite étale scheme over `Spec ℤ` is isomorphic to `Spec ℤ`. -/
theorem isIso_of_isConnected_specInt
    (Y : FiniteEtaleScheme (Spec (.of ℤ))) [PreGaloisCategory.IsConnected Y] :
    IsIso Y.obj.hom :=
  isIso_of_isConnected_spec
    (by
      intro B _ _ hAlg _ _
      obtain rfl : hAlg = Ring.toIntAlgebra B :=
        Algebra.algebra_ext _ _ fun z ↦ RingHom.congr_fun (RingHom.ext_int _ _) z
      exact bijective_algebraMap_of_etale_domain_int (B := B)) Y

/-- **Triviality of `π₁(Spec ℤ, s)`** (Minkowski's theorem): the étale fundamental group of `Spec ℤ`
is trivial at every geometric point `s`. -/
theorem subsingleton_aut_fiber_specInt {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of ℤ)) :
    Subsingleton (Aut (TauCeti.FiniteEtaleScheme.fiber s)) :=
  subsingleton_aut_fiber_of_forall_isConnected_isIso
    (fun Y _ ↦ isIso_of_isConnected_specInt Y) s

end ArithmeticAffineSpaces

end AlgebraicGeometry.FiniteEtale
