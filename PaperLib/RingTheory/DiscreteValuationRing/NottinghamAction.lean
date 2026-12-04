/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.EquicharacteristicCompletion

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The Nottingham Subgroup and Equivariant Formal-Neighborhood Actions on DVRs

This module constructs the Nottingham subgroup of formal power series automorphisms over an
arbitrary commutative ring and develops the equivariant formal-neighborhood representation of groups
(and `p`-groups) acting on equicharacteristic discrete valuation rings, building on
`PaperLib.RingTheory.DiscreteValuationRing.EquicharacteristicCompletion`:

1. **Tangent chain rule and Nottingham subgroup (`PowerSeries.nottinghamSubgroup`)**: over any
   commutative ring `A`, `A`-algebra endomorphisms `φ : A⟦X⟧ →ₐ[A] A⟦X⟧` with
   `constantCoeff (φ X) = 0` preserve constant coefficients and scale linear coefficients by
   `coeff 1 (φ X)`, making `{φ | constantCoeff (φ X) = 0 ∧ coeff 1 (φ X) = 1}` a subgroup of
   `A⟦X⟧ ≃ₐ[A] A⟦X⟧`, witnessed by `PowerSeries.addXSqAlgEquiv` and `PowerSeries.negXAlgEquivInt`.
2. **Induced adic-completion and formal-neighborhood actions**:
   `IsLocalRing.localQuotientSmulAlgHom` and `IsLocalRing.adicCompletionSmulAlgHom` lift a
   `G`-action on a local `k`-algebra `R` to
   `AdicCompletion (maximalIdeal R) R`, and conjugation by
   `IsDiscreteValuationRing.rationalAdicCompletionAlgEquiv` defines
   `IsDiscreteValuationRing.powerSeriesAutHom : G →* (k⟦X⟧ ≃ₐ[k] k⟦X⟧)`.
3. **`p`-group image in the Nottingham subgroup over `ZMod p`**: when `p` is prime, `k = ZMod p`,
   and `hG : IsPGroup p G`, every `g ∈ G` maps into `PowerSeries.nottinghamSubgroup (ZMod p)`,
   yielding `IsPGroup.dvrNottinghamSubgroupHom : G →* PowerSeries.nottinghamSubgroup (ZMod p)`.

## Main declarations

* `PowerSeries.constantCoeff_algHom_apply_of_constantCoeff_eq_zero`,
  `PowerSeries.coeff_one_algHom_apply_of_constantCoeff_eq_zero`,
  `PowerSeries.nottinghamSubgroup`, `PowerSeries.addXSqAlgEquiv`, `PowerSeries.negXAlgEquivInt`:
  tangent chain rule on `A⟦X⟧`, the Nottingham subgroup `Aut₀(A⟦X⟧)`, and nontrivial positive and
  negative witnesses.
* `IsLocalRing.localQuotientSmulAlgHom`, `IsLocalRing.adicCompletionSmulAlgHom`,
  `IsDiscreteValuationRing.powerSeriesAutHom`,
  `IsDiscreteValuationRing.powerSeriesAutHom_apply_jet`,
  `IsDiscreteValuationRing.powerSeriesAutHom_injective`: induced `G`-action on truncated local
  quotients and adic completions, and equivariant formal power series representation.
* `IsPGroup.powerSeriesAutHom_mem_nottinghamSubgroup`, `IsPGroup.dvrNottinghamSubgroupHom`,
  `IsPGroup.dvrNottinghamSubgroupHom_apply_jet`, `IsPGroup.dvrNottinghamSubgroupHom_injective`:
  equivariant representation of a `p`-group into `PowerSeries.nottinghamSubgroup (ZMod p)`.
-/

@[expose] public section

/-! ### Tangent chain rule and the Nottingham subgroup `Aut₀(A⟦X⟧)` -/

namespace PowerSeries

open scoped PowerSeries

section TangentChainRule

variable {A : Type*} [CommRing A]

private lemma exists_algHom_apply_eq_mod_X_sq (φ : A⟦X⟧ →ₐ[A] A⟦X⟧) (f : A⟦X⟧) :
    ∃ h : A⟦X⟧, φ f = C (constantCoeff f) + C (coeff 1 f) * φ X + φ X ^ 2 * φ h := by
  have hdvd : (X : A⟦X⟧) ^ 2 ∣ f - C (constantCoeff f) - C (coeff 1 f) * X := by
    rw [X_pow_dvd_iff]
    intro m hm
    rcases m with _ | _ | m
    · simp
    · simp
    · omega
  rcases hdvd with ⟨h, hh⟩
  have hf : f = C (constantCoeff f) + C (coeff 1 f) * X + X ^ 2 * h := by linear_combination hh
  have hC : ∀ c : A, φ (C c) = C c := fun c ↦ by rw [← algebraMap_eq, φ.commutes]
  refine ⟨h, ?_⟩
  conv_lhs => rw [hf]
  rw [map_add, map_add, map_mul, map_mul, map_pow, hC, hC]

/-- Any `A`-algebra endomorphism `φ : A⟦X⟧ →ₐ[A] A⟦X⟧` satisfying `constantCoeff (φ X) = 0`
preserves constant coefficients on all formal power series `f ∈ A⟦X⟧`. -/
theorem constantCoeff_algHom_apply_of_constantCoeff_eq_zero {φ : A⟦X⟧ →ₐ[A] A⟦X⟧}
    (hφ : constantCoeff (φ X) = 0) (f : A⟦X⟧) :
    constantCoeff (φ f) = constantCoeff f := by
  obtain ⟨h, hφf⟩ := exists_algHom_apply_eq_mod_X_sq φ f
  rw [hφf]
  simp [hφ]

/-- Tangent chain rule on `A⟦X⟧`: if `φ : A⟦X⟧ →ₐ[A] A⟦X⟧` satisfies `constantCoeff (φ X) = 0`,
then `coeff 1 (φ f) = coeff 1 f * coeff 1 (φ X)` for every `f ∈ A⟦X⟧`. -/
theorem coeff_one_algHom_apply_of_constantCoeff_eq_zero {φ : A⟦X⟧ →ₐ[A] A⟦X⟧}
    (hφ : constantCoeff (φ X) = 0) (f : A⟦X⟧) :
    coeff 1 (φ f) = coeff 1 f * coeff 1 (φ X) := by
  obtain ⟨h, hφf⟩ := exists_algHom_apply_eq_mod_X_sq φ f
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr hφ
  have hsq : coeff 1 (φ X ^ 2 * φ h) = 0 := by
    have hdvd : (X : A⟦X⟧) ^ 2 ∣ φ X ^ 2 * φ h := ⟨g ^ 2 * φ h, by rw [hg]; ring⟩
    exact X_pow_dvd_iff.mp hdvd 1 (by omega)
  rw [hφf, map_add, map_add, hsq, add_zero]
  simp

/-- If `φ₁, φ₂ : A⟦X⟧ ≃ₐ[A] A⟦X⟧` satisfy `constantCoeff (φ₁ X) = 0` and
`constantCoeff (φ₂ X) = 0`, then `constantCoeff ((φ₁ * φ₂) X) = 0`. -/
theorem constantCoeff_mul_X_of_constantCoeff_eq_zero {φ₁ φ₂ : A⟦X⟧ ≃ₐ[A] A⟦X⟧}
    (h₁ : constantCoeff (φ₁ X) = 0) (h₂ : constantCoeff (φ₂ X) = 0) :
    constantCoeff ((φ₁ * φ₂) X) = 0 :=
  (constantCoeff_algHom_apply_of_constantCoeff_eq_zero (φ := φ₁.toAlgHom) h₁ (φ₂ X)).trans h₂

/-- First-order chain rule for `φ₁, φ₂ : A⟦X⟧ ≃ₐ[A] A⟦X⟧`: when `constantCoeff (φ₁ X) = 0`,
`coeff 1 ((φ₁ * φ₂) X) = coeff 1 (φ₁ X) * coeff 1 (φ₂ X)`. -/
theorem coeff_one_mul_X_of_constantCoeff_eq_zero {φ₁ φ₂ : A⟦X⟧ ≃ₐ[A] A⟦X⟧}
    (h₁ : constantCoeff (φ₁ X) = 0) :
    coeff 1 ((φ₁ * φ₂) X) = coeff 1 (φ₁ X) * coeff 1 (φ₂ X) :=
  (coeff_one_algHom_apply_of_constantCoeff_eq_zero (φ := φ₁.toAlgHom) h₁ (φ₂ X)).trans
    (mul_comm _ _)

end TangentChainRule

section NottinghamSubgroup

/-- The Nottingham subgroup `Aut₀(A⟦X⟧) ≤ (A⟦X⟧ ≃ₐ[A] A⟦X⟧)` of `A`-algebra automorphisms `φ`
that preserve `(X)` and act tangentially as the identity modulo `(X ^ 2)`
(`constantCoeff (φ X) = 0` and `coeff 1 (φ X) = 1`). -/
def nottinghamSubgroup (A : Type*) [CommRing A] : Subgroup (A⟦X⟧ ≃ₐ[A] A⟦X⟧) where
  carrier := {φ | constantCoeff (φ X) = 0 ∧ coeff 1 (φ X) = 1}
  one_mem' := ⟨constantCoeff_X, coeff_one_X⟩
  mul_mem' {φ₁ φ₂} h₁ h₂ :=
    ⟨constantCoeff_mul_X_of_constantCoeff_eq_zero h₁.1 h₂.1, by
      rw [coeff_one_mul_X_of_constantCoeff_eq_zero (φ₂ := φ₂) h₁.1, h₁.2, h₂.2, mul_one]⟩
  inv_mem' {φ} hφ := by
    have hinv : φ (φ⁻¹ X) = X := by simp
    have h0 : constantCoeff (φ⁻¹ X) = 0 := by
      have hc := constantCoeff_algHom_apply_of_constantCoeff_eq_zero (φ := φ.toAlgHom) hφ.1 (φ⁻¹ X)
      simpa [hinv] using hc.symm
    refine ⟨h0, ?_⟩
    have h1 := coeff_one_algHom_apply_of_constantCoeff_eq_zero (φ := φ.toAlgHom) hφ.1 (φ⁻¹ X)
    simpa [hinv, hφ.2] using h1.symm

/-- Definitional unfolding of `PowerSeries.nottinghamSubgroup`. -/
lemma nottinghamSubgroup_def (A : Type*) [CommRing A] :
    (nottinghamSubgroup A : Set (A⟦X⟧ ≃ₐ[A] A⟦X⟧)) =
      {φ | constantCoeff (φ X) = 0 ∧ coeff 1 (φ X) = 1} := rfl

@[simp, grind =]
lemma mem_nottinghamSubgroup_iff {A : Type*} [CommRing A] {φ : A⟦X⟧ ≃ₐ[A] A⟦X⟧} :
    φ ∈ nottinghamSubgroup A ↔ constantCoeff (φ X) = 0 ∧ coeff 1 (φ X) = 1 := Iff.rfl

end NottinghamSubgroup

end PowerSeries

end

public section

namespace PowerSeries

open scoped PowerSeries

private lemma constantCoeff_X_add_X_sq (A : Type*) [CommRing A] :
    constantCoeff ((X : A⟦X⟧) + X ^ 2) = 0 := by
  simp

private lemma coeff_one_X_add_X_sq (A : Type*) [CommRing A] :
    coeff 1 ((X : A⟦X⟧) + X ^ 2) = 1 := by
  have hsq : coeff 1 ((X : A⟦X⟧) ^ 2) = 0 :=
    X_pow_dvd_iff.mp (dvd_refl (X ^ 2)) 1 (by omega)
  rw [map_add, coeff_one_X, hsq, add_zero]

private lemma isUnit_coeff_one_X_add_X_sq (A : Type*) [CommRing A] :
    IsUnit (coeff 1 ((X : A⟦X⟧) + X ^ 2)) :=
  coeff_one_X_add_X_sq A ▸ isUnit_one

/-- The formal power series `A`-algebra automorphism substituting `X ↦ X + X ^ 2`. -/
noncomputable def addXSqAlgEquiv (A : Type*) [CommRing A] : A⟦X⟧ ≃ₐ[A] A⟦X⟧ :=
  let P : A⟦X⟧ := X + X ^ 2
  let hP0 : P.constantCoeff = 0 := constantCoeff_X_add_X_sq A
  let hPu : IsUnit (P.coeff 1) := isUnit_coeff_one_X_add_X_sq A
  let hPs : HasSubst P := HasSubst.of_constantCoeff_zero' hP0
  let Q : A⟦X⟧ := P.substInvOfIsUnit hPu
  let hQs : HasSubst Q := HasSubst.substInvOfIsUnit P hPu
  AlgEquiv.ofAlgHom (substAlgHom hPs) (substAlgHom hQs)
    (AlgHom.ext fun f ↦ by
      change substAlgHom hPs (substAlgHom hQs f) = f
      rw [coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply hQs hPs,
        P.subst_substInvOfIsUnit_left hP0 hPu, X_subst])
    (AlgHom.ext fun f ↦ by
      change substAlgHom hQs (substAlgHom hPs f) = f
      rw [coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply hPs hQs,
        P.subst_substInvOfIsUnit_right hP0 hPu, X_subst])

@[simp, grind =]
theorem addXSqAlgEquiv_X (A : Type*) [CommRing A] :
    addXSqAlgEquiv A X = X + X ^ 2 :=
  substAlgHom_X (HasSubst.of_constantCoeff_zero' (constantCoeff_X_add_X_sq A))

/-- Substitution of `X + X ^ 2` belongs to `PowerSeries.nottinghamSubgroup A`. -/
theorem addXSqAlgEquiv_mem_nottinghamSubgroup (A : Type*) [CommRing A] :
    addXSqAlgEquiv A ∈ nottinghamSubgroup A := by
  rw [mem_nottinghamSubgroup_iff, addXSqAlgEquiv_X]
  exact ⟨constantCoeff_X_add_X_sq A, coeff_one_X_add_X_sq A⟩

/-- Over any nontrivial commutative ring `A`, `PowerSeries.addXSqAlgEquiv A` is not the identity
automorphism. -/
theorem addXSqAlgEquiv_ne_one (A : Type*) [CommRing A] [Nontrivial A] :
    addXSqAlgEquiv A ≠ 1 := by
  intro h
  have h2 := congr_arg (coeff 2) (DFunLike.congr_fun h (X : A⟦X⟧))
  simp [coeff_X] at h2

/-- Positive non-vacuity witness: over any nontrivial commutative ring `A`,
`PowerSeries.nottinghamSubgroup A` contains a non-identity automorphism. -/
theorem exists_ne_one_mem_nottinghamSubgroup (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ φ : A⟦X⟧ ≃ₐ[A] A⟦X⟧, φ ≠ 1 ∧ φ ∈ nottinghamSubgroup A :=
  ⟨addXSqAlgEquiv A, addXSqAlgEquiv_ne_one A, addXSqAlgEquiv_mem_nottinghamSubgroup A⟩

/-- The involutive `ℤ`-algebra automorphism of `ℤ⟦X⟧` sending `X ↦ -X`. -/
noncomputable def negXAlgEquivInt : ℤ⟦X⟧ ≃ₐ[ℤ] ℤ⟦X⟧ :=
  have hinv : (rescaleAlgHom (-1 : ℤ)).comp (rescaleAlgHom (-1 : ℤ)) = AlgHom.id ℤ ℤ⟦X⟧ := by
    apply AlgHom.ext
    intro f
    have h1 : rescaleAlgHom (-1 : ℤ) f = rescale (-1 : ℤ) f :=
      DFunLike.congr_fun (coe_rescaleAlgHom (-1 : ℤ)) f
    have h2 : rescaleAlgHom (-1 : ℤ) (rescale (-1 : ℤ) f) =
        rescale (-1 : ℤ) (rescale (-1 : ℤ) f) :=
      DFunLike.congr_fun (coe_rescaleAlgHom (-1 : ℤ)) _
    rw [AlgHom.comp_apply, AlgHom.id_apply, h1, h2, rescale_rescale,
      show (-1 : ℤ) * -1 = 1 by ring, rescale_one, RingHom.id_apply]
  AlgEquiv.ofAlgHom (rescaleAlgHom (-1 : ℤ)) (rescaleAlgHom (-1 : ℤ)) hinv hinv

@[simp, grind =]
theorem negXAlgEquivInt_X : negXAlgEquivInt X = -X := by
  have h1 : negXAlgEquivInt X = rescale (-1 : ℤ) X :=
    DFunLike.congr_fun (coe_rescaleAlgHom (-1 : ℤ)) X
  rw [h1]
  ext n
  rw [coeff_rescale, map_neg, coeff_X]
  by_cases hn : n = 1 <;> simp [hn]

/-- The involution `X ↦ -X` on `ℤ⟦X⟧` does not belong to `PowerSeries.nottinghamSubgroup ℤ`. -/
theorem negXAlgEquivInt_notMem_nottinghamSubgroup :
    negXAlgEquivInt ∉ nottinghamSubgroup ℤ := by
  rw [mem_nottinghamSubgroup_iff, negXAlgEquivInt_X]
  rintro ⟨_, h1⟩
  have hneg : coeff 1 (-X : ℤ⟦X⟧) = -1 := by simp
  omega

/-- Negative non-tautology witness: there exists a `ℤ`-algebra automorphism of `ℤ⟦X⟧` outside
`PowerSeries.nottinghamSubgroup ℤ`. -/
theorem exists_notMem_nottinghamSubgroup :
    ∃ φ : ℤ⟦X⟧ ≃ₐ[ℤ] ℤ⟦X⟧, φ ∉ nottinghamSubgroup ℤ :=
  ⟨negXAlgEquivInt, negXAlgEquivInt_notMem_nottinghamSubgroup⟩

end PowerSeries

end

@[expose] public section

/-! ### Induced group action on truncated local quotients and adic completions -/

namespace IsLocalRing

local notation "R̂(" R ")" => AdicCompletion (maximalIdeal R) R

section LocalCompletionAction

private lemma smul_mem_maximalIdeal_pow {R G : Type*} [CommRing R] [IsLocalRing R]
    [Group G] [MulSemiringAction G R] (g : G) (n : ℕ) {r : R} (hr : r ∈ maximalIdeal R ^ n) :
    g • r ∈ maximalIdeal R ^ n := by
  let τ : R ≃+* R := MulSemiringAction.toRingAut G R g
  have hmap_max : (maximalIdeal R).map τ.toRingHom ≤ maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun hu ↦ hx (by simpa using hu.map τ.symm.toRingHom)
  have hpow : (maximalIdeal R ^ n).map τ.toRingHom ≤ maximalIdeal R ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap_max n
  exact hpow (Ideal.mem_map_of_mem τ.toRingHom hr)

/-- Elements of `maximalIdeal R ^ n` map to `0` in `R ⧸ maximalIdeal R ^ n` after acting by `g`. -/
lemma mkₐ_comp_toAlgAut_eq_zero_of_mem_maximalIdeal_pow (k : Type*) {R G : Type*} [CommRing k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] (g : G) (n : ℕ) (r : R) (hr : r ∈ maximalIdeal R ^ n) :
    ((Ideal.Quotient.mkₐ k (maximalIdeal R ^ n)).comp
      (MulSemiringAction.toAlgAut G k R g).toAlgHom) r = 0 := by
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom,
    MulSemiringAction.toAlgAut_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact smul_mem_maximalIdeal_pow g n hr

/-- Quotient `k`-algebra endomorphism of `R ⧸ maximalIdeal R ^ n` induced by `g ∈ G` acting by
`k`-algebra automorphisms on a commutative local `k`-algebra `R`. -/
noncomputable def localQuotientSmulAlgHom (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g : G) (n : ℕ) :
    (R ⧸ maximalIdeal R ^ n) →ₐ[k] (R ⧸ maximalIdeal R ^ n) :=
  Ideal.Quotient.liftₐ (maximalIdeal R ^ n)
    ((Ideal.Quotient.mkₐ k (maximalIdeal R ^ n)).comp
      (MulSemiringAction.toAlgAut G k R g).toAlgHom)
    (mkₐ_comp_toAlgAut_eq_zero_of_mem_maximalIdeal_pow k g n)

/-- Definitional unfolding of `IsLocalRing.localQuotientSmulAlgHom`. -/
lemma localQuotientSmulAlgHom_def (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g : G) (n : ℕ) :
    localQuotientSmulAlgHom (R := R) k g n =
      Ideal.Quotient.liftₐ (maximalIdeal R ^ n)
        ((Ideal.Quotient.mkₐ k (maximalIdeal R ^ n)).comp
          (MulSemiringAction.toAlgAut G k R g).toAlgHom)
        (mkₐ_comp_toAlgAut_eq_zero_of_mem_maximalIdeal_pow k g n) := rfl

@[simp, grind =]
lemma localQuotientSmulAlgHom_mk (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g : G) (n : ℕ) (r : R) :
    localQuotientSmulAlgHom k g n (Ideal.Quotient.mk (maximalIdeal R ^ n) r) =
      Ideal.Quotient.mk (maximalIdeal R ^ n) (g • r) := rfl

/-- Compatibility of `IsLocalRing.localQuotientSmulAlgHom` with quotient transition maps. -/
lemma factorₐ_comp_localQuotientSmulAlgHom_evalₐ (k : Type*) {R G : Type*} [CommRing k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] (g : G) {a b : ℕ} (hab : a ≤ b) :
    (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hab)).comp
      ((localQuotientSmulAlgHom (R := R) k g b).comp
        ((AdicCompletion.evalₐ (maximalIdeal R) b).restrictScalars k)) =
    (localQuotientSmulAlgHom (R := R) k g a).comp
      ((AdicCompletion.evalₐ (maximalIdeal R) a).restrictScalars k) := by
  ext x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) b x)
  have hfac := AdicCompletion.factor_evalₐ hab x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rw [← hfac, ← hr, localQuotientSmulAlgHom_mk]
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hab) _ =
    localQuotientSmulAlgHom k g a (Ideal.Quotient.factor _ _)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, localQuotientSmulAlgHom_mk]

/-- Induced `k`-algebra endomorphism of `AdicCompletion (maximalIdeal R) R` associated with `g ∈ G`
acting by `k`-algebra automorphisms on a commutative local `k`-algebra `R`. -/
noncomputable def adicCompletionSmulAlgHom (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R] (g : G) :
    R̂(R) →ₐ[k] R̂(R) :=
  AdicCompletion.liftAlgHom (maximalIdeal R)
    (fun n ↦ (localQuotientSmulAlgHom (R := R) k g n).comp
      ((AdicCompletion.evalₐ (maximalIdeal R) n).restrictScalars k))
    (fun hab ↦ factorₐ_comp_localQuotientSmulAlgHom_evalₐ (R := R) k g hab)

/-- Definitional unfolding of `IsLocalRing.adicCompletionSmulAlgHom`. -/
lemma adicCompletionSmulAlgHom_def (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R] (g : G) :
    adicCompletionSmulAlgHom (R := R) k g =
      AdicCompletion.liftAlgHom (maximalIdeal R)
        (fun n ↦ (localQuotientSmulAlgHom (R := R) k g n).comp
          ((AdicCompletion.evalₐ (maximalIdeal R) n).restrictScalars k))
        (fun hab ↦ factorₐ_comp_localQuotientSmulAlgHom_evalₐ (R := R) k g hab) := rfl

@[simp, grind =]
lemma evalₐ_adicCompletionSmulAlgHom (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g : G) (n : ℕ) (x : R̂(R)) :
    AdicCompletion.evalₐ (maximalIdeal R) n (adicCompletionSmulAlgHom k g x) =
      localQuotientSmulAlgHom k g n (AdicCompletion.evalₐ (maximalIdeal R) n x) := by
  rw [adicCompletionSmulAlgHom_def, AdicCompletion.evalₐ_liftAlgHom, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply]

@[simp, grind =]
lemma adicCompletionSmulAlgHom_algebraMap (k : Type*) {R G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g : G) (r : R) :
    adicCompletionSmulAlgHom k g (algebraMap R (R̂(R)) r) = algebraMap R (R̂(R)) (g • r) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionSmulAlgHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, localQuotientSmulAlgHom_mk]

/-- The identity element `1 ∈ G` acts as the identity `k`-algebra endomorphism on
`AdicCompletion (maximalIdeal R) R`. -/
theorem adicCompletionSmulAlgHom_one (k R G : Type*) [CommRing k] [CommRing R] [IsLocalRing R]
    [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R] :
    adicCompletionSmulAlgHom (R := R) k (1 : G) = AlgHom.id k (R̂(R)) := by
  apply AlgHom.ext; intro x
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionSmulAlgHom, AlgHom.id_apply]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← hr, localQuotientSmulAlgHom_mk, one_smul]

/-- Multiplication in `G` corresponds to composition of induced `k`-algebra endomorphisms on
`AdicCompletion (maximalIdeal R) R`. -/
theorem adicCompletionSmulAlgHom_mul (k R : Type*) {G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R]
    (g₁ g₂ : G) :
    adicCompletionSmulAlgHom (R := R) k (g₁ * g₂) =
      (adicCompletionSmulAlgHom (R := R) k g₁).comp (adicCompletionSmulAlgHom (R := R) k g₂) := by
  apply AlgHom.ext; intro x
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [AlgHom.comp_apply, evalₐ_adicCompletionSmulAlgHom, evalₐ_adicCompletionSmulAlgHom,
    evalₐ_adicCompletionSmulAlgHom]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← hr, localQuotientSmulAlgHom_mk, localQuotientSmulAlgHom_mk, localQuotientSmulAlgHom_mk,
    mul_smul]

/-- Right-inverse law for `IsLocalRing.adicCompletionSmulAlgHom` at `g` and `g⁻¹`. -/
lemma adicCompletionSmulAlgHom_comp_inv (k R : Type*) {G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R] (g : G) :
    (adicCompletionSmulAlgHom (R := R) k g).comp (adicCompletionSmulAlgHom (R := R) k g⁻¹) =
      AlgHom.id k (R̂(R)) := by
  rw [← adicCompletionSmulAlgHom_mul k R, mul_inv_cancel, adicCompletionSmulAlgHom_one k R G]

/-- Left-inverse law for `IsLocalRing.adicCompletionSmulAlgHom` at `g⁻¹` and `g`. -/
lemma adicCompletionSmulAlgHom_inv_comp (k R : Type*) {G : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Group G] [MulSemiringAction G R] [SMulCommClass G k R] (g : G) :
    (adicCompletionSmulAlgHom (R := R) k g⁻¹).comp (adicCompletionSmulAlgHom (R := R) k g) =
      AlgHom.id k (R̂(R)) := by
  rw [← adicCompletionSmulAlgHom_mul k R, inv_mul_cancel, adicCompletionSmulAlgHom_one k R G]

end LocalCompletionAction

end IsLocalRing

/-! ### Equivariant formal power series representation of DVR automorphisms -/

namespace IsDiscreteValuationRing

open IsLocalRing
open scoped PowerSeries

local notation "R̂(" R ")" => AdicCompletion (maximalIdeal R) R

section PowerSeriesAutHom

variable {k R : Type*} [CommRing k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R]

/-- Group homomorphism `G →* (k⟦X⟧ ≃ₐ[k] k⟦X⟧)` obtained by conjugating the induced `G`-action on
`AdicCompletion (maximalIdeal R) R` by `IsDiscreteValuationRing.rationalAdicCompletionAlgEquiv`. -/
noncomputable def powerSeriesAutHom (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] : G →* (k⟦X⟧ ≃ₐ[k] k⟦X⟧) where
  toFun g := (rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm.trans
    ((AlgEquiv.ofAlgHom (adicCompletionSmulAlgHom (R := R) k g)
      (adicCompletionSmulAlgHom (R := R) k g⁻¹)
      (adicCompletionSmulAlgHom_comp_inv k R g)
      (adicCompletionSmulAlgHom_inv_comp k R g)).trans
      (rationalAdicCompletionAlgEquiv ϖ hϖ eRes))
  map_one' := by
    apply AlgEquiv.ext; intro f
    change rationalAdicCompletionAlgEquiv ϖ hϖ eRes
        (adicCompletionSmulAlgHom k (1 : G)
          ((rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm f)) = f
    rw [adicCompletionSmulAlgHom_one k R G, AlgHom.id_apply, AlgEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := by
    apply AlgEquiv.ext; intro f
    change rationalAdicCompletionAlgEquiv ϖ hϖ eRes
        (adicCompletionSmulAlgHom k (g₁ * g₂)
          ((rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm f)) =
      rationalAdicCompletionAlgEquiv ϖ hϖ eRes
        (adicCompletionSmulAlgHom k g₁
          ((rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm
            (rationalAdicCompletionAlgEquiv ϖ hϖ eRes
              (adicCompletionSmulAlgHom k g₂
                ((rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm f)))))
    rw [AlgEquiv.symm_apply_apply, adicCompletionSmulAlgHom_mul k R, AlgHom.comp_apply]

/-- Definitional unfolding of `IsDiscreteValuationRing.powerSeriesAutHom`. -/
lemma powerSeriesAutHom_def (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] :
    (powerSeriesAutHom ϖ hϖ eRes G : G → (k⟦X⟧ ≃ₐ[k] k⟦X⟧)) =
      fun g ↦ (rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm.trans
        ((AlgEquiv.ofAlgHom (adicCompletionSmulAlgHom (R := R) k g)
          (adicCompletionSmulAlgHom (R := R) k g⁻¹)
          (adicCompletionSmulAlgHom_comp_inv k R g)
          (adicCompletionSmulAlgHom_inv_comp k R g)).trans
          (rationalAdicCompletionAlgEquiv ϖ hϖ eRes)) := rfl

@[simp, grind =]
lemma powerSeriesAutHom_apply (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] (g : G) (f : k⟦X⟧) :
    powerSeriesAutHom ϖ hϖ eRes G g f =
      rationalAdicCompletionAlgEquiv ϖ hϖ eRes
        (adicCompletionSmulAlgHom k g ((rationalAdicCompletionAlgEquiv ϖ hϖ eRes).symm f)) := rfl

/-- `IsDiscreteValuationRing.powerSeriesAutHom` intertwines
`IsDiscreteValuationRing.rationalAdicJet` with the `G`-action on `R`. -/
theorem powerSeriesAutHom_apply_jet (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] (g : G) (r : R) :
    powerSeriesAutHom ϖ hϖ eRes G g (rationalAdicJet ϖ hϖ eRes r) =
      rationalAdicJet ϖ hϖ eRes (g • r) := by
  rw [powerSeriesAutHom_apply, rationalAdicJet_apply, AlgEquiv.symm_apply_apply,
    adicCompletionSmulAlgHom_algebraMap, rationalAdicJet_apply]

/-- Every `g ∈ G` sends `X` under `IsDiscreteValuationRing.powerSeriesAutHom` to a formal power
series with zero constant coefficient. -/
theorem constantCoeff_powerSeriesAutHom_X (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] (g : G) :
    PowerSeries.constantCoeff (powerSeriesAutHom ϖ hϖ eRes G g PowerSeries.X) = 0 := by
  rw [← rationalAdicJet_uniformizer ϖ hϖ eRes, powerSeriesAutHom_apply_jet,
    constantCoeff_rationalAdicJet]
  have hmem : g • ϖ ∈ maximalIdeal R := by
    have hmk : localQuotientSmulAlgHom k g 1 (Ideal.Quotient.mk (maximalIdeal R ^ 1) ϖ) = 0 := by
      have h0 : Ideal.Quotient.mk (maximalIdeal R ^ 1) ϖ = 0 := by
        rw [pow_one, Ideal.Quotient.eq_zero_iff_mem, hϖ]
        exact Ideal.mem_span_singleton_self ϖ
      rw [h0, map_zero]
    rw [localQuotientSmulAlgHom_mk, Ideal.Quotient.eq_zero_iff_mem, pow_one] at hmk
    exact hmk
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-- When `G` acts faithfully on `R`, `IsDiscreteValuationRing.powerSeriesAutHom` is injective. -/
theorem powerSeriesAutHom_injective (ϖ : R) (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[k] k) (G : Type*) [Group G] [MulSemiringAction G R]
    [SMulCommClass G k R] [FaithfulSMul G R] :
    Function.Injective (powerSeriesAutHom ϖ hϖ eRes G) := by
  intro g₁ g₂ h
  refine eq_of_smul_eq_smul fun r : R ↦ ?_
  apply rationalAdicJet_injective ϖ hϖ eRes
  rw [← powerSeriesAutHom_apply_jet ϖ hϖ eRes G, ← powerSeriesAutHom_apply_jet ϖ hϖ eRes G,
    DFunLike.congr_fun h]

end PowerSeriesAutHom

end IsDiscreteValuationRing

/-! ### `p`-group representation into the Nottingham subgroup over `ZMod p` -/

namespace IsPGroup

open IsLocalRing IsDiscreteValuationRing
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime] {R G : Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra (ZMod p) R] [Group G] [MulSemiringAction G R]
  [SMulCommClass G (ZMod p) R]

/-- Any `p`-group `G` acting by `ZMod p`-algebra automorphisms on a discrete valuation ring `R`
over `ZMod p` with `ZMod p`-rational residue field maps into
`PowerSeries.nottinghamSubgroup (ZMod p)` under `IsDiscreteValuationRing.powerSeriesAutHom`. -/
theorem powerSeriesAutHom_mem_nottinghamSubgroup (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) (g : G) :
    powerSeriesAutHom ϖ hϖ eRes G g ∈ PowerSeries.nottinghamSubgroup (ZMod p) := by
  let Φ := powerSeriesAutHom ϖ hϖ eRes G
  have h0 : ∀ x : G, PowerSeries.constantCoeff (Φ x PowerSeries.X) = 0 :=
    constantCoeff_powerSeriesAutHom_X ϖ hϖ eRes G
  have hpow : ∀ m : ℕ, PowerSeries.coeff 1 (Φ (g ^ m) PowerSeries.X) =
      (PowerSeries.coeff 1 (Φ g PowerSeries.X)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, PowerSeries.coeff_one_mul_X_of_constantCoeff_eq_zero (h0 g), ih,
        pow_succ']
  obtain ⟨d, hd⟩ := hG g
  rw [PowerSeries.mem_nottinghamSubgroup_iff]
  refine ⟨h0 g, ?_⟩
  calc
    PowerSeries.coeff 1 (Φ g PowerSeries.X) =
        (PowerSeries.coeff 1 (Φ g PowerSeries.X)) ^ (p ^ d) := (ZMod.pow_card_pow _).symm
    _ = PowerSeries.coeff 1 (Φ (g ^ (p ^ d)) PowerSeries.X) := (hpow (p ^ d)).symm
    _ = PowerSeries.coeff 1 (Φ 1 PowerSeries.X) := by rw [hd]
    _ = 1 := by simp

/-- Equivariant formal-neighborhood group homomorphism `G →* PowerSeries.nottinghamSubgroup
(ZMod p)` induced by a `p`-group `G` acting on a discrete valuation ring `R` over `ZMod p` with
`ZMod p`-rational residue field. -/
noncomputable def dvrNottinghamSubgroupHom (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) :
    G →* PowerSeries.nottinghamSubgroup (ZMod p) :=
  (powerSeriesAutHom ϖ hϖ eRes G).codRestrict (PowerSeries.nottinghamSubgroup (ZMod p))
    (hG.powerSeriesAutHom_mem_nottinghamSubgroup ϖ hϖ eRes)

/-- Definitional unfolding of `IsPGroup.dvrNottinghamSubgroupHom`. -/
lemma dvrNottinghamSubgroupHom_def (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) :
    hG.dvrNottinghamSubgroupHom ϖ hϖ eRes =
      (powerSeriesAutHom ϖ hϖ eRes G).codRestrict (PowerSeries.nottinghamSubgroup (ZMod p))
        (hG.powerSeriesAutHom_mem_nottinghamSubgroup ϖ hϖ eRes) := rfl

@[simp, grind =]
lemma coe_dvrNottinghamSubgroupHom_apply (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) (g : G) :
    (hG.dvrNottinghamSubgroupHom ϖ hϖ eRes g : (ZMod p)⟦X⟧ ≃ₐ[ZMod p] (ZMod p)⟦X⟧) =
      powerSeriesAutHom ϖ hϖ eRes G g := rfl

/-- `IsPGroup.dvrNottinghamSubgroupHom` intertwines `IsDiscreteValuationRing.rationalAdicJet` with
the `G`-action on `R`. -/
theorem dvrNottinghamSubgroupHom_apply_jet (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) (g : G) (r : R) :
    (hG.dvrNottinghamSubgroupHom ϖ hϖ eRes g : (ZMod p)⟦X⟧ ≃ₐ[ZMod p] (ZMod p)⟦X⟧)
        (rationalAdicJet ϖ hϖ eRes r) =
      rationalAdicJet ϖ hϖ eRes (g • r) :=
  powerSeriesAutHom_apply_jet ϖ hϖ eRes G g r

/-- When a `p`-group `G` acts faithfully on `R`, `IsPGroup.dvrNottinghamSubgroupHom` is injective.
-/
theorem dvrNottinghamSubgroupHom_injective [FaithfulSMul G R] (hG : IsPGroup p G) (ϖ : R)
    (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ maximalIdeal R) ≃ₐ[ZMod p] ZMod p) :
    Function.Injective (hG.dvrNottinghamSubgroupHom ϖ hϖ eRes) := fun _ _ h ↦
  powerSeriesAutHom_injective ϖ hϖ eRes G (congr_arg Subtype.val h)

end IsPGroup

end
