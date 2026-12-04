module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsHecke
import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsZeros
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits

/-!
# Effective Prime-Logarithm Asymptotic for Monomial Subgroup Characters

This module translates the effective Prime Number Theorem for ray-class characters
(`NumberTheory.exists_abs_rayClassLogDeriv_sum_sub_le`) to characters `Ind_H^G ψ` induced from a
one-dimensional character `ψ : H →* ℂˣ` of a subgroup `H ≤ Gal(L / ℚ)`:

* `NumberTheory.exists_abs_indClassFun_prime_sum_sub_le`: for any finite Galois extension `L / ℚ`,
  subgroup `H ≤ Gal(L / ℚ)`, linear character `ψ : H →* ℂˣ`, exceptional finite set `S`, and
  unramified Frobenius assignment `p ↦ frob p`,
  `∑_{p ≤ x, p ∉ S} (Ind_H^G ψ)(frob p) log p = 1_{ψ = 1} x + O(x exp(-c √(log x)))`
  for all `x ≥ 2`, matching unramified primes exactly to degree-one primes of `L^H` and absorbing
  ramified primes and prime powers via `NumberTheory.norm_rayClassLogDerivCoeff_le` and
  `Chebyshev.exists_classical_pnt_bounds`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Pointwise

namespace NumberTheory

section SubCharHelpers

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private def subCharLift (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    Gal(L / IntermediateField.fixedField H) →* ℂˣ :=
  ψ.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom

private def subCharField (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    IntermediateField (IntermediateField.fixedField H) L :=
  IntermediateField.fixedField (subCharLift H ψ).ker

private def subCharDescend (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    Gal(subCharField H ψ / IntermediateField.fixedField H) →* ℂˣ :=
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  (AlgEquiv.restrictNormalHom (subCharField H ψ)).liftOfSurjective
    (AlgEquiv.restrictNormalHom_surjective L) ⟨subCharLift H ψ, by
      rw [IntermediateField.restrictNormalHom_ker, subCharField,
        IntermediateField.fixingSubgroup_fixedField]⟩

private theorem subCharDescend_restrictNormalHom (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ)
    [IsGalois (IntermediateField.fixedField H) (subCharField H ψ)]
    (τ : Gal(L/IntermediateField.fixedField H)) :
    subCharDescend H ψ (AlgEquiv.restrictNormalHom (subCharField H ψ) τ) =
      subCharLift H ψ τ := by
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  have hcomp : (subCharDescend H ψ).comp
      (AlgEquiv.restrictNormalHom (subCharField H ψ)) = subCharLift H ψ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  exact DFunLike.congr_fun hcomp τ

private theorem subCharDescend_injective (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    Function.Injective (subCharDescend H ψ) := by
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  rw [MonoidHom.mem_ker, subCharDescend_restrictNormalHom] at hσ
  exact MonoidHom.mem_ker.mp <| by
    rw [IntermediateField.restrictNormalHom_ker, subCharField,
      IntermediateField.fixingSubgroup_fixedField]
    exact MonoidHom.mem_ker.mpr hσ

private theorem subCharDescend_eq_one_iff (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    subCharDescend H ψ = 1 ↔ ψ = 1 := by
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  constructor
  · intro h1
    apply MonoidHom.ext
    intro h
    have heq := subCharDescend_restrictNormalHom H ψ
      (IntermediateField.subgroupEquivAlgEquiv H h)
    rw [h1, MonoidHom.one_apply, subCharLift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at heq
    exact heq.symm
  · rintro rfl
    apply MonoidHom.ext
    intro σ
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    rw [subCharDescend_restrictNormalHom, subCharLift, MonoidHom.one_comp, MonoidHom.one_apply,
      MonoidHom.one_apply]

private def subCharRayChar (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    PrimitiveRayClassCharacter (IntermediateField.fixedField H) :=
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  let instAbE : IsAbelianGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    { is_comm := ⟨fun σ τ ↦ subCharDescend_injective H ψ (by simp [mul_comm])⟩ }
  primitiveArtinCharacter (IntermediateField.fixedField H)
    (subCharField H ψ) (subCharDescend H ψ)

private theorem subCharRayChar_character_eq_one_iff (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    (subCharRayChar H ψ).character = 1 ↔ ψ = 1 := by
  let instGalKH : IsGalois (IntermediateField.fixedField H) L :=
    IsGalois.of_fixed_field L H
  let instGalE : IsGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  let instAbE : IsAbelianGalois (IntermediateField.fixedField H) (subCharField H ψ) :=
    { is_comm := ⟨fun σ τ ↦ subCharDescend_injective H ψ (by simp [mul_comm])⟩ }
  change (primitiveArtinCharacter (IntermediateField.fixedField H)
      (subCharField H ψ) (subCharDescend H ψ)).character = 1 ↔ ψ = 1
  rw [character_primitiveArtinCharacter_eq_one_iff, subCharDescend_eq_one_iff]

private def subCharWeight (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) :
    TauCeti.MultiplicativeIdealWeight (IntermediateField.fixedField H) :=
  (subCharRayChar H ψ).character.toMultiplicativeIdealWeight

private theorem pow_mem_iff_inertiaDeg_dvd {H : Subgroup Gal(L/ℚ)} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] {φ : Gal(L/ℚ)} (hφ : IsArithFrobAt (𝓞 ℚ) φ Q) (m : ℕ) :
    φ ^ m ∈ H ↔ (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 ℚ) ∣ m := by
  set f := (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 ℚ)
  have hleast : IsLeast {n : ℕ | 0 < n ∧ φ ^ n ∈ H} f :=
    Ideal.isLeast_pow_mem_inertiaDeg_under_fixedField Q H hφ
  have hfpos : 0 < f := hleast.1.1
  have hfmem : φ ^ f ∈ H := hleast.1.2
  constructor
  · intro hm
    have hrem : φ ^ (m % f) ∈ H := by
      have hdiv : φ ^ (f * (m / f)) ∈ H := by rw [pow_mul]; exact H.pow_mem hfmem _
      have heq : φ ^ (m % f) = (φ ^ (f * (m / f)))⁻¹ * φ ^ m := by
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.div_add_mod]
      rw [heq]
      exact H.mul_mem (H.inv_mem hdiv) hm
    by_contra hndvd
    have hrpos : 0 < m % f := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hle : f ≤ m % f := hleast.2 ⟨hrpos, hrem⟩
    exact absurd hle (not_le.mpr (Nat.mod_lt m hfpos))
  · rintro ⟨r, rfl⟩
    rw [pow_mul]
    exact H.pow_mem hfmem r

private theorem subCharWeight_under_eq_apply_pow {H : Subgroup Gal(L/ℚ)} (ψ : H →* ℂˣ)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQne : Q ≠ ⊥) [Algebra.IsUnramifiedAt (𝓞 ℚ) Q]
    {φ : Gal(L/ℚ)} (hφ : IsArithFrobAt (𝓞 ℚ) φ Q)
    {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H))} (h𝔮 : Q.under _ = 𝔮)
    (hmem : φ ^ (𝔮.inertiaDeg (𝓞 ℚ)) ∈ H) :
    subCharWeight H ψ 𝔮 = (ψ ⟨φ ^ (𝔮.inertiaDeg (𝓞 ℚ)), hmem⟩ : ℂ) := by
  subst h𝔮
  set K_H := IntermediateField.fixedField H
  set E := subCharField H ψ
  let instGalKH : IsGalois K_H L := IsGalois.of_fixed_field L H
  let instGalE : IsGalois K_H E := IsGalois.of_fixedField_normal_subgroup (subCharLift H ψ).ker
  let instAbE : IsAbelianGalois K_H E :=
    { is_comm := ⟨fun σ τ ↦ subCharDescend_injective H ψ (by simp [mul_comm])⟩ }
  let instTower1 : IsScalarTower ℚ K_H L := K_H.isScalarTower_mid'
  let instTower2 : IsScalarTower K_H E L := E.isScalarTower_mid'
  let instUR1 : Algebra.IsUnramifiedAt (𝓞 K_H) Q :=
    Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 ℚ) Q
  let instUR2 : Algebra.IsUnramifiedAt (𝓞 K_H) (Q.under (𝓞 E)) :=
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 K_H) (Q.under (𝓞 E)) Q
  let τ : Gal(L / K_H) :=
    IntermediateField.subgroupEquivAlgEquiv H ⟨φ ^ (Q.under (𝓞 K_H)).inertiaDeg (𝓞 ℚ), hmem⟩
  have hτ_res : AlgEquiv.restrictScalars ℚ τ = φ ^ (Q.under (𝓞 K_H)).inertiaDeg (𝓞 ℚ) := by
    ext x; exact Subgroup.coe_subgroupEquivAlgEquiv H _ x
  have hτ : IsArithFrobAt (𝓞 K_H) τ Q :=
    (NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg hφ τ).mpr hτ_res
  have hτE : IsArithFrobAt (𝓞 K_H) (AlgEquiv.restrictNormalHom E τ) (Q.under (𝓞 E)) :=
    hτ.restrictNormal
  let 𝔮P : HeightOneSpectrum (𝓞 K_H) := ⟨Q.under (𝓞 K_H), inferInstance, Ideal.under_ne_bot _ hQne⟩
  let QE : HeightOneSpectrum (𝓞 E) := ⟨Q.under (𝓞 E), inferInstance, Ideal.under_ne_bot _ hQne⟩
  have hQE_over : QE.asIdeal.LiesOver 𝔮P.asIdeal := ⟨by simp [QE, 𝔮P, Ideal.under_under]⟩
  have hIbot : QE.asIdeal.inertia Gal(E / K_H) ≤ (subCharDescend H ψ).ker := by
    rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K_H) QE.asIdeal).mp inferInstance]
    exact bot_le
  have hw := primitiveArtinCharacter_weight_apply_of_inertia_le (K := K_H)
    (L := E) (subCharDescend H ψ) (𝔭 := 𝔮P) QE hIbot hτE
  dsimp only [subCharWeight, subCharRayChar]
  rw [hw, subCharDescend_restrictNormalHom, subCharLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

private theorem indClassFun_apply_pow_eq_sum_primesOver
    (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L)
    (Q₀ : HeightOneSpectrum (𝓞 L)) [Q₀.asIdeal.LiesOver 𝔭.asIdeal]
    {σ : Gal(L/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q₀.asIdeal) (m : ℕ) :
    Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) (σ ^ m) =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal
          (𝓞 ↥(IntermediateField.fixedField H)),
        if 𝔮.inertiaDeg (𝓞 ℚ) ∣ m then
          (𝔮.inertiaDeg (𝓞 ℚ) : ℂ) * (subCharWeight H ψ 𝔮) ^ (m / 𝔮.inertiaDeg (𝓞 ℚ))
        else 0 := by
  classical
  set K_H := IntermediateField.fixedField H
  let instTower1 : IsScalarTower ℚ K_H L := K_H.isScalarTower_mid'
  let instMaxP : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let instMaxQ : Q₀.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₀.asIdeal 𝔭.asIdeal
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at h𝔭
    exact h𝔭
  let instURQ0 : Algebra.IsUnramifiedAt (𝓞 ℚ) Q₀.asIdeal := hur Q₀.asIdeal
  let instFintypeCoset : Fintype (Gal(L/ℚ) ⧸ H) := Fintype.ofFinite _
  let instFintypePrimes : Fintype (𝔭.asIdeal.primesOver (𝓞 K_H)) := Fintype.ofFinite _
  let Φ : Gal(L/ℚ) ⧸ H → 𝔭.asIdeal.primesOver (𝓞 K_H) :=
    Ideal.primesOverOfCoset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H)
  rw [Subgroup.indClassFun_apply]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Gal(L/ℚ) ⧸ H)))
    (t := (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 K_H))))
    (g := Φ) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun t ↦ if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
      (ψ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0)
  rw [← hfib]
  have hsum_eq :
      (∑ 𝔮 : 𝔭.asIdeal.primesOver (𝓞 K_H),
          ∑ t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮),
            if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
              (ψ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0) =
        ∑ 𝔮 : 𝔭.asIdeal.primesOver (𝓞 K_H),
          if 𝔮.1.inertiaDeg (𝓞 ℚ) ∣ m then
            (𝔮.1.inertiaDeg (𝓞 ℚ) : ℂ) *
              (subCharWeight H ψ 𝔮.1) ^ (m / 𝔮.1.inertiaDeg (𝓞 ℚ))
          else 0 := by
    refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    obtain ⟨t₀, ht₀⟩ := Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) 𝔮
    have hcard_fib : (Finset.univ.filter (fun t ↦ Φ t = 𝔮)).card = 𝔮.1.inertiaDeg (𝓞 ℚ) := by
      have hset : (Finset.univ.filter (fun t ↦ Φ t = 𝔮) : Set (Gal(L/ℚ) ⧸ H)) =
          MulAction.orbit (MulAction.stabilizer Gal(L/ℚ) Q₀.asIdeal) t₀ := by
        ext t
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ← ht₀]
        exact Ideal.primesOverOfCoset_eq_iff 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t t₀
      have hncard := Ideal.card_orbit_stabilizer_coset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t₀
      rw [ht₀] at hncard
      have hram1 : 𝔮.1.ramificationIdx (𝓞 ℚ) = 1 := by
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective t₀
        have h𝔮x : 𝔮.1 = (x⁻¹ • Q₀.asIdeal).under (𝓞 K_H) := by
          rw [← ht₀, ← hx, Ideal.coe_primesOverOfCoset_mk]
        have hurx : Algebra.IsUnramifiedAt (𝓞 ℚ) (x⁻¹ • Q₀.asIdeal) :=
          (Q₀.asIdeal.isUnramifiedAt_pointwise_smul_iff x⁻¹).mpr inferInstance
        have hurq : Algebra.IsUnramifiedAt (𝓞 ℚ) ((x⁻¹ • Q₀.asIdeal).under (𝓞 K_H)) :=
          Algebra.IsUnramifiedAt.of_liesOver (𝓞 ℚ) _ (x⁻¹ • Q₀.asIdeal)
        rw [h𝔮x]
        exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
      rw [hram1, one_mul, ← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hncard
      exact hncard
    have hterm_const : ∀ t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮),
        (if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
          (ψ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0) =
        (if 𝔮.1.inertiaDeg (𝓞 ℚ) ∣ m then
          (subCharWeight H ψ 𝔮.1) ^ (m / 𝔮.1.inertiaDeg (𝓞 ℚ)) else 0) := by
      intro t ht
      have hΦt : Φ t = 𝔮 := (Finset.mem_filter.mp ht).2
      set x : Gal(L/ℚ) := Quotient.out t
      have hQx_eq : (x⁻¹ • Q₀.asIdeal).under (𝓞 K_H) = 𝔮.1 := by
        have hmk : (x : Gal(L/ℚ) ⧸ H) = t := Quotient.out_eq t
        rw [← hΦt, ← hmk]
        exact (Ideal.coe_primesOverOfCoset_mk 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) x).symm
      set Qx : Ideal (𝓞 L) := x⁻¹ • Q₀.asIdeal
      have hQx_ne : Qx ≠ ⊥ := by
        intro hbot
        have h0 : x • Qx = x • (⊥ : Ideal (𝓞 L)) := congrArg (x • ·) hbot
        rw [smul_inv_smul, Ideal.pointwise_smul_def, Ideal.map_bot] at h0
        exact Q₀.ne_bot h0
      have hurx : Algebra.IsUnramifiedAt (𝓞 ℚ) Qx :=
        (Q₀.asIdeal.isUnramifiedAt_pointwise_smul_iff x⁻¹).mpr inferInstance
      have hφx : IsArithFrobAt (𝓞 ℚ) (x⁻¹ * σ * x) Qx := by
        simpa only [inv_inv] using hσ.conj x⁻¹
      have hpow_conj : x⁻¹ * σ ^ m * x = (x⁻¹ * σ * x) ^ m := by
        simpa [MulAut.conj_apply] using map_pow (MulAut.conj x⁻¹) σ m
      have hmem_iff : x⁻¹ * σ ^ m * x ∈ H ↔ 𝔮.1.inertiaDeg (𝓞 ℚ) ∣ m := by
        rw [hpow_conj, pow_mem_iff_inertiaDeg_dvd hφx m, hQx_eq]
      by_cases hdvd : 𝔮.1.inertiaDeg (𝓞 ℚ) ∣ m
      · have hmem : x⁻¹ * σ ^ m * x ∈ H := hmem_iff.mpr hdvd
        simp only [hmem, hdvd, dite_true, ite_true]
        have hfmem : (x⁻¹ * σ * x) ^ 𝔮.1.inertiaDeg (𝓞 ℚ) ∈ H := by
          rw [pow_mem_iff_inertiaDeg_dvd hφx, hQx_eq]
        have hw := subCharWeight_under_eq_apply_pow ψ hQx_ne hφx hQx_eq hfmem
        have hpow_eq : (⟨x⁻¹ * σ ^ m * x, hmem⟩ : H) =
            (⟨(x⁻¹ * σ * x) ^ 𝔮.1.inertiaDeg (𝓞 ℚ), hfmem⟩ : H) ^
              (m / 𝔮.1.inertiaDeg (𝓞 ℚ)) := by
          ext
          simp only [Subgroup.coe_pow, ← pow_mul, Nat.mul_div_cancel' hdvd, hpow_conj]
        rw [hpow_eq, map_pow, Units.val_pow_eq_pow_val, hw]
      · have hnot : ¬ (x⁻¹ * σ ^ m * x ∈ H) := mt hmem_iff.mp hdvd
        simp only [hnot, hdvd, dite_false, ite_false]
    rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, nsmul_eq_mul, hcard_fib]
    split_ifs <;> simp
  rw [hsum_eq]
  refine Finset.sum_bij (fun 𝔮 _ ↦ 𝔮.1)
    (fun 𝔮 _ ↦ (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mpr 𝔮.2)
    (fun 𝔮₁ _ 𝔮₂ _ h ↦ Subtype.ext h)
    (fun 𝔮 h𝔮 ↦ ⟨⟨𝔮, (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma rayClassLogDerivCoeff_subCharRayChar_eq_indClassFun
    (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) {p : ℕ} (hp : p.Prime)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h𝔭_norm : Ideal.absNorm 𝔭.asIdeal = p)
    {σ : Gal(L/ℚ)}
    (hmem : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk σ)) :
    rayClassLogDerivCoeff (subCharRayChar H ψ).character p =
      Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) σ * (Real.log p : ℂ) := by
  classical
  set K_H := IntermediateField.fixedField H
  have h𝔭_unram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L := by
    have hnot := NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes
      (ConjClasses.mk σ) hmem
    simpa using hnot
  obtain ⟨Q₀, hσ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hmem
  let instQ0Lies : Q₀.1.LiesOver 𝔭.asIdeal := Q₀.2.2
  let Q₀_spec : HeightOneSpectrum (𝓞 L) :=
    ⟨Q₀.1, Q₀.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q₀.1⟩
  have hind := indClassFun_apply_pow_eq_sum_primesOver H ψ h𝔭_unram Q₀_spec hσ 1
  simp only [pow_one, Nat.dvd_one] at hind
  set T₁ : Finset (Ideal (𝓞 K_H)) :=
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H)).filter
      fun 𝔮 ↦ 𝔮.inertiaDeg (𝓞 ℚ) = 1
  have hRHS : Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) σ * (Real.log p : ℂ) =
      ∑ 𝔮 ∈ T₁, subCharWeight H ψ 𝔮 * (Real.log p : ℂ) := by
    rw [hind, ← Finset.sum_filter (p := fun 𝔮 : Ideal (𝓞 K_H) ↦ 𝔮.inertiaDeg (𝓞 ℚ) = 1),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun 𝔮 h𝔮 ↦ ?_
    have hdeg1 : 𝔮.inertiaDeg (𝓞 ℚ) = 1 := (Finset.mem_filter.mp h𝔮).2
    simp [hdeg1]
  set fn := (subCharWeight H ψ).toIdealArithmeticFunction
  have hLHS : rayClassLogDerivCoeff (subCharRayChar H ψ).character p =
      ∑ A ∈ TauCeti.normFiber K_H p, fn.vonMangoldtTransform A := by
    rw [rayClassLogDerivCoeff_def, PrimitiveRayClassCharacter.of_character,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      RayClassCharacter.val_toUnitaryIdealWeight, TauCeti.normCoeff_eq_sum_normFiber]
    rfl
  rw [hLHS, hRHS]
  set S₁ : Finset ((Ideal (𝓞 K_H))⁰) := (TauCeti.normFiber K_H p).filter fun A ↦ A.1 ∈ T₁
  have hdrop : ∑ A ∈ TauCeti.normFiber K_H p, fn.vonMangoldtTransform A =
      ∑ A ∈ S₁, fn.vonMangoldtTransform A := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot ↦ ?_
    by_contra hne
    obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ :=
      ((TauCeti.IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp hne).1
    let instIPrime : I.IsPrime := Ideal.isPrime_of_prime hI_prime
    let P : HeightOneSpectrum (𝓞 K_H) := ⟨I, instIPrime, hI_prime.ne_zero⟩
    set q : ℕ := TauCeti.rationalPrimeBelow P
    have hq_prime : q.Prime := TauCeti.prime_rationalPrimeBelow P
    have hp_eq : p = q ^ (I.inertiaDeg ℤ * k) := by
      have hAn := (TauCeti.mem_normFiber K_H).mp hA
      rw [← hAn, ← hIk, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow P, ← pow_mul]
    have hqp : q = p := by
      have hdvd : q ∣ p := by
        rw [hp_eq]
        exact dvd_pow_self q (mul_pos (Ideal.inertiaDeg_pos I ℤ) hk_pos).ne'
      exact (hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq_prime.ne_one
    have hexp_eq : I.inertiaDeg ℤ * k = 1 := by
      have hpow : p ^ (I.inertiaDeg ℤ * k) = p ^ 1 := by
        calc p ^ (I.inertiaDeg ℤ * k) = q ^ (I.inertiaDeg ℤ * k) := by rw [← hqp]
          _ = p ^ 1 := hp_eq.symm.trans (pow_one p).symm
      exact Nat.pow_right_injective hp.one_lt hpow
    have hfk : I.inertiaDeg ℤ = 1 ∧ k = 1 :=
      ⟨by nlinarith [Ideal.inertiaDeg_pos I ℤ], by nlinarith [Ideal.inertiaDeg_pos I ℤ]⟩
    have hAI : A.1 = I := by rw [← hIk, hfk.2, pow_one]
    have hunder : I.under (𝓞 ℚ) = 𝔭.asIdeal := by
      have huZ : I.under ℤ = Ideal.span {(p : ℤ)} := by
        have h := TauCeti.under_eq_span_rationalPrimeBelow P
        rwa [show TauCeti.rationalPrimeBelow P = q from rfl, hqp] at h
      rw [Ideal.under_ringOfIntegers_rat_eq_map, huZ, Ideal.map_span, Set.image_singleton,
        map_natCast, ← h𝔭_norm, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
    have hI_primes : I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H) :=
      (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mpr
        ⟨instIPrime, ⟨hunder.symm⟩⟩
    have hAT1 : A.1 ∈ T₁ := by
      rw [hAI, Finset.mem_filter]
      exact ⟨hI_primes, by rw [Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, hfk.1]⟩
    exact hnot (Finset.mem_filter.mpr ⟨hA, hAT1⟩)
  rw [hdrop]
  refine Finset.sum_bij (fun A _ ↦ A.1) (fun A hA ↦ (Finset.mem_filter.mp hA).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun 𝔮 h𝔮 ↦ ?_) (fun A hA ↦ ?_)
  · obtain ⟨h𝔮_over, hdeg⟩ := Finset.mem_filter.mp h𝔮
    obtain ⟨h𝔮_prime, h𝔮_lies⟩ :=
      (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮_over
    have h𝔮_ne : 𝔮 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot 𝔮
    let P : HeightOneSpectrum (𝓞 K_H) := ⟨𝔮, h𝔮_prime, h𝔮_ne⟩
    have hu1 : 𝔮.under ℤ = Ideal.span {(p : ℤ)} := by
      have hl := Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 𝔮
      rw [h𝔭_norm] at hl
      exact hl.over.symm
    have hu2 : 𝔮.under ℤ = Ideal.span {(TauCeti.rationalPrimeBelow P : ℤ)} :=
      TauCeti.under_eq_span_rationalPrimeBelow P
    have hqp : TauCeti.rationalPrimeBelow P = p := by
      have heq : (Ideal.span {(TauCeti.rationalPrimeBelow P : ℤ)} : Ideal ℤ) =
          Ideal.span {(p : ℤ)} := hu2.symm.trans hu1
      have hdvd1 : (p : ℤ) ∣ (TauCeti.rationalPrimeBelow P : ℤ) :=
        Ideal.span_singleton_le_span_singleton.mp heq.le
      have hdvd2 : (TauCeti.rationalPrimeBelow P : ℤ) ∣ (p : ℤ) :=
        Ideal.span_singleton_le_span_singleton.mp heq.symm.le
      have hnat := Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd2) (Int.ofNat_dvd.mp hdvd1)
      exact hnat
    have habs : Ideal.absNorm 𝔮 = p := by
      rw [show Ideal.absNorm 𝔮 = Ideal.absNorm P.asIdeal from rfl,
        TauCeti.absNorm_eq_rationalPrimeBelow_pow P, hqp,
        ← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, hdeg, pow_one]
    have hmem_fib : (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ : (Ideal (𝓞 K_H))⁰) ∈
        TauCeti.normFiber K_H p :=
      (TauCeti.mem_normFiber K_H).mpr habs
    exact ⟨⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩, Finset.mem_filter.mpr ⟨hmem_fib, h𝔮⟩, rfl⟩
  · obtain ⟨hA_fib, hAT1⟩ := Finset.mem_filter.mp hA
    obtain ⟨hA_over, _⟩ := Finset.mem_filter.mp hAT1
    obtain ⟨hA_prime, _⟩ :=
      (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp hA_over
    have hA_ne : A.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot A.1
    have hP : Prime A.1 := (Ideal.isPrime_iff_bot_or_prime.mp hA_prime).resolve_left hA_ne
    have hAn : Ideal.absNorm A.1 = p := (TauCeti.mem_normFiber K_H).mp hA_fib
    have hv := TauCeti.MultiplicativeIdealWeight.vonMangoldtTransform_apply_prime_pow
      (subCharWeight H ψ) hP (n := 1) one_pos
    simpa only [pow_one, hAn] using hv

end SubCharHelpers

/-- **Effective prime-logarithm asymptotic for induced subgroup linear characters**:
for any finite Galois extension `L / ℚ`, subgroup `H ≤ Gal(L / ℚ)`, linear character
`ψ : H →* ℂˣ`, finite set `S`, and unramified Frobenius selection `frob`,
`∑_{p ≤ x, p ∉ S} (Ind_H^G ψ)(frob p) log p = 1_{ψ = 1} x + O(x exp(-c √(log x)))`. -/
theorem exists_abs_indClassFun_prime_sum_sub_le (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (H : Subgroup Gal(L/ℚ)) (ψ : H →* ℂˣ) (S : Finset ℕ) (frob : ℕ → Gal(L/ℚ))
    (hfrob : ∀ p : ℕ, p.Prime → p ∉ S →
      ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm 𝔭.asIdeal = p ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk (frob p))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ∉ S),
          Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) (frob p) * (Real.log p : ℂ)) -
        ({1} : Set (H →* ℂˣ)).indicator (fun _ ↦ (x : ℂ)) ψ‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  set K_H := IntermediateField.fixedField H
  set χ := (subCharRayChar H ψ).character
  obtain ⟨c₁, C₁, hc₁, hC₁, hRay⟩ := exists_abs_rayClassLogDeriv_sum_sub_le K_H χ
  obtain ⟨c_pnt, C_pnt, hc_pnt, hC_pnt, hPNT⟩ := Chebyshev.exists_classical_pnt_bounds
  set c : ℝ := min c₁ c_pnt
  have hc_pos : 0 < c := lt_min hc₁ hc_pnt
  set B_S : ℝ := ∑ p ∈ S, ‖rayClassLogDerivCoeff χ p‖
  have hB_S_nn : 0 ≤ B_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set nKH : ℕ := Module.finrank ℚ K_H
  set C : ℝ := C₁ + 2 * (nKH : ℝ) * C_pnt + B_S * Real.exp (c ^ 2 / 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨c, C, hc_pos, hC_pos, fun x hx ↦ ?_⟩
  have hind_ψ : ({1} : Set (H →* ℂˣ)).indicator (fun _ ↦ (x : ℂ)) ψ =
      if ψ = 1 then (x : ℂ) else 0 := by
    by_cases hψ : ψ = 1 <;> simp [hψ]
  rw [hind_ψ]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx_pos : 0 < x := by linarith
  set I := Finset.Icc 1 ⌊x⌋₊
  set I_unram := I.filter fun p ↦ p.Prime ∧ p ∉ S
  set I_ram := I.filter fun p ↦ p.Prime ∧ p ∈ S
  set I_nonprime := I.filter fun n ↦ ¬ n.Prime
  have hsplit1 : ∑ n ∈ I, rayClassLogDerivCoeff χ n =
      (∑ p ∈ I.filter Nat.Prime, rayClassLogDerivCoeff χ p) +
        ∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n :=
    (Finset.sum_filter_add_sum_filter_not I Nat.Prime (rayClassLogDerivCoeff χ)).symm
  have hsplit2 : ∑ p ∈ I.filter Nat.Prime, rayClassLogDerivCoeff χ p =
      (∑ p ∈ I_unram, rayClassLogDerivCoeff χ p) +
        ∑ p ∈ I_ram, rayClassLogDerivCoeff χ p := by
    rw [← Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime) (fun p ↦ p ∉ S)]
    congr 1
    · congr 1; ext p; simp [I_unram, Finset.mem_filter, and_assoc]
    · congr 1; ext p; simp [I_ram, Finset.mem_filter, and_assoc]
  have hmatch : ∑ p ∈ I_unram, rayClassLogDerivCoeff χ p =
      ∑ p ∈ I_unram,
        Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) (frob p) * (Real.log p : ℂ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨_, hp_prime, hp_notS⟩ := Finset.mem_filter.mp hp
    obtain ⟨𝔭, h𝔭_norm, hmem⟩ := hfrob p hp_prime hp_notS
    exact rayClassLogDerivCoeff_subCharRayChar_eq_indClassFun H ψ hp_prime h𝔭_norm hmem
  have hmain_eq : (if ψ = 1 then (x : ℂ) else 0) =
      ({1} : Set (RayClassCharacter (subCharRayChar H ψ).conductor)).indicator
        (fun _ ↦ (x : ℂ)) χ := by
    by_cases hψ : ψ = 1
    · have hχ1 : χ = 1 := (subCharRayChar_character_eq_one_iff H ψ).mpr hψ
      simp [hψ, hχ1]
    · have hχ1 : χ ≠ 1 := mt (subCharRayChar_character_eq_one_iff H ψ).mp hψ
      simp [hψ, hχ1]
  have hdecomp : (∑ p ∈ I_unram,
        Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) (frob p) * (Real.log p : ℂ)) -
      (if ψ = 1 then (x : ℂ) else 0) =
      ((∑ n ∈ I, rayClassLogDerivCoeff χ n) -
        ({1} : Set (RayClassCharacter (subCharRayChar H ψ).conductor)).indicator
          (fun _ ↦ (x : ℂ)) χ) -
        (∑ p ∈ I_ram, rayClassLogDerivCoeff χ p) -
        (∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n) := by
    rw [hsplit1, hsplit2, hmatch, hmain_eq]; ring
  have h1 : ‖(∑ n ∈ I, rayClassLogDerivCoeff χ n) -
        ({1} : Set (RayClassCharacter (subCharRayChar H ψ).conductor)).indicator
          (fun _ ↦ (x : ℂ)) χ‖ ≤
      C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    refine (hRay x hx).trans ?_
    have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x), min_le_left c₁ c_pnt])
    gcongr
  have h2 : ‖∑ p ∈ I_ram, rayClassLogDerivCoeff χ p‖ ≤
      B_S * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hsum_ram : ‖∑ p ∈ I_ram, rayClassLogDerivCoeff χ p‖ ≤ B_S :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2) fun _ _ _ ↦ norm_nonneg _)
    have h1_le : 1 ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (c ^ 2 / 2 + Real.log x - c * Real.sqrt (Real.log x)) :=
            Real.exp_le_exp.mpr (by
              nlinarith [sq_nonneg (Real.sqrt (Real.log x) - c), Real.sq_sqrt hlog_nn])
        _ = Real.exp (c ^ 2 / 2) * Real.exp (Real.log x) *
              Real.exp (-c * Real.sqrt (Real.log x)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul]
        _ = Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
            rw [Real.exp_log hx_pos]
    calc ‖∑ p ∈ I_ram, rayClassLogDerivCoeff χ p‖ ≤ B_S := hsum_ram
      _ = B_S * 1 := (mul_one B_S).symm
      _ ≤ B_S * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left h1_le hB_S_nn
      _ = _ := by ring
  have h3 : ‖∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n‖ ≤
      2 * (nKH : ℝ) * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hsum_nonp : ∑ n ∈ I_nonprime, ArithmeticFunction.vonMangoldt n =
        Chebyshev.psi x - Chebyshev.theta x := by
      have hIoc : Finset.Ioc 0 ⌊x⌋₊ = I := by ext n; simp [I, Nat.succ_le_iff]
      have hpsi : Chebyshev.psi x = ∑ n ∈ I, ArithmeticFunction.vonMangoldt n := by
        rw [Chebyshev.psi, hIoc]
      have htheta : Chebyshev.theta x =
          ∑ n ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
        rw [Chebyshev.theta, hIoc]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      have hpart := Finset.sum_filter_add_sum_filter_not I Nat.Prime
        ArithmeticFunction.vonMangoldt
      rw [← hpsi, ← htheta] at hpart
      linarith
    have hdiff_pnt : Chebyshev.psi x - Chebyshev.theta x ≤
        2 * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      obtain ⟨hψ, hθ, _⟩ := hPNT x hx
      have hexp : Real.exp (-c_pnt * Real.sqrt (Real.log x)) ≤
          Real.exp (-c * Real.sqrt (Real.log x)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x), min_le_right c₁ c_pnt])
      calc Chebyshev.psi x - Chebyshev.theta x
          ≤ |Chebyshev.psi x - x| + |Chebyshev.theta x - x| := by
              linarith [le_abs_self (Chebyshev.psi x - x), neg_le_abs (Chebyshev.theta x - x)]
        _ ≤ C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)) +
              C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)) := add_le_add hψ hθ
        _ = 2 * C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)) := by ring
        _ ≤ 2 * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
    calc ‖∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n‖
        ≤ ∑ n ∈ I_nonprime, ‖rayClassLogDerivCoeff χ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ I_nonprime, (nKH : ℝ) * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ ↦ norm_rayClassLogDerivCoeff_le K_H χ n
      _ = (nKH : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
          rw [← Finset.mul_sum, hsum_nonp]
      _ ≤ (nKH : ℝ) * (2 * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x))) := by gcongr
      _ = 2 * (nKH : ℝ) * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  rw [hdecomp]
  calc ‖((∑ n ∈ I, rayClassLogDerivCoeff χ n) - (if χ = 1 then (x : ℂ) else 0)) -
          (∑ p ∈ I_ram, rayClassLogDerivCoeff χ p) -
          (∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n)‖
      ≤ ‖(∑ n ∈ I, rayClassLogDerivCoeff χ n) - (if χ = 1 then (x : ℂ) else 0)‖ +
          ‖∑ p ∈ I_ram, rayClassLogDerivCoeff χ p‖ +
          ‖∑ n ∈ I_nonprime, rayClassLogDerivCoeff χ n‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          B_S * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          2 * (nKH : ℝ) * C_pnt * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          add_le_add (add_le_add h1 h2) h3
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          dsimp only [C]
          nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-c * Real.sqrt (Real.log x))).le]

end NumberTheory
