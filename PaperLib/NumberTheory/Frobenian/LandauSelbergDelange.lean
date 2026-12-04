module

public import PaperLib.NumberTheory.Frobenian.DirichletTwist
public import PaperLib.NumberTheory.Frobenian.FrobenianEulerProduct

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin
import PaperLib.NumberTheory.Frobenian.ModelAlgebra
import PaperLib.NumberTheory.Frobenian.ModelAsymptotics
import PaperLib.NumberTheory.Frobenian.ModelHolomorphic
import PaperLib.NumberTheory.SelbergDelange.Cofactor
import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Landau–Selberg–Delange Asymptotic for Weak Frobenian Multiplicative Functions

This module establishes the full Selberg–Delange summatory asymptotic under standard Lean
axioms for every weak Frobenian multiplicative arithmetic function `ρ : ℕ → ℂ`
(`NumberTheory.IsWeakFrobenianMultiplicative ε ρ`):
\[
  \sum_{1 \le n \le x} \rho(n)
  = c_\rho\, x (\log x)^{m(\rho) - 1} + O\!\left(x (\log x)^{\mathrm{Re}(m(\rho)) - 2}\right)
  \qquad (x \ge 2),
\]
where `m(ρ) = NumberTheory.frobenianMean ρ` is the Frobenian mean and
`c_ρ = NumberTheory.frobEulerConst ρ` is the conditionally convergent Frobenian Euler-product
constant.

The proof expands the Frobenian prime function via Brauer monomial induction into a finite
`ℤ`-linear combination of induced linear characters of subgroups `H ≤ Gal(K / ℚ)`, identifies each
induced character with a primitive ray-class character over the fixed field `K^H`, builds the
Brauer–Hecke complex-power model `NumberTheory.rayClassModelArith L` matching `ρ` at all
unramified primes and sharing the same pole exponent `m(ρ)`, verifies absolute convergence of the
error cofactor `g = ρ * F_L⁻¹` at some `σ₀ < 1` via Euler-product and divisor-power estimates,
identifies `c_ρ = L(g, 1) * c_L` via the Abelian limit
`NumberTheory.tendsto_sub_one_cpow_mul_LSeries_eq`, and transfers the model asymptotic
`NumberTheory.exists_norm_sum_Icc_rayClassModelArith_sub_le` via
`ArithmeticFunction.exists_norm_sum_Icc_mul_sub_le`.

## Main declarations

- `NumberTheory.exists_norm_sum_Icc_weakFrobenianMultiplicative_sub_le`
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Pointwise Topology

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
  let 𝔮P : HeightOneSpectrum (𝓞 K_H) :=
    ⟨Q.under (𝓞 K_H), inferInstance, Ideal.under_ne_bot _ hQne⟩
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
  let instMaxQ : Q₀.asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal Q₀.asIdeal 𝔭.asIdeal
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
    obtain ⟨t₀, ht₀⟩ :=
      Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) 𝔮
    have hcard_fib :
        (Finset.univ.filter (fun t ↦ Φ t = 𝔮)).card = 𝔮.1.inertiaDeg (𝓞 ℚ) := by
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
    obtain ⟨h𝔮_prime, _⟩ :=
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
      exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd2) (Int.ofNat_dvd.mp hdvd1)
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

private lemma indClassFun_avg_eq {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H →* ℂˣ) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) g =
      ({1} : Set (H →* ℂˣ)).indicator (fun _ ↦ (1 : ℂ)) ψ := by
  classical
  let instFintypeH : Fintype H := Fintype.ofFinite _
  let instFintypeQuot : Fintype (G ⧸ H) := Fintype.ofFinite _
  simp only [Subgroup.indClassFun_apply]
  rw [Finset.sum_comm]
  have hrow (y : G ⧸ H) :
      ∑ x : G, (if h : (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H then
        (ψ ⟨(Quotient.out y)⁻¹ * x * Quotient.out y, h⟩ : ℂ) else 0) = ∑ h : H, (ψ h : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : G ↦ (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H),
      Finset.sum_eq_zero (fun x hx ↦ dite_eq_right (Finset.mem_filter.mp hx).2), add_zero]
    exact Finset.sum_bij (fun x hx ↦ ⟨_, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ mul_left_cancel (mul_right_cancel (congrArg Subtype.val hab)))
      (fun h _ ↦ ⟨Quotient.out y * h.1 * (Quotient.out y)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_assoc, h.2]⟩,
        by ext; simp [mul_assoc]⟩) (fun x hx ↦ dite_eq_left (Finset.mem_filter.mp hx).2)
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hlag : (Nat.card G : ℂ) = (Nat.card (G ⧸ H) : ℂ) * (Nat.card H : ℂ) := by
    exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases hψ : ψ = 1
  · subst hψ
    rw [Set.indicator_of_mem (Set.mem_singleton (1 : H →* ℂˣ))]
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    rw [← hlag, inv_mul_cancel₀ hGne]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hψ),
      sum_monoidHom_units_eq_zero_of_ne_one hψ, mul_zero, mul_zero]

end SubCharHelpers

section BrauerModelAndCofactor

private lemma mul_apply_prime_of_apply_one {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : f₁ 1 = 1) (hf₂ : f₂ 1 = 1) {p : ℕ} (hp : p.Prime) :
    (f₁ * f₂) p = f₁ p + f₂ p := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun x y ↦ f₁ x * f₂ y,
    hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_self hp.pos, Nat.div_one, hf₁, hf₂]
  ring

private lemma multichoose_natCast_le_two_pow (M j : ℕ) :
    Ring.multichoose (M : ℝ) j ≤ (2 : ℝ) ^ (M + j) := by
  suffices h : ∀ n M j : ℕ, M + j = n → Ring.multichoose (M : ℝ) j ≤ (2 : ℝ) ^ n from
    h (M + j) M j rfl
  intro n
  induction n with
  | zero =>
    intro M j hMj
    obtain ⟨rfl, rfl⟩ : M = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    simp
  | succ n ih =>
    intro M j hMj
    cases M with
    | zero =>
      cases j with
      | zero => omega
      | succ k =>
        rw [Nat.cast_zero, Ring.multichoose_zero_succ]
        positivity
    | succ m =>
      cases j with
      | zero =>
        rw [Ring.multichoose_zero_right]
        exact one_le_pow₀ (by norm_num)
      | succ k =>
        rw [Nat.cast_add, Nat.cast_one, Ring.multichoose_succ_succ]
        have h1 := ih (m + 1) k (by omega)
        have h2 := ih m (k + 1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h1
        have hadd : (2 : ℝ) ^ n + (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by ring
        linarith

private lemma divisorPow_natCast_prime_pow_le_two_pow (M : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ArithmeticFunction.divisorPow (M : ℝ) (p ^ j) ≤ (2 : ℝ) ^ (M + j) := by
  rw [ArithmeticFunction.divisorPow_prime_pow _ hp j]
  exact multichoose_natCast_le_two_pow M j

private lemma natCast_add_one_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc ((k + 1 : ℕ) : ℝ) + 1
        = (k + 1 : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * (k + 1 : ℝ) := by linarith
      _ ≤ 2 * (2 : ℝ) ^ k := by gcongr
      _ = (2 : ℝ) ^ (k + 1) := by ring

private lemma exists_model_of_isFrobenian {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ (L : List RayClassPowerFactor) (S : Finset ℕ),
      rayClassModelExponent L = frobenianMean ρ ∧
      ∀ p : ℕ, p.Prime → p ∉ S → rayClassModelArith L p = ρ p := by
  classical
  obtain ⟨K, hNF, hGal, S, φ, hφ_conj, hram, hρ_eq⟩ := hρ.exists_galois
  let G := (↥K ≃ₐ[ℚ] ↥K)
  let instInv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let φ_cf : TauCeti.ClassFunction ℂ G :=
    ⟨φ, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ hφ_conj h g⟩
  let b := TauCeti.basisIrreducibleCharacter ℂ G
  have hbrauer : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∃ ci : (Σ H : Subgroup G, H →* ℂˣ) →₀ ℤ,
        TauCeti.LFunctions.monomialIndHom G ci = TauCeti.irreducibleCharacter ℂ i := fun i ↦
    TauCeti.LFunctions.mem_range_monomialIndHom_of_mem_virtualCharacters
      (TauCeti.irreducibleCharacter_mem_virtualCharacters (k := ℂ) i)
  choose ci hci using hbrauer
  have hφ_expand (γ : G) : φ γ = ∑ i : Fin (Nat.card (ConjClasses G)),
      b.repr φ_cf i * ∑ q ∈ (ci i).support,
        (ci i q : ℂ) * Subgroup.indClassFun q.1 (fun h ↦ (q.2 h : ℂ)) γ := by
    have h1 := congrArg (fun f : TauCeti.ClassFunction ℂ G ↦ f.1 γ) (b.sum_repr φ_cf)
    dsimp only [b, φ_cf] at h1
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, TauCeti.basisIrreducibleCharacter_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hi := congrFun (hci i) γ
    rw [TauCeti.LFunctions.monomialIndHom_apply] at hi
    exact hi.symm
  have hmean_expand : frobenianMean ρ = ∑ i : Fin (Nat.card (ConjClasses G)),
      b.repr φ_cf i * ∑ q ∈ (ci i).support,
        (ci i q : ℂ) * ({1} : Set (q.1 →* ℂˣ)).indicator (fun _ ↦ (1 : ℂ)) q.2 := by
    rw [frobenianMean_eq_of_galois (↥K) S φ hφ_conj hρ_eq, div_eq_inv_mul]
    simp_rw [hφ_expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    exact indClassFun_avg_eq q.1 q.2
  let T := (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))).sigma fun i ↦ (ci i).support
  let coeff : (Σ i : Fin (Nat.card (ConjClasses G)), Σ H : Subgroup G, H →* ℂˣ) → ℂ :=
    fun p ↦ b.repr φ_cf p.1 * (ci p.1 p.2 : ℂ)
  let L : List RayClassPowerFactor :=
    T.toList.map fun p ↦ ⟨↥(IntermediateField.fixedField p.2.1), subCharRayChar p.2.1 p.2.2,
      coeff p⟩
  refine ⟨L, S, ?_, ?_⟩
  · rw [rayClassModelExponent_def]
    dsimp only [L]
    rw [List.map_map, Finset.sum_map_toList]
    dsimp only [Function.comp_def]
    refine Eq.trans
      (b := ∑ p ∈ T, coeff p *
        ({1} : Set (p.2.1 →* ℂˣ)).indicator (fun _ ↦ (1 : ℂ)) p.2.2)
      (Finset.sum_congr rfl fun p _ ↦ ?_) ?_
    · split_ifs with hch1
      · have hp1 : p.2.2 = 1 := (subCharRayChar_character_eq_one_iff p.2.1 p.2.2).mp hch1
        rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hp1), mul_one]
      · have hp1 : p.2.2 ≠ 1 := mt (subCharRayChar_character_eq_one_iff p.2.1 p.2.2).mpr hch1
        rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp1), mul_zero]
    · rw [hmean_expand]
      dsimp only [T, coeff]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
  · intro p hp hpS
    obtain ⟨𝔭, h𝔭_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    have hunr : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ ↥K :=
      fun hr ↦ hpS (h𝔭_norm ▸ hram 𝔭 hr)
    have hmem_un : 𝔭 ∈ (↑(NumberField.Chebotarev.ramifiedPrimes ℚ ↥K) :
        Set (HeightOneSpectrum (𝓞 ℚ)))ᶜ := by simpa using hunr
    rw [← NumberField.Chebotarev.iUnion_frobeniusPrimeSet ℚ ↥K, Set.mem_iUnion] at hmem_un
    obtain ⟨C, hC⟩ := hmem_un
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hρ_p : ρ p = φ σ := by
      have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S := h𝔭_norm ▸ hpS
      simpa only [h𝔭_norm] using hρ_eq 𝔭 σ hnotS hC
    have hlog_ne : (Real.log p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    apply mul_right_cancel₀ hlog_ne
    rw [rayClassModelArith_prime_mul_log L hp]
    dsimp only [L]
    rw [List.map_map, Finset.sum_map_toList]
    dsimp only [Function.comp_def]
    have hterm :
        ∑ q ∈ T, coeff q * rayClassLogDerivCoeff (subCharRayChar q.2.1 q.2.2).character p =
          ∑ q ∈ T, (coeff q *
            Subgroup.indClassFun q.2.1 (fun h ↦ (q.2.2 h : ℂ)) σ) * (Real.log p : ℂ) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [coeff]
      rw [rayClassLogDerivCoeff_subCharRayChar_eq_indClassFun q.2.1 q.2.2 hp h𝔭_norm hC]
      ring
    rw [hterm, ← Finset.sum_mul, hρ_p, hφ_expand σ]
    congr 1
    dsimp only [T, coeff]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring

private lemma cofactor_local_summable {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) (L : List RayClassPowerFactor)
    (a : ArithmeticFunction ℂ) (ha : ∀ n, a n = ρ n) (p : Nat.Primes) :
    Summable (fun k : ℕ ↦
      ‖LSeries.term ((a * rayClassModelArith (L.map RayClassPowerFactor.negExp)) ·)
        (((3 + max ε (1 / 2)) / 4 : ℝ) : ℂ) ((p : ℕ) ^ (k + 1))‖) := by
  classical
  let F_neg : ArithmeticFunction ℂ := rayClassModelArith (L.map RayClassPowerFactor.negExp)
  let g : ArithmeticFunction ℂ := a * F_neg
  let α : ℝ := max ε (1 / 2)
  have hα_ge : 1 / 2 ≤ α := le_max_right _ _
  have hε_le_α : ε ≤ α := le_max_left _ _
  have hα_lt1 : α < 1 := max_lt hρ.eps_lt_one (by norm_num)
  have hα_nn : 0 ≤ α := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hα_ge
  let δ : ℝ := (1 - α) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let σ₀ : ℝ := (3 + α) / 4
  have hexp_neg : α + 2 * δ - σ₀ = -δ := by dsimp only [δ, σ₀]; ring
  obtain ⟨M, -, hFneg_div⟩ :=
    exists_norm_rayClassModelArith_le_divisorPow (L.map RayClassPowerFactor.negExp)
  obtain ⟨C_ρ0, _, hρ_poly⟩ := hρ.exists_poly_bound
  let C_ρ : ℝ := max C_ρ0 1
  have hCρ_pos : 0 < C_ρ := zero_lt_one.trans_le (le_max_right _ _)
  have ha_poly : ∀ d : ℕ, 1 ≤ d → ‖a d‖ ≤ C_ρ * (d : ℝ) ^ α := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc ‖a d‖ = ‖ρ d‖ := by rw [ha d]
      _ ≤ C_ρ0 * (d : ℝ) ^ ε := hρ_poly d hd
      _ ≤ C_ρ * (d : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ C_ρ * (d : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hε_le_α) hCρ_pos.le
  obtain ⟨C_div, hCdiv_pos, hdiv_bd⟩ := ArithmeticFunction.exists_abs_divisorPow_le_mul_rpow
    (M : ℝ) hδ
  obtain ⟨C_τ, hCτ_pos, hτ_bd⟩ := ArithmeticFunction.exists_abs_divisorPow_le_mul_rpow (2 : ℝ) hδ
  let C_g : ℝ := C_τ * C_ρ * C_div
  have hg_poly : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ C_g * (n : ℝ) ^ (α + 2 * δ) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change ‖(a * F_neg) n‖ ≤ _
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun d m ↦ a d * F_neg m]
    have hterm_bd : ∀ d ∈ n.divisors,
        ‖a d * F_neg (n / d)‖ ≤ C_ρ * C_div * (n : ℝ) ^ α * (n : ℝ) ^ δ := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_le : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.divisor_le hd
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
      have hnd_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n d
      have ha_d : ‖a d‖ ≤ C_ρ * (n : ℝ) ^ α := (ha_poly d hd_pos).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le hα_nn) hCρ_pos.le)
      have hF_nd : ‖F_neg (n / d)‖ ≤ C_div * (n : ℝ) ^ δ := by
        have h1 := hFneg_div (n / d)
        have h2 := hdiv_bd (n / d) hnd_pos.ne'
        have hnn : 0 ≤ ArithmeticFunction.divisorPow (M : ℝ) (n / d) :=
          ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg M) (n / d)
        rw [abs_of_nonneg hnn] at h2
        calc ‖F_neg (n / d)‖ ≤ ArithmeticFunction.divisorPow (M : ℝ) (n / d) := h1
          _ ≤ C_div * ((n / d : ℕ) : ℝ) ^ δ := h2
          _ ≤ C_div * (n : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hnd_le hδ.le) hCdiv_pos.le
      calc ‖a d * F_neg (n / d)‖ = ‖a d‖ * ‖F_neg (n / d)‖ := norm_mul _ _
        _ ≤ (C_ρ * (n : ℝ) ^ α) * (C_div * (n : ℝ) ^ δ) :=
            mul_le_mul ha_d hF_nd (norm_nonneg _) (by positivity)
        _ = C_ρ * C_div * (n : ℝ) ^ α * (n : ℝ) ^ δ := by ring
    have hcard_bd : (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ δ := by
      have h2 := hτ_bd n hn0
      have hnn : 0 ≤ ArithmeticFunction.divisorPow (2 : ℝ) n :=
        ArithmeticFunction.divisorPow_nonneg zero_le_two n
      rwa [abs_of_nonneg hnn, ArithmeticFunction.divisorPow_two_apply] at h2
    calc ‖∑ d ∈ n.divisors, a d * F_neg (n / d)‖
        ≤ ∑ d ∈ n.divisors, ‖a d * F_neg (n / d)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ n.divisors, C_ρ * C_div * (n : ℝ) ^ α * (n : ℝ) ^ δ :=
          Finset.sum_le_sum hterm_bd
      _ = (n.divisors.card : ℝ) * (C_ρ * C_div * (n : ℝ) ^ α * (n : ℝ) ^ δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_τ * (n : ℝ) ^ δ) * (C_ρ * C_div * (n : ℝ) ^ α * (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_right hcard_bd (by positivity)
      _ = C_g * ((n : ℝ) ^ α * ((n : ℝ) ^ δ * (n : ℝ) ^ δ)) := by dsimp only [C_g]; ring
      _ = C_g * (n : ℝ) ^ (α + 2 * δ) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← two_mul]
  change Summable (fun k : ℕ ↦ ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖)
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  let r : ℝ := ((p : ℕ) : ℝ) ^ (α + 2 * δ - σ₀)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by rw [hexp_neg]; linarith)
  have hgeom : Summable (fun k : ℕ ↦ (C_g * r) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (C_g * r)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero (k + 1), norm_mul, norm_pow,
    Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, Complex.ofReal_re]
  have hpk1 : 1 ≤ (p : ℕ) ^ (k + 1) := Nat.one_le_pow (k + 1) p p.prop.pos
  have hg_bd := hg_poly ((p : ℕ) ^ (k + 1)) hpk1
  have hpk_rpow : (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ (α + 2 * δ) =
      (((p : ℕ) : ℝ) ^ (α + 2 * δ)) ^ (k + 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℕ) : ℝ) (k + 1),
      ← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (α + 2 * δ)) (k + 1),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm]
  have hmul_rpow : (((p : ℕ) : ℝ) ^ (α + 2 * δ)) ^ (k + 1) *
      (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 1) = r ^ (k + 1) := by
    rw [← mul_pow, ← Real.rpow_add hp_pos, ← sub_eq_add_neg]
  calc ‖g ((p : ℕ) ^ (k + 1))‖ * (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 1)
      ≤ (C_g * (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ (α + 2 * δ)) *
          (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hg_bd (pow_nonneg (Real.rpow_nonneg hp_pos.le _) _)
    _ = C_g * ((((p : ℕ) : ℝ) ^ (α + 2 * δ)) ^ (k + 1) *
          (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 1)) := by rw [hpk_rpow]; ring
    _ = C_g * r ^ (k + 1) := by rw [hmul_rpow]
    _ = (C_g * r) * r ^ k := by rw [pow_succ']; ring

private lemma cofactor_primePow_bound {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ) (L : List RayClassPowerFactor)
    (a : ArithmeticFunction ℂ) (ha : ∀ n, a n = ρ n) (M : ℕ)
    (hFneg_div : ∀ n : ℕ,
      ‖rayClassModelArith (L.map RayClassPowerFactor.negExp) n‖ ≤
        ArithmeticFunction.divisorPow (M : ℝ) n) :
    ∃ H_g : ℕ, 0 < H_g ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      ‖(a * rayClassModelArith (L.map RayClassPowerFactor.negExp)) (p ^ k)‖ ≤
        (H_g : ℝ) ^ k := by
  let F_neg : ArithmeticFunction ℂ := rayClassModelArith (L.map RayClassPowerFactor.negExp)
  obtain ⟨H, hH⟩ := hρ.exists_primePow_bound
  let H₀ : ℕ := max H 2
  have hH₀_ge2 : 2 ≤ H₀ := le_max_right _ _
  have ha_pow : ∀ p : ℕ, p.Prime → ∀ i : ℕ, ‖a (p ^ i)‖ ≤ (H₀ : ℝ) ^ i := by
    intro p hp i
    cases i with
    | zero =>
      have ha1 : a (p ^ 0) = 1 := by rw [pow_zero, ha 1, hρ.map_one]
      rw [ha1, norm_one, pow_zero]
    | succ k =>
      have hHk : ‖a (p ^ (k + 1))‖ ≤ (H : ℝ) ^ (k + 1) := by
        rw [ha]
        exact hH p hp (k + 1) (by omega)
      have hHle : (H : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_max_left H 2
      exact hHk.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hHle (k + 1))
  let H_g : ℕ := 2 * 2 ^ M * H₀
  have hHg_pos : 0 < H_g := by
    dsimp only [H_g]
    exact mul_pos (mul_pos two_pos (pow_pos two_pos M)) (by omega)
  refine ⟨H_g, hHg_pos, fun p hp k hk ↦ ?_⟩
  change ‖(a * F_neg) (p ^ k)‖ ≤ (H_g : ℝ) ^ k
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ a x * F_neg y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hsum_le : ‖∑ i ∈ Finset.range (k + 1), a (p ^ i) * F_neg (p ^ k / p ^ i)‖ ≤
      ∑ _i ∈ Finset.range (k + 1), (2 : ℝ) ^ M * (H₀ : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hik hp.pos, norm_mul]
    have ha_i : ‖a (p ^ i)‖ ≤ (H₀ : ℝ) ^ i := ha_pow p hp i
    have hF_ki : ‖F_neg (p ^ (k - i))‖ ≤ (2 : ℝ) ^ M * (H₀ : ℝ) ^ (k - i) := by
      calc ‖F_neg (p ^ (k - i))‖
          ≤ ArithmeticFunction.divisorPow (M : ℝ) (p ^ (k - i)) := hFneg_div _
        _ ≤ (2 : ℝ) ^ (M + (k - i)) := divisorPow_natCast_prime_pow_le_two_pow M hp (k - i)
        _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (k - i) := pow_add 2 M (k - i)
        _ ≤ (2 : ℝ) ^ M * (H₀ : ℝ) ^ (k - i) := by
            gcongr
            exact_mod_cast hH₀_ge2
    calc ‖a (p ^ i)‖ * ‖F_neg (p ^ (k - i))‖
        ≤ (H₀ : ℝ) ^ i * ((2 : ℝ) ^ M * (H₀ : ℝ) ^ (k - i)) :=
          mul_le_mul ha_i hF_ki (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ M * ((H₀ : ℝ) ^ i * (H₀ : ℝ) ^ (k - i)) := by ring
      _ = (2 : ℝ) ^ M * (H₀ : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hik]
  have h2M_le : (2 : ℝ) ^ M ≤ ((2 : ℝ) ^ M) ^ k :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
  calc ‖∑ i ∈ Finset.range (k + 1), a (p ^ i) * F_neg (p ^ k / p ^ i)‖
      ≤ ∑ _i ∈ Finset.range (k + 1), (2 : ℝ) ^ M * (H₀ : ℝ) ^ k := hsum_le
    _ = ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ M * (H₀ : ℝ) ^ k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (k + 1 : ℝ) * ((2 : ℝ) ^ M * (H₀ : ℝ) ^ k) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ M) ^ k * (H₀ : ℝ) ^ k) := by
        gcongr
        exact natCast_add_one_le_two_pow k
    _ = (H_g : ℝ) ^ k := by
        dsimp only [H_g]
        push_cast
        rw [← mul_pow, ← mul_pow]
        ring_nf

private lemma cofactor_LSeriesSummable {ε : ℝ} {ρ : ℕ → ℂ}
    (hρ : IsWeakFrobenianMultiplicative ε ρ)
    (L : List RayClassPowerFactor) (S : Finset ℕ)
    (hagree : ∀ p : ℕ, p.Prime → p ∉ S → rayClassModelArith L p = ρ p) :
    ∃ σ₀ : ℝ, σ₀ < 1 ∧
      let a : ArithmeticFunction ℂ := { toFun := ρ, map_zero' := hρ.map_zero }
      let g : ArithmeticFunction ℂ := a * rayClassModelArith (L.map RayClassPowerFactor.negExp)
      g * rayClassModelArith L = a ∧ LSeriesSummable (g ·) (σ₀ : ℂ) := by
  classical
  let a : ArithmeticFunction ℂ := { toFun := ρ, map_zero' := hρ.map_zero }
  let F_neg : ArithmeticFunction ℂ := rayClassModelArith (L.map RayClassPowerFactor.negExp)
  let g : ArithmeticFunction ℂ := a * F_neg
  have ha_mul : a.IsMultiplicative :=
    ⟨hρ.map_one, fun {m n} hmn ↦ hρ.map_mul_of_coprime hmn⟩
  have hFneg_mul : F_neg.IsMultiplicative := isMultiplicative_rayClassModelArith _
  have hg_mul : g.IsMultiplicative := ha_mul.mul hFneg_mul
  have hga : g * rayClassModelArith L = a := by
    dsimp only [g, F_neg]
    rw [mul_assoc, mul_comm (rayClassModelArith (L.map RayClassPowerFactor.negExp)),
      rayClassModelArith_mul_neg L, mul_one]
  have hg_prime_zero : ∀ p : ℕ, p.Prime → p ∉ S → g p = 0 := by
    intro p hp hpS
    have hinv : (rayClassModelArith L * F_neg) p = 0 := by
      rw [rayClassModelArith_mul_neg L]
      simp [hp.ne_one]
    have hFneg_p : F_neg p = -(ρ p) := by
      rw [mul_apply_prime_of_apply_one (rayClassModelArith_one L) (rayClassModelArith_one _) hp,
        hagree p hp hpS] at hinv
      exact eq_neg_of_add_eq_zero_right hinv
    dsimp only [g]
    rw [mul_apply_prime_of_apply_one ha_mul.map_one hFneg_mul.map_one hp, hFneg_p]
    change ρ p + -(ρ p) = 0
    ring
  let α : ℝ := max ε (1 / 2)
  have hα_ge : 1 / 2 ≤ α := le_max_right _ _
  have hα_lt1 : α < 1 := max_lt hρ.eps_lt_one (by norm_num)
  let σ₀ : ℝ := (3 + α) / 4
  have hσ₀_ge : 3 / 4 ≤ σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lt1 : σ₀ < 1 := by dsimp only [σ₀]; linarith
  have htwo_σ₀ : 1 < 2 * σ₀ := by linarith
  have hloc (p : Nat.Primes) :
      Summable (fun k : ℕ ↦ ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖) :=
    cofactor_local_summable hρ L a (fun _ ↦ rfl) p
  obtain ⟨M, -, hFneg_div⟩ :=
    exists_norm_rayClassModelArith_le_divisorPow (L.map RayClassPowerFactor.negExp)
  obtain ⟨H_g, hHg_pos, hg_pow⟩ := cofactor_primePow_bound hρ L a (fun _ ↦ rfl) M hFneg_div
  let P_bad : Finset ℕ := (S ∪ Finset.range ((2 * H_g) ^ 2)).filter Nat.Prime
  let K₀ : ℝ := ∑ q ∈ P_bad,
    (∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) (q ^ (k + 1))‖) * (q : ℝ) ^ (2 * σ₀)
  have hbound (p : Nat.Primes) :
      ∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖ ≤
        max (2 * (H_g : ℝ) ^ 2) K₀ * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
    by_cases hp_bad : (p : ℕ) ∈ P_bad
    · have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
      have hle_K₀ :
          (∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖) *
              ((p : ℕ) : ℝ) ^ (2 * σ₀) ≤ K₀ :=
        Finset.single_le_sum
          (f := fun q ↦ (∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) (q ^ (k + 1))‖) *
            (q : ℝ) ^ (2 * σ₀))
          (fun q _ ↦ mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg q) _))
          hp_bad
      have hdiv : ∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖ ≤
          K₀ * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
        rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hp_pos (2 * σ₀))]
        exact hle_K₀
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hp_pos.le _))
    · have hp_notS : (p : ℕ) ∉ S := fun hS ↦
        hp_bad (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS, p.prop⟩)
      have hp_ge : (2 * H_g) ^ 2 ≤ (p : ℕ) := by
        by_contra hlt
        push Not at hlt
        exact hp_bad (Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_range.mpr hlt), p.prop⟩)
      have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_lt.le
      have hpσ_ge : 2 * (H_g : ℝ) ≤ ((p : ℕ) : ℝ) ^ σ₀ := by
        have hsq : (2 * (H_g : ℝ)) ^ 2 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp_ge
        calc 2 * (H_g : ℝ) = Real.sqrt ((2 * (H_g : ℝ)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((p : ℕ) : ℝ) := Real.sqrt_le_sqrt hsq
          _ = ((p : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ ≤ ((p : ℕ) : ℝ) ^ σ₀ :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hratio : (H_g : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv, div_le_div_iff₀
          (Real.rpow_pos_of_pos hp_pos σ₀) two_pos]
        linarith [hpσ_ge]
      have hk0_zero : LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (0 + 1)) = 0 := by
        rw [Nat.zero_add, pow_one, LSeries.term_of_ne_zero p.prop.ne_zero,
          hg_prime_zero (p : ℕ) p.prop hp_notS, zero_div]
      rw [(hloc p).tsum_eq_zero_add, hk0_zero, norm_zero, zero_add]
      have htail_term (k : ℕ) :
          ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1 + 1))‖ ≤
            ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) * (1 / 2 : ℝ) ^ k := by
        rw [show k + 1 + 1 = k + 2 from rfl,
          TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero (k + 2), norm_mul, norm_pow,
          Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, Complex.ofReal_re]
        have hg_k2 : ‖g ((p : ℕ) ^ (k + 2))‖ ≤ (H_g : ℝ) ^ (k + 2) :=
          hg_pow (p : ℕ) p.prop (k + 2) (by omega)
        have hpow_2σ : (((p : ℕ) : ℝ) ^ (-σ₀)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
          rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-σ₀)) 2, ← Real.rpow_mul hp_pos.le]
          congr 1; push_cast; ring
        calc ‖g ((p : ℕ) ^ (k + 2))‖ * (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 2)
            ≤ (H_g : ℝ) ^ (k + 2) * (((p : ℕ) : ℝ) ^ (-σ₀)) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right hg_k2 (pow_nonneg (Real.rpow_nonneg hp_pos.le _) _)
          _ = ((H_g : ℝ) ^ 2 * (((p : ℕ) : ℝ) ^ (-σ₀)) ^ 2) *
                ((H_g : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀)) ^ k := by
              rw [pow_add, pow_add, mul_pow]; ring
          _ = ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) *
                ((H_g : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀)) ^ k := by rw [hpow_2σ]
          _ ≤ ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) * (1 / 2 : ℝ) ^ k := by
              gcongr
      have hgeom : Summable (fun k : ℕ ↦
          ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have htail_sum :
          Summable (fun k : ℕ ↦ ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1 + 1))‖) :=
        (summable_nat_add_iff 1).mpr (hloc p)
      have htsum_bd :
          ∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1 + 1))‖ ≤
            2 * (H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
        calc ∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1 + 1))‖
            ≤ ∑' k : ℕ, ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) * (1 / 2 : ℝ) ^ k :=
              htail_sum.tsum_le_tsum htail_term hgeom
          _ = ((H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
              tsum_mul_left
          _ = 2 * (H_g : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
      exact htsum_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hp_pos.le _))
  have hsum_primes :
      Summable (fun p : Nat.Primes ↦
        ∑' k : ℕ, ‖LSeries.term (g ·) (σ₀ : ℂ) ((p : ℕ) ^ (k + 1))‖) := by
    have hdom : Summable (fun p : Nat.Primes ↦
        max (2 * (H_g : ℝ) ^ 2) K₀ * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
    exact hdom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hbound
  refine ⟨σ₀, hσ₀_lt1, hga, ?_⟩
  have hh₁ : LSeries.term (g ·) (σ₀ : ℂ) 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, hg_mul.map_one, Nat.cast_one, Complex.one_cpow,
      div_one]
  exact (EulerProduct.summable_norm_of_prime_pow (LSeries.term_zero _ _) hh₁
    (TauCeti.LSeries.term_mul_of_coprime fun {m n} _ _ hmn ↦ hg_mul.map_mul_of_coprime hmn)
    hloc hsum_primes).of_norm

end BrauerModelAndCofactor

/-! ### Main Landau–Selberg–Delange Asymptotic -/

/-- **Landau–Selberg–Delange asymptotic for weak Frobenian multiplicative functions**:
for every weak Frobenian multiplicative arithmetic function `ρ : ℕ → ℂ`
(`IsWeakFrobenianMultiplicative ε ρ`), there exists `C > 0` such that for all `x ≥ 2`,
`‖∑_{1 ≤ n ≤ x} ρ(n) - c_ρ x (log x)^{m(ρ) - 1}‖ ≤ C x (log x)^{Re(m(ρ)) - 2}`,
where `m(ρ) = frobenianMean ρ` and `c_ρ = frobEulerConst ρ`. -/
theorem exists_norm_sum_Icc_weakFrobenianMultiplicative_sub_le
    {ε : ℝ} {ρ : ℕ → ℂ} (hρ : IsWeakFrobenianMultiplicative ε ρ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ρ n) -
        frobEulerConst ρ * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (frobenianMean ρ - 1)‖ ≤
        C * x * (Real.log x) ^ ((frobenianMean ρ).re - 2) := by
  obtain ⟨L, S, hmean_eq, hagree⟩ := exists_model_of_isFrobenian hρ.isFrobenian
  obtain ⟨σ₀, hσ₀, hga, hg_sum⟩ := cofactor_LSeriesSummable hρ L S hagree
  let a : ArithmeticFunction ℂ := ⟨ρ, hρ.map_zero⟩
  let g : ArithmeticFunction ℂ := a * rayClassModelArith (L.map RayClassPowerFactor.negExp)
  change g * rayClassModelArith L = a at hga
  change LSeriesSummable (g ·) (σ₀ : ℂ) at hg_sum
  obtain ⟨L_prod, hfrob_eq, _, habel_lim⟩ := tendsto_sub_one_cpow_mul_LSeries_eq hρ
  obtain ⟨H₀, ρ₀, _, _, _, hρ₀_pos, _, _, _, _, hH₀_an, hH₀_one, hH₀_dir, _⟩ :=
    exists_model_holomorphic_factor L
  have hprod_id : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ * LSeries (fun n ↦ ρ n) (σ : ℂ) =
        LSeries (g ·) (σ : ℂ) * H₀ (σ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : 1 < σ := hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ1
    have hg_σ : LSeriesSummable (g ·) (σ : ℂ) :=
      hg_sum.of_re_le_re (by simp [hσ₀.le.trans hσ1.le])
    have hL_σ : LSeriesSummable (rayClassModelArith L ·) (σ : ℂ) :=
      LSeriesSummable_rayClassModelArith L hs_re
    have hmul_L : LSeries (fun n ↦ ρ n) (σ : ℂ) =
        LSeries (g ·) (σ : ℂ) * LSeries (rayClassModelArith L ·) (σ : ℂ) := by
      change LSeries (a ·) (σ : ℂ) = _
      rw [← ArithmeticFunction.LSeries_mul' hg_σ hL_σ, hga]
    have hσ_ne : (σ : ℂ) - 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, ofReal_re, one_re, zero_re] at hre
      linarith
    have hcpow_cancel : ((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ *
        ((σ : ℂ) - 1) ^ (-frobenianMean ρ) = 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.cpow_add _ _ hσ_ne,
        add_neg_cancel, Complex.cpow_zero]
    rw [hmul_L, hH₀_dir (σ : ℂ) hs_re, hmean_eq]
    calc ((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ *
          (LSeries (g ·) (σ : ℂ) * (H₀ (σ : ℂ) * ((σ : ℂ) - 1) ^ (-frobenianMean ρ)))
        = (LSeries (g ·) (σ : ℂ) * H₀ (σ : ℂ)) *
            (((σ - 1 : ℝ) : ℂ) ^ frobenianMean ρ * ((σ : ℂ) - 1) ^ (-frobenianMean ρ)) := by
          ring
      _ = LSeries (g ·) (σ : ℂ) * H₀ (σ : ℂ) := by rw [hcpow_cancel, mul_one]
  have hg_cont : ContinuousAt (LSeries (g ·)) 1 := by
    have habs : LSeries.abscissaOfAbsConv (g ·) < (1 : ℂ).re := by
      have hle : LSeries.abscissaOfAbsConv (g ·) ≤ ((σ₀ : ℝ) : EReal) := by
        simpa using hg_sum.abscissaOfAbsConv_le
      have hlt : ((σ₀ : ℝ) : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hσ₀
      simpa using hle.trans_lt hlt
    exact (LSeries_hasDerivAt habs).continuousAt
  have hH₀_cont : ContinuousAt H₀ 1 :=
    (hH₀_an 1 (Metric.mem_closedBall_self hρ₀_pos.le)).continuousAt
  have hlim_ofReal :
      Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun σ : ℝ ↦ LSeries (g ·) (σ : ℂ) * H₀ (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (LSeries (g ·) 1 * H₀ 1)) :=
    (hg_cont.tendsto.comp hlim_ofReal).mul (hH₀_cont.tendsto.comp hlim_ofReal)
  have hL_prod_eq : L_prod = LSeries (g ·) 1 * H₀ 1 :=
    tendsto_nhds_unique (habel_lim.congr' hprod_id) hlim_rhs
  have hfrob_const_eq : frobEulerConst ρ = LSeries (g ·) 1 * rayClassModelLeadingConst L := by
    rw [hfrob_eq, hL_prod_eq, rayClassModelLeadingConst_def, hH₀_one, hmean_eq]
    ring
  obtain ⟨K_m, _, h_model⟩ := exists_norm_sum_Icc_rayClassModelArith_sub_le L
  obtain ⟨C, hC_pos, h_trans⟩ :=
    ArithmeticFunction.exists_norm_sum_Icc_mul_sub_le hσ₀ hg_sum h_model
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hx_res := h_trans x hx
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g * rayClassModelArith L) n =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ρ n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hga]
    rfl
  rwa [hsum_eq, ← hfrob_const_eq, hmean_eq] at hx_res

end NumberTheory

end
