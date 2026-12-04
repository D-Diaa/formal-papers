/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Local Split-Prime Whittaker Vanishing and Frobenius–Inertia Splitting Laws

Establishes the unconditional local Kudla–Rapoport Siegel–Weil and Whittaker central-derivative
vanishing theory at rational primes split in an imaginary quadratic field `K / ℚ` of odd
fundamental discriminant `-D` (Bruinier, Howard, Kudla, Rapoport, and Yang, *Modularity of
Generating Series of Divisors on Unitary Shimura Varieties*, *Astérisque* **421**, 2020, Theorem B
and Theorem 7.2.1, and Kudla and Rapoport, *Special cycles on unitary Shimura varieties I:
Unramified local theory*, *Invent. Math.* **184**, 2011, Theorem 1.1):

1. **Off-CM Frobenius–Inertia Coset Weights and Kronecker Character Dichotomy**:
   provides complete definitional, nonnegativity, and zero/positivity characterizations for
   `frobOffCmSet`, `krLocalWhittakerWeight`, and `krQuadDensity`, proving the unramified
   `±1` dichotomy `quadChar_prime_eq_one_or_neg_one` and the bidirectional vanishing criterion
   `krQuadDensity_eq_zero_iff`.
2. **Unramified Inertia Invariance and Unified Frobenius Splitting Law**:
   proves that at every rational prime `p ∤ D` (including `p = 2`), every inertia automorphism at a
   prime of `𝓞 E` above `p` fixes the embedded half-integer generator of `K`, while an arithmetic
   Frobenius fixes `ιK(K)` if and only if `quadChar D hD (p : ZMod D) = 1`
   (`arithFrob_mem_cmInflatedSubgroup_iff`), yielding the exact prime-power coset criterion
   `coset_mem_cmInflatedSubgroup_iff` and emptiness characterization `frobOffCmSet_eq_empty_iff`.
3. **Main Theorem Synthesis and Split-Prime Filtering of Serre–Tate Sums**:
   proves `krLocalWhittakerWeight_eq_zero_of_split` (kernel-identical to `main_theorem`), the
     unramified weight
   equivalence `krLocalWhittakerWeight_eq_zero_iff`, and split-prime filtering of
   `frobeniusValuationSum` and `jetAvg`.
4. **Closed Cyclotomic Ground Witnesses and Inert-Prime Sharpness**:
   constructs `quadNeg3ToCyc12 : QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ`, verifying split-prime
   Whittaker vanishing at `p = 7` (`cyclotomicTwelve_split_seven_witness`) and refuting vanishing
   at both the dyadic inert prime `p = 2` and the odd inert prime `p = 5` at odd exponent `i = 1`
   (`cyclotomicTwelve_inert_sharpness`).
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker

/-! ### 0. Frobenius–Inertia Valuation Sums, Averaged Jet Profiles, and Cyclotomic Realizations -/

/-- **Integer Frobenius–inertia formal-group valuation sum** at prime-power truncation `N_cut`,
derivation order `K_ord : ℕ`, and integer cutoff profile `ν : (E ≃ₐ[ℚ] E) → ℕ`. -/
@[expose] noncomputable def frobeniusValuationSum {K E : Type*} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
    (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
      ∑ i ∈ Finset.Icc 1 N_cut,
        ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
          (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
          (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
          (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- Definitional unfolding of `frobeniusValuationSum`. -/
theorem frobeniusValuationSum_def {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobeniusValuationSum ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Finset.Icc 1 N_cut,
            ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
              (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
              (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
              (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) :=
  rfl

/-- Galois-subgroup averaged finite-place Frobenius valuation sum across `H_sub`. -/
@[expose] noncomputable def jetAvg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((subSet H_sub).card : ℝ)⁻¹ *
    ∑ u₀ ∈ subSet H_sub, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ))

/-- Definitional unfolding of `jetAvg`. -/
theorem jetAvg_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvg ιK H_sub N_cut K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
        ∑ u₀ ∈ subSet H_sub, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) :=
  rfl

/-- Single-step finite-minus-archimedean main discrepancy `(jetAvg / R_ten) - normMain`. -/
@[expose] noncomputable def stepGap.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (R_ten K_ord N_cut : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  jetAvg ιK H_sub N_cut K_ord ν / (R_ten : ℝ) - normMain D hD ιK R_ten K_ord ν

/-- Off-CM Frobenius–inertia coset `Finset` at rational prime `p` and exponent `i`. -/
@[expose] noncomputable def frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) : Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E)
    (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Inertia-normalized local Kudla–Rapoport Whittaker central-derivative density at `(p, i)`. -/
@[expose] noncomputable def krLocalWhittakerWeight.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) : ℝ :=
  (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ)

/-- Translated reflex partner membership `u⁻¹ * cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK`. -/
theorem reflex_mem_cm {K E : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {u σ : E ≃ₐ[ℚ] E} (hu : u ∈ H_sub) (hnot : σ ∉ cmInflatedSubgroup ιK) :
    u⁻¹ * cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
  (cmInflatedSubgroup ιK).mul_mem ((cmInflatedSubgroup ιK).inv_mem (hH_sub hu))
    ((cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (cmInflatedSubgroup ιK).one_mem σ).mpr
      hnot)

/-- Constant-cutoff evaluation of `jetAvg` when `ν σ = c` across `cmInflatedSubgroup ιK`. -/
theorem jetAvg_const.{u} {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (N_cut K_ord c : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → ν σ = c) :
    jetAvg ιK H_sub N_cut K_ord ν = frobeniusValuationSum ιK N_cut K_ord (fun _ ↦ c) := by
  have hcard_pos : (0 : ℝ) < ((subSet H_sub).card : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  rw [jetAvg_def]
  have hterm : ∀ u₀ ∈ subSet H_sub,
      frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) =
        frobeniusValuationSum ιK N_cut K_ord (fun _ ↦ c) := fun u₀ hu₀ ↦ by
    rw [frobeniusValuationSum_def, frobeniusValuationSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun σ hσ ↦ ?_)
    exact congrArg (fun m : ℕ ↦ ((K_ord / p ^ i - m : ℕ) : ℝ))
      (hν _ (reflex_mem_cm hneg ιK hH_sub ((mem_subSet H_sub u₀).mp hu₀)
        (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard_pos.ne']

/-- Sub-threshold vanishing `jetAvg = 0` when `K_ord ≤ 2 * ν σ` across `cmInflatedSubgroup ιK`. -/
theorem jetAvg_vanish.{u} {K E : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (N_cut K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ 2 * ν σ) :
    jetAvg ιK H_sub N_cut K_ord ν = 0 := by
  rw [jetAvg_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u₀ hu₀ ↦ ?_)
  rw [frobeniusValuationSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_)
  have hpow2 : 2 ≤ p ^ i := (Finset.mem_filter.mp hp).2.two_le.trans
    (Nat.le_self_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1) p)
  have hle : K_ord ≤ p ^ i * ν (u₀⁻¹ * cmReflexPartner ιK 1 σ) :=
    (hν _ (reflex_mem_cm hneg ιK hH_sub ((mem_subSet H_sub u₀).mp hu₀)
      (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2))).trans
      (Nat.mul_le_mul_right _ hpow2)
  rw [Nat.sub_eq_zero_of_le (Nat.div_le_of_le_mul hle), Nat.cast_zero]

/-- Concrete CM reflex and inertia properties on `QuadNeg3 ↪ CyclotomicField 12 ℚ`. -/
theorem cyclotomicTwelve_cmProps :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
    ∃ (_hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)))
      (ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E),
      NumberField.discr _root_.UnitaryShimura.QuadNeg3 = -(3 : ℤ) ∧
      cmConjAut E ∉ cmInflatedSubgroup ιK ∧
      IsCMUnramifiedExtension E ∧
      1 ≤ primeInertiaOrder E 5 := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
  have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E := quadNeg3ToCyclotomicTwelve
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [discr_quadNeg3_eq_neg_three]
    decide
  exact ⟨hD3, ιK, discr_quadNeg3_eq_neg_three,
    cmConjAut_notMem_cmInflatedSubgroup hneg ιK, isCMUnramifiedExtension_cyclotomicTwelve,
    one_le_primeInertiaOrder E (by decide)⟩

private theorem cmConjAut_mul_self_cyc12 (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    cmConjAut E * cmConjAut E = 1 := by
  let φ : E →+* ℂ := Classical.choice inferInstance
  refine AlgEquiv.ext fun x ↦ φ.injective ?_
  change φ (cmConjAut E (cmConjAut E x)) = φ x
  rw [cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj, cmConjAut_apply,
    NumberField.IsCMField.complexEmbedding_complexConj, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- Divisibility `3 ∣ |discr(ℚ(ζ₁₂))|`. -/
theorem three_dvd_discr_cyclotomicTwelve :
    3 ∣ (NumberField.discr (CyclotomicField 12 ℚ)).natAbs := by
  let E := CyclotomicField 12 ℚ
  let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E := quadNeg3ToCyclotomicTwelve
  let K_im : IntermediateField ℚ E := ιK.fieldRange
  have heq_alg : (K_im : Type) ≃ₐ[ℚ] _root_.UnitaryShimura.QuadNeg3 :=
    (AlgEquiv.ofInjectiveField ιK).symm
  have _ : NumberField K_im := NumberField.of_intermediateField K_im
  have hdiscr_im : NumberField.discr K_im = -(3 : ℤ) :=
    (NumberField.discr_eq_discr_of_algEquiv K_im heq_alg).trans
      discr_quadNeg3_eq_neg_three
  let B : Type := K_im
  let _ : Field B := inferInstanceAs (Field K_im)
  let _ : NumberField B := inferInstanceAs (NumberField K_im)
  let _ : Algebra B E := RingHom.toAlgebra K_im.val.toRingHom
  have _ : IsScalarTower ℚ B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional B E := Module.Finite.of_restrictScalars_finite ℚ B E
  have htower :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow B (𝓞 B) E (𝓞 E)
  rw [show (NumberField.discr B).natAbs = 3 by
    change (NumberField.discr K_im).natAbs = 3
    rw [hdiscr_im]
    decide] at htower
  rw [htower]
  exact dvd_mul_of_dvd_right (dvd_pow_self 3 (Module.finrank_pos (R := B) (M := E)).ne') _

private theorem one_sub_pow_mem_ideal_cyc12 {R : Type*} [CommRing R] {I : Ideal R} {x : R}
    (hx : 1 - x ∈ I) : ∀ k : ℕ, 1 - x ^ k ∈ I
  | 0 => by rw [pow_zero, sub_self]; exact I.zero_mem
  | k + 1 => by
      rw [pow_succ, show 1 - x ^ k * x = (1 - x ^ k) + x ^ k * (1 - x) by ring]
      exact I.add_mem (one_sub_pow_mem_ideal_cyc12 hx k) (I.mul_mem_left (x ^ k) hx)

private theorem eq_of_cube_eq_one_of_sub_mem_cyc12 {E : Type*} [Field E]
    {P : HeightOneSpectrum (𝓞 E)} {p : ℕ} (hcop : Nat.Coprime p 3)
    (hpP : (p : 𝓞 E) ∈ P.asIdeal) {x y : 𝓞 E}
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hsub : x - y ∈ P.asIdeal) : x = y := by
  by_contra hne
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one (y ^ 2) (by linear_combination hy)
  let ξ : 𝓞 E := x * ↑(u⁻¹)
  have hξ_ne1 : (ξ : E) ≠ 1 := fun h1 ↦ hne <| Subtype.ext <| by
    have hmul : (x : E) * ((u⁻¹ : (𝓞 E)ˣ) : E) * (u : E) = 1 * (u : E) :=
      congrArg (· * (u : E)) h1
    have hu_inv : ((u⁻¹ : (𝓞 E)ˣ) : E) * (u : E) = 1 :=
      congrArg (algebraMap (𝓞 E) E) u.inv_mul
    rwa [mul_assoc, hu_inv, mul_one, one_mul, hu] at hmul
  have hξ3 : (ξ : E) ^ 3 = 1 := by
    change ((x : E) * ((u⁻¹ : (𝓞 E)ˣ) : E)) ^ 3 = 1
    rw [mul_pow, show (x : E) ^ 3 = 1 from congrArg Subtype.val hx, one_mul]
    have hu3 : ((u : E) * ((u⁻¹ : (𝓞 E)ˣ) : E)) ^ 3 = 1 := by
      rw [show (u : E) * ((u⁻¹ : (𝓞 E)ˣ) : E) = 1 from
        congrArg (algebraMap (𝓞 E) E) u.mul_inv, one_pow]
    rwa [mul_pow, hu, show (y : E) ^ 3 = 1 from congrArg Subtype.val hy, one_mul] at hu3
  have hprim3 : IsPrimitiveRoot (ξ : E) 3 :=
    { pow_eq_one := hξ3
      dvd_of_pow_eq_one := fun l hl ↦ by
        have hmod : (ξ : E) ^ (l % 3) = 1 := by
          rw [← Nat.div_add_mod l 3, pow_add, pow_mul, hξ3, one_pow, one_mul] at hl
          exact hl
        have _hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
        interval_cases hrem : l % 3
        · exact Nat.dvd_of_mod_eq_zero hrem
        · rw [pow_one] at hmod
          exact absurd hmod hξ_ne1
        · exact absurd (by calc (ξ : E) = (ξ : E) ^ 3 * (ξ : E) := by rw [hξ3, one_mul]
            _ = ((ξ : E) ^ 2) ^ 2 := by ring
            _ = 1 := by rw [hmod, one_pow]) hξ_ne1 }
  have hgeomO : 1 + ξ + ξ ^ 2 = 0 := Subtype.ext <| by
    have hg := hprim3.geom_sum_eq_zero (by decide)
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one] at hg
  have h1_sub : 1 - ξ ∈ P.asIdeal := by
    have hmul : (y - x) * ↑(u⁻¹) = 1 - ξ := by
      dsimp only [ξ]
      have hyu : y * ↑(u⁻¹) = 1 := hu ▸ u.mul_inv
      linear_combination hyu
    rw [← hmul]
    exact P.asIdeal.mul_mem_right _ (by simpa [neg_sub] using P.asIdeal.neg_mem hsub)
  have h3_mem : (3 : 𝓞 E) ∈ P.asIdeal := by
    rw [show (3 : 𝓞 E) = (1 - ξ ^ 0) + (1 - ξ ^ 1) + (1 - ξ ^ 2) by
      rw [pow_zero, pow_one]
      linear_combination hgeomO]
    exact P.asIdeal.add_mem
      (P.asIdeal.add_mem
        (one_sub_pow_mem_ideal_cyc12 h1_sub 0) (one_sub_pow_mem_ideal_cyc12 h1_sub 1))
      (one_sub_pow_mem_ideal_cyc12 h1_sub 2)
  have hbez := congrArg (Int.cast : ℤ → 𝓞 E) (Nat.gcd_eq_gcd_ab p 3)
  rw [hcop.gcd_eq_one] at hbez
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbez
  have hone : (1 : 𝓞 E) ∈ P.asIdeal := by
    rw [hbez]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ hpP) (P.asIdeal.mul_mem_right _ h3_mem)
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hone isUnit_one)

/-- Set-theoretic Artin reciprocity Frobenius lift at conductor `3` on
`QuadNeg3 ↪ CyclotomicField 12 ℚ`. -/
theorem isArtinFrobeniusLift_cyclotomicTwelve
    (ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ) :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
    IsArtinFrobeniusLift (cmInflatedSubgroup ιK) 3 := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [discr_quadNeg3_eq_neg_three]
    decide
  have hζ₁₂ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ E) 12 :=
    IsCyclotomicExtension.zeta_spec 12 ℚ E
  let ω₃ : E := (IsCyclotomicExtension.zeta 12 ℚ E) ^ 4
  have hω₃_prim : IsPrimitiveRoot ω₃ 3 := hζ₁₂.pow (by decide) (by norm_num : 12 = 3 * 4)
  have hω₃_cube : ω₃ ^ 3 = 1 := hω₃_prim.pow_eq_one
  have hc_ω₃ : cmConjAut E ω₃ = ω₃ ^ 2 := by
    let φ : E →+* ℂ := Classical.choice inferInstance
    have hn3 : ‖φ ω₃‖ ^ 3 = 1 := by rw [← norm_pow, ← map_pow, hω₃_cube, map_one, norm_one]
    have hn1 : ‖φ ω₃‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hn3
    have hmul1 : cmConjAut E ω₃ * ω₃ = 1 := φ.injective <| by
      rw [map_mul, map_one, cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj,
        mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hn1, one_pow]
    linear_combination ω₃ ^ 2 * hmul1 - cmConjAut E ω₃ * hω₃_cube
  let sK : E := ιK ⟨0, 1⟩
  have hsK_sq : sK ^ 2 = -3 := by
    have hj_sq : (⟨0, 1⟩ : _root_.UnitaryShimura.QuadNeg3) ^ 2 =
        (-3 : _root_.UnitaryShimura.QuadNeg3) := by
      rw [sq]
      ext <;> norm_num
    rw [show sK ^ 2 = ιK ((⟨0, 1⟩ : _root_.UnitaryShimura.QuadNeg3) ^ 2) from
        (map_pow ιK _ 2).symm, hj_sq, map_neg, map_ofNat]
  have hs_ω_sq : (2 * ω₃ + 1) ^ 2 = -3 := by
    have hg := hω₃_prim.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hg
    linear_combination 4 * hg
  have hsK_cases : sK = 2 * ω₃ + 1 ∨ sK = -(2 * ω₃ + 1) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsK_sq.trans hs_ω_sq.symm)
  have hmem_iff_ω₃ : ∀ τ : E ≃ₐ[ℚ] E, τ ∈ cmInflatedSubgroup ιK ↔ τ ω₃ = ω₃ := fun τ ↦ by
    rw [mem_cmInflatedSubgroup_iff]
    refine ⟨fun hτ ↦ ?_, fun hω z ↦ ?_⟩
    · have hs_fix : τ sK = sK := hτ ⟨0, 1⟩
      rcases hsK_cases with heq | heq
      · rw [heq, map_add, map_mul, map_ofNat, map_one] at hs_fix
        linear_combination (1 / 2 : E) * hs_fix
      · rw [heq, map_neg, map_add, map_mul, map_ofNat, map_one] at hs_fix
        linear_combination -(1 / 2 : E) * hs_fix
    · have hz_decomp : z = z.re • (1 : _root_.UnitaryShimura.QuadNeg3) + z.im • ⟨0, 1⟩ := by
        ext
        · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_smul,
            QuadraticAlgebra.re_one]
          simp
        · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_smul,
            QuadraticAlgebra.im_one]
          simp
      have hs_fix : τ sK = sK := by
        rcases hsK_cases with heq | heq
        · rw [heq, map_add, map_mul, map_ofNat, map_one, hω]
        · rw [heq, map_neg, map_add, map_mul, map_ofNat, map_one, hω]
      rw [hz_decomp, Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul,
        AlgHom.commutes, AlgHom.commutes, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
        hs_fix]
  let artinRep : (ZMod 3)ˣ → (E ≃ₐ[ℚ] E) := fun u ↦ if u = 1 then 1 else cmConjAut E
  have hm1_ne1 : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
  have hu_cases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  refine ⟨artinRep, ?_, ?_, ?_, ?_⟩
  · simp only [artinRep, hm1_ne1, ↓reduceIte]
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  · intro u v
    have hmul_rep : artinRep (u * v) = artinRep u * artinRep v := by
      rcases hu_cases u with rfl | rfl <;> rcases hu_cases v with rfl | rfl
      · simp [artinRep]
      · simp [artinRep, hm1_ne1]
      · simp [artinRep, hm1_ne1]
      · rw [show (-1 : (ZMod 3)ˣ) * (-1 : (ZMod 3)ˣ) = 1 by decide]
        simp only [artinRep, hm1_ne1, ↓reduceIte]
        exact (cmConjAut_mul_self_cyc12 E).symm
    rw [hmul_rep, mul_inv_cancel]
    exact Subgroup.one_mem _
  · intro σ
    by_cases hσ : σ ∈ cmInflatedSubgroup ιK
    · exact ⟨1, by simp only [artinRep, ↓reduceIte, one_mul]; exact Subgroup.inv_mem _ hσ⟩
    · refine ⟨-1, ?_⟩
      simp only [artinRep, hm1_ne1, ↓reduceIte]
      rw [show cmConjAut E * σ⁻¹ = cmReflexPartner ιK 1 σ by
        rw [cmReflexPartner_apply, one_mul]
        exact mul_comm' (cmConjAut E) σ⁻¹]
      exact (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (Subgroup.one_mem _) σ).mpr hσ
  · intro p hp hcop σ ⟨P, frob, u_in, hpP, hfrob, hu_in, hσ_eq⟩
    rw [pow_one] at hσ_eq
    let _ : Fact p.Prime := ⟨hp⟩
    have hover : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨(PrincipalIdealRing.isMaximal_of_irreducible
          (Nat.prime_iff_prime_int.mp hp).irreducible).eq_of_le
        (P.isPrime.comap _).ne_top (by rw [Ideal.span_singleton_le_iff_mem]; exact hpP)⟩
    let ωO : 𝓞 E := ⟨ω₃, hω₃_prim.isIntegral (by decide)⟩
    have hωO_cube : ωO ^ 3 = 1 := Subtype.ext (by exact_mod_cast hω₃_cube)
    have hfrob_sub : RingOfIntegers.mapAlgEquiv frob ωO - ωO ^ p ∈ P.asIdeal := by
      have h := hfrob ωO
      rwa [Ideal.natCard_quotient_under_of_liesOver (n := p) P.asIdeal] at h
    have hu_sub := Ideal.mem_inertia.mp hu_in (RingOfIntegers.mapAlgEquiv frob ωO)
    have hσ_sub : RingOfIntegers.mapAlgEquiv σ ωO - ωO ^ p ∈ P.asIdeal := by
      rw [show RingOfIntegers.mapAlgEquiv σ ωO = u_in (RingOfIntegers.mapAlgEquiv frob ωO) by
          rw [hσ_eq]; rfl,
        show u_in (RingOfIntegers.mapAlgEquiv frob ωO) - ωO ^ p =
          (u_in (RingOfIntegers.mapAlgEquiv frob ωO) - RingOfIntegers.mapAlgEquiv frob ωO) +
            (RingOfIntegers.mapAlgEquiv frob ωO - ωO ^ p) by ring]
      exact P.asIdeal.add_mem hu_sub hfrob_sub
    have hσ_ω₃ : σ ω₃ = ω₃ ^ p := congrArg Subtype.val <|
      eq_of_cube_eq_one_of_sub_mem_cyc12 hcop hpP (by rw [← map_pow, hωO_cube, map_one])
        (by rw [← pow_mul, mul_comm, pow_mul, hωO_cube, one_pow]) hσ_sub
    rw [show ω₃ ^ p = ω₃ ^ (p % 3) by
      conv_lhs => rw [← Nat.div_add_mod p 3]
      rw [pow_add, pow_mul, hω₃_cube, one_pow, one_mul]] at hσ_ω₃
    rcases hu_cases (ZMod.unitOfCoprime p hcop) with hu1 | hum1
    · rw [hu1]
      simp only [artinRep, ↓reduceIte, one_mul, hmem_iff_ω₃]
      have hval := congrArg (fun u : (ZMod 3)ˣ ↦ (u : ZMod 3).val) hu1
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at hval
      rw [show p % 3 = 1 from hval, pow_one] at hσ_ω₃
      exact σ.injective (by rw [show σ (σ⁻¹ ω₃) = ω₃ from σ.apply_symm_apply ω₃, hσ_ω₃])
    · rw [hum1]
      simp only [artinRep, hm1_ne1, ↓reduceIte, hmem_iff_ω₃]
      have hval := congrArg (fun u : (ZMod 3)ˣ ↦ (u : ZMod 3).val) hum1
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at hval
      rw [show p % 3 = 2 from hval, ← hc_ω₃] at hσ_ω₃
      change cmConjAut E (σ⁻¹ ω₃) = ω₃
      have hinv_eq : σ⁻¹ ω₃ = cmConjAut E ω₃ := σ.injective <| by
        conv_lhs => rw [show σ (σ⁻¹ ω₃) = ω₃ from σ.apply_symm_apply ω₃]
        rw [hc_ω₃, map_pow, hσ_ω₃, hc_ω₃, ← pow_mul, show 2 * 2 = 3 + 1 by decide,
          pow_add, pow_one, hω₃_cube, one_mul]
      rw [hinv_eq, ← AlgEquiv.mul_apply, cmConjAut_mul_self_cyc12, AlgEquiv.one_apply]

/-- Closed ground realization on `QuadNeg3 ↪ CyclotomicField 12 ℚ`: `(cmSet ιK).card = 2` and
`0 < jetAvg ιK (cmInflatedSubgroup ιK) 5 10 (fun _ ↦ 1)`. -/
theorem twelve_jet_pos :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
      (cmSet ιK).card = 2 ∧
        0 < jetAvg ιK (cmInflatedSubgroup ιK) 5 10 (fun _ ↦ 1) := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E := quadNeg3ToCyclotomicTwelve
  let s : E := ιK ⟨0, 1⟩
  have hs_sq_three : s ^ 2 = -3 := by
    have hj_sq : (⟨0, 1⟩ : _root_.UnitaryShimura.QuadNeg3) ^ 2 =
        (-3 : _root_.UnitaryShimura.QuadNeg3) := by
      rw [sq]
      ext <;> norm_num
    rw [show s ^ 2 = ιK ((⟨0, 1⟩ : _root_.UnitaryShimura.QuadNeg3) ^ 2) from
        (map_pow ιK _ 2).symm, hj_sq, map_neg, map_ofNat]
  obtain ⟨_, _, _, _, hdiscr3⟩ := quadNeg3_discr_props
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 := by
    rw [hdiscr3]
    norm_num
  have hfin4 : Module.finrank ℚ E = 4 :=
    (IsCyclotomicExtension.finrank (n := 12) E
      (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 12))).trans (by decide)
  have hcard2 : (cmSet ιK).card = 2 := by
    have := (two_card_cm hneg ιK).2
    omega
  refine ⟨ιK, hcard2, ?_⟩
  rw [jetAvg_const hneg ιK le_rfl 5 10 1 (fun _ _ ↦ rfl), frobeniusValuationSum_def]
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  have hp5 : (5 : ℕ).Prime := by norm_num
  let _instFact5 : Fact (5 : ℕ).Prime := ⟨hp5⟩
  have hp5_not_unit : ¬ IsUnit (5 : 𝓞 E) := by
    rintro ⟨v, hv⟩
    have hmul_inv : ((v⁻¹ : (𝓞 E)ˣ) : E) * (5 : E) = 1 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) v.inv_mul
      change ((v⁻¹ : (𝓞 E)ˣ) : E) * ((v : (𝓞 E)ˣ) : E) = 1 at h1
      rwa [hv] at h1
    have hinv_eq : algebraMap ℚ E (1 / 5) = (((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [show algebraMap ℚ E (1 / 5) = (1 : E) / (5 : E) by norm_num,
        div_eq_iff (by norm_num : (5 : E) ≠ 0)]
      exact hmul_inv.symm
    have hintE : IsIntegral ℤ (algebraMap ℚ E (1 / 5)) := hinv_eq ▸ ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hintE)
    have h5m : (5 : ℤ) * m = 1 := Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_one, ← eq_intCast (algebraMap ℤ ℚ) m, hm]
      norm_num
    omega
  obtain ⟨M, hM_max, hpM⟩ := Ideal.exists_le_maximal (Ideal.span {(5 : 𝓞 E)})
    (Ideal.span_singleton_ne_top hp5_not_unit)
  have hp_mem : (5 : 𝓞 E) ∈ M := hpM (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : M ≠ ⊥ := fun hbot ↦ (by norm_num : (5 : E) ≠ 0)
    (congrArg (algebraMap (𝓞 E) E) (show (5 : 𝓞 E) = 0 from Ideal.mem_bot.mp (hbot ▸ hp_mem)))
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM_max.isPrime, hne_bot⟩
  let p_int : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp5).irreducible
  have hp_le : p_int ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa only [eq_intCast, Int.cast_ofNat] using hp_mem
  have _instOver : P.asIdeal.LiesOver p_int := ⟨hp_max.eq_of_le ((P.isPrime.comap _).ne_top) hp_le⟩
  obtain ⟨frob, hfrob⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := 5) P.asIdeal
  have hs_sq_int : s ^ 2 = algebraMap ℤ E (-3 : ℤ) := by
    rw [hs_sq_three]
    norm_num
  have hfrob_ne : frob s ≠ s := by
    have hiff := NumberField.isArithFrobAt_apply_sqrt_eq_self_iff (by norm_num : 5 ≠ 2)
      (by omega : ¬ ((5 : ℤ) ∣ -3)) hs_sq_int P.asIdeal hfrob
    have hleg : @legendreSym 5 ⟨hp5⟩ (-3 : ℤ) ≠ 1 := by
      rw [Subsingleton.elim (⟨hp5⟩ : Fact (5 : ℕ).Prime) ⟨by decide⟩]
      decide
    exact mt hiff.mp hleg
  have hfrob_not_cm : frob ∉ cmInflatedSubgroup ιK := fun hmem ↦ hfrob_ne (hmem ⟨0, 1⟩)
  have hfrob_cos : isPrimePowFrobeniusCoset E 5 1 frob :=
    ⟨P, frob, 1, hp_mem, hfrob, (P.asIdeal.inertia _).one_mem, by simp⟩
  have hfrob_in : frob ∈ @Finset.filter (E ≃ₐ[ℚ] E)
      (fun σ ↦ isPrimePowFrobeniusCoset E 5 1 σ ∧ σ ∉ cmInflatedSubgroup ιK)
      (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ instFT frob, hfrob_cos, hfrob_not_cm⟩
  have h5_in : 5 ∈ (Finset.range 6).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), hp5⟩
  have h1_in : 1 ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
  refine Finset.sum_pos' (fun p hp ↦ mul_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr
      (Finset.mem_filter.mp hp).2.one_le)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) ⟨5, h5_in, ?_⟩
  have he_pos : (0 : ℝ) < (primeInertiaOrder E 5 : ℝ) :=
    Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp5)
  refine mul_pos (mul_pos (div_pos two_pos he_pos) (Real.log_pos (by norm_num))) ?_
  refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) ⟨1, h1_in, ?_⟩
  refine Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨frob, hfrob_in, ?_⟩
  norm_num

/-! ### 1. Off-CM Frobenius–Inertia Coset Weights and Kronecker Character Dichotomy -/

section UnfoldingAndQuadChar

/-- Definitional unfolding of `frobOffCmSet`. -/
theorem frobOffCmSet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobOffCmSet ιK p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  rfl

/-- Membership in `frobOffCmSet ιK p i` holds iff `σ` lies in the `p ^ i`-th Frobenius–inertia
coset and outside `cmInflatedSubgroup ιK`. -/
theorem mem_frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) (σ : E ≃ₐ[ℚ] E) :
    σ ∈ frobOffCmSet ιK p i ↔
      isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobOffCmSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobOffCmSet
/-- Definitional unfolding of `krLocalWhittakerWeight`. -/
theorem krLocalWhittakerWeight_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    krLocalWhittakerWeight ιK p i =
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ((frobOffCmSet ιK p i).card : ℝ) :=
  rfl

/-- Unconditional nonnegativity of `krLocalWhittakerWeight`. -/
theorem krLocalWhittakerWeight_nonneg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    0 ≤ krLocalWhittakerWeight ιK p i := by
  rw [krLocalWhittakerWeight_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
    exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hp1)) (Nat.cast_nonneg _)

/-- At any rational prime `p`, `krLocalWhittakerWeight ιK p i = 0` holds if and only if
`frobOffCmSet ιK p i` is empty. -/
theorem krLocalWhittakerWeight_eq_zero_iff_empty.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    krLocalWhittakerWeight ιK p i = 0 ↔ frobOffCmSet ιK p i = ∅ := by
  rw [krLocalWhittakerWeight_def]
  have he_pos : 0 < (primeInertiaOrder E p : ℝ) :=
    Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcoeff_pos : 0 < (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_pos (div_pos two_pos he_pos) (Real.log_pos hp_gt1)
  rw [mul_eq_zero, or_iff_right hcoeff_pos.ne', Nat.cast_eq_zero, Finset.card_eq_zero]

/-- At any rational prime `p`, `0 < krLocalWhittakerWeight ιK p i` holds if and only if
`frobOffCmSet ιK p i` is nonempty. -/
theorem krLocalWhittakerWeight_pos_iff_nonempty.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < krLocalWhittakerWeight ιK p i ↔ (frobOffCmSet ιK p i).Nonempty := by
  have hnn : 0 ≤ krLocalWhittakerWeight ιK p i := krLocalWhittakerWeight_nonneg ιK p i
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne,
    krLocalWhittakerWeight_eq_zero_iff_empty ιK hp i, Finset.nonempty_iff_ne_empty]

/-- Definitional unfolding of `krQuadDensity`. -/
theorem krQuadDensity_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (p i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i =
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  rfl

/-- At ramified places `p ∣ D`, `krQuadDensity D hD p i = log p`. -/
@[scoped simp]
theorem krQuadDensity_of_dvd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hdvd : p ∣ D) (i : ℕ) :
    krQuadDensity D hD p i = Real.log (p : ℝ) := by
  rw [krQuadDensity_def, ite_eq_left hdvd]

/-- At unramified places `p ∤ D`, `krQuadDensity D hD p i` equals
`(1 - (quadChar D hD p).re ^ i) * log p`. -/
theorem krQuadDensity_of_not_dvd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hndvd : ¬ (p ∣ D)) (i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i =
      (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) := by
  rw [krQuadDensity_def, ite_eq_right hndvd]

/-- **Unramified Quadratic Character Dichotomy**: for any prime `p ∤ D`,
`quadChar D hD (p : ZMod D)` takes values in `{1, -1}`. -/
theorem quadChar_prime_eq_one_or_neg_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hcop : Nat.Coprime p D := hp.coprime_iff_not_dvd.mpr hndvd
  let u : (ZMod D)ˣ := ZMod.unitOfCoprime p hcop
  have hu : (u : ZMod D) = (p : ZMod D) := ZMod.coe_unitOfCoprime p hcop
  have hmul1 : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) *
      _root_.UnitaryShimura.quadChar D hD ((u⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  have hne0 : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hmul1
  exact ((_root_.UnitaryShimura.quadChar_isQuadratic D hD) (p : ZMod D)).resolve_left hne0

/-- At any split prime `p ∤ D` (`quadChar D hD (p : ZMod D) = 1`), `krQuadDensity D hD p i = 0`. -/
theorem krQuadDensity_eq_zero_of_split (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    (i : ℕ) :
    krQuadDensity D hD p i = 0 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [krQuadDensity_of_not_dvd D hD hndvd i, hsplit, Complex.one_re, one_pow, sub_self, zero_mul]

/-- **Exact Unramified Vanishing Criterion for `krQuadDensity`**: at any prime `p ∤ D`,
`krQuadDensity D hD p i = 0` holds if and only if `quadChar D hD (p : ZMod D) = 1` or `Even i`. -/
theorem krQuadDensity_eq_zero_iff (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) (i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i = 0 ↔
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨ Even i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [krQuadDensity_of_not_dvd D hD hndvd i]
  have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [mul_eq_zero, or_iff_left hlog_ne, sub_eq_zero, eq_comm]
  rcases quadChar_prime_eq_one_or_neg_one D hD hp hndvd with h1 | hm1
  · rw [h1, Complex.one_re, one_pow]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · rw [hm1, Complex.neg_re, Complex.one_re]
    rcases Nat.even_or_odd i with he | ho
    · rw [Even.neg_one_pow he]
      exact ⟨fun _ ↦ Or.inr he, fun _ ↦ rfl⟩
    · rw [Odd.neg_one_pow ho]
      exact ⟨fun hbad ↦ False.elim (by norm_num at hbad),
        fun h ↦ False.elim ((Nat.not_even_iff_odd.mpr ho) (h.resolve_left (by norm_num)))⟩

end UnfoldingAndQuadChar

/-! ### 2. Unramified Inertia Invariance and Unified Frobenius Splitting Law -/

section FrobeniusSplitting

private theorem quadChar_intCast_eq_fundamentalDiscriminantChar
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℤ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    _root_.UnitaryShimura.quadChar D hD (n : ZMod D) =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD n : ℂ) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have htr : ∀ (m : ℕ) (hm : (-(D : ℤ)).natAbs = m),
      DirichletCharacter.changeLevel (dvd_of_eq hm)
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD) (n : ZMod m) =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD n : ℂ) := by
    intro m hm
    subst hm
    rw [DirichletCharacter.changeLevel_self,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [_root_.UnitaryShimura.quadChar_def]
  exact htr D (by simp)

private theorem exists_odd_neg_quadratic_gen.{u}
    {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {D : ℕ} (hodd : Odd D) (hdiscr : NumberField.discr K = -(D : ℤ)) :
    (-(D : ℤ)) % 4 = 1 ∧
      ∃ θ : 𝓞 K,
        minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-(D : ℤ)) ∧
        Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hK : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hd4 : d % 4 = 1 := by
    by_contra hne4
    have hd_eq : NumberField.discr K = 4 * d :=
      NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hne4
    have hodd_nat : D % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hdiscr] at hd_eq
    omega
  have hd_discr : NumberField.discr K = d :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
  have hd_val : d = -(D : ℤ) := hd_discr.symm.trans hdiscr
  subst hd_val
  exact ⟨hd4, θ, hmin, hgen⟩

private theorem inertia_fixes_sqrt_of_not_dvd.{u}
    {E : Type u} [Field E] [NumberField E]
    {D p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) (hd4 : (-(D : ℤ)) % 4 = 1)
    {sE : E} (hs_sq : sE ^ 2 = algebraMap ℤ E (-(D : ℤ)))
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal)
    {u : (𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)} (hu : u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))) :
    let wE : 𝓞 E := ⟨(1 + sE) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq hs_sq hd4⟩
    u (2 * wE - 1) = 2 * wE - 1 := by
  let wE : 𝓞 E := ⟨(1 + sE) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq hs_sq hd4⟩
  change u (2 * wE - 1) = 2 * wE - 1
  have hwE_coe : algebraMap (𝓞 E) E wE = (1 + sE) / 2 := RingOfIntegers.map_mk _ _
  have hwE_sq : wE ^ 2 - wE = algebraMap ℤ (𝓞 E) ((-(D : ℤ)) / 4) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    simpa only [map_sub, map_pow, hwE_coe, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E] using
      TauCeti.sq_one_add_div_two_sub_self hs_sq hd4
  have h2w_sq : (2 * wE - 1) ^ 2 = -(D : 𝓞 E) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    have h2w : algebraMap (𝓞 E) E (2 * wE - 1) = sE := by
      rw [map_sub, map_mul, map_ofNat, map_one, hwE_coe]
      ring
    rw [map_pow, h2w, hs_sq, map_neg, map_natCast, map_neg, map_natCast]
  have hu_quad : (u wE) ^ 2 - u wE = wE ^ 2 - wE := by
    have h := congrArg u hwE_sq
    simp only [map_sub, map_pow, eq_intCast, map_intCast] at h
    have hwE_sq' : wE ^ 2 - wE = (((-(D : ℤ)) / 4 : ℤ) : 𝓞 E) := by
      simpa only [eq_intCast] using hwE_sq
    exact h.trans hwE_sq'.symm
  have hfac : (u wE - wE) * (u wE + wE - 1) = 0 := by
    linear_combination hu_quad
  have hu_wE : u wE = wE := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hdiff_mem : u wE - wE ∈ P.asIdeal := Ideal.mem_inertia.mp hu wE
      have hdiff_eq : u wE - wE = -(2 * wE - 1) := by
        linear_combination h2
      have hsq_mem : (u wE - wE) ^ 2 ∈ P.asIdeal := by
        rw [sq]
        exact P.asIdeal.mul_mem_left _ hdiff_mem
      have hsq_eq : (u wE - wE) ^ 2 = -(D : 𝓞 E) := by
        rw [hdiff_eq, neg_sq]
        exact h2w_sq
      rw [hsq_eq] at hsq_mem
      have hD_mem : (D : 𝓞 E) ∈ P.asIdeal := by
        simpa only [neg_neg] using P.asIdeal.neg_mem hsq_mem
      have hcop : Nat.Coprime p D := hp.coprime_iff_not_dvd.mpr hndvd
      have hbez := congrArg (Int.cast : ℤ → 𝓞 E) (Nat.gcd_eq_gcd_ab p D)
      rw [hcop.gcd_eq_one] at hbez
      simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbez
      have hone : (1 : 𝓞 E) ∈ P.asIdeal := by
        rw [hbez]
        exact P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ hpP) (P.asIdeal.mul_mem_right _ hD_mem)
      exact False.elim (P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hone isUnit_one))
  rw [map_sub, map_mul, map_ofNat, map_one, hu_wE]

/-- **Arithmetic Frobenius Quadratic Splitting Criterion**: at any rational prime `p ∤ D`
(including `p = 2`) and any prime ideal `P` of `𝓞 E` above `p`, an arithmetic Frobenius
`frob : E ≃ₐ[ℚ] E` at `P` belongs to `cmInflatedSubgroup ιK` if and only if
`quadChar D hD (p : ZMod D) = 1`. -/
theorem arithFrob_mem_cmInflatedSubgroup_iff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal)
    {frob : E ≃ₐ[ℚ] E} (hfrob : IsArithFrobAt ℤ frob P.asIdeal) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    frob ∈ cmInflatedSubgroup ιK ↔ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  let _instFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd4, θ, hmin, hgen⟩ := exists_odd_neg_quadratic_gen hodd hdiscr
  set sE : E := ιK (θ : K)
  have hθ_sq : (θ : K) ^ 2 = algebraMap ℤ K (-(D : ℤ)) := NumberField.coe_gen_sq hmin
  have hs_sq : sE ^ 2 = algebraMap ℤ E (-(D : ℤ)) := by
    dsimp only [sE]
    rw [← map_pow, hθ_sq]
    simp only [eq_intCast, map_intCast]
  have hmem_iff : frob ∈ cmInflatedSubgroup ιK ↔ frob sE = sE :=
    ⟨fun hg ↦ hg (θ : K), fun hg y ↦ by
      obtain ⟨a, b, rfl⟩ := NumberField.exists_eq_add_mul_gen hmin hgen y
      simp only [map_add, map_mul, AlgHom.commutes, AlgEquiv.commutes]
      rw [hg]⟩
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hp_le : p_int ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa only [eq_intCast, Int.cast_natCast] using hpP
  have _instOver : P.asIdeal.LiesOver p_int :=
    ⟨hp_max.eq_of_le ((P.isPrime.comap _).ne_top) hp_le⟩
  have hchar_eq : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD (p : ℤ) : ℂ) := by
    simpa only [Int.cast_natCast] using quadChar_intCast_eq_fundamentalDiscriminantChar D hD (p : ℤ)
  have hcast_one :
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD (p : ℤ) : ℂ) = 1 ↔
        TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD (p : ℤ) = 1 :=
    ⟨fun h ↦ Int.cast_injective (α := ℂ) (h.trans Int.cast_one.symm),
      fun h ↦ (congrArg (Int.cast : ℤ → ℂ) h).trans Int.cast_one⟩
  rw [hmem_iff, hchar_eq, hcast_one]
  by_cases hp2 : p = 2
  · subst hp2
    have hfrob2 : frob sE = sE ↔ (-(D : ℤ)) % 8 = 1 :=
      TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hs_sq hd4 P.asIdeal hfrob
    have hchar2 : TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(D : ℤ)) hD 2 = 1 ↔
        (-(D : ℤ)) % 8 = 1 :=
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_two_eq_one_iff hD
    simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hfrob2.trans hchar2.symm
  · have hd_ndvd : ¬ (p : ℤ) ∣ -(D : ℤ) := by
      rw [Int.dvd_neg, Int.natCast_dvd_natCast]
      exact hndvd
    have hfrob_odd : frob sE = sE ↔ legendreSym p (-(D : ℤ)) = 1 :=
      NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hd_ndvd hs_sq P.asIdeal hfrob
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2]
    exact hfrob_odd

/-- **Prime-Power Frobenius–Inertia Coset Criterion**: for every rational prime `p ∤ D`, exponent
`i : ℕ`, and `σ : E ≃ₐ[ℚ] E` satisfying `isPrimePowFrobeniusCoset E p i σ`, `σ` belongs to
`cmInflatedSubgroup ιK` if and only if `quadChar D hD (p : ZMod D) = 1` or `Even i`. -/
theorem coset_mem_cmInflatedSubgroup_iff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    {σ : E ≃ₐ[ℚ] E} (hcos : isPrimePowFrobeniusCoset E p i σ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    σ ∈ cmInflatedSubgroup ιK ↔ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨ Even i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  obtain ⟨P, frob, u, hpP, hfrob, hu, hσ_eq⟩ := hcos
  obtain ⟨hd4, θ, hmin, hgen⟩ := exists_odd_neg_quadratic_gen hodd hdiscr
  set sE : E := ιK (θ : K)
  have hθ_sq : (θ : K) ^ 2 = algebraMap ℤ K (-(D : ℤ)) := NumberField.coe_gen_sq hmin
  have hs_sq : sE ^ 2 = algebraMap ℤ E (-(D : ℤ)) := by
    dsimp only [sE]
    rw [← map_pow, hθ_sq]
    simp only [eq_intCast, map_intCast]
  have hs_ne : sE ≠ 0 := (map_ne_zero ιK).mpr (NumberField.coe_gen_ne_zero hmin)
  have hs_neg_ne : -sE ≠ sE := fun hneg ↦
    mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hs_ne (by linear_combination -hneg)
  have hmem_iff : ∀ g : E ≃ₐ[ℚ] E, g ∈ cmInflatedSubgroup ιK ↔ g sE = sE :=
    fun g ↦ ⟨fun hg ↦ hg (θ : K), fun hg y ↦ by
      obtain ⟨a, b, rfl⟩ := NumberField.exists_eq_add_mul_gen hmin hgen y
      simp only [map_add, map_mul, AlgHom.commutes, AlgEquiv.commutes]
      rw [hg]⟩
  let wE : 𝓞 E := ⟨(1 + sE) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq hs_sq hd4⟩
  let sO : 𝓞 E := 2 * wE - 1
  have hsO_coe : (sO : E) = sE := by
    change (2 : E) * ((1 + sE) / 2) - 1 = sE
    ring
  have hu_fix : u sO = sO := inertia_fixes_sqrt_of_not_dvd hp hndvd hd4 hs_sq P hpP hu
  have hσ_eq_frob_pow : σ sE = (frob ^ i) sE := by
    have hmap_σ : (RingOfIntegers.mapAlgEquiv σ sO : E) = σ sE := by
      rw [← hsO_coe]
      rfl
    have hmap_fi : (RingOfIntegers.mapAlgEquiv (frob ^ i) sO : E) = (frob ^ i) sE := by
      rw [← hsO_coe]
      rfl
    have hfi_sq : ((frob ^ i) sE) ^ 2 = sE ^ 2 := by
      rw [← map_pow, hs_sq]
      simp only [eq_intCast, map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfi_sq with hpos | hneg
    · have hfi_O : RingOfIntegers.mapAlgEquiv (frob ^ i) sO = sO :=
        Subtype.ext (hmap_fi.trans (hpos.trans hsO_coe.symm))
      have hσ_O : RingOfIntegers.mapAlgEquiv σ sO = sO := by
        rw [hσ_eq, AlgEquiv.mul_apply, hfi_O, hu_fix]
      exact (hmap_σ.symm.trans (congrArg Subtype.val hσ_O)).trans (hsO_coe.trans hpos.symm)
    · have hfi_O : RingOfIntegers.mapAlgEquiv (frob ^ i) sO = -sO :=
        Subtype.ext (hmap_fi.trans (hneg.trans (congrArg Neg.neg hsO_coe.symm)))
      have hσ_O : RingOfIntegers.mapAlgEquiv σ sO = -sO := by
        rw [hσ_eq, AlgEquiv.mul_apply, hfi_O, map_neg, hu_fix]
      exact (hmap_σ.symm.trans (congrArg Subtype.val hσ_O)).trans
        ((congrArg Neg.neg hsO_coe).trans hneg.symm)
  have hfrob_split : frob ∈ cmInflatedSubgroup ιK ↔
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 :=
    arithFrob_mem_cmInflatedSubgroup_iff hD hodd hdiscr ιK hp hndvd P hpP hfrob
  rw [hmem_iff σ, hσ_eq_frob_pow, ← hmem_iff (frob ^ i)]
  by_cases hf_mem : frob ∈ cmInflatedSubgroup ιK
  · have hq1 : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 := hfrob_split.mp hf_mem
    exact ⟨fun _ ↦ Or.inl hq1, fun _ ↦ (cmInflatedSubgroup ιK).pow_mem hf_mem i⟩
  · have hq_ne1 : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ 1 := mt hfrob_split.mpr hf_mem
    have hf_sq : (frob sE) ^ 2 = sE ^ 2 := by
      rw [← map_pow, hs_sq]
      simp only [eq_intCast, map_intCast]
    have hf_neg : frob sE = -sE :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp hf_sq).resolve_left (mt (hmem_iff frob).mpr hf_mem)
    have hpow_act : ∀ k : ℕ, (frob ^ k) sE = (-1 : E) ^ k * sE := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hf_neg, map_neg, ih, pow_succ]
        ring
    rw [hmem_iff (frob ^ i), hpow_act i]
    rcases Nat.even_or_odd i with he | ho
    · rw [Even.neg_one_pow he, one_mul]
      exact ⟨fun _ ↦ Or.inr he, fun _ ↦ rfl⟩
    · rw [Odd.neg_one_pow ho, neg_one_mul]
      exact ⟨fun hbad ↦ False.elim (hs_neg_ne hbad),
        fun h ↦ False.elim ((Nat.not_even_iff_odd.mpr ho) (h.resolve_left hq_ne1))⟩

/-- At any rational prime `p ∤ D` split in `K / ℚ` (`quadChar D hD (p : ZMod D) = 1`), the off-CM
Frobenius–inertia coset `frobOffCmSet ιK p i` is empty for every `i : ℕ`. -/
theorem frobOffCmSet_eq_empty_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    (i : ℕ) :
    frobOffCmSet ιK p i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hcos, hnot⟩ := (mem_frobOffCmSet ιK p i σ).mp hσ
  exact hnot
    ((coset_mem_cmInflatedSubgroup_iff hD hodd hdiscr ιK hp hndvd hcos).mpr (Or.inl hsplit))

/-- At any unramified prime `p ∤ D` and even exponent `Even i`, `frobOffCmSet ιK p i` is empty. -/
theorem frobOffCmSet_eq_empty_of_even.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) (heven : Even i) :
    frobOffCmSet ιK p i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hcos, hnot⟩ := (mem_frobOffCmSet ιK p i σ).mp hσ
  exact hnot
    ((coset_mem_cmInflatedSubgroup_iff hD hodd hdiscr ιK hp hndvd hcos).mpr (Or.inr heven))

private theorem exists_primePowFrobeniusCoset.{u}
    (E : Type u) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∃ σ : E ≃ₐ[ℚ] E, isPrimePowFrobeniusCoset E p i σ := by
  let _instFact : Fact p.Prime := ⟨hp⟩
  have hp_not_unit : ¬ IsUnit (p : 𝓞 E) := by
    rintro ⟨v, hv⟩
    have hmul_inv : ((v⁻¹ : (𝓞 E)ˣ) : E) * (p : E) = 1 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) v.inv_mul
      change ((v⁻¹ : (𝓞 E)ˣ) : E) * ((v : (𝓞 E)ˣ) : E) = 1 at h1
      rwa [hv] at h1
    have hpE_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hinv_eq : algebraMap ℚ E (1 / (p : ℚ)) = (((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [map_div₀, map_one, map_natCast, div_eq_iff hpE_ne]
      exact hmul_inv.symm
    have hintE : IsIntegral ℤ (algebraMap ℚ E (1 / (p : ℚ))) := by
      rw [hinv_eq]
      exact ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
    have hintQ : IsIntegral ℤ (1 / (p : ℚ)) := isIntegral_algebraMap_iff.mp hintE
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hpm : (p : ℤ) * m = 1 := Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_one, ← eq_intCast (algebraMap ℤ ℚ) m, hm]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨m, hpm.symm⟩)
  obtain ⟨M, hM_max, hpM⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 E)})
    (Ideal.span_singleton_ne_top hp_not_unit)
  have hp_mem : (p : 𝓞 E) ∈ M := hpM (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : M ≠ ⊥ := fun hbot ↦
    Nat.cast_ne_zero.mpr hp.ne_zero
      (congrArg (algebraMap (𝓞 E) E) (show (p : 𝓞 E) = 0 from Ideal.mem_bot.mp (hbot ▸ hp_mem)))
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM_max.isPrime, hne_bot⟩
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_max : p_int.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hp_le : p_int ≤ P.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa only [eq_intCast, Int.cast_natCast] using hp_mem
  have _instOver : P.asIdeal.LiesOver p_int :=
    ⟨hp_max.eq_of_le ((P.isPrime.comap _).ne_top) hp_le⟩
  obtain ⟨frob, hfrob⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P.asIdeal
  exact ⟨frob ^ i, P, frob, 1, hp_mem, hfrob, (P.asIdeal.inertia _).one_mem, (one_mul _).symm⟩

/-- **Exact Unramified Emptiness Criterion for `frobOffCmSet`**: in an abelian Galois extension
`E / ℚ` containing `K`, for any prime `p ∤ D` and `i : ℕ`, `frobOffCmSet ιK p i = ∅` if and only if
`quadChar D hD (p : ZMod D) = 1` or `Even i`. -/
theorem frobOffCmSet_eq_empty_iff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) (i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    frobOffCmSet ιK p i = ∅ ↔
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨ Even i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  refine ⟨fun hemp ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    obtain ⟨σ, hcos⟩ := exists_primePowFrobeniusCoset E hp i
    have hnot_cm : σ ∉ cmInflatedSubgroup ιK :=
      mt (coset_mem_cmInflatedSubgroup_iff hD hodd hdiscr ιK hp hndvd hcos).mp hnot
    have hmem : σ ∈ frobOffCmSet ιK p i := (mem_frobOffCmSet ιK p i σ).mpr ⟨hcos, hnot_cm⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty σ hmem
  · rcases h with hsplit | heven
    · exact frobOffCmSet_eq_empty_of_split hD hodd hdiscr ιK hp hndvd hsplit i
    · exact frobOffCmSet_eq_empty_of_even hD hodd hdiscr ιK hp hndvd heven

/-- **Inert Odd-Exponent Nonemptiness and Strict Positivity**: at every unramified inert prime
`p ∤ D` (`quadChar D hD (p : ZMod D) = -1`) and odd exponent `Odd i`, `frobOffCmSet ιK p i` is
nonempty and `0 < krLocalWhittakerWeight ιK p i`. -/
theorem frobOffCmSet_nonempty_of_inert_odd.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (hodd_i : Odd i) :
    (frobOffCmSet ιK p i).Nonempty ∧ 0 < krLocalWhittakerWeight ιK p i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hne_empty : frobOffCmSet ιK p i ≠ ∅ := fun hemp ↦ by
    rcases (frobOffCmSet_eq_empty_iff hD hodd hdiscr ιK hp hndvd i).mp hemp with hq1 | heven
    · rw [hinert] at hq1
      norm_num at hq1
    · exact (Nat.not_even_iff_odd.mpr hodd_i) heven
  have hne : (frobOffCmSet ιK p i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
  exact ⟨hne, (krLocalWhittakerWeight_pos_iff_nonempty ιK hp i).mpr hne⟩

end FrobeniusSplitting

/-! ### 3. Main Theorem Synthesis and Split-Prime Filtering of Serre–Tate Sums -/

section SplitWhittakerMain

/-- **Unramified Vanishing Equivalence**: at every prime `p ∤ D` and `i : ℕ`,
`krLocalWhittakerWeight ιK p i = 0` holds iff `quadChar D hD (p : ZMod D) = 1 ∨ Even i`, and
consequently iff `krQuadDensity D hD p i = 0`. -/
theorem krLocalWhittakerWeight_eq_zero_iff.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) (i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (krLocalWhittakerWeight ιK p i = 0 ↔
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨ Even i) ∧
    (krLocalWhittakerWeight ιK p i = 0 ↔ krQuadDensity D hD p i = 0) := by
  have h1 := (krLocalWhittakerWeight_eq_zero_iff_empty ιK hp i).trans
    (frobOffCmSet_eq_empty_iff hD hodd hdiscr ιK hp hndvd i)
  exact ⟨h1, h1.trans (krQuadDensity_eq_zero_iff D hD hp hndvd i).symm⟩

/-- **Main Theorem (`LocalSplitWhittaker`)**: at every rational prime `p ∤ D` split in `K / ℚ`
(`quadChar D hD (p : ZMod D) = 1`), the local Kudla–Rapoport Whittaker central-derivative weight
vanishes and agrees with `krQuadDensity D hD p i`. -/
theorem krLocalWhittakerWeight_eq_zero_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) :
    krLocalWhittakerWeight ιK p i = 0 ∧
      krLocalWhittakerWeight ιK p i =
        krQuadDensity D hD p i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hneg : NumberField.discr K < 0 := by
    rw [hdiscr]
    exact neg_lt_zero.mpr (Int.natCast_pos.mpr (NeZero.pos D))
  have hemp : frobOffCmSet ιK p i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨hcos, hnot⟩ := (mem_frobOffCmSet ιK p i σ).mp hσ
    have hτ_in : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
      (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK
        (cmInflatedSubgroup ιK).one_mem σ).mpr hnot
    have hinv : cmReflexPartner ιK 1 (cmReflexPartner ιK 1 σ) = σ := by
      rw [cmReflexPartner_apply, cmReflexPartner_apply, one_mul, one_mul, mul_inv_rev, inv_inv,
        mul_assoc, mul_comm' σ (cmConjAut E), ← mul_assoc, inv_mul_cancel, one_mul]
    have hσ_in : σ ∈ cmInflatedSubgroup ιK :=
      (coset_mem_cmInflatedSubgroup_iff hD hodd hdiscr ιK hp hndvd hcos).mpr (Or.inl hsplit)
    have hτ_out : cmReflexPartner ιK 1 σ ∉ cmInflatedSubgroup ιK :=
      (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK
        (cmInflatedSubgroup ιK).one_mem (cmReflexPartner ιK 1 σ)).mp (hinv.symm ▸ hσ_in)
    exact hτ_out hτ_in
  have hw0 : krLocalWhittakerWeight ιK p i = 0 :=
    (krLocalWhittakerWeight_eq_zero_iff_empty ιK hp i).mpr hemp
  have hd0 : krQuadDensity D hD p i = 0 := by
    rw [krQuadDensity_of_not_dvd D hD hndvd i, ← Nat.sub_add_cancel hi, pow_succ, hsplit,
      Complex.one_re, mul_one, one_pow, sub_self, zero_mul]
  exact ⟨hw0, hw0.trans hd0.symm⟩

/-- **Split-Prime Filtering of `frobeniusValuationSum`**: every rational prime `p ≤ N_cut`
unramified and split in `K / ℚ` contributes zero to `frobeniusValuationSum ιK N_cut K_ord ν`,
reducing the outer prime sum to ramified and inert places. -/
theorem frobeniusValuationSum_eq_sum_not_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    frobeniusValuationSum ιK N_cut K_ord ν =
      ∑ p ∈ ((Finset.range (N_cut + 1)).filter Nat.Prime).filter
        (fun p ↦ p ∣ D ∨ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ 1),
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Finset.Icc 1 N_cut,
            ∑ σ ∈ frobOffCmSet ιK p i,
              (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [frobeniusValuationSum_def]
  have hfrob_eq : ∀ (p i : ℕ),
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) (Fintype.ofFinite _)) =
      frobOffCmSet ιK p i := fun p i ↦ by
    ext σ
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_frobOffCmSet]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ (Fintype.ofFinite _) σ, h⟩⟩
  simp_rw [hfrob_eq]
  classical
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  by_cases hkeep : p ∣ D ∨ _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ 1
  · rw [ite_eq_left hkeep]
  · rw [ite_eq_right hkeep]
    have hndvd : ¬ (p ∣ D) := fun hd ↦ hkeep (Or.inl hd)
    have hsplit : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 :=
      Classical.not_not.mp fun hne ↦ hkeep (Or.inr hne)
    have hisum : ∑ i ∈ Finset.Icc 1 N_cut,
        ∑ σ ∈ frobOffCmSet ιK p i,
          (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [frobOffCmSet_eq_empty_of_split hD hodd hdiscr ιK hp_prime hndvd hsplit i,
        Finset.sum_empty]
    rw [hisum, mul_zero]

/-- **Pure-Split Cutoff Vanishing of `jetAvg`**: whenever every rational prime `p ≤ N_cut` is
unramified and split in `K / ℚ`, both `frobeniusValuationSum ιK N_cut K_ord ν` and
`jetAvg ιK H_sub N_cut K_ord ν` vanish identically for all `H_sub`, `K_ord`, and `ν`. -/
theorem jetAvg_eq_zero_of_forall_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (hall : ∀ p : ℕ, p.Prime → p ≤ N_cut →
      ¬ (p ∣ D) ∧
        let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) :
    frobeniusValuationSum ιK N_cut K_ord ν = 0 ∧
      jetAvg ιK H_sub N_cut K_ord ν = 0 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hst_zero : ∀ ν' : (E ≃ₐ[ℚ] E) → ℕ, frobeniusValuationSum ιK N_cut K_ord ν' = 0 :=
    fun ν' ↦ by
      rw [frobeniusValuationSum_eq_sum_not_split hD hodd hdiscr ιK N_cut K_ord ν']
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hp_base, hbad⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_lt, hp_prime⟩ := Finset.mem_filter.mp hp_base
      have hp_le : p ≤ N_cut := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_lt)
      obtain ⟨hndvd, hsplit⟩ := hall p hp_prime hp_le
      rcases hbad with hdvd | hne1
      · exact False.elim (hndvd hdvd)
      · exact False.elim (hne1 hsplit)
  refine ⟨hst_zero ν, ?_⟩
  rw [jetAvg_def, Finset.sum_eq_zero fun u _ ↦ hst_zero _, mul_zero]

end SplitWhittakerMain

/-! ### 4. Closed Cyclotomic Ground Witnesses and Inert-Prime Sharpness -/

section GroundWitnesses

/-- Canonical `ℚ`-algebra embedding `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ` sending `⟨0, 1⟩` (`√-3`)
to `2 * ζ₁₂ ^ 4 + 1`. -/
@[expose] noncomputable def quadNeg3ToCyc12 : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField
    12 ℚ := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  have hζ₁₂ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ E) 12 :=
    IsCyclotomicExtension.zeta_spec 12 ℚ E
  let ω₃ : E := (IsCyclotomicExtension.zeta 12 ℚ E) ^ 4
  have hω₃_prim : IsPrimitiveRoot ω₃ 3 := hζ₁₂.pow (by norm_num) (by norm_num : 12 = 3 * 4)
  let s : E := 2 * ω₃ + 1
  have hs_sq : s ^ 2 = -3 := by
    have hg := hω₃_prim.geom_sum_eq_zero (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hg
    dsimp only [s]
    linear_combination 4 * hg
  exact
    { toFun := fun z ↦ algebraMap ℚ E z.re + algebraMap ℚ E z.im * s
      map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y ↦ by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
          map_add, map_mul]
        have hmap_neg3 : algebraMap ℚ E ((-3 : ℤ) : ℚ) = -3 := by norm_num
        rw [hmap_neg3]
        linear_combination -(algebraMap ℚ E x.im * algebraMap ℚ E y.im) * hs_sq
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
        ring
      commutes' := fun q ↦ by simp }

/-- **Closed Split-Prime Ground Witness (`D = 3`, `p = 7`)**: instantiates
`krLocalWhittakerWeight_eq_zero_of_split`
unconditionally on `quadNeg3ToCyc12 : QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ` at the split prime
`p = 7` across all exponents `1 ≤ i`. -/
private theorem cyclotomicTwelve_split_seven_witness :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    _root_.UnitaryShimura.quadChar 3 hD3 (7 : ZMod 3) = 1 ∧
      ∀ {i : ℕ}, 1 ≤ i →
        frobOffCmSet quadNeg3ToCyc12 7 i = ∅ ∧
        krLocalWhittakerWeight quadNeg3ToCyc12 7 i = 0 ∧
        krLocalWhittakerWeight quadNeg3ToCyc12 7 i = krQuadDensity 3 hD3 7 i := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have h3_zero : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have h7_eq1 : (7 : ZMod 3) = 1 := by
    calc (7 : ZMod 3) = 2 * (3 : ZMod 3) + 1 := by norm_num
      _ = 1 := by rw [h3_zero, mul_zero, zero_add]
  have hsplit7 : _root_.UnitaryShimura.quadChar 3 hD3 (7 : ZMod 3) = 1 := by
    rw [h7_eq1, map_one]
  have hp7 : Nat.Prime 7 := by norm_num
  have hndvd7 : ¬ (7 ∣ 3) := by omega
  refine ⟨hsplit7, fun {i} hi ↦ ?_⟩
  have hmain := krLocalWhittakerWeight_eq_zero_of_split hD3 hodd3 hdiscr3 quadNeg3ToCyc12 hp7 hi
      hndvd7 hsplit7
  exact ⟨frobOffCmSet_eq_empty_of_split hD3 hodd3 hdiscr3 quadNeg3ToCyc12 hp7 hndvd7 hsplit7 i,
    hmain.1, hmain.2⟩

/-- **Inert-Prime Hypothesis-Sharpness Witness (`D = 3`, `p ∈ {2, 5}`)**: at both the dyadic inert
prime `p = 2` and the odd inert prime `p = 5` (satisfying all hypotheses of
  `krLocalWhittakerWeight_eq_zero_of_split`
except `hsplit`), `frobOffCmSet quadNeg3ToCyc12 p 1` is nonempty and
`0 < krLocalWhittakerWeight quadNeg3ToCyc12 p 1`, whereas at even exponent `i = 2`,
`krLocalWhittakerWeight quadNeg3ToCyc12 5 2 = 0 = krQuadDensity 3 hD3 5 2`. -/
theorem cyclotomicTwelve_inert_sharpness :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 ∧
      _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 ∧
      (frobOffCmSet quadNeg3ToCyc12 2 1).Nonempty ∧
      0 < krLocalWhittakerWeight quadNeg3ToCyc12 2 1 ∧
      (frobOffCmSet quadNeg3ToCyc12 5 1).Nonempty ∧
      0 < krLocalWhittakerWeight quadNeg3ToCyc12 5 1 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 5 2 = 0 ∧
      krLocalWhittakerWeight quadNeg3ToCyc12 5 2 = krQuadDensity 3 hD3 5 2 := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have h3_zero : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have h2_eq_neg1 : (2 : ZMod 3) = -1 := by
    calc (2 : ZMod 3) = (3 : ZMod 3) - 1 := by norm_num
      _ = -1 := by rw [h3_zero, zero_sub]
  have h5_eq_neg1 : (5 : ZMod 3) = -1 := by
    calc (5 : ZMod 3) = 2 * (3 : ZMod 3) - 1 := by norm_num
      _ = -1 := by rw [h3_zero, mul_zero, zero_sub]
  have hinert2 : _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 := by
    rw [h2_eq_neg1]
    exact _root_.UnitaryShimura.quadChar_odd 3 hD3
  have hinert5 : _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := by
    rw [h5_eq_neg1]
    exact _root_.UnitaryShimura.quadChar_odd 3 hD3
  have hp5 : Nat.Prime 5 := by norm_num
  have hndvd2 : ¬ (2 ∣ 3) := by omega
  have hndvd5 : ¬ (5 ∣ 3) := by omega
  obtain ⟨hne2, hpos2⟩ := frobOffCmSet_nonempty_of_inert_odd hD3 hodd3 hdiscr3 quadNeg3ToCyc12
    Nat.prime_two hndvd2 hinert2 odd_one
  obtain ⟨hne5, hpos5⟩ := frobOffCmSet_nonempty_of_inert_odd hD3 hodd3 hdiscr3 quadNeg3ToCyc12
    hp5 hndvd5 hinert5 odd_one
  have hw5_2 : krLocalWhittakerWeight quadNeg3ToCyc12 5 2 = 0 :=
    (krLocalWhittakerWeight_eq_zero_iff hD3 hodd3 hdiscr3 quadNeg3ToCyc12
      hp5 hndvd5 2).1.mpr (Or.inr even_two)
  have hd5_2 : krQuadDensity 3 hD3 5 2 = 0 :=
    (krQuadDensity_eq_zero_iff 3 hD3 hp5 hndvd5 2).mpr (Or.inr even_two)
  exact ⟨hinert2, hinert5, hne2, hpos2, hne5, hpos5, hw5_2, hw5_2.trans hd5_2.symm⟩

end GroundWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
