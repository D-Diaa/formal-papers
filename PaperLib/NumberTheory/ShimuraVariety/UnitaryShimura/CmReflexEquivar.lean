/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# CM Reflex-Partner Artin Equivariance and Kudla–Rapoport Layer-Cake Splitting

Develops the unconditional Galois-equivariance, local Whittaker–Kronecker density
matching, reflex-partner coset averaging, Abel layer-cake summation, and ramified/coprime
prime-filter decomposition underlying Bruinier, Howard, Kudla, Rapoport, and Yang
(*Modularity of Generating Series of Divisors on Unitary Shimura Varieties*, *Astérisque*
**421**, 2020, Theorem B and Theorem 7.2.1):

1. **Off-CM Frobenius Cosets, Local Kudla–Rapoport Densities, and Filtered Jet Sums**:
   defines `frobOffCmSet`, `krLocalWhittakerWeight`, `krQuadDensity`, `krUniformFiniteJet`,
   `krChebyshevDiff`, `krLayerCakeSum`, `primeFilteredJetAvg`, `ramifiedSubgroupJetDiff`,
   and `coprimeSubgroupJetDiff`, together with their definitional unfoldings, `@[scoped simp]`
   base-case evaluations, and ground positivity at discriminant `-3`.
2. **Imaginary Quadratic Radicand Generators and Abelian Frobenius–Inertia Cosets**:
   proves `three_le_of_isFundamentalDiscr_neg_odd`, `two_le_finrank_of_cmUnramified`, and
   `krLocalWhittakerWeight_eq_krQuadDensity` across ramified primes (`p ∣ D`), odd unramified
   primes (`p ∤ 2D`, via quadratic reciprocity), and dyadic unramified primes (`p = 2`).
3. **Full-CM Reflex Averaging, Abel Layer-Cake Summation, and Prime-Filter Splitting**:
   proves `jetAvg_cmInflatedSubgroup_eq_krUniformFiniteJet`,
   `krUniformFiniteJet_eq_krLayerCakeSum`, `ramified_add_coprime_jetDiff`,
   and the complete Unitary Shimura synthesis `jetAvg_sub_krLayerCakeSum_eq_ramified_add_coprime`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open LocalSplitWhittaker (frobeniusValuationSum)
open LocalSplitWhittaker (frobeniusValuationSum_def)
open LocalSplitWhittaker (jetAvg jetAvg_def)
open scoped BigOperators NumberField Pointwise Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexEquivar

/-! ### 1. Off-CM Frobenius Cosets, Kudla–Rapoport Densities, and Filtered Jet Functionals -/

/-- Off-CM Frobenius–inertia coset `Finset` at rational prime `p` and exponent `i`. -/
@[expose] noncomputable def frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) : Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E)
    (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `frobOffCmSet`. -/
theorem frobOffCmSet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    frobOffCmSet ιK p i =
      @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  by rfl

/-- Membership characterization for `frobOffCmSet`. -/
theorem mem_frobOffCmSet.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) (σ : E ≃ₐ[ℚ] E) :
    σ ∈ frobOffCmSet ιK p i ↔
      isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  rw [frobOffCmSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobOffCmSet
/-- Inertia-normalized local Kudla–Rapoport Whittaker central-derivative density at `(p, i)`. -/
@[expose] noncomputable def krLocalWhittakerWeight.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) : ℝ :=
  (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ)

/-- Definitional unfolding of `krLocalWhittakerWeight`. -/
theorem krLocalWhittakerWeight_def.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    krLocalWhittakerWeight ιK p i =
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ((frobOffCmSet ιK p i).card : ℝ) :=
  by rfl

/-- Base-case vanishing of `krLocalWhittakerWeight` at `p = 0`. -/
@[scoped simp]
theorem krLocalWhittakerWeight_zero_left.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (i : ℕ) :
    krLocalWhittakerWeight ιK 0 i = 0 := by
  rw [krLocalWhittakerWeight_def, Nat.cast_zero, Real.log_zero, mul_zero, zero_mul]

/-- Quadratic Kronecker character local Siegel–Weil derivative weight `(1 - χ_{-D}(p)^i) log p`
(equal to `log p` at ramified primes `p ∣ D`). -/
@[expose] noncomputable def krQuadDensity (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p i : ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  if p ∣ D then Real.log (p : ℝ)
  else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ)

/-- Definitional unfolding of `krQuadDensity`. -/
theorem krQuadDensity_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (p i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i =
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  by rfl

/-- Base-case vanishing of `krQuadDensity` at `p = 0`. -/
@[scoped simp]
theorem krQuadDensity_zero_left (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (i : ℕ) :
    krQuadDensity D hD 0 i = 0 := by
  rw [krQuadDensity_def]
  simp only [Nat.cast_zero, Real.log_zero, mul_zero, ite_self]

/-- Ramified-prime evaluation `krQuadDensity D hD p i = log p` whenever `p ∣ D`. -/
theorem krQuadDensity_of_dvd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {p : ℕ}
    (hdvd : p ∣ D) (i : ℕ) :
    krQuadDensity D hD p i = Real.log (p : ℝ) := by
  rw [krQuadDensity_def, ite_eq_left hdvd]

/-- Full-`cmSet` averaged finite-place Kudla–Rapoport jet pairing at truncation `N_cut`. -/
@[expose] noncomputable def krUniformFiniteJet.{u} {K E : Type u} [Field K] [Field E]
  [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 N_cut,
      krQuadDensity D hD p i *
        (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))

/-- Definitional unfolding of `krUniformFiniteJet`. -/
theorem krUniformFiniteJet_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i *
            (((cmSet ιK).card : ℝ)⁻¹ *
              ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) :=
  by rfl

/-- Base-case vanishing of `krUniformFiniteJet` at truncation `N_cut = 0`. -/
@[scoped simp]
theorem krUniformFiniteJet_zero_left.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK 0 K_ord ν = 0 := by
  rw [krUniformFiniteJet_def]
  have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
  rw [hemp]
  simp only [Finset.sum_empty, Finset.sum_const_zero]

/-- Truncated prime-power Chebyshev difference sum `∑_{p^i ≤ M} krQuadDensity D hD p i`. -/
@[expose] noncomputable def krChebyshevDiff (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 M,
      if p ^ i ≤ M then krQuadDensity D hD p i else 0

/-- Definitional unfolding of `krChebyshevDiff`. -/
theorem krChebyshevDiff_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    krChebyshevDiff D hD M =
      ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 M,
          if p ^ i ≤ M then krQuadDensity D hD p i else 0 :=
  by rfl

/-- Base-case vanishing of `krChebyshevDiff` at `M = 0`. -/
@[scoped simp]
theorem krChebyshevDiff_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    krChebyshevDiff D hD 0 = 0 := by
  rw [krChebyshevDiff_def]
  have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
  rw [hemp]
  simp only [Finset.sum_empty, Finset.sum_const_zero]

/-- Layer-cake / Abel summation form of `krUniformFiniteJet` at full cutoff `K_ord`. -/
@[expose] noncomputable def krLayerCakeSum.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((cmSet ιK).card : ℝ)⁻¹ *
    ∑ τ ∈ cmSet ιK,
      ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
        krChebyshevDiff D hD (K_ord / k)

/-- Definitional unfolding of `krLayerCakeSum`. -/
theorem krLayerCakeSum_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krLayerCakeSum D hD ιK K_ord ν =
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ τ ∈ cmSet ιK,
          ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
            krChebyshevDiff D hD (K_ord / k) :=
  by rfl

/-- Base-case vanishing of `krLayerCakeSum` at derivation order `K_ord = 0`. -/
@[scoped simp]
theorem krLayerCakeSum_zero_left.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krLayerCakeSum D hD ιK 0 ν = 0 := by
  rw [krLayerCakeSum_def]
  have hsum : ∑ τ ∈ cmSet ιK,
      ∑ k ∈ Finset.Icc (ν τ + 1) 0, krChebyshevDiff D hD (0 / k) = 0 := by
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hemp : Finset.Icc (ν τ + 1) 0 = ∅ :=
      Finset.Icc_eq_empty_of_lt (Nat.succ_pos (ν τ))
    rw [hemp, Finset.sum_empty]
  rw [hsum, mul_zero]

/-- Prime-filtered Serre–Tate formal-group jet valuation average across `H_sub`. -/
@[expose] noncomputable def primeFilteredJetAvg.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (keepPrime : ℕ → Bool) (K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((subSet H_sub).card : ℝ)⁻¹ *
    ∑ u ∈ subSet H_sub,
      ∑ p ∈ (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ keepPrime p = true),
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Finset.Icc 1 K_ord,
            ∑ σ ∈ frobOffCmSet ιK p i,
              (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- Definitional unfolding of `primeFilteredJetAvg`. -/
theorem primeFilteredJetAvg_def.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (keepPrime : ℕ → Bool) (K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    primeFilteredJetAvg ιK H_sub keepPrime K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
        ∑ u ∈ subSet H_sub,
          ∑ p ∈ (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ keepPrime p = true),
            (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
              ∑ i ∈ Finset.Icc 1 K_ord,
                ∑ σ ∈ frobOffCmSet ιK p i,
                  (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) :=
  by rfl

/-- Empty-filter vanishing of `primeFilteredJetAvg`. -/
@[scoped simp]
theorem primeFilteredJetAvg_false.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    primeFilteredJetAvg ιK H_sub (fun _ ↦ false) K_ord ν = 0 := by
  rw [primeFilteredJetAvg_def]
  simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.sum_empty,
    Finset.sum_const_zero, mul_zero]

/-- Ramified (`gcd(p, cond) ≠ 1`) subgroup-to-CM jet difference. -/
@[expose] noncomputable def ramifiedSubgroupJetDiff.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  primeFilteredJetAvg ιK H_sub (fun p ↦ Nat.gcd p cond != 1) K_ord ν -
    primeFilteredJetAvg ιK (cmInflatedSubgroup ιK)
      (fun p ↦ Nat.gcd p cond != 1) K_ord ν

/-- Definitional unfolding of `ramifiedSubgroupJetDiff`. -/
theorem ramifiedSubgroupJetDiff_def.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν =
      primeFilteredJetAvg ιK H_sub (fun p ↦ Nat.gcd p cond != 1) K_ord ν -
        primeFilteredJetAvg ιK (cmInflatedSubgroup ιK)
          (fun p ↦ Nat.gcd p cond != 1) K_ord ν :=
  by rfl

/-- Self-cancellation of `ramifiedSubgroupJetDiff` on `cmInflatedSubgroup ιK`. -/
@[scoped simp]
theorem ramifiedSubgroupJetDiff_self.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ramifiedSubgroupJetDiff ιK (cmInflatedSubgroup ιK) cond K_ord ν = 0 := by
  rw [ramifiedSubgroupJetDiff_def, sub_self]

/-- Unramified (`gcd(p, cond) = 1`) subgroup-to-CM jet difference. -/
@[expose] noncomputable def coprimeSubgroupJetDiff.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  primeFilteredJetAvg ιK H_sub (fun p ↦ Nat.gcd p cond == 1) K_ord ν -
    primeFilteredJetAvg ιK (cmInflatedSubgroup ιK)
      (fun p ↦ Nat.gcd p cond == 1) K_ord ν

/-- Definitional unfolding of `coprimeSubgroupJetDiff`. -/
theorem coprimeSubgroupJetDiff_def.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    coprimeSubgroupJetDiff ιK H_sub cond K_ord ν =
      primeFilteredJetAvg ιK H_sub (fun p ↦ Nat.gcd p cond == 1) K_ord ν -
        primeFilteredJetAvg ιK (cmInflatedSubgroup ιK)
          (fun p ↦ Nat.gcd p cond == 1) K_ord ν :=
  by rfl

/-- Self-cancellation of `coprimeSubgroupJetDiff` on `cmInflatedSubgroup ιK`. -/
@[scoped simp]
theorem coprimeSubgroupJetDiff_self.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    coprimeSubgroupJetDiff ιK (cmInflatedSubgroup ιK) cond K_ord ν = 0 := by
  rw [coprimeSubgroupJetDiff_def, sub_self]

/-! ### 2. Discriminant Arithmetic, Radicand Generators, and Local Whittaker Densities -/

/-- Every odd natural number `D` with `-(D : ℤ)` a fundamental discriminant satisfies
`3 ≤ D` and `D % 4 = 3`. -/
theorem three_le_of_isFundamentalDiscr_neg_odd {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D) :
    3 ≤ D ∧ D % 4 = 3 := by
  have hmod4 := hD.emod_four_eq_zero_or_one
  have hmod2 : D % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private theorem exists_prime_ideal_above (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal := by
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
      (congrArg (algebraMap (𝓞 E) E)
        (show (p : 𝓞 E) = 0 from Ideal.mem_bot.mp (hbot ▸ hp_mem)))
  exact ⟨⟨M, hM_max.isPrime, hne_bot⟩, hp_mem⟩

/-- Every finite-place unramified abelian CM extension `E / ℚ` has nontrivial complex
conjugation (`cmConjAut E ≠ 1`) and degree `2 ≤ Module.finrank ℚ E`. -/
theorem two_le_finrank_of_cmUnramified.{u} {E : Type u} [Field E] [NumberField E]
    [IsCMField E] [IsAbelianGalois ℚ E] (hunram : IsCMUnramifiedExtension E) :
    cmConjAut E ≠ 1 ∧ 2 ≤ Module.finrank ℚ E := by
  obtain ⟨P₂, _⟩ := exists_prime_ideal_above E Nat.prime_two
  have hc_ne : cmConjAut E ≠ 1 := fun heq ↦ by
    have hmem : RingOfIntegers.mapAlgEquiv (cmConjAut E) ∈
        P₂.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) := by
      rw [heq, Ideal.mem_inertia]
      intro x
      have hx : RingOfIntegers.mapAlgEquiv (1 : E ≃ₐ[ℚ] E) • x = x := Subtype.ext rfl
      rw [hx, sub_self]
      exact P₂.asIdeal.zero_mem
    exact (isCMUnramifiedExtension_def E).mp hunram P₂ hmem
  refine ⟨hc_ne, ?_⟩
  by_contra hlt
  have hpos : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hcard1 : Nat.card (E ≃ₐ[ℚ] E) = 1 := by
    rw [IsGalois.card_aut_eq_finrank ℚ E]
    omega
  have hsub : Subsingleton (E ≃ₐ[ℚ] E) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  exact hc_ne (hsub.elim (cmConjAut E) 1)

private theorem isTotallyComplex_of_quad_discr_neg {K : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (hdiscr : NumberField.discr K < 0) :
    NumberField.IsTotallyComplex K := by
  have hrank : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hnr : NumberField.InfinitePlace.nrComplexPlaces K = 1 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hdiscr (by omega)
  exact NumberField.nrRealPlaces_eq_zero_iff.mp
    (by
      have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
      omega)

private theorem exists_quad_radicand_gen.{u} {K E : Type u} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E) :
    ∃ sK : E,
      sK ≠ 0 ∧
      -sK ≠ sK ∧
      sK ^ 2 = algebraMap ℤ E (-(D : ℤ)) ∧
      (∀ g : E ≃ₐ[ℚ] E, g ∈ cmInflatedSubgroup ιK ↔ g sK = sK) ∧
      (∀ g : E ≃ₐ[ℚ] E, g ∉ cmInflatedSubgroup ιK ↔ g sK = -sK) ∧
      IntermediateField.adjoin ℚ ({sK} : Set E) = ιK.fieldRange := by
  obtain ⟨hD3, _⟩ := three_le_of_isFundamentalDiscr_neg_odd hD hodd
  have hdiscr_neg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  have _instTC : NumberField.IsTotallyComplex K :=
    isTotallyComplex_of_quad_discr_neg hdiscr_neg
  have hrank : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  obtain ⟨d, ⟨hd_neg, hd_sf, ⟨eK⟩⟩, _⟩ :=
    NumberField.existsUnique_neg_squarefree_algEquiv hrank
  have hnot_sq : ¬ IsSquare d := by
    rintro ⟨m, rfl⟩
    have hnn : 0 ≤ m * m := mul_self_nonneg m
    omega
  let _instNS : Fact (¬ IsSquare d) := ⟨hnot_sq⟩
  have hdiscr_eq : NumberField.discr K =
      NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    NumberField.discr_eq_discr_of_algEquiv K eK
  have hmod2 : D % 2 = 1 := Nat.odd_iff.mp hodd
  have hd4 : d % 4 = 1 := by
    by_contra hne
    have h4d := QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hd_sf hne
    rw [hdiscr, h4d] at hdiscr_eq
    omega
  have hd_eq : d = -(D : ℤ) := by
    have hd1 := QuadraticAlgebra.discr_eq_of_mod_four_eq_one hd_sf hd4
    rw [hdiscr, hd1] at hdiscr_eq
    exact hdiscr_eq.symm
  let θK : K := eK.symm QuadraticAlgebra.omega
  have hθ_sq : θK ^ 2 = algebraMap ℤ K (-(D : ℤ)) := by
    have homega := QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := d)
    have hmap : θK ^ 2 = eK.symm (algebraMap ℤ (QuadraticAlgebra ℚ (d : ℚ) 0) d) := by
      change (eK.symm QuadraticAlgebra.omega) ^ 2 = _
      rw [← map_pow, homega]
    rw [hmap, eq_intCast, map_intCast, hd_eq, eq_intCast]
  have hdecomp : ∀ x : K,
      x = algebraMap ℚ K (eK x).re + algebraMap ℚ K (eK x).im * θK := fun x ↦ by
    apply eK.injective
    have heθ : eK θK = QuadraticAlgebra.omega := eK.apply_symm_apply _
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, heθ]
    ext
    · simp [QuadraticAlgebra.omega]
    · simp [QuadraticAlgebra.omega]
  let sK : E := ιK θK
  have hsK_sq : sK ^ 2 = algebraMap ℤ E (-(D : ℤ)) := by
    change (ιK θK) ^ 2 = algebraMap ℤ E (-(D : ℤ))
    rw [← map_pow, hθ_sq, eq_intCast, map_intCast, eq_intCast]
  have hsK_ne : sK ≠ 0 := fun h0 ↦ by
    have hsq0 : algebraMap ℤ E (-(D : ℤ)) = 0 := by
      rw [← hsK_sq, h0, sq, zero_mul]
    rw [eq_intCast, Int.cast_eq_zero] at hsq0
    omega
  have hneg_ne : -sK ≠ sK := fun hneg ↦ hsK_ne <| by
    have h2 : (2 : E) * sK = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hfix : ∀ g : E ≃ₐ[ℚ] E, g ∈ cmInflatedSubgroup ιK ↔ g sK = sK := fun g ↦ by
    rw [mem_cmInflatedSubgroup_iff]
    refine ⟨fun hg ↦ hg θK, fun hgs x ↦ ?_⟩
    rw [hdecomp x, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, map_add, map_mul,
      AlgEquiv.commutes, AlgEquiv.commutes]
    change algebraMap ℚ E (eK x).re + algebraMap ℚ E (eK x).im * g sK =
      algebraMap ℚ E (eK x).re + algebraMap ℚ E (eK x).im * sK
    rw [hgs]
  have hsK_sqQ : sK ^ 2 = algebraMap ℚ E ((-(D : ℤ) : ℚ)) := by
    rw [hsK_sq, eq_intCast, eq_ratCast]
    norm_cast
  have hnot_fix : ∀ g : E ≃ₐ[ℚ] E, g ∉ cmInflatedSubgroup ιK ↔ g sK = -sK := fun g ↦ by
    rw [hfix g]
    rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq g hsK_sqQ with hpos | hneg
    · exact ⟨fun hne ↦ absurd hpos hne, fun hn ↦ absurd (hpos.symm.trans hn) hneg_ne.symm⟩
    · exact ⟨fun _ ↦ hneg, fun _ hp ↦ hneg_ne (hneg.symm.trans hp)⟩
  have hadj : IntermediateField.adjoin ℚ ({sK} : Set E) = ιK.fieldRange := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨θK, rfl⟩
    · rintro y ⟨x, rfl⟩
      change ιK x ∈ IntermediateField.adjoin ℚ ({sK} : Set E)
      rw [hdecomp x, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
      refine IntermediateField.add_mem _ (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _) ?_)
      exact IntermediateField.mem_adjoin_simple_self ℚ sK
  exact ⟨sK, hsK_ne, hneg_ne, hsK_sq, hfix, hnot_fix, hadj⟩

private theorem mapAlgEquiv_smul_eq {E : Type*} [Field E] [NumberField E]
    (w : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    RingOfIntegers.mapAlgEquiv w • x = w • x := by
  apply RingOfIntegers.ext
  exact (NumberField.algebraMap_smul_eq_apply w x).symm

private theorem mapAlgEquiv_mem_inertia_iff {E : Type*} [Field E] [NumberField E]
    (Q : Ideal (𝓞 E)) (w : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv w ∈ Q.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) ↔
      w ∈ Q.inertia (E ≃ₐ[ℚ] E) := by
  rw [Ideal.mem_inertia, Ideal.mem_inertia]
  exact forall_congr' fun x ↦ by rw [mapAlgEquiv_smul_eq]

private theorem mapAlgEquiv_mul {E : Type*} [Field E] [NumberField E]
    (a b : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv (a * b) =
      RingOfIntegers.mapAlgEquiv a * RingOfIntegers.mapAlgEquiv b :=
  AlgEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

private theorem mapAlgEquiv_inv {E : Type*} [Field E] [NumberField E]
    (a : E ≃ₐ[ℚ] E) :
    RingOfIntegers.mapAlgEquiv a⁻¹ = (RingOfIntegers.mapAlgEquiv a)⁻¹ := by
  apply mul_left_cancel (a := RingOfIntegers.mapAlgEquiv a)
  rw [← mapAlgEquiv_mul, mul_inv_cancel, mul_inv_cancel]
  exact AlgEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

private theorem liesOver_span_prime_iff {E : Type*} [Field E] {p : ℕ}
    (hp : p.Prime) (P : HeightOneSpectrum (𝓞 E)) :
    (p : 𝓞 E) ∈ P.asIdeal ↔ P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  constructor
  · intro hpP
    have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ P.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 E) (p : ℤ) ∈ P.asIdeal
      rwa [eq_intCast, Int.cast_natCast]
    exact ⟨hp_max.eq_of_le ((P.isPrime.comap _).ne_top) hle⟩
  · intro hover
    have hmem : (p : ℤ) ∈ P.asIdeal.under ℤ := by
      rw [← hover.over]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 E) (p : ℤ) ∈ P.asIdeal at hmem
    rwa [eq_intCast, Int.cast_natCast] at hmem

private theorem frob_div_mem_inertia {E : Type*} [Field E] [NumberField E]
    {Q : Ideal (𝓞 E)} {frob₁ frob₂ : E ≃ₐ[ℚ] E}
    (h₁ : IsArithFrobAt ℤ frob₁ Q) (h₂ : IsArithFrobAt ℤ frob₂ Q) :
    frob₁ * frob₂⁻¹ ∈ Q.inertia (E ≃ₐ[ℚ] E) := by
  rw [Ideal.mem_inertia]
  intro x
  let y : 𝓞 E := frob₂⁻¹ • x
  have hy : frob₂ • y = x := by simp [y]
  have hc₁ : frob₁ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := h₁ y
  have hc₂ : frob₂ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := h₂ y
  have hsub := Q.sub_mem hc₁ hc₂
  have hrew : (frob₁ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ)) -
      (frob₂ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ)) = (frob₁ * frob₂⁻¹) • x - x := by
    rw [mul_smul]
    change (frob₁ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ)) -
      (frob₂ • y - y ^ Nat.card (ℤ ⧸ Q.under ℤ)) = frob₁ • y - x
    rw [← hy]
    ring
  rwa [hrew] at hsub

private theorem abelian_frob_coset_iff.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (P₀ : HeightOneSpectrum (𝓞 E)) (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal)
    {frob₀ : E ≃ₐ[ℚ] E} (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal)
    (i : ℕ) (σ : E ≃ₐ[ℚ] E) :
    isPrimePowFrobeniusCoset E p i σ ↔
      σ * (frob₀ ^ i)⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := by
  have hover₀ : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_prime_iff hp P₀).mp hpP₀
  rw [isPrimePowFrobeniusCoset_def]
  constructor
  · rintro ⟨P, frob, u, hpP, hfrob, hu_in, hmap⟩
    have hoverP : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_prime_iff hp P).mp hpP
    have hu_eq : u = RingOfIntegers.mapAlgEquiv (σ * (frob ^ i)⁻¹) := by
      rw [mapAlgEquiv_mul, mapAlgEquiv_inv, hmap, mul_inv_cancel_right]
    rw [hu_eq] at hu_in
    have hσ_inP : σ * (frob ^ i)⁻¹ ∈ P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      (mapAlgEquiv_mem_inertia_iff P.asIdeal _).mp hu_in
    have hin_eq : P.asIdeal.inertia (E ≃ₐ[ℚ] E) = P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      Ideal.inertia_eq_of_liesOver (Ideal.span {(p : ℤ)}) P.asIdeal P₀.asIdeal (E ≃ₐ[ℚ] E)
    have hσ_in₀ : σ * (frob ^ i)⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := hin_eq ▸ hσ_inP
    obtain ⟨g, hgP⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(p : ℤ)}) P₀.asIdeal P.asIdeal (E ≃ₐ[ℚ] E)
    have hfrob₀_conj : IsArithFrobAt ℤ (g * frob₀ * g⁻¹) (g • P₀.asIdeal) :=
      hfrob₀.conj g
    have hg_comm : g * frob₀ * g⁻¹ = frob₀ := by
      rw [mul_comm' g frob₀, mul_assoc, mul_inv_cancel, mul_one]
    rw [hg_comm, hgP] at hfrob₀_conj
    have hv_inP : frob * frob₀⁻¹ ∈ P.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      frob_div_mem_inertia hfrob hfrob₀_conj
    have hv_in₀ : frob * frob₀⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) := hin_eq ▸ hv_inP
    have hpow_in₀ : (frob * frob₀⁻¹) ^ i ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      (P₀.asIdeal.inertia _).pow_mem hv_in₀ i
    have hprod := (P₀.asIdeal.inertia _).mul_mem hσ_in₀ hpow_in₀
    have halg : (σ * (frob ^ i)⁻¹) * (frob * frob₀⁻¹) ^ i = σ * (frob₀ ^ i)⁻¹ := by
      have hcomm : Commute frob frob₀⁻¹ := mul_comm' frob frob₀⁻¹
      rw [hcomm.mul_pow i, inv_pow, ← mul_assoc,
        mul_assoc σ (frob ^ i)⁻¹ (frob ^ i), inv_mul_cancel, mul_one]
    rwa [halg] at hprod
  · intro hw_in
    refine ⟨P₀, frob₀, RingOfIntegers.mapAlgEquiv (σ * (frob₀ ^ i)⁻¹), hpP₀, hfrob₀,
      (mapAlgEquiv_mem_inertia_iff P₀.asIdeal _).mpr hw_in, ?_⟩
    rw [← mapAlgEquiv_mul, mul_assoc, inv_mul_cancel, mul_one]

private theorem primeInertiaOrder_eq_card_inertia.{u} {E : Type u} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (P₀ : HeightOneSpectrum (𝓞 E)) (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    primeInertiaOrder E p =
      (@Finset.filter (E ≃ₐ[ℚ] E) (· ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E))
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)).card := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  have hover₀ : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_prime_iff hp P₀).mp hpP₀
  have hset : {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} =
      {u : E ≃ₐ[ℚ] E | u ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)} := by
    ext u
    change (∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))) ↔
      u ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)
    constructor
    · rintro ⟨P, hpP, huP⟩
      have hoverP : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        (liesOver_span_prime_iff hp P).mp hpP
      have hin_eq : P.asIdeal.inertia (E ≃ₐ[ℚ] E) = P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
        Ideal.inertia_eq_of_liesOver (Ideal.span {(p : ℤ)}) P.asIdeal P₀.asIdeal (E ≃ₐ[ℚ] E)
      exact hin_eq ▸ (mapAlgEquiv_mem_inertia_iff P.asIdeal u).mp huP
    · intro hu₀
      exact ⟨P₀, hpP₀, (mapAlgEquiv_mem_inertia_iff P₀.asIdeal u).mpr hu₀⟩
  rw [primeInertiaOrder_def, hset]
  let S_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E))
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  let e : {u : E ≃ₐ[ℚ] E | u ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E)} ≃ {u // u ∈ S_fin} :=
    { toFun := fun x ↦ ⟨x.1,
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨@Finset.mem_univ _ instFT x.1, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1,
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem frobOffCmSet_card_eq_filter.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime)
    (P₀ : HeightOneSpectrum (𝓞 E)) (hpP₀ : (p : 𝓞 E) ∈ P₀.asIdeal)
    {frob₀ : E ≃ₐ[ℚ] E} (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) (i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let I_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E))
      (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    (frobOffCmSet ιK p i).card =
      (@Finset.filter (E ≃ₐ[ℚ] E) (fun w ↦ w * frob₀ ^ i ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) I_fin).card := by
  intro instFT I_fin
  symm
  refine Finset.card_bij (fun w _ ↦ w * frob₀ ^ i) (fun w hw ↦ ?_)
    (fun w₁ _ w₂ _ heq ↦ mul_right_cancel heq) (fun σ hσ ↦ ?_)
  · have hw1 := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
    have hw_in : w ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw1.1).2
    rw [mem_frobOffCmSet, abelian_frob_coset_iff hp P₀ hpP₀ hfrob₀ i]
    rw [mul_inv_cancel_right]
    exact ⟨hw_in, hw1.2⟩
  · obtain ⟨hcos, hnot⟩ := (mem_frobOffCmSet ιK p i σ).mp hσ
    have hw_in : σ * (frob₀ ^ i)⁻¹ ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
      (abelian_frob_coset_iff hp P₀ hpP₀ hfrob₀ i σ).mp hcos
    have hmul : (σ * (frob₀ ^ i)⁻¹) * frob₀ ^ i = σ := inv_mul_cancel_right σ (frob₀ ^ i)
    refine ⟨σ * (frob₀ ^ i)⁻¹, ?_, hmul⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ instFT _, hw_in⟩, ?_⟩
    rwa [hmul]

private theorem legendre_neg_eq_jacobi_of_mod_four_three {D p : ℕ}
    (hd4 : D % 4 = 3) (hp : p.Prime) (hp2 : p ≠ 2) :
    have _instP : Fact p.Prime := ⟨hp⟩
    legendreSym p (-(D : ℤ)) = jacobiSym (p : ℤ) D := by
  intro _instP
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hodd_D : Odd D := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym p (-(D : ℤ)),
    show (-(D : ℤ)) = (-1 : ℤ) * (D : ℤ) by ring,
    jacobiSym.mul_left (-1) (D : ℤ) p]
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hodd_p
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp_mod4 with hp1 | hp3
  · have hneg1 : jacobiSym (-1) p = 1 := by
      rw [jacobiSym.at_neg_one hodd_p, ZMod.χ₄_nat_one_mod_four hp1]
    have hrec : jacobiSym (D : ℤ) p = jacobiSym (p : ℤ) D :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hp1 hodd_D).symm
    rw [hneg1, hrec, one_mul]
  · have hneg1 : jacobiSym (-1) p = -1 := by
      rw [jacobiSym.at_neg_one hodd_p, ZMod.χ₄_nat_three_mod_four hp3]
    have hr : jacobiSym (p : ℤ) D = -jacobiSym (D : ℤ) p :=
      jacobiSym.quadratic_reciprocity_three_mod_four hp3 hd4
    rw [hneg1, hr]
    ring

private theorem frob_apply_sK_eq_jacobi.{u} {E : Type u} [Field E] [NumberField E]
    {D : ℕ} (hd4 : D % 4 = 3) {sK : E}
    (hsK_sq : sK ^ 2 = algebraMap ℤ E (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (P₀ : HeightOneSpectrum (𝓞 E)) [P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {frob₀ : E ≃ₐ[ℚ] E} (hfrob₀ : IsArithFrobAt ℤ frob₀ P₀.asIdeal) :
    frob₀ sK = jacobiSym (p : ℤ) D • sK := by
  let _instP : Fact p.Prime := ⟨hp⟩
  have hodd_D : Odd D := Nat.odd_iff.mpr (by omega)
  by_cases hp2 : p = 2
  · subst hp2
    have hd_mod4 : (-(D : ℤ)) % 4 = 1 := by omega
    rw [TauCeti.isArithFrobAt_apply_sqrt_two hsK_sq hd_mod4 P₀.asIdeal hfrob₀,
      Nat.cast_ofNat, jacobiSym.at_two hodd_D]
    have hd_mod8 : D % 8 = 3 ∨ D % 8 = 7 := by omega
    rcases hd_mod8 with hd3 | hd7
    · have hnot8 : (-(D : ℤ)) % 8 ≠ 1 := by omega
      have hchi : ZMod.χ₈ (D : ZMod 8) = -1 := by
        rw [ZMod.χ₈_nat_mod_eight, hd3]
        rfl
      rw [ite_eq_right hnot8, hchi, neg_one_smul]
    · have heq8 : (-(D : ℤ)) % 8 = 1 := by omega
      have hchi : ZMod.χ₈ (D : ZMod 8) = 1 := by
        rw [ZMod.χ₈_nat_mod_eight, hd7]
        rfl
      rw [ite_eq_left heq8, hchi, one_smul]
  · have hndvd_int : ¬ ((p : ℤ) ∣ -(D : ℤ)) := by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact hndvd
    rw [NumberField.isArithFrobAt_apply_sqrt hp2 hndvd_int hsK_sq P₀.asIdeal hfrob₀,
      legendre_neg_eq_jacobi_of_mod_four_three hd4 hp hp2]

private theorem algEquiv_pow_apply_zsmul {E : Type*} [Field E] [Algebra ℚ E]
    (g : E ≃ₐ[ℚ] E) (ε : ℤ) (s : E) (hg : g s = ε • s) (i : ℕ) :
    (g ^ i) s = (ε ^ i) • s := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_zsmul, hg, smul_smul, mul_comm, ← pow_succ']

/-- **Local Kudla–Rapoport Whittaker–Kronecker Density Identity**: for every prime `p` and
exponent `i : ℕ`, the inertia-normalized Frobenius coset density `krLocalWhittakerWeight`
equals the quadratic Kronecker character weight `krQuadDensity`. -/
theorem krLocalWhittakerWeight_eq_krQuadDensity.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i := by
  obtain ⟨_, hd4⟩ := three_le_of_isFundamentalDiscr_neg_odd hD hodd
  obtain ⟨sK, _, hneg_ne, hsK_sq, hfix, hnot_fix, hadj⟩ :=
    exists_quad_radicand_gen hD hodd hdiscr ιK
  obtain ⟨P₀, hpP₀⟩ := exists_prime_ideal_above E hp
  have hover₀ : P₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_prime_iff hp P₀).mp hpP₀
  let _instP : Fact p.Prime := ⟨hp⟩
  obtain ⟨frob₀, hfrob₀⟩ :=
    NumberField.exists_isArithFrobAt_int_of_liesOver (p := p) P₀.asIdeal
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set I_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E))
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have hcard_I : primeInertiaOrder E p = I_fin.card :=
    primeInertiaOrder_eq_card_inertia hp P₀ hpP₀
  have hcard_off : (frobOffCmSet ιK p i).card =
      (@Finset.filter (E ≃ₐ[ℚ] E) (fun w ↦ w * frob₀ ^ i ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) I_fin).card :=
    frobOffCmSet_card_eq_filter ιK hp P₀ hpP₀ hfrob₀ i
  have he_pos : (0 : ℝ) < (primeInertiaOrder E p : ℝ) :=
    Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp)
  let F_K : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({sK} : Set E)
  let _instNF_FK : NumberField F_K := NumberField.of_intermediateField F_K
  have hram_iff : p ∈ NumberField.ramifiedPrimes F_K ↔ p ∣ D := by
    have hequivK : K ≃ₐ[ℚ] F_K :=
      (AlgEquiv.ofInjectiveField ιK).trans (IntermediateField.equivOfEq hadj.symm)
    rw [← hequivK.ramifiedPrimes_eq, NumberField.mem_ramifiedPrimes_iff_dvd_discr hp,
      hdiscr, dvd_neg, Int.natCast_dvd_natCast]
  have hfix_sub : fixingSubgroup (E ≃ₐ[ℚ] E) (F_K : Set E) = cmInflatedSubgroup ιK := by
    ext g
    rw [TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple,
      MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, hfix g]
  by_cases hdvd : p ∣ D
  · rw [krQuadDensity_of_dvd D hD hdvd i, krLocalWhittakerWeight_def]
    have hp_ram : p ∈ NumberField.ramifiedPrimes F_K := hram_iff.mpr hdvd
    have hsK_sqQ : sK ^ 2 = algebraMap ℚ E ((-(D : ℤ) : ℚ)) := by
      rw [hsK_sq, eq_intCast, eq_ratCast]
      norm_cast
    obtain ⟨v₀, hv₀_in, hv₀_neg⟩ :=
      TauCeti.NumberField.exists_mem_inertia_apply_eq_neg hsK_sqQ hp_ram P₀.asIdeal
    set I_on := @Finset.filter (E ≃ₐ[ℚ] E) (fun w ↦ w * frob₀ ^ i ∈ cmInflatedSubgroup ιK)
      (Classical.decPred _) I_fin
    set I_off := @Finset.filter (E ≃ₐ[ℚ] E) (fun w ↦ w * frob₀ ^ i ∉ cmInflatedSubgroup ιK)
      (Classical.decPred _) I_fin
    have hpart : I_on.card + I_off.card = I_fin.card :=
      @Finset.card_filter_add_card_filter_not _ I_fin
        (fun w ↦ w * frob₀ ^ i ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
        (Classical.decPred _)
    have hbij : I_on.card = I_off.card := by
      refine Finset.card_bij (fun w _ ↦ v₀ * w) (fun w hw ↦ ?_)
        (fun w₁ _ w₂ _ heq ↦ mul_left_cancel heq) (fun y hy ↦ ?_)
      · have hw1 := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
        have hw_in : w ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw1.1).2
        have hw_fix : (w * frob₀ ^ i) sK = sK := (hfix _).mp hw1.2
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨@Finset.mem_univ _ instFT _, (P₀.asIdeal.inertia _).mul_mem hv₀_in hw_in⟩, ?_⟩
        rw [hnot_fix, mul_assoc, AlgEquiv.mul_apply, hw_fix, hv₀_neg]
      · have hy1 := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy
        have hy_in : y ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy1.1).2
        have hy_neg : (y * frob₀ ^ i) sK = -sK := (hnot_fix _).mp hy1.2
        have hv₀_inv_neg : v₀⁻¹ sK = -sK := by
          apply v₀.injective
          change (v₀ * v₀⁻¹) sK = v₀ (-sK)
          rw [mul_inv_cancel, AlgEquiv.one_apply, map_neg, hv₀_neg, neg_neg]
        refine ⟨v₀⁻¹ * y, ?_, mul_inv_cancel_left v₀ y⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨@Finset.mem_univ _ instFT _,
            (P₀.asIdeal.inertia _).mul_mem ((P₀.asIdeal.inertia _).inv_mem hv₀_in) hy_in⟩, ?_⟩
        rw [hfix, mul_assoc, AlgEquiv.mul_apply, hy_neg, map_neg, hv₀_inv_neg, neg_neg]
    have htwo_card : 2 * (frobOffCmSet ιK p i).card = primeInertiaOrder E p := by
      rw [hcard_off, hcard_I]
      omega
    have htwo_real : 2 * ((frobOffCmSet ιK p i).card : ℝ) = (primeInertiaOrder E p : ℝ) := by
      exact_mod_cast htwo_card
    calc
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ((frobOffCmSet ιK p i).card : ℝ) =
        ((2 * ((frobOffCmSet ιK p i).card : ℝ)) / (primeInertiaOrder E p : ℝ)) *
          Real.log (p : ℝ) := by ring
      _ = Real.log (p : ℝ) := by
        rw [htwo_real, div_self he_pos.ne', one_mul]
  · rw [krQuadDensity_def, ite_eq_right hdvd, krLocalWhittakerWeight_def]
    have hp_unram : p ∉ NumberField.ramifiedPrimes F_K := mt hram_iff.mp hdvd
    have hin_le : P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) ≤ cmInflatedSubgroup ιK := by
      rw [← hfix_sub]
      exact (NumberField.notMem_ramifiedPrimes_iff_inertia_le (K := E) (F := F_K)
        (fixingSubgroup (E ≃ₐ[ℚ] E) (F_K : Set E)) hp P₀.asIdeal P₀.isPrime hover₀).mp
        hp_unram
    set ε : ℤ := jacobiSym (p : ℤ) D
    have hchar_re : (_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re = (ε : ℝ) := by
      have hcast : ((p : ℤ) : ZMod D) = (p : ZMod D) := Int.cast_natCast p
      rw [← hcast, _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym D hD hodd (p : ℤ),
        Complex.intCast_re]
    have hfrob_sK : frob₀ sK = ε • sK :=
      frob_apply_sK_eq_jacobi hd4 hsK_sq hp hdvd P₀ hfrob₀
    have hpow_sK : (frob₀ ^ i) sK = (ε ^ i) • sK :=
      algEquiv_pow_apply_zsmul frob₀ ε sK hfrob_sK i
    have hcop : Nat.Coprime p D := hp.coprime_iff_not_dvd.mpr hdvd
    have hε_ne0 : ε ≠ 0 := by
      intro h0
      have hgcd : (p : ℤ).gcd (D : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact hcop.gcd_eq_one
      exact (jacobiSym.eq_zero_iff.mp h0).2 hgcd
    have hε_dich : ε = 1 ∨ ε = -1 := by
      rcases jacobiSym.trichotomy (p : ℤ) D with h0 | h1 | hm1
      · exact absurd h0 hε_ne0
      · exact Or.inl h1
      · exact Or.inr hm1
    have hpow_dich : ε ^ i = 1 ∨ ε ^ i = -1 := by
      rcases hε_dich with h1 | hm1
      · rw [h1, one_pow]
        exact Or.inl rfl
      · rw [hm1]
        exact neg_one_pow_eq_or ℤ i
    rw [hchar_re, ← Int.cast_pow]
    rcases hpow_dich with hp1 | hpm1
    · have hfrob_in : frob₀ ^ i ∈ cmInflatedSubgroup ιK := by
        rw [hfix, hpow_sK, hp1, one_smul]
      have hcard0 : (frobOffCmSet ιK p i).card = 0 := by
        rw [hcard_off, Finset.card_eq_zero,
          @Finset.filter_eq_empty_iff _ _ (Classical.decPred _) I_fin]
        intro w hw hnot_mem
        have hw_in : w ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
        exact hnot_mem ((cmInflatedSubgroup ιK).mul_mem (hin_le hw_in) hfrob_in)
      rw [hcard0, hp1, Nat.cast_zero, Int.cast_one, sub_self, mul_zero, zero_mul]
    · have hfrob_out : frob₀ ^ i ∉ cmInflatedSubgroup ιK := by
        rw [hnot_fix, hpow_sK, hpm1, neg_one_smul]
      have hcard_all : (frobOffCmSet ιK p i).card = primeInertiaOrder E p := by
        rw [hcard_off, hcard_I]
        have hfilt : @Finset.filter (E ≃ₐ[ℚ] E)
            (fun w ↦ w * frob₀ ^ i ∉ cmInflatedSubgroup ιK) (Classical.decPred _) I_fin =
            I_fin := by
          rw [@Finset.filter_eq_self _ _ (Classical.decPred _) I_fin]
          intro w hw hmem_prod
          have hw_in : w ∈ P₀.asIdeal.inertia (E ≃ₐ[ℚ] E) :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).2
          have hw_cm : w ∈ cmInflatedSubgroup ιK := hin_le hw_in
          have hf_cm := (cmInflatedSubgroup ιK).mul_mem
            ((cmInflatedSubgroup ιK).inv_mem hw_cm) hmem_prod
          rw [inv_mul_cancel_left] at hf_cm
          exact hfrob_out hf_cm
        rw [hfilt]
      rw [hcard_all, hpm1, Int.cast_neg, Int.cast_one]
      calc
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            (primeInertiaOrder E p : ℝ) =
          (2 * ((primeInertiaOrder E p : ℝ) / (primeInertiaOrder E p : ℝ))) *
            Real.log (p : ℝ) := by ring
        _ = (1 - -1) * Real.log (p : ℝ) := by
          rw [div_self he_pos.ne']
          ring

/-- Nonnegativity of `krQuadDensity D hD p i` for every prime `p` and exponent `i`. -/
theorem krQuadDensity_nonneg {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 ≤ krQuadDensity D hD p i := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [krQuadDensity_def]
  by_cases hdvd : p ∣ D
  · rw [ite_eq_left hdvd]
    exact hlog
  · rw [ite_eq_right hdvd]
    set ε : ℤ := jacobiSym (p : ℤ) D
    have hcast : ((p : ℤ) : ZMod D) = (p : ZMod D) := Int.cast_natCast p
    rw [← hcast, _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym D hD hodd (p : ℤ),
      Complex.intCast_re, ← Int.cast_pow]
    have hle1 : ε ^ i ≤ 1 := by
      change jacobiSym (p : ℤ) D ^ i ≤ 1
      rcases jacobiSym.trichotomy (p : ℤ) D with h0 | h1 | hm1
      · rw [h0]
        by_cases hi0 : i = 0
        · rw [hi0, pow_zero]
        · rw [zero_pow hi0]
          omega
      · rw [h1, one_pow]
      · rw [hm1]
        rcases neg_one_pow_eq_or ℤ i with hp1 | hpm1
        · rw [hp1]
        · rw [hpm1]
          omega
    have hsub_nn : 0 ≤ 1 - ((ε ^ i : ℤ) : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle1)
    exact mul_nonneg hsub_nn hlog

/-- **Closed `0`-Binder Ground Positivity at Discriminant `-3`**: evaluates
`krChebyshevDiff 3 hD3 3` above `Real.log 3 > 0`. -/
theorem krChebyshevDiff_three_pos :
    ∃ hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)),
      Odd 3 ∧ Real.log (3 : ℝ) ≤ krChebyshevDiff 3 hD3 3 ∧ 0 < krChebyshevDiff 3 hD3 3 := by
  have hmod4 : (-(3 : ℤ)) % 4 = 1 := by omega
  have hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨hmod4, Int.prime_three.squarefree.neg⟩)
  have hodd3 : Odd 3 := ⟨1, by norm_num⟩
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hle : Real.log (3 : ℝ) ≤ krChebyshevDiff 3 hD3 3 := by
    rw [krChebyshevDiff_def]
    have h3_mem : 3 ∈ (Finset.range 4).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_three⟩
    have hsum_p_nn : ∀ p ∈ (Finset.range 4).filter Nat.Prime,
        0 ≤ ∑ i ∈ Finset.Icc 1 3,
          if p ^ i ≤ 3 then krQuadDensity 3 hD3 p i else 0 := fun p hp ↦ by
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs
      · exact krQuadDensity_nonneg hD3 hodd3 hp_pr i
      · exact le_rfl
    have hp3_ge : Real.log (3 : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 3, if 3 ^ i ≤ 3 then krQuadDensity 3 hD3 3 i else 0 := by
      have h1_mem : 1 ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hi_nn : ∀ i ∈ Finset.Icc 1 3,
          0 ≤ (if 3 ^ i ≤ 3 then krQuadDensity 3 hD3 3 i else 0) := fun i _ ↦ by
        split_ifs
        · exact krQuadDensity_nonneg hD3 hodd3 Nat.prime_three i
        · exact le_rfl
      have hterm1 : (if 3 ^ 1 ≤ 3 then krQuadDensity 3 hD3 3 1 else 0) = Real.log (3 : ℝ) := by
        rw [ite_eq_left (by norm_num), krQuadDensity_of_dvd 3 hD3 (dvd_refl 3) 1]
        norm_num
      exact hterm1 ▸ Finset.single_le_sum hi_nn h1_mem
    exact le_trans hp3_ge (Finset.single_le_sum hsum_p_nn h3_mem)
  exact ⟨hD3, hodd3, hle, lt_of_lt_of_le hlog3_pos hle⟩

/-! ### 3. Full-CM Reflex Averaging, Abel Layer-Cake Identity, and Prime-Filter Splitting -/

/-- **Full-CM Reflex-Partner Averaging Identity**: averaging `frobeniusValuationSum` across
the full CM fixing subgroup `cmInflatedSubgroup ιK` collapses every off-CM Frobenius–inertia
coset to `krUniformFiniteJet`. -/
theorem jetAvg_cmInflatedSubgroup_eq_krUniformFiniteJet.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
      krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  obtain ⟨hD3, _⟩ := three_le_of_isFundamentalDiscr_neg_odd hD hodd
  have hdiscr_neg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  have hsub_eq : subSet (cmInflatedSubgroup ιK) = cmSet ιK := rfl
  rw [jetAvg_def, hsub_eq, krUniformFiniteJet_def]
  have hexpand : ∑ u ∈ cmSet ιK,
      frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u⁻¹ * σ)) =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ∑ σ ∈ frobOffCmSet ιK p i,
              ∑ u ∈ cmSet ιK,
                (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := by
    trans ∑ u ∈ cmSet ιK,
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ∑ σ ∈ frobOffCmSet ιK p i,
              (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [frobeniusValuationSum_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreidx : ∀ σ ∈ frobOffCmSet ιK p i,
      ∑ u ∈ cmSet ιK, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
        ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) := fun σ hσ ↦ by
    have hnot_cm : σ ∉ cmInflatedSubgroup ιK := (mem_frobOffCmSet ιK p i σ).mp hσ |>.2
    have href_mem : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
      (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_neg ιK
        (cmInflatedSubgroup ιK).one_mem σ).mpr hnot_cm
    refine Finset.sum_bij (fun u _ ↦ u⁻¹ * cmReflexPartner ιK 1 σ) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ heq ↦ ?_) (fun τ hτ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_cmSet]
      exact (cmInflatedSubgroup ιK).mul_mem
        ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK u).mp hu)) href_mem
    · have h1 := mul_right_cancel heq
      exact inv_injective h1
    · have hτ_mem : τ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK τ).mp hτ
      refine ⟨cmReflexPartner ιK 1 σ * τ⁻¹, ?_, ?_⟩
      · rw [mem_cmSet]
        exact (cmInflatedSubgroup ιK).mul_mem href_mem
          ((cmInflatedSubgroup ιK).inv_mem hτ_mem)
      · rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [Finset.sum_congr rfl hreidx, Finset.sum_const, nsmul_eq_mul,
    ← krLocalWhittakerWeight_eq_krQuadDensity hD hodd hdiscr ιK hp_pr i,
    krLocalWhittakerWeight_def]
  ring

private theorem nat_sub_eq_sum_Icc_indicator {K_ord q v : ℕ} (hq_pos : 0 < q) :
    (((K_ord / q - v : ℕ)) : ℝ) =
      ∑ k ∈ Finset.Icc (v + 1) K_ord, if q ≤ K_ord / k then (1 : ℝ) else 0 := by
  have hle_K : K_ord / q ≤ K_ord := Nat.div_le_self K_ord q
  have hfilt : (Finset.Icc (v + 1) K_ord).filter (fun k ↦ q ≤ K_ord / k) =
      Finset.Icc (v + 1) (K_ord / q) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, _⟩, hdiv⟩
      have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)
      have hmul : q * k ≤ K_ord := (Nat.le_div_iff_mul_le hk_pos).mp hdiv
      have hk_le : k ≤ K_ord / q := (Nat.le_div_iff_mul_le hq_pos).mpr
        (by rwa [mul_comm])
      exact ⟨hlo, hk_le⟩
    · rintro ⟨hlo, hk_le⟩
      have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)
      have hmul : k * q ≤ K_ord := (Nat.le_div_iff_mul_le hq_pos).mp hk_le
      have hdiv : q ≤ K_ord / k := (Nat.le_div_iff_mul_le hk_pos).mpr
        (by rwa [mul_comm])
      exact ⟨⟨hlo, le_trans hk_le hle_K⟩, hdiv⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    Nat.succ_sub_succ_eq_sub]

/-- **Abel / Layer-Cake Summation Identity**: whenever `1 ≤ ν σ` on `cmInflatedSubgroup ιK`,
`krUniformFiniteJet D hD ιK K_ord K_ord ν = krLayerCakeSum D hD ιK K_ord ν`. -/
theorem krUniformFiniteJet_eq_krLayerCakeSum.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    krUniformFiniteJet D hD ιK K_ord K_ord ν = krLayerCakeSum D hD ιK K_ord ν := by
  rw [krUniformFiniteJet_def, krLayerCakeSum_def]
  have hpull : ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
      ∑ i ∈ Finset.Icc 1 K_ord,
        krQuadDensity D hD p i *
          (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) =
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ τ ∈ cmSet ιK,
          ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
            ∑ i ∈ Finset.Icc 1 K_ord,
              krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) := by
    trans ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
      ∑ i ∈ Finset.Icc 1 K_ord,
        ((cmSet ιK).card : ℝ)⁻¹ *
          ∑ τ ∈ cmSet ιK, krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (krQuadDensity D hD p i), mul_assoc, Finset.mul_sum]
    · rw [Finset.mul_sum]
      trans ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
        ∑ τ ∈ cmSet ιK,
          ((cmSet ιK).card : ℝ)⁻¹ *
            ∑ i ∈ Finset.Icc 1 K_ord,
              krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.mul_sum]
  rw [hpull]
  refine congrArg _ (Finset.sum_congr rfl fun τ hτ ↦ ?_)
  by_cases hτ0 : ν τ = 0
  · have hτ1 : 1 ≤ ν τ := hν_pos τ ((mem_cmSet ιK τ).mp hτ)
    rw [hτ0] at hτ1
    exact absurd hτ1 (Nat.not_succ_le_zero 0)
  · have hterm : ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 K_ord,
          krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) =
        ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
          ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
            ∑ i ∈ Finset.Icc 1 K_ord,
              if p ^ i ≤ K_ord / k then krQuadDensity D hD p i else 0 := by
      trans ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 K_ord,
          ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
            if p ^ i ≤ K_ord / k then krQuadDensity D hD p i else 0
      · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
        have hq_pos : 0 < p ^ i := Nat.pow_pos hp_pos
        rw [nat_sub_eq_sum_Icc_indicator hq_pos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · exact mul_one _
        · exact mul_zero _
      · trans ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
          ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
            ∑ i ∈ Finset.Icc 1 K_ord,
              if p ^ i ≤ K_ord / k then krQuadDensity D hD p i else 0
        · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
    rw [hterm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set M := K_ord / k
    have hM_le : M ≤ K_ord := Nat.div_le_self K_ord k
    rw [krChebyshevDiff_def]
    have hsub_p : (Finset.range (M + 1)).filter Nat.Prime ⊆
        (Finset.range (K_ord + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub_p (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hpK, hp_notM⟩ := Finset.mem_sdiff.mp hp
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpK).2
      have hp_gt : M < p := by
        by_contra hle
        exact hp_notM (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩)
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hp_le_pow : p ≤ p ^ i := Nat.le_self_pow (Nat.ne_of_gt hi1) p
      rw [ite_eq_right (by omega)]
    · have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      have hsub_i : Finset.Icc 1 M ⊆ Finset.Icc 1 K_ord :=
        Finset.Icc_subset_Icc_right hM_le
      refine Finset.sum_subset_zero_on_sdiff hsub_i (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hiK, hi_notM⟩ := Finset.mem_sdiff.mp hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiK).1
      have hi_gt : M < i := by
        by_contra hle
        exact hi_notM (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
      have hi_le_pow : i ≤ p ^ i :=
        le_trans (le_of_lt i.lt_two_pow_self) (Nat.pow_le_pow_left hp2 i)
      rw [ite_eq_right (by omega)]

private theorem primeFilteredJetAvg_partition.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (G : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    primeFilteredJetAvg ιK G (fun p ↦ Nat.gcd p cond != 1) K_ord ν +
      primeFilteredJetAvg ιK G (fun p ↦ Nat.gcd p cond == 1) K_ord ν =
      jetAvg ιK G K_ord K_ord ν := by
  rw [primeFilteredJetAvg_def, primeFilteredJetAvg_def, jetAvg_def, ← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [frobeniusValuationSum_def]
  set P_all := (Finset.range (K_ord + 1)).filter Nat.Prime
  have hf_ram : (Finset.range (K_ord + 1)).filter
      (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true) =
      P_all.filter (fun p ↦ ¬ (Nat.gcd p cond = 1)) := by
    ext p
    simp only [P_all, Finset.mem_filter, bne_iff_ne, ne_eq, and_assoc]
  have hf_cop : (Finset.range (K_ord + 1)).filter
      (fun p ↦ p.Prime ∧ (Nat.gcd p cond == 1) = true) =
      P_all.filter (fun p ↦ Nat.gcd p cond = 1) := by
    ext p
    simp only [P_all, Finset.mem_filter, beq_iff_eq, and_assoc]
  rw [hf_ram, hf_cop, add_comm, Finset.sum_filter_add_sum_filter_not]
  rfl

/-- **Exact Ramified/Coprime Prime-Filter Decomposition**: for every subgroup `H_sub`,
`ramifiedSubgroupJetDiff + coprimeSubgroupJetDiff` equals
`jetAvg ιK H_sub K_ord K_ord ν - jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν`. -/
theorem ramified_add_coprime_jetDiff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν +
      coprimeSubgroupJetDiff ιK H_sub cond K_ord ν =
      jetAvg ιK H_sub K_ord K_ord ν -
        jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν := by
  have hH := primeFilteredJetAvg_partition ιK H_sub cond K_ord ν
  have hCM := primeFilteredJetAvg_partition ιK (cmInflatedSubgroup ιK) cond K_ord ν
  rw [ramifiedSubgroupJetDiff_def, coprimeSubgroupJetDiff_def]
  linarith [hH, hCM]

/-- **Main Theorem (`CmReflexEquivar`)**: full-CM Kudla–Rapoport identity
`jetAvg(Φ_K) = krLayerCakeSum`, quadratic degree lower bound `2 ≤ Module.finrank ℚ E`,
primitive character witness `(quadChar D hD).IsPrimitive` (`3 ≤ D`), and exact prime-filter
split `jetAvg(H_sub) - krLayerCakeSum = ramifiedSubgroupJetDiff + coprimeSubgroupJetDiff`.
-/
theorem jetAvg_sub_krLayerCakeSum_eq_ramified_add_coprime.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ))
    (ιK : K →ₐ[ℚ] E) (_hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (_hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (cond K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (_hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    3 ≤ D ∧
      2 ≤ Module.finrank ℚ E ∧
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      (_root_.UnitaryShimura.quadChar D hD).IsPrimitive) ∧
      jetAvg ιK H_sub K_ord K_ord ν - krLayerCakeSum D hD ιK K_ord ν =
        ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν +
          coprimeSubgroupJetDiff ιK H_sub cond K_ord ν := by
  obtain ⟨hD3, _⟩ := three_le_of_isFundamentalDiscr_neg_odd hD hodd
  have hdiscr_neg : NumberField.discr K < 0 := by
    rw [hdiscr]
    omega
  have hc_ne : cmConjAut E ≠ 1 := (two_le_finrank_of_cmUnramified _hunram).1
  have hdeg2 : 2 ≤ Module.finrank ℚ E := by
    by_contra hlt
    by_cases h1 : Module.finrank ℚ E = 1
    · have hcard1 : Nat.card (E ≃ₐ[ℚ] E) = 1 := by
        rw [IsGalois.card_aut_eq_finrank ℚ E]
        exact h1
      have hsub : Subsingleton (E ≃ₐ[ℚ] E) := (Nat.card_eq_one_iff_unique.mp hcard1).1
      exact hc_ne (hsub.elim (cmConjAut E) 1)
    · have hsub_pos : 1 ≤ (subSet H_sub).card := subSet_pos H_sub
      have hcm_le : (subSet H_sub).card ≤ (cmSet ιK).card := (card_cm_mul ιK _hH_sub).1
      have htwo := (two_card_cm hdiscr_neg ιK).2
      have hge2 : 2 ≤ Module.finrank ℚ E := by omega
      exact hlt hge2
  have hprim :
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      (_root_.UnitaryShimura.quadChar D hD).IsPrimitive) :=
    _root_.UnitaryShimura.quadChar_isPrimitive D hD
  have hcm_avg : jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν =
      krLayerCakeSum D hD ιK K_ord ν :=
    (jetAvg_cmInflatedSubgroup_eq_krUniformFiniteJet hD hodd hdiscr ιK K_ord K_ord ν).trans
      (krUniformFiniteJet_eq_krLayerCakeSum D hD ιK K_ord _hν_pos)
  have hpart := ramified_add_coprime_jetDiff ιK H_sub cond K_ord ν
  refine ⟨hD3, hdeg2, hprim, ?_⟩
  linarith [hcm_avg, hpart]

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexEquivar
