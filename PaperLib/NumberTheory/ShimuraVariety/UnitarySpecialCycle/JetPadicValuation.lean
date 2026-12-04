/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.MobiusCycleInversion
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CycleHeightDeconvolution

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-to-Global Kudla–Rapoport Finite Valuations for CM-Point Jet Evaluation

Develops the non-archimedean finite-place `p`-adic valuation lower bounds for CM-point jet
evaluation and Kudla–Rapoport special-cycle restriction maps on integral unitary modular forms at
inert primes, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Local-to-Global Inert-Prime Kudla–Rapoport Valuations and Additivity**:
   defines the pure inert-prime `p`-adic jet valuation multiplicity `inertPrimeJetOrder`, the
   placewise Serre–Tate Frobenius valuation `localPrimeJetVal`, the uniform Kudla–Rapoport local
   contribution `localKrUniformJet`, and the prime-subset sum `primeSubsetJetVal`. Proves exact
   disjoint-union additivity, exact local-to-global decompositions of `frobeniusValuationSum` and
   `krUniformFiniteJet`, vanishing at split primes, exact evaluation
   `localPrimeJetVal = inertPrimeJetOrder * log p` at inert primes with constant cutoff, the
   inert-prime `p`-adic lower bound for arbitrary bounded cutoff profiles `ν ≤ ν_max`, global
   inert/ramified splitting, and multi-factor pairwise-coprime additivity of `krInertFiniteDegree`.
2. **Galois-Orbit Averaging Invariance over CM Reflex Subgroups**:
   proves left-translation invariance of `jetAvg` on arbitrary subgroups `H_sub`, nested
   subgroup-tower averaging invariance (`H₁ ≤ H₂`), collapse to `frobeniusValuationSum` for
   `H_sub`-invariant profiles, left-translation and abelian reflex-shear invariance of
   `cmAvgJetMult` and `localKrUniformJet`, monotonicity in `K_ord` and antitonicity in `ν`, the
   global inert-prime CM-orbit `p`-adic valuation lower bound on `jetAvg`, and stabilized
   full-CM-orbit matching with `krUniformFiniteJet`.
3. **Möbius Inversion and Prime-Power Comparison Bounds**:
   bridges the local inert Whittaker sum in `LocalInertWhittaker` directly to the valuation-weighted
   Kudla–Rapoport multiplicity `krLocalValuationMult` in `MobiusCycleInversion`, proves the
   prime-power trichotomy ordering `inert ≤ ramified ≤ split` and dominance by
   `krInertFiniteDegree = localHermitianDensityDeriv`, proves strict prime-power lower bounds on
   double-deconvolved inert `bhkryPrimitiveFiniteHeight`, and recovers `Real.log m` by summing
   Möbius-deconvolved local valuations across `m.primeFactors`.
4. **Arithmetic BHKRY Synthesis for Inert-Prime CM-Jet Heights**:
   proves finite CM-orbit additivity of `primitiveCMArithHeight` and packages the inert prime-power
   lower bound, local Siegel–Eisenstein central-derivative jump limit, exponential finite-`y`
   envelope, and composite vanishing for `primitiveCMJetHeight`.

## Main definitions

* `inertPrimeJetOrder`: inert-prime `p`-adic jet valuation order
  `∑_{1 ≤ i ≤ N_cut, Odd i} 2 * (K_ord / p^i - ν₀)`.
* `localPrimeJetVal`, `localKrUniformJet`, `primeSubsetJetVal`: placewise Serre–Tate Frobenius jet
  valuation, uniform Kudla–Rapoport prime contribution, and prime-subset valuation sum.

## Main results

* `primeSubsetJetVal_union`, `frobeniusValuationSum_eq_primeSubsetJetVal`,
  `krUniformFiniteJet_eq_sum_localKrUniformJet`, `localPrimeJetVal_eq_inert_order_mul_log`,
  `localPrimeJetVal_ge_inert_order_mul_log`, `frobeniusValuationSum_inert_ramified_split`,
  `krInertFiniteDegree_prod_pairwise_coprime`, `sum_inert_subset_le_krInertFiniteDegree`.
* `jetAvg_shift_inv`, `jetAvg_tower_avg_eq`, `jetAvg_eq_frobeniusValuationSum_of_invariant`,
  `cmAvgJetMult_shift_inv`, `localKrUniformJet_shift_inv`, `cmAvgJetMult_reflex_shear_inv`,
  `jetAvg_mono_and_anti`, `sum_inert_order_log_le_jetAvg`,
  `jetAvg_cmInflated_stabilized_and_inert_lower`.
* `sum_Icc_krLocalWhittakerWeight_eq_two_mul_krLocalValuationMult_log`,
  `krLocalValuationMult_prime_pow_comparison`,
  `krLocalValuationMult_inert_log_le_krInertFiniteDegree`,
  `prime_pow_lt_bhkryPrimitiveFiniteHeight_inert`,
  `sum_mobiusDeconv_krLocalValuationMult_log_eq_log`.
* `primitiveCMArithHeight_sum_cmCycles`,
  `primitiveCMJetHeight_inert_prime_pow_lower_and_limit`.

## References

* B. H. Gross, *On canonical and quasi-canonical liftings*, Invent. Math. **84** (1986), 321–326.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Cycles on Siegel threefolds and derivatives of Eisenstein series*,
  Forum Math. **12** (2000), 299–346.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* B. Howard, *Complex multiplication cycles and Kudla–Rapoport divisors*, Ann. of Math. (2) **176**
  (2012), no. 2, 1097–1171.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Kudla-Rapoport, p-adic valuation, CM jet evaluation, inert prime, reflex subgroup, Galois orbit,
Möbius inversion, BHKRY height identity, unitary Shimura variety
-/

public noncomputable section

open Filter Finset NumberField
open PaperLib.LocalWhittakerInversion
open PaperLib.CycleHeightDeconvolution
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
open scoped ArithmeticFunction.Moebius BigOperators NumberField Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetPadicValuation

/-! ### 1. Local-to-Global Inert-Prime Kudla–Rapoport Valuations and Additivity -/

section LocalGlobalInertValuation

/-- Inert-prime `p`-adic jet valuation multiplicity order summed over odd prime-power exponents
`1 ≤ i ≤ N_cut`: `∑_{1 ≤ i ≤ N_cut, Odd i} 2 * (K_ord / p ^ i - ν₀)`. -/
@[expose]
def inertPrimeJetOrder (p N_cut K_ord ν₀ : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 N_cut, if Odd i then 2 * (K_ord / p ^ i - ν₀) else 0

/-- Base vanishing of `inertPrimeJetOrder` at cutoff `N_cut = 0`. -/
@[simp]
theorem inertPrimeJetOrder_zero_cut (p K_ord ν₀ : ℕ) :
    inertPrimeJetOrder p 0 K_ord ν₀ = 0 := by
  simp [inertPrimeJetOrder]

/-- Base vanishing of `inertPrimeJetOrder` at jet order `K_ord = 0`. -/
@[simp]
theorem inertPrimeJetOrder_zero_ord (p N_cut ν₀ : ℕ) :
    inertPrimeJetOrder p N_cut 0 ν₀ = 0 := by
  simp [inertPrimeJetOrder]

/-- Monotonicity of `inertPrimeJetOrder` in the prime-power cutoff `N_cut`. -/
theorem inertPrimeJetOrder_mono_cut (p : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (K_ord ν₀ : ℕ) :
    inertPrimeJetOrder p N₁ K_ord ν₀ ≤ inertPrimeJetOrder p N₂ K_ord ν₀ := by
  unfold inertPrimeJetOrder
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hN)

/-- Monotonicity of `inertPrimeJetOrder` in `K_ord` and antitonicity in the vanishing cutoff `ν₀`.
-/
theorem inertPrimeJetOrder_mono_and_anti (p N_cut : ℕ) {K₁ K₂ ν₁ ν₂ : ℕ}
    (hK : K₁ ≤ K₂) (hν : ν₁ ≤ ν₂) :
    inertPrimeJetOrder p N_cut K₁ ν₂ ≤ inertPrimeJetOrder p N_cut K₂ ν₂ ∧
      inertPrimeJetOrder p N_cut K₂ ν₂ ≤ inertPrimeJetOrder p N_cut K₂ ν₁ := by
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · split_ifs
    · exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (Nat.div_le_div_right hK) ν₂)
    · exact le_rfl
  · split_ifs
    · exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hν _)
    · exact le_rfl

/-- Leading `i = 1` lower bound: for every `1 ≤ N_cut`,
`2 * (K_ord / p - ν₀) ≤ inertPrimeJetOrder p N_cut K_ord ν₀`. -/
theorem two_mul_div_sub_le_inertPrimeJetOrder (p : ℕ) {N_cut : ℕ} (hN : 1 ≤ N_cut)
    (K_ord ν₀ : ℕ) :
    2 * (K_ord / p - ν₀) ≤ inertPrimeJetOrder p N_cut K_ord ν₀ := by
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N_cut := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hle := Finset.single_le_sum
    (f := fun i : ℕ ↦ if Odd i then 2 * (K_ord / p ^ i - ν₀) else 0)
    (fun _ _ ↦ Nat.zero_le _) h1_mem
  simpa [inertPrimeJetOrder, pow_one] using hle

/-- Exact real-cast weighted identity connecting `inertPrimeJetOrder` to the parity-weighted
logarithmic exponent sum `∑_{1 ≤ i ≤ N_cut} (1 - (-1)^i) * log p * (K_ord / p^i - ν₀)`. -/
theorem inertPrimeJetOrder_cast_mul_log (p N_cut K_ord ν₀ : ℕ) :
    (inertPrimeJetOrder p N_cut K_ord ν₀ : ℝ) * Real.log (p : ℝ) =
      ∑ i ∈ Finset.Icc 1 N_cut,
        (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
  rw [inertPrimeJetOrder, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.even_or_odd i with hev | hodd
  · have hnot : ¬ Odd i := Nat.not_odd_iff_even.mpr hev
    simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_mul, hev.neg_one_pow]
    ring
  · simp only [hodd, ↓reduceIte, hodd.neg_one_pow]
    push_cast
    ring

/-- **Cutoff Stabilization of `inertPrimeJetOrder`**: for any prime `p`, positive vanishing cutoff
`1 ≤ ν₀`, and `K_ord ≤ N_cut * ν₀`, `inertPrimeJetOrder` stabilizes identically at `N_cut = K_ord`.
-/
theorem inertPrimeJetOrder_stabilize {p N_cut K_ord ν₀ : ℕ} (hp : p.Prime)
    (hν₀ : 1 ≤ ν₀) (hcut : K_ord ≤ N_cut * ν₀) :
    inertPrimeJetOrder p N_cut K_ord ν₀ = inertPrimeJetOrder p K_ord K_ord ν₀ := by
  have hred : ∀ {M : ℕ}, min N_cut K_ord ≤ M →
      inertPrimeJetOrder p M K_ord ν₀ = inertPrimeJetOrder p (min N_cut K_ord) K_ord ν₀ := by
    intro M hM
    unfold inertPrimeJetOrder
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun i hi hni ↦ ?_).symm
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hgt : min N_cut K_ord < i := by
      by_contra hle
      exact hni (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
    have hsub := (div_prime_pow_lt_of_gt_min hν₀ hcut hp hi1 (Or.inr hgt)).2
    simp [hsub]
  exact (hred (min_le_left N_cut K_ord)).trans (hred (min_le_right N_cut K_ord)).symm

/-- Placewise Serre–Tate Frobenius–inertia valuation contribution at a single rational prime `p`,
truncation `N_cut`, jet order `K_ord`, and cutoff profile `ν : (E ≃ₐ[ℚ] E) → ℕ`. -/
@[expose]
def localPrimeJetVal.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
    ∑ i ∈ Finset.Icc 1 N_cut,
      ∑ σ ∈ frobOffCmSet ιK p i,
        (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- Placewise uniform Kudla–Rapoport jet contribution at a single rational prime `p`, combining
`krQuadDensity D hD p i` with the full-CM-averaged multiplicity `cmAvgJetMult`. -/
@[expose]
def localKrUniformJet.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (p N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N_cut, krQuadDensity D hD p i * cmAvgJetMult ιK p i K_ord ν

/-- Prime-subset Serre–Tate jet valuation sum `∑_{p ∈ S} localPrimeJetVal ιK p N_cut K_ord ν`. -/
@[expose]
def primeSubsetJetVal.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (S : Finset ℕ) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ p ∈ S, localPrimeJetVal ιK p N_cut K_ord ν

/-- Base vanishing of `localPrimeJetVal` at cutoff `N_cut = 0`. -/
@[simp]
theorem localPrimeJetVal_zero_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    localPrimeJetVal ιK p 0 K_ord ν = 0 := by
  simp [localPrimeJetVal]

/-- Base vanishing of `localKrUniformJet` at cutoff `N_cut = 0`. -/
@[simp]
theorem localKrUniformJet_zero_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (p K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    localKrUniformJet D hD ιK p 0 K_ord ν = 0 := by
  simp [localKrUniformJet]

/-- Empty-set vanishing of `primeSubsetJetVal`. -/
@[simp]
theorem primeSubsetJetVal_empty.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    primeSubsetJetVal ιK ∅ N_cut K_ord ν = 0 := by
  simp [primeSubsetJetVal]

/-- Nonnegativity of `localPrimeJetVal` at every `1 ≤ p`. -/
theorem localPrimeJetVal_nonneg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : 1 ≤ p) (N_cut K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ localPrimeJetVal ιK p N_cut K_ord ν := by
  unfold localPrimeJetVal
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  have hc : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) hlog
  exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Nonnegativity of `localKrUniformJet` at every `1 ≤ p`. -/
theorem localKrUniformJet_nonneg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : 1 ≤ p) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ localKrUniformJet D hD ιK p N_cut K_ord ν := by
  unfold localKrUniformJet
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (KudlaRapoportMultiplicity.krQuadDensity_nonneg D hD hp i)
      (cmAvgJetMult_nonneg ιK p i K_ord ν)

/-- Monotonicity of `localPrimeJetVal` in `K_ord` and antitonicity in `ν` on
`cmInflatedSubgroup ιK` for an imaginary quadratic subfield `NumberField.discr K < 0`. -/
theorem localPrimeJetVal_mono_and_anti.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E) {p : ℕ} (hp : 1 ≤ p) (N_cut : ℕ)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    localPrimeJetVal ιK p N_cut K₁ ν₂ ≤ localPrimeJetVal ιK p N_cut K₂ ν₂ ∧
      localPrimeJetVal ιK p N_cut K₂ ν₂ ≤ localPrimeJetVal ιK p N_cut K₂ ν₁ := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  have hc : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) hlog
  refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun σ _ ↦
      Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.div_le_div_right hK) _)) hc,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun σ hσ ↦ ?_) hc⟩
  have hmem : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
    (mem_cmSet ιK _).mp (reflexPartner_mem_cmSet_of_offCm hneg ιK hσ)
  exact Nat.cast_le.mpr (Nat.sub_le_sub_left (hν _ hmem) _)

/-- Exact disjoint-union additivity of `primeSubsetJetVal` over finite sets of primes. -/
theorem primeSubsetJetVal_union.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    primeSubsetJetVal ιK (S₁ ∪ S₂) N_cut K_ord ν =
      primeSubsetJetVal ιK S₁ N_cut K_ord ν + primeSubsetJetVal ιK S₂ N_cut K_ord ν := by
  classical
  simpa only [primeSubsetJetVal] using Finset.sum_union hdisj

/-- **Exact Local-to-Global Decomposition of `frobeniusValuationSum`**: expresses
`frobeniusValuationSum ιK N_cut K_ord ν` as the prime-subset sum `primeSubsetJetVal` over all
primes `p ≤ N_cut`. -/
theorem frobeniusValuationSum_eq_primeSubsetJetVal.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    frobeniusValuationSum ιK N_cut K_ord ν =
      primeSubsetJetVal ιK ((Finset.range (N_cut + 1)).filter Nat.Prime) N_cut K_ord ν := by
  rw [frobeniusValuationSum_def, primeSubsetJetVal]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold localPrimeJetVal
  congr 1

/-- **Exact Local-to-Global Decomposition of `krUniformFiniteJet`**: expresses
`krUniformFiniteJet` as the sum of `localKrUniformJet` over all primes `p ≤ N_cut`. -/
theorem krUniformFiniteJet_eq_sum_localKrUniformJet.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        localKrUniformJet D hD ιK p N_cut K_ord ν :=
  krUniformFiniteJet_eq_sum_cmAvgJetMult D hD ιK N_cut K_ord ν

/-- **Split-Prime Vanishing of Local Jet Valuations**: at every rational prime `p ∤ D` that splits
in `K / ℚ` (`quadChar D hD (p : ZMod D) = 1`), both `localPrimeJetVal` and `localKrUniformJet`
vanish identically. -/
theorem localPrimeJetVal_eq_zero_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    localPrimeJetVal ιK p N_cut K_ord ν = 0 ∧
      localKrUniformJet D hD ιK p N_cut K_ord ν = 0 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  refine ⟨?_, ?_⟩
  · unfold localPrimeJetVal
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [(frobOffCmSet_eq_empty_of_split hD hodd hdiscr ιK hp i hndvd hsplit).1, Finset.sum_empty]
  · unfold localKrUniformJet
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hq : krQuadDensity D hD p i = 0 := by
      have h0 : krQuadDensity D hD p i =
          if p ∣ D then Real.log (p : ℝ)
          else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) *
            Real.log (p : ℝ) := rfl
      rw [h0]
      simp only [hndvd, ↓reduceIte, hsplit, Complex.one_re, one_pow, sub_self, zero_mul]
    rw [hq, zero_mul]

/-- **Exact Inert-Prime Local Jet Valuation Identity**: at an inert prime `p ∤ D`
(`quadChar D hD p = -1`) in an abelian CM extension `E / ℚ`, whenever `ν ≡ ν₀` on
`cmInflatedSubgroup ιK`, both `localPrimeJetVal` and `localKrUniformJet` equal
`(inertPrimeJetOrder p N_cut K_ord ν₀ : ℝ) * Real.log p`. -/
theorem localPrimeJetVal_eq_inert_order_mul_log.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (N_cut K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    localPrimeJetVal ιK p N_cut K_ord ν =
        (inertPrimeJetOrder p N_cut K_ord ν₀ : ℝ) * Real.log (p : ℝ) ∧
      localKrUniformJet D hD ιK p N_cut K_ord ν =
        (inertPrimeJetOrder p N_cut K_ord ν₀ : ℝ) * Real.log (p : ℝ) := by
  have hneg : NumberField.discr K < 0 := (discr_neg_of_fundamental hD hdiscr).2
  have hwt : ∀ i ∈ Finset.Icc 1 N_cut,
      krLocalWhittakerWeight ιK p i = (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ) ∧
        krQuadDensity D hD p i = (1 - (-1 : ℝ) ^ i) * Real.log (p : ℝ) := fun i hi ↦ by
    have h1 := (krLocalWhittakerWeight_eq_of_inert hD hodd hdiscr ιK hp
      (Finset.mem_Icc.mp hi).1 hndvd hinert).1
    exact ⟨h1, krQuadDensity_of_inert hD i hndvd hinert⟩
  refine ⟨?_, ?_⟩
  · rw [localPrimeJetVal, Finset.mul_sum, inertPrimeJetOrder_cast_mul_log]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hconst :
        ∑ σ ∈ frobOffCmSet ιK p i, (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
          ((frobOffCmSet ιK p i).card : ℝ) * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
      have hpt : ∀ σ ∈ frobOffCmSet ιK p i,
          (((K_ord / p ^ i - ν (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
            (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := fun σ hσ ↦ by
        rw [hν _ ((mem_cmSet ιK _).mp (reflexPartner_mem_cmSet_of_offCm hneg ιK hσ))]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← mul_assoc]
    change krLocalWhittakerWeight ιK p i * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) = _
    rw [(hwt i hi).1]
  · rw [localKrUniformJet, inertPrimeJetOrder_cast_mul_log]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hwt i hi).2, cmAvgJetMult_const ιK p i K_ord ν₀ hν]

/-- **Local Inert-Prime `p`-Adic Valuation Lower Bound**: at any inert prime `p ∤ D`
(`quadChar D hD p = -1`) in an abelian CM extension `E / ℚ`, if the vanishing cutoff profile `ν`
is bounded above by `ν_max` on `cmInflatedSubgroup ιK`, then both `localPrimeJetVal` and
`localKrUniformJet` are bounded below by `(inertPrimeJetOrder p N_cut K_ord ν_max) * log p`. -/
theorem localPrimeJetVal_ge_inert_order_mul_log.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (N_cut K_ord ν_max : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max) :
    (inertPrimeJetOrder p N_cut K_ord ν_max : ℝ) * Real.log (p : ℝ) ≤
        localPrimeJetVal ιK p N_cut K_ord ν ∧
      (inertPrimeJetOrder p N_cut K_ord ν_max : ℝ) * Real.log (p : ℝ) ≤
        localKrUniformJet D hD ιK p N_cut K_ord ν := by
  have hneg : NumberField.discr K < 0 := (discr_neg_of_fundamental hD hdiscr).2
  obtain ⟨heq_loc, heq_uni⟩ :=
    localPrimeJetVal_eq_inert_order_mul_log hD hodd hdiscr ιK hp hndvd hinert N_cut K_ord ν_max
      (ν := fun _ ↦ ν_max) (fun _ _ ↦ rfl)
  refine ⟨heq_loc ▸ (localPrimeJetVal_mono_and_anti hneg ιK hp.one_le N_cut le_rfl hν).2, ?_⟩
  rw [← heq_uni]
  unfold localKrUniformJet
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (cmAvgJetMult_mono_and_anti ιK p i le_rfl hν).2
    (KudlaRapoportMultiplicity.krQuadDensity_nonneg D hD hp.one_le i)

/-- **Global Inert–Ramified Decomposition of `frobeniusValuationSum`**: across all primes
`p ≤ N_cut`, split primes contribute `0` identically, so `frobeniusValuationSum` decomposes as the
exact sum of its inert-prime and ramified-prime (`p ∣ D`) components. -/
theorem frobeniusValuationSum_inert_ramified_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    let P_all := (Finset.range (N_cut + 1)).filter Nat.Prime
    let P_ram := P_all.filter (fun p ↦ p ∣ D)
    let P_inert := P_all.filter (fun p ↦ ¬ (p ∣ D) ∧
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    frobeniusValuationSum ιK N_cut K_ord ν =
      primeSubsetJetVal ιK P_inert N_cut K_ord ν + primeSubsetJetVal ιK P_ram N_cut K_ord ν := by
  classical
  dsimp only
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  set P_all := (Finset.range (N_cut + 1)).filter Nat.Prime
  set P_ram := P_all.filter (fun p ↦ p ∣ D)
  set P_inert := P_all.filter (fun p ↦ ¬ (p ∣ D) ∧
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
  have hdisj : Disjoint P_inert P_ram := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2
  have hsub : P_inert ∪ P_ram ⊆ P_all :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [frobeniusValuationSum_eq_primeSubsetJetVal, ← primeSubsetJetVal_union ιK hdisj]
  unfold primeSubsetJetVal
  symm
  refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hndvd : ¬ (p ∣ D) := fun hdvd ↦
    hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hdvd⟩))
  have hne_inert : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ -1 := fun hin ↦
    hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hndvd, hin⟩))
  have htri := quadChar_prime_trichotomy hD hpr
  have hsplit : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 := by
    rcases htri with hram | hsp | hin
    · exact absurd hram hndvd
    · exact hsp.2
    · exact absurd hin.2 hne_inert
  exact (localPrimeJetVal_eq_zero_of_split hD hodd hdiscr ιK hpr hndvd hsplit N_cut K_ord ν).1

/-- **Multi-Factor Pairwise-Coprime Local-to-Global Additivity of `krInertFiniteDegree`**: for any
finite family of pairwise coprime positive integers `m : ι → ℕ`,
`krInertFiniteDegree (∏ i ∈ S, m i) = ∑ i ∈ S, krInertFiniteDegree (m i)`. -/
theorem krInertFiniteDegree_prod_pairwise_coprime {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    (hpos : ∀ i ∈ S, m i ≠ 0)
    (hcop : (S : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) :
    krInertFiniteDegree (∏ i ∈ S, m i) = ∑ i ∈ S, krInertFiniteDegree (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [krInertFiniteDegree_one]
  | @insert a s ha ih =>
    have hpos_a : m a ≠ 0 := hpos a (Finset.mem_insert_self a s)
    have hpos_s : ∀ i ∈ s, m i ≠ 0 := fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, m i ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos_s
    have hcop_s : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hcop_as : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    change krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) (m a * ∏ i ∈ s, m i) =
      krInertFiniteDegree (m a) + ∑ i ∈ s, krInertFiniteDegree (m i)
    rw [krFiniteDegree_mul_coprime _ hpos_a hprod_ne hcop_as, ← ih hpos_s hcop_s]
    rfl

/-- **Subset Lower Bound on Inert Kudla–Rapoport Finite Degrees**: for every `m ≥ 1` and every
subset `S ⊆ m.primeFactors`, summing the local Siegel–Eisenstein central derivatives
`localHermitianDensityDeriv p (v_p(m))` over `p ∈ S` is bounded above by `krInertFiniteDegree m`.
-/
theorem sum_inert_subset_le_krInertFiniteDegree {m : ℕ} {S : Finset ℕ}
    (hS : S ⊆ m.primeFactors) :
    ∑ p ∈ S, localHermitianDensityDeriv p (m.factorization p) ≤ krInertFiniteDegree m := by
  rw [krInertFiniteDegree_eq_sum_localHermitianDensityDeriv]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [localHermitianDensityDeriv_eq_log_mul_krInertMult hpr.pos]
  exact mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hpr.one_le)) (Nat.cast_nonneg _)

end LocalGlobalInertValuation

/-! ### 2. Galois-Orbit Averaging Invariance over CM Reflex Subgroups -/

section GaloisOrbitInvariance

private theorem sum_subSet_mul_right_eq.{u, v} {G : Type u} {M : Type v} [Group G] [Finite G]
    [AddCommMonoid M] (H : Subgroup G) {h : G} (hh : h ∈ H) (f : G → M) :
    ∑ u ∈ subSet H, f (u * h) = ∑ u ∈ subSet H, f u := by
  refine Finset.sum_bij (fun u _ ↦ u * h) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u hu
    exact (mem_subSet H _).mpr (H.mul_mem ((mem_subSet H u).mp hu) hh)
  · intro u₁ _ u₂ _ heq
    exact mul_right_cancel heq
  · intro w hw
    exact ⟨w * h⁻¹, (mem_subSet H _).mpr (H.mul_mem ((mem_subSet H w).mp hw) (H.inv_mem hh)),
      inv_mul_cancel_right w h⟩

private theorem sum_subSet_mul_left_eq.{u, v} {G : Type u} {M : Type v} [Group G] [Finite G]
    [AddCommMonoid M] (H : Subgroup G) {h : G} (hh : h ∈ H) (f : G → M) :
    ∑ u ∈ subSet H, f (h * u) = ∑ u ∈ subSet H, f u := by
  refine Finset.sum_bij (fun u _ ↦ h * u) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u hu
    exact (mem_subSet H _).mpr (H.mul_mem hh ((mem_subSet H u).mp hu))
  · intro u₁ _ u₂ _ heq
    exact mul_left_cancel heq
  · intro w hw
    exact ⟨h⁻¹ * w, (mem_subSet H _).mpr (H.mul_mem (H.inv_mem hh) ((mem_subSet H w).mp hw)),
      mul_inv_cancel_left h w⟩

/-- **Galois-Orbit Left-Translation Invariance of `jetAvg`**: for any subgroup
`H_sub : Subgroup (E ≃ₐ[ℚ] E)` and any element `h ∈ H_sub`, translating the jet cutoff profile `ν`
by `h⁻¹` leaves `jetAvg ιK H_sub N_cut K_ord ν` strictly invariant. -/
theorem jetAvg_shift_inv.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) {h : E ≃ₐ[ℚ] E} (hh : h ∈ H_sub) :
    jetAvg ιK H_sub N_cut K_ord (fun σ ↦ ν (h⁻¹ * σ)) =
      jetAvg ιK H_sub N_cut K_ord ν := by
  rw [jetAvg_def, jetAvg_def]
  refine congrArg _ ?_
  have hcongr :
      ∑ u ∈ subSet H_sub, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (h⁻¹ * (u⁻¹ * σ))) =
        ∑ u ∈ subSet H_sub, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν ((u * h)⁻¹ * σ)) := by
    refine Finset.sum_congr rfl fun u _ ↦ congrArg _ (funext fun σ ↦ ?_)
    rw [mul_inv_rev, mul_assoc]
  rw [hcongr]
  exact sum_subSet_mul_right_eq H_sub hh
    (fun u ↦ frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u⁻¹ * σ)))

/-- **Nested Subgroup-Tower Orbit Averaging Invariance**: for any nested subgroups
`H₁ ≤ H₂ ≤ (E ≃ₐ[ℚ] E)`, averaging `jetAvg ιK H₁` over translates `g ∈ subSet H₂` equals
`jetAvg ιK H₂` identically. -/
theorem jetAvg_tower_avg_eq.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {H₁ H₂ : Subgroup (E ≃ₐ[ℚ] E)} (h12 : H₁ ≤ H₂)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ((subSet H₂).card : ℝ)⁻¹ *
        ∑ g ∈ subSet H₂, jetAvg ιK H₁ N_cut K_ord (fun σ ↦ ν (g⁻¹ * σ)) =
      jetAvg ιK H₂ N_cut K_ord ν := by
  have hcard1 : (0 : ℝ) < ((subSet H₁).card : ℝ) := Nat.cast_pos.mpr (subSet_pos H₁)
  simp_rw [jetAvg_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ u ∈ subSet H₁,
      ∑ g ∈ subSet H₂, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (g⁻¹ * (u⁻¹ * σ))) =
        ∑ w ∈ subSet H₂, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (w⁻¹ * σ)) := by
    intro u hu
    have hu2 : u ∈ H₂ := h12 ((mem_subSet H₁ u).mp hu)
    have hcongr :
        ∑ g ∈ subSet H₂, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (g⁻¹ * (u⁻¹ * σ))) =
          ∑ g ∈ subSet H₂, frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν ((u * g)⁻¹ * σ)) := by
      refine Finset.sum_congr rfl fun g _ ↦ congrArg _ (funext fun σ ↦ ?_)
      rw [mul_inv_rev, mul_assoc]
    rw [hcongr]
    exact sum_subSet_mul_left_eq H₂ hu2
      (fun w ↦ frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (w⁻¹ * σ)))
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard1.ne']

/-- **Collapse of `jetAvg` for `H_sub`-Invariant Cutoff Profiles**: if `ν` is left `H_sub`-invariant
on `cmInflatedSubgroup ιK`, then `jetAvg ιK H_sub N_cut K_ord ν` equals
`frobeniusValuationSum ιK N_cut K_ord ν`. -/
theorem jetAvg_eq_frobeniusValuationSum_of_invariant.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (N_cut K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hinv : ∀ h ∈ H_sub, ∀ τ ∈ cmInflatedSubgroup ιK, ν (h⁻¹ * τ) = ν τ) :
    jetAvg ιK H_sub N_cut K_ord ν = frobeniusValuationSum ιK N_cut K_ord ν := by
  have hcard : (0 : ℝ) < ((subSet H_sub).card : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  rw [jetAvg_def]
  have hterm : ∀ u ∈ subSet H_sub,
      frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u⁻¹ * σ)) =
        frobeniusValuationSum ιK N_cut K_ord ν := fun u hu ↦ by
    have hu_mem : u ∈ H_sub := (mem_subSet H_sub u).mp hu
    rw [frobeniusValuationSum_def, frobeniusValuationSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun σ hσ ↦ ?_)
    have hnot : σ ∉ cmInflatedSubgroup ιK :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2
    have href : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
      (cmReflexPartner_mem_cmInflatedSubgroup_iff hneg ιK (cmInflatedSubgroup ιK).one_mem σ).mpr
        hnot
    rw [hinv u hu_mem _ href]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- **Left-Translation Invariance of `cmAvgJetMult`** under any element
`h ∈ cmInflatedSubgroup ιK`. -/
theorem cmAvgJetMult_shift_inv.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {h : E ≃ₐ[ℚ] E} (hh : h ∈ cmInflatedSubgroup ιK) :
    cmAvgJetMult ιK p i K_ord (fun τ ↦ ν (h * τ)) = cmAvgJetMult ιK p i K_ord ν := by
  rw [cmAvgJetMult_def, cmAvgJetMult_def, ← subSet_cmInflated_eq_cmSet ιK]
  exact congrArg _ (sum_subSet_mul_left_eq (cmInflatedSubgroup ιK) hh
    (fun τ ↦ (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)))

/-- **Left-Translation Invariance of `localKrUniformJet`** under any element
`h ∈ cmInflatedSubgroup ιK`. -/
theorem localKrUniformJet_shift_inv.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (p N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {h : E ≃ₐ[ℚ] E} (hh : h ∈ cmInflatedSubgroup ιK) :
    localKrUniformJet D hD ιK p N_cut K_ord (fun τ ↦ ν (h * τ)) =
      localKrUniformJet D hD ιK p N_cut K_ord ν := by
  unfold localKrUniformJet
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cmAvgJetMult_shift_inv ιK p i K_ord ν hh]

/-- **Abelian Reflex-Shear Invariance of `cmAvgJetMult`**: in an abelian extension `E / ℚ`,
replacing `ν τ` by `ν (τ⁻¹ * r)` for any `r ∈ cmInflatedSubgroup ιK` preserves `cmAvgJetMult`. -/
theorem cmAvgJetMult_reflex_shear_inv.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {r : E ≃ₐ[ℚ] E} (hr : r ∈ cmInflatedSubgroup ιK) :
    cmAvgJetMult ιK p i K_ord (fun τ ↦ ν (τ⁻¹ * r)) = cmAvgJetMult ιK p i K_ord ν := by
  rw [cmAvgJetMult_def, cmAvgJetMult_def]
  exact congrArg _ (sum_cmSet_inv_mul_eq ιK hr (fun τ ↦ (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)))

/-- Monotonicity of `jetAvg` in `K_ord` and antitonicity in `ν` on `cmInflatedSubgroup ιK` for
every subgroup `H_sub ≤ cmInflatedSubgroup ιK`. -/
theorem jetAvg_mono_and_anti.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (N_cut : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    jetAvg ιK H_sub N_cut K₁ ν₂ ≤ jetAvg ιK H_sub N_cut K₂ ν₂ ∧
      jetAvg ιK H_sub N_cut K₂ ν₂ ≤ jetAvg ιK H_sub N_cut K₂ ν₁ := by
  have hshift : ∀ u ∈ subSet H_sub, ∀ τ ∈ cmInflatedSubgroup ιK,
      ν₁ (u⁻¹ * τ) ≤ ν₂ (u⁻¹ * τ) := fun u hu τ hτ ↦
    hν _ ((cmInflatedSubgroup ιK).mul_mem
      ((cmInflatedSubgroup ιK).inv_mem (hH_sub ((mem_subSet H_sub u).mp hu))) hτ)
  refine ⟨?_, ?_⟩
  · rw [jetAvg_def, jetAvg_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
    rw [frobeniusValuationSum_eq_primeSubsetJetVal, frobeniusValuationSum_eq_primeSubsetJetVal]
    exact Finset.sum_le_sum fun p hp ↦
      (localPrimeJetVal_mono_and_anti hneg ιK (Finset.mem_filter.mp hp).2.one_le N_cut hK
        (fun _ _ ↦ le_rfl)).1
  · rw [jetAvg_def, jetAvg_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_) (by positivity)
    rw [frobeniusValuationSum_eq_primeSubsetJetVal, frobeniusValuationSum_eq_primeSubsetJetVal]
    exact Finset.sum_le_sum fun p hp ↦
      (localPrimeJetVal_mono_and_anti hneg ιK (Finset.mem_filter.mp hp).2.one_le N_cut le_rfl
        (hshift u hu)).2

/-- **Global Inert-Prime CM-Orbit `p`-Adic Valuation Lower Bound**: for an imaginary quadratic
field `K` of odd negative fundamental discriminant `-D` embedded into an abelian CM extension
`E / ℚ`, any CM reflex subgroup `H_sub ≤ cmInflatedSubgroup ιK`, any cutoff profile `ν ≤ ν_max` on
`cmInflatedSubgroup ιK`, and any finite set `S` of inert primes `p ≤ N_cut`,
`∑_{p ∈ S} inertPrimeJetOrder(p, N_cut, K_ord, ν_max) * log p ≤ jetAvg ιK H_sub N_cut K_ord ν`. -/
theorem sum_inert_order_log_le_jetAvg.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {N_cut K_ord ν_max : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N_cut ∧ ¬ (p ∣ D) ∧
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)) :
    ∑ p ∈ S, (inertPrimeJetOrder p N_cut K_ord ν_max : ℝ) * Real.log (p : ℝ) ≤
      jetAvg ιK H_sub N_cut K_ord ν := by
  have hneg : NumberField.discr K < 0 := (discr_neg_of_fundamental hD hdiscr).2
  have hsub : S ⊆ (Finset.range (N_cut + 1)).filter Nat.Prime := fun p hp ↦ by
    obtain ⟨hpr, hle, _, _⟩ := hS p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩
  have hconst_le : jetAvg ιK H_sub N_cut K_ord (fun _ ↦ ν_max) ≤
      jetAvg ιK H_sub N_cut K_ord ν :=
    (jetAvg_mono_and_anti hneg ιK hH_sub N_cut le_rfl hν).2
  rw [jetAvg_const hneg ιK hH_sub N_cut K_ord ν_max (fun _ _ ↦ rfl),
    frobeniusValuationSum_eq_primeSubsetJetVal] at hconst_le
  have hsum_eq :
      ∑ p ∈ S, (inertPrimeJetOrder p N_cut K_ord ν_max : ℝ) * Real.log (p : ℝ) =
        primeSubsetJetVal ιK S N_cut K_ord (fun _ ↦ ν_max) := by
    unfold primeSubsetJetVal
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpr, _, hndvd, hinert⟩ := hS p hp
    exact (localPrimeJetVal_eq_inert_order_mul_log hD hodd hdiscr ιK hpr hndvd hinert
      N_cut K_ord ν_max (fun _ _ ↦ rfl)).1.symm
  have hsubset_le :
      primeSubsetJetVal ιK S N_cut K_ord (fun _ ↦ ν_max) ≤
        primeSubsetJetVal ιK ((Finset.range (N_cut + 1)).filter Nat.Prime) N_cut K_ord
          (fun _ ↦ ν_max) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      localPrimeJetVal_nonneg ιK (Finset.mem_filter.mp hp).2.one_le N_cut K_ord _
  exact (hsum_eq.le.trans hsubset_le).trans hconst_le

/-- **Stabilized Full-CM-Orbit Identification and Inert-Prime Valuation Lower Bound**: at the full
inflated CM subgroup `cmInflatedSubgroup ιK`, under `1 ≤ ν τ ≤ ν_max` and `K_ord ≤ N_cut * ν τ`,
`jetAvg` stabilizes at `K_ord`, coincides with `krUniformFiniteJet` at both `N_cut` and `K_ord`,
and dominates the inert-prime valuation sum over any finite set `S` of inert primes `≤ N_cut`. -/
theorem jetAvg_cmInflated_stabilized_and_inert_lower.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {K_ord N_cut ν_max : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ τ, τ ∈ cmInflatedSubgroup ιK → 1 ≤ ν τ)
    (hν_le : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (hν_cut : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν τ)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N_cut ∧ ¬ (p ∣ D) ∧
      (let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)) :
    jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
        jetAvg ιK (cmInflatedSubgroup ιK) K_ord K_ord ν ∧
      jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
        krUniformFiniteJet D hD ιK N_cut K_ord ν ∧
      krUniformFiniteJet D hD ιK N_cut K_ord ν =
        krUniformFiniteJet D hD ιK K_ord K_ord ν ∧
      ∑ p ∈ S, (inertPrimeJetOrder p N_cut K_ord ν_max : ℝ) * Real.log (p : ℝ) ≤
        krUniformFiniteJet D hD ιK K_ord K_ord ν := by
  obtain ⟨hstab_jet, hstab_kr⟩ :=
    jetAvg_and_krUniformFiniteJet_cutoff_eq hD hdiscr ιK le_rfl hν_pos hν_cut
  have hmatch : jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
      krUniformFiniteJet D hD ιK N_cut K_ord ν :=
    jetAvg_cmInflated_eq_krUniformFiniteJet hD hdiscr ιK N_cut K_ord ν
      (fun hp hi ↦ krLocalWhittakerWeight_eq_krQuadDensity_all_primes hD hodd hdiscr ιK hp hi)
  have hlow := sum_inert_order_log_le_jetAvg hD hodd hdiscr ιK le_rfl (K_ord := K_ord) hν_le S hS
  exact ⟨hstab_jet, hmatch, hstab_kr, by linarith⟩

end GaloisOrbitInvariance

/-! ### 3. Möbius Inversion and Prime-Power Comparison Bounds -/

section MobiusPrimePowerComparison

/-- **Exact Bridge Between `LocalInertWhittaker` and `MobiusCycleInversion`**: at any inert prime
`p ∤ D` (`quadChar D hD p = -1`) and any character `χ : ℕ →* ℤ` with `χ p = -1`, the truncated
Whittaker sum `∑_{1 ≤ i ≤ e} krLocalWhittakerWeight ιK p i` equals
`2 * (krLocalValuationMult χ p (p ^ e) : ℝ) * Real.log p`. -/
theorem sum_Icc_krLocalWhittakerWeight_eq_two_mul_krLocalValuationMult_log.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    {χ : ℕ →* ℤ} (hχ : χ p = -1) (e : ℕ) :
    ∑ i ∈ Finset.Icc 1 e, krLocalWhittakerWeight ιK p i =
      2 * (krLocalValuationMult χ p (p ^ e) : ℝ) * Real.log (p : ℝ) := by
  rw [sum_Icc_krLocalWhittakerWeight_of_inert hD hodd hdiscr ιK hp hndvd hinert e,
    krLocalValuationMult_prime_pow_inert hp hχ e, Int.cast_natCast]
  ring

/-- **Prime-Power Trichotomy Ordering of `krLocalValuationMult`**: at every prime `p` and exponent
`e : ℕ`, the inert, ramified, and split local valuation multiplicities satisfy
`inert ≤ ramified ≤ split` (with equality across all three at `e = 1`). -/
theorem krLocalValuationMult_prime_pow_comparison {χ_in χ_ram χ_sp : ℕ →* ℤ} {p : ℕ}
    (hp : p.Prime) (hin : χ_in p = -1) (hram : χ_ram p = 0) (hsp : χ_sp p = 1) (e : ℕ) :
    krLocalValuationMult χ_in p (p ^ e) ≤ krLocalValuationMult χ_ram p (p ^ e) ∧
      krLocalValuationMult χ_ram p (p ^ e) ≤ krLocalValuationMult χ_sp p (p ^ e) := by
  rw [krLocalValuationMult_prime_pow_inert hp hin e,
    krLocalValuationMult_prime_pow_ramified hp hram e,
    krLocalValuationMult_prime_pow_split hp hsp e]
  refine ⟨by exact_mod_cast (by omega : (e + 1) / 2 ≤ e), ?_⟩
  have hle : e ≤ e * (e + 1) / 2 := by
    rcases e with _ | e
    · omega
    · exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by nlinarith)
  exact_mod_cast hle

/-- **Prime-Power Dominance of `krInertFiniteDegree` over `krLocalValuationMult`**: for every prime
`p`, inert character `χ p = -1`, and exponent `e ≥ 1`, the local valuation-weighted multiplicity
times `log p` is bounded above by `krInertFiniteDegree (p ^ e) = localHermitianDensityDeriv p e`.
-/
theorem krLocalValuationMult_inert_log_le_krInertFiniteDegree {χ : ℕ →* ℤ} {p e : ℕ}
    (hp : p.Prime) (hχ : χ p = -1) (he : 1 ≤ e) :
    (krLocalValuationMult χ p (p ^ e) : ℝ) * Real.log (p : ℝ) ≤ krInertFiniteDegree (p ^ e) ∧
      krInertFiniteDegree (p ^ e) = localHermitianDensityDeriv p e := by
  have he_ne : e ≠ 0 := by omega
  have hid := (localHermitianDensityDeriv_eq_krInertFiniteDegree_prime_pow hp he_ne).1
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le)
  have hmult_ge : (e + 1) / 2 ≤ krInertMult p e := by
    have hle : e + 1 ≤ krInertMult p e := krSplitMult_le_krInertMult p e
    omega
  refine ⟨?_, hid.symm⟩
  rw [← hid, localHermitianDensityDeriv_eq_log_mul_krInertMult hp.pos e,
    krLocalValuationMult_prime_pow_inert hp hχ e, mul_comm (Real.log (p : ℝ))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult_ge) hlog_nn

/-- **Strict Prime-Power Lower Bound on Double-Deconvolved Inert BHKRY Heights**: for every prime
`p`, `χ : ℕ →* ℝ`, `k : ℕ`, and `r : ℕ`, the double-deconvolved inert primitive finite height at
`p ^ (r + 2)` strictly exceeds both `p ^ (r + 2) * Λ(p ^ (r + 2))` and the corresponding split
primitive finite height `Λ(p ^ (r + 2))`. -/
theorem prime_pow_lt_bhkryPrimitiveFiniteHeight_inert (χ : ℕ →* ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (r : ℕ) :
    ((p ^ (r + 2) : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ (r + 2)) <
        bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) (p ^ (r + 2)) ∧
      bhkryPrimitiveFiniteHeight χ k (fun _ j ↦ (krSplitMult j : ℝ)) (p ^ (r + 2)) <
        bhkryPrimitiveFiniteHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) (p ^ (r + 2)) := by
  have hvm_pos : 0 < ArithmeticFunction.vonMangoldt (p ^ (r + 2)) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hsiegel := (bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel χ k hp r).1
  have hsplit := bhkryPrimitiveFiniteHeight_split_prime_pow_succ χ k hp r
  have hden_gt : ((p ^ (r + 2) : ℕ) : ℝ) < localSiegelDensityFn p (r + 2) 0 := by
    rw [localSiegelDensityFn_zero]
    have hsplit_sum :
        ∑ j ∈ Finset.range (r + 2 + 1), (p : ℝ) ^ j =
          (∑ j ∈ Finset.range (r + 2), (p : ℝ) ^ j) + (p : ℝ) ^ (r + 2) :=
      Finset.sum_range_succ _ (r + 2)
    have hhead_pos : (0 : ℝ) < ∑ j ∈ Finset.range (r + 2), (p : ℝ) ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos (Nat.cast_pos.mpr hp.pos) j)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    push_cast
    linarith
  have h1_lt_pow : (1 : ℝ) < ((p ^ (r + 2) : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  rw [hsiegel, hsplit]
  exact ⟨mul_lt_mul_of_pos_right hden_gt hvm_pos,
    by nlinarith [mul_lt_mul_of_pos_right (h1_lt_pow.trans hden_gt) hvm_pos]⟩

/-- **Local-to-Global Logarithmic Recovery via Möbius Deconvolution**: for every `m ≥ 1` and
character `χ : ℕ →* ℤ`, summing the Möbius-deconvolved local Kudla–Rapoport valuation multiplicities
`(mobiusCycleDeconv χ (krLocalValuationMult χ p) m) * log p` over `p ∈ m.primeFactors` recovers
`Real.log m` identically. -/
theorem sum_mobiusDeconv_krLocalValuationMult_log_eq_log (χ : ℕ →* ℤ) {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors,
        ((mobiusCycleDeconv χ (krLocalValuationMult χ p) m : ℤ) : ℝ) * Real.log (p : ℝ) =
      Real.log (m : ℝ) := by
  have hrew :
      ∑ p ∈ m.primeFactors,
          ((mobiusCycleDeconv χ (krLocalValuationMult χ p) m : ℤ) : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * (m.factorization p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mobiusCycleDeconv_krLocalValuationMult χ p hm, Int.cast_natCast, mul_comm]
  rw [hrew]
  exact krFiniteDegree_valuation_eq_log hm.ne'

end MobiusPrimePowerComparison

/-! ### 4. Arithmetic BHKRY Synthesis for Inert-Prime CM-Jet Heights -/

section ArithmeticBhkryInertSynthesis

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- **Finite CM-Orbit Additivity of `primitiveCMArithHeight`**: summing over any finite orbit
`s : Finset ι` of CM zero-cycles `Y : ι → ArithmeticDivisor D G` commutes with the double
Möbius-deconvolved primitive CM arithmetic height. -/
theorem primitiveCMArithHeight_sum_cmCycles {ι : Type*} (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℕ → ArithmeticDivisor D G)
    (s : Finset ι) (Y : ι → ArithmeticDivisor D G) (m : ℕ) :
    primitiveCMArithHeight P χ k Z (∑ i ∈ s, Y i) m =
      ∑ i ∈ s, primitiveCMArithHeight P χ k Z (Y i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : primitiveCMArithHeight P χ k Z 0 m + primitiveCMArithHeight P χ k Z 0 m =
        primitiveCMArithHeight P χ k Z 0 m := by
      simpa only [add_zero] using (primitiveCMArithHeight_add_right P χ k Z 0 0 m).symm
    linarith
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, primitiveCMArithHeight_add_right, ih]

/-- **Inert Prime-Power Arithmetic BHKRY Valuation Lower Bound and Asymptotic Limit**:
for a `y`-parametrized arithmetic divisor family `Z` paired against a CM zero-cycle `Y` with
inert finite pairing `c * krInertFiniteDegree n` (`0 < c`) and Kudla Green archimedean pairing
`c * archCoeff n * E₁(4π n y)`, at every prime `p` and `r : ℕ` the double-deconvolved CM-jet height
converges as `y → ∞` to `c * localSiegelDensityFn p (r + 2) 0 * Λ(p^(r+2)) = c * (E'_{p,r+1}(0) -
E'_{p,r+2}(0))`, strictly exceeding `c * p^(r+2) * Λ(p^(r+2))`, with explicit exponential finite-`y`
error envelope and composite vanishing on all non-prime-powers. -/
theorem primitiveCMJetHeight_inert_prime_pow_lower_and_limit (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    {c : ℝ} (hc : 0 < c) (archCoeff : ℕ → ℝ)
    (hfin : ∀ y : ℝ, ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krInertFiniteDegree n)
    (harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    Tendsto (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) atTop
        (𝓝 (c * (localSiegelDensityFn p (r + 2) 0 *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))))) ∧
      c * (((p ^ (r + 2) : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (p ^ (r + 2))) <
        c * (localSiegelDensityFn p (r + 2) 0 * ArithmeticFunction.vonMangoldt (p ^ (r + 2))) ∧
      c * (localSiegelDensityFn p (r + 2) 0 * ArithmeticFunction.vonMangoldt (p ^ (r + 2))) =
        c * (deriv (localSiegelDensityFn p (r + 1)) 0 - deriv (localSiegelDensityFn p (r + 2)) 0) ∧
      (∀ m ≥ 1, ¬ IsPrimePow m → Tendsto (primitiveCMJetHeight P χ k Z Y m) atTop (𝓝 0)) := by
  have hfin' : ∀ y : ℝ, ∀ n > 0,
      cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) n :=
    hfin
  have hjump := krInertMult_jump_eq_localSiegelDensityFn_zero hp (r + 1)
  have hbhkry := bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel χ k hp r
  have hderiv := bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_deriv_jump χ k hp r
  have hlt := (prime_pow_lt_bhkryPrimitiveFiniteHeight_inert χ k hp r).1
  rw [hbhkry.1] at hlt hderiv
  have heq : ∀ y : ℝ, primitiveCMJetHeight P χ k Z Y (p ^ (r + 2)) y =
      c * bhkryPrimitiveHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) archCoeff (p ^ (r + 2)) y := by
    intro y
    change weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k (Z y) Y)) (p ^ (r + 2)) =
      c * weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k
          (fun n ↦ convolvedArithHeight χ k (fun q j ↦ (krInertMult q j : ℝ)) archCoeff n y))
        (p ^ (r + 2))
    rw [weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_pos : 0 < p ^ (r + 2) / d :=
      Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
    rw [weightedMobiusDeconv_convolvedCMArithPairing P χ k (Z y) Y hq_pos,
      weightedMobiusDeconv_convolvedArithHeight χ k _ archCoeff hq_pos y,
      cmCycleArithPairing_eq_add, hfin' y _ hq_pos, harch y _ hq_pos, krArithDegree_eq_add]
    simp only [smul_eq_mul]
    ring
  have htend : Tendsto (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) atTop
      (𝓝 (c * (localSiegelDensityFn p (r + 2) 0 *
        ArithmeticFunction.vonMangoldt (p ^ (r + 2))))) := by
    have h := (tendsto_bhkryPrimitiveHeight_prime_pow_succ χ k (fun q j ↦ (krInertMult q j : ℝ))
      archCoeff hp r).const_mul c
    rw [hjump] at h
    exact h.congr fun y ↦ (heq y).symm
  refine ⟨htend, mul_lt_mul_of_pos_left hlt hc, congrArg (c * ·) hderiv, fun m hm hnp ↦ ?_⟩
  exact (primitiveCMJetHeight_nonPrimePow_envelope_and_tendsto P χ k Z Y c
    (fun q j ↦ (krInertMult q j : ℝ)) archCoeff hfin' harch hm hnp).2

end ArithmeticBhkryInertSynthesis

/-! ### 5. Concrete `0`-Binder Non-Vacuity Witnesses -/

section NonVacuity

local instance instJpvCycTwelveExt : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

local instance instJpvCycTwelveAbGalois : IsAbelianGalois ℚ (CyclotomicField 12 ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {12} ℚ (CyclotomicField 12 ℚ)

local instance instJpvCycTwelveCM : IsCMField (CyclotomicField 12 ℚ) :=
  NumberField.IsCMField.of_cyclotomicField 12 (by omega)

/-- Witness 1 (`0`-binder): on `QuadNeg3 ↪ CyclotomicField 12 ℚ` (`D = 3`), both `p = 2` and
`p = 5` are inert; at `(N_cut, K_ord, ν) = (10, 20, 2)`, `inertPrimeJetOrder` evaluates to `16` and
`4`, yielding the explicit local-to-global lower bound `16 * log 2 + 4 * log 5 ≤ jetAvg`, together
with stabilization at `K_ord = 20` and exact identification with `krUniformFiniteJet`. -/
private example :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let ι := LocalInertWhittaker.quadNeg3ToCyc12
    inertPrimeJetOrder 2 10 20 2 = 16 ∧
      inertPrimeJetOrder 5 10 20 2 = 4 ∧
      16 * Real.log 2 + 4 * Real.log 5 ≤
        jetAvg ι (cmInflatedSubgroup ι) 10 20 (fun _ ↦ 2) ∧
      jetAvg ι (cmInflatedSubgroup ι) 10 20 (fun _ ↦ 2) =
        krUniformFiniteJet 3 hD3 ι 20 20 (fun _ ↦ 2) := by
  dsimp only
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  set ι := LocalInertWhittaker.quadNeg3ToCyc12
  have hord2 : inertPrimeJetOrder 2 10 20 2 = 16 := by decide
  have hord5 : inertPrimeJetOrder 5 10 20 2 = 4 := by decide
  have hp5 : (5 : ℕ).Prime := by decide
  let _instP5 : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hinert2 : _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 :=
    (quadChar_two_iff_mod_eight hD3 hodd3).1.mpr (by norm_num)
  have hinert5 : _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := by
    have hleg5 : legendreSym 5 (-((3 : ℕ) : ℤ)) = -1 := by norm_num
    rw [show (5 : ZMod 3) = ((5 : ℕ) : ZMod 3) by simp,
      LocalInertWhittaker.quadChar_odd_prime_eq_legendreSym hD3 (by norm_num),
      hleg5, Int.cast_neg, Int.cast_one]
  have hS : ∀ p ∈ ({2, 5} : Finset ℕ), p.Prime ∧ p ≤ 10 ∧ ¬ (p ∣ 3) ∧
      _root_.UnitaryShimura.quadChar 3 hD3 (p : ZMod 3) = -1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨Nat.prime_two, by norm_num, by norm_num, hinert2⟩
    · rcases Finset.mem_singleton.mp hp' with rfl
      exact ⟨hp5, by norm_num, by norm_num, hinert5⟩
  obtain ⟨_, hmatch, hstab, hlow⟩ :=
    jetAvg_cmInflated_stabilized_and_inert_lower hD3 hodd3 hdiscr3 ι
      (K_ord := 20) (N_cut := 10) (ν_max := 2) (ν := fun _ ↦ 2)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) {2, 5} hS
  rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 5), hord2, hord5] at hlow
  norm_num at hlow
  exact ⟨hord2, hord5, by linarith, hmatch.trans hstab⟩

/-- Witness 2 (`0`-binder): exact `LocalInertWhittaker` ↔ `MobiusCycleInversion` bridge at the
inert prime `p = 5`, exponent `e = 3`, coprime additivity of `krInertFiniteDegree (2 * 5)`, and
strict prime-power dominance at `5 ^ 2 = 25` alongside composite vanishing at `m = 10`. -/
private example :
    let χ₅ : ℕ →* ℤ :=
      { toFun := fun n ↦ if n = 0 then 0 else (-1 : ℤ) ^ (n.factorization 5)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rcases eq_or_ne a 0 with rfl | ha
          · simp
          rcases eq_or_ne b 0 with rfl | hb
          · simp
          simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte,
            Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add] }
    ∑ i ∈ Finset.Icc 1 3, krLocalWhittakerWeight LocalInertWhittaker.quadNeg3ToCyc12 5 i =
        2 * (krLocalValuationMult χ₅ 5 (5 ^ 3) : ℝ) * Real.log 5 ∧
      krInertFiniteDegree (2 * 5) = 4 * Real.log 2 + 7 * Real.log 5 ∧
      25 * Real.log 5 <
        bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 25 ∧
      bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 10 = 0 := by
  dsimp only
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have hp5 : (5 : ℕ).Prime := by decide
  let _instP5 : Fact (Nat.Prime 5) := ⟨hp5⟩
  let χ₅ : ℕ →* ℤ :=
    { toFun := fun n ↦ if n = 0 then 0 else (-1 : ℤ) ^ (n.factorization 5)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        rcases eq_or_ne b 0 with rfl | hb
        · simp
        simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte,
          Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add] }
  have hχ₅ : χ₅ 5 = -1 := by
    change (if (5 : ℕ) = 0 then (0 : ℤ) else (-1 : ℤ) ^ ((5 : ℕ).factorization 5)) = -1
    rw [hp5.factorization_self]
    norm_num
  have hinert5 : _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := by
    have hleg5 : legendreSym 5 (-((3 : ℕ) : ℤ)) = -1 := by norm_num
    rw [show (5 : ZMod 3) = ((5 : ℕ) : ZMod 3) by simp,
      LocalInertWhittaker.quadChar_odd_prime_eq_legendreSym hD3 (by norm_num),
      hleg5, Int.cast_neg, Int.cast_one]
  have hbridge := sum_Icc_krLocalWhittakerWeight_eq_two_mul_krLocalValuationMult_log
    hD3 hodd3 hdiscr3 LocalInertWhittaker.quadNeg3ToCyc12 hp5 (by norm_num) hinert5 hχ₅ 3
  have hcop : krInertFiniteDegree (2 * 5) = 4 * Real.log 2 + 7 * Real.log 5 := by
    have h1 := krInertFiniteDegree_prod_pairwise_coprime ({0, 1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then 2 else 5)
      (fun i _ ↦ by fin_cases i <;> decide)
      (by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h1
    simpa [krInertFiniteDegree_two, krInertFiniteDegree_five] using h1
  have h25 : 25 * Real.log 5 <
      bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 25 := by
    have h := (prime_pow_lt_bhkryPrimitiveFiniteHeight_inert (1 : ℕ →* ℝ) 1 hp5 0).1
    have hvm : ArithmeticFunction.vonMangoldt (5 ^ 2) = Real.log 5 := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp5]
      norm_num
    rw [show 0 + 2 = 2 by rfl, hvm] at h
    simpa [show (5 : ℕ) ^ 2 = 25 by decide] using h
  have h10 : bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun q j ↦ (krInertMult q j : ℝ)) 10 = 0 :=
    bhkryPrimitiveFiniteHeight_nonPrimePow (1 : ℕ →* ℝ) 1 _ (by decide : ¬ IsPrimePow 10)
  exact ⟨by simpa using hbridge, hcop, h25, h10⟩

end NonVacuity

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.JetPadicValuation
