/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerInversion

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inert-Prime Kudla–Rapoport Vanishing-Order Profiles and `p`-Adic Jet Divisibility Lower Bounds

Develops the textbook vanishing-order and truncated Taylor / Serre–Tate `p`-adic jet-order lower
bounds at inert unramified primes for sections vanishing along Kudla–Rapoport special cycles on
unitary Shimura varieties, connecting local Kudla–Rapoport intersection multiplicities
(`KudlaRapoportMultiplicity`, `LocalInertWhittaker`, `QuasiCanonicalModuli`,
`LocalWhittakerInversion`) to Galois-orbit `p`-adic jet divisibility profiles (`CmReflexSubgroup`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Truncated Serre–Tate Jet-Order Multiplicities and Vanishing-Order Lower Bounds**:
   Defines `jetOrderMult K_ord p i ν_val = K_ord / p ^ i - ν_val`, the prime-`p` truncated
   jet-order sum `localJetOrderSum`, and the inert odd-exponent jet-order sum `oddExpJetOrderSum`.
   Proves monotonicity in `K_ord`, antitonicity in `ν_val` and `i`, exact threshold positivity
   `0 < jetOrderMult K_ord p i ν_val ↔ (ν_val + 1) * p ^ i ≤ K_ord`, superadditivity, sub-threshold
   box vanishing via `KudlaRapoportMultiplicity.div_prime_pow_lt_of_gt_min`, exact odd-exponent
   cardinality `((Icc 1 M).filter Odd).card = (M + 1) / 2`, and sharp lower bounds
   `(r + 1) * m ≤ oddExpJetOrderSum p M K_ord ν_val` whenever
   `(ν_val + m) * p ^ (2 * r + 1) ≤ K_ord`.
2. **Inert-Prime Kudla–Rapoport Local Jet Profiles and Whittaker Multiplicity Bridge**:
   Defines `inertPrimeJetProfile` (weighted by `krLocalWhittakerWeight ιK p i`) and
   `quadDensityJetProfile` (weighted by `krQuadDensity D hD p i`), proving exact inert-prime
   odd-exponent localization `inertPrimeJetProfile = (2 log p) * ∑_{i odd} cmAvgJetMult`,
   split-prime vanishing, constant-threshold evaluation `(2 log p) * oddExpJetOrderSum`, sharp
   `p`-adic jet divisibility lower bounds across bounded threshold profiles `ν τ ≤ ν_max`, strict
   positivity criteria, and direct coupling with `LocalWhittakerInversion.krInertMult` and
   `localSiegelDensityFn`.
3. **Galois-Orbit Divisibility Profiles, Reflex Translation Invariance, and Global Lower Bounds**:
   Defines `galoisOrbitLocalProfile` across an arbitrary Galois subgroup `H_sub`, proving
   nonnegativity, monotonicity/antitonicity, split-prime vanishing and inert odd-exponent
   localization for EVERY subgroup `H_sub`, exact full-CM coincidence
   `galoisOrbitLocalProfile (cmInflatedSubgroup ιK) = inertPrimeJetProfile` via
   `QuasiCanonicalModuli.local_serreTate_avg_eq_whittaker_mul`, invariance under
   `cmInflatedSubgroup` left translation, sub-threshold cutoff stabilization at `min N_cut K_ord`,
   and single inert-prime global lower bounds on `jetAvg` (both before and after `K_ord`-cutoff
   stabilization via `KudlaRapoportMultiplicity.jetAvg_and_krUniformFiniteJet_cutoff_eq`).

## Main definitions

* `jetOrderMult`, `localJetOrderSum`, `oddExpJetOrderSum`: truncated `p^i`-level Serre–Tate jet
  multiplicity and its full and odd-exponent prime-power sums.
* `inertPrimeJetProfile`, `quadDensityJetProfile`: local prime-`p` `p`-adic jet divisibility
  profiles weighted by `krLocalWhittakerWeight` and `krQuadDensity`.
* `galoisOrbitLocalProfile`: subgroup-averaged prime-`p` Galois-orbit `p`-adic jet divisibility
  profile over an arbitrary `H_sub : Subgroup (E ≃ₐ[ℚ] E)`.

## Main results

* `jetOrderMult_pos_iff`, `le_jetOrderMult_of_mul_le`, `jetOrderMult_superadd`,
  `jetOrderMult_sub_threshold_zero`, `card_Icc_filter_odd`, `le_oddExpJetOrderSum_of_pow_le`,
  `le_localJetOrderSum_of_pow_le`.
* `inertPrimeJetProfile_eq_of_inert`, `inertPrimeJetProfile_eq_zero_of_split`,
  `inertPrimeJetProfile_const_eq_oddExpJetOrderSum`, `inertPrimeJetProfile_ge_of_bound`,
  `inertPrimeJetProfile_pos_of_inert`, `inertPrimeJetProfile_ge_krInertMult_of_pow_le`.
* `galoisOrbitLocalProfile_eq_zero_of_split`, `galoisOrbitLocalProfile_eq_odd_of_inert`,
  `galoisOrbitLocalProfile_cmInflated_eq_inertPrimeJetProfile`,
  `inertPrimeJetProfile_translate_invariance`, `inertPrimeJetProfile_cutoff_eq_min`,
  `inertPrimeJetProfile_le_krWhittakerFiniteJet`, `single_inert_prime_lower_bound_jetAvg`,
  `single_inert_prime_lower_bound_jetAvg_stabilized`.

## References

* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, MR2800697.
* B. Howard, *Complex multiplication cycles and Kudla–Rapoport divisors*, Ann. of Math. (2)
  **176** (2012), no. 2, 1097–1171, doi:10.4007/annals.2012.176.2.9.
* B. Howard, *Complex multiplication cycles and Kudla–Rapoport divisors, II*, Amer. J. Math.
  **137** (2015), no. 3, 639–698, doi:10.1353/ajm.2015.0021.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) **81**
  (1965), 380–387, doi:10.2307/1970622.
-/

public noncomputable section

open Finset NumberField
open PaperLib.LocalWhittakerInversion
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaJetOrder

/-! ### Section 1: Truncated Serre–Tate Jet-Order Multiplicities & Vanishing-Order Bounds -/

section JetOrderProfile

/-- Truncated `p ^ i`-level Serre–Tate jet-order multiplicity `(⌊K_ord / p ^ i⌋ - ν_val)_+`
measuring excess `p`-adic jet divisibility above derivative threshold `ν_val`. -/
@[expose]
def jetOrderMult (K_ord p i ν_val : ℕ) : ℕ :=
  K_ord / p ^ i - ν_val

/-- Definitional unfolding of `jetOrderMult`. -/
theorem jetOrderMult_def (K_ord p i ν_val : ℕ) :
    jetOrderMult K_ord p i ν_val = K_ord / p ^ i - ν_val :=
  rfl

@[simp]
theorem jetOrderMult_zero_ord (p i ν_val : ℕ) : jetOrderMult 0 p i ν_val = 0 := by
  simp [jetOrderMult]

/-- Monotonicity of `jetOrderMult` in the vanishing order `K_ord`. -/
theorem jetOrderMult_mono_ord {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (p i ν_val : ℕ) :
    jetOrderMult K₁ p i ν_val ≤ jetOrderMult K₂ p i ν_val :=
  Nat.sub_le_sub_right (Nat.div_le_div_right hK) ν_val

/-- Antitonicity of `jetOrderMult` in the derivative threshold `ν_val`. -/
theorem jetOrderMult_anti_threshold (K_ord p i : ℕ) {ν₁ ν₂ : ℕ} (hν : ν₁ ≤ ν₂) :
    jetOrderMult K_ord p i ν₂ ≤ jetOrderMult K_ord p i ν₁ :=
  Nat.sub_le_sub_left hν _

/-- Antitonicity of `jetOrderMult` in the prime-power exponent `i` for every `1 ≤ p`. -/
theorem jetOrderMult_anti_exp (K_ord : ℕ) {p i₁ i₂ : ℕ} (hp : 1 ≤ p) (hi : i₁ ≤ i₂) (ν_val : ℕ) :
    jetOrderMult K_ord p i₂ ν_val ≤ jetOrderMult K_ord p i₁ ν_val := by
  have hpow_pos : 0 < p ^ i₁ := pow_pos (Nat.pos_of_ne_zero (by omega)) i₁
  have hpow_le : p ^ i₁ ≤ p ^ i₂ := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega)) hi
  exact Nat.sub_le_sub_right (Nat.div_le_div_left hpow_le hpow_pos) ν_val

/-- Vanishing characterization of `jetOrderMult`: `jetOrderMult K_ord p i ν_val = 0` iff
`K_ord / p ^ i ≤ ν_val`. -/
theorem jetOrderMult_eq_zero_iff (K_ord p i ν_val : ℕ) :
    jetOrderMult K_ord p i ν_val = 0 ↔ K_ord / p ^ i ≤ ν_val :=
  Nat.sub_eq_zero_iff_le

/-- Exact threshold lower bound: if `1 ≤ p` and `(ν_val + m) * p ^ i ≤ K_ord`, then
`m ≤ jetOrderMult K_ord p i ν_val`. -/
theorem le_jetOrderMult_of_mul_le {K_ord p i ν_val m : ℕ} (hp : 1 ≤ p)
    (hle : (ν_val + m) * p ^ i ≤ K_ord) :
    m ≤ jetOrderMult K_ord p i ν_val := by
  have hpow_pos : 0 < p ^ i := pow_pos (Nat.pos_of_ne_zero (by omega)) i
  have hdiv : ν_val + m ≤ K_ord / p ^ i := (Nat.le_div_iff_mul_le hpow_pos).mpr hle
  rw [jetOrderMult_def]
  omega

/-- Exact positivity characterization of `jetOrderMult` for `1 ≤ p`:
`0 < jetOrderMult K_ord p i ν_val ↔ (ν_val + 1) * p ^ i ≤ K_ord`. -/
theorem jetOrderMult_pos_iff {K_ord p i ν_val : ℕ} (hp : 1 ≤ p) :
    0 < jetOrderMult K_ord p i ν_val ↔ (ν_val + 1) * p ^ i ≤ K_ord := by
  have hpow_pos : 0 < p ^ i := pow_pos (Nat.pos_of_ne_zero (by omega)) i
  rw [jetOrderMult_def]
  constructor
  · intro hpos
    have hge : ν_val + 1 ≤ K_ord / p ^ i := by omega
    exact (Nat.le_div_iff_mul_le hpow_pos).mp hge
  · intro hle
    have hdiv : ν_val + 1 ≤ K_ord / p ^ i := (Nat.le_div_iff_mul_le hpow_pos).mpr hle
    omega

/-- **Superadditivity of Truncated Jet Multiplicities**: whenever both pieces lie above their
thresholds (`ν₁ ≤ K₁ / p ^ i` and `ν₂ ≤ K₂ / p ^ i`),
`jetOrderMult K₁ p i ν₁ + jetOrderMult K₂ p i ν₂ ≤ jetOrderMult (K₁ + K₂) p i (ν₁ + ν₂)`. -/
theorem jetOrderMult_superadd {K₁ K₂ p i ν₁ ν₂ : ℕ}
    (h₁ : ν₁ ≤ K₁ / p ^ i) (h₂ : ν₂ ≤ K₂ / p ^ i) :
    jetOrderMult K₁ p i ν₁ + jetOrderMult K₂ p i ν₂ ≤
      jetOrderMult (K₁ + K₂) p i (ν₁ + ν₂) := by
  rw [jetOrderMult_def, jetOrderMult_def, jetOrderMult_def]
  rcases eq_or_ne (p ^ i) 0 with hd | hd
  · simp [hd]
  · have hd_pos : 0 < p ^ i := Nat.pos_of_ne_zero hd
    have hdiv_add : K₁ / p ^ i + K₂ / p ^ i ≤ (K₁ + K₂) / p ^ i := by
      rw [Nat.le_div_iff_mul_le hd_pos, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self K₁ (p ^ i)) (Nat.div_mul_le_self K₂ (p ^ i))
    omega

/-- **Sub-Threshold Box Vanishing of `jetOrderMult`**: outside the `min N_cut K_ord` prime-power
box, `jetOrderMult K_ord p i ν_val = 0` whenever `1 ≤ ν_val` and `K_ord ≤ N_cut * ν_val`. -/
theorem jetOrderMult_sub_threshold_zero {K_ord N_cut ν_val p i : ℕ} (hν : 1 ≤ ν_val)
    (hcut : K_ord ≤ N_cut * ν_val) (hp : p.Prime) (hi : 1 ≤ i)
    (hout : min N_cut K_ord < p ∨ min N_cut K_ord < i) :
    jetOrderMult K_ord p i ν_val = 0 :=
  (div_prime_pow_lt_of_gt_min hν hcut hp hi hout).2

/-- Unweighted prime-`p` truncated Taylor jet-order sum `∑_{1 ≤ i ≤ M} jetOrderMult K_ord p i ν_val`
up to exponent cutoff `M`. -/
@[expose]
def localJetOrderSum (p M K_ord ν_val : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 M, jetOrderMult K_ord p i ν_val

/-- Odd-exponent prime-`p` truncated jet-order sum
`∑_{1 ≤ i ≤ M, i odd} jetOrderMult K_ord p i ν_val`, governing inert-prime Kudla–Rapoport
contributions. -/
@[expose]
def oddExpJetOrderSum (p M K_ord ν_val : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 M).filter Odd, jetOrderMult K_ord p i ν_val

/-- Sum expansion of `localJetOrderSum`. -/
theorem localJetOrderSum_def (p M K_ord ν_val : ℕ) :
    localJetOrderSum p M K_ord ν_val = ∑ i ∈ Finset.Icc 1 M, jetOrderMult K_ord p i ν_val :=
  rfl

/-- Sum expansion of `oddExpJetOrderSum`. -/
theorem oddExpJetOrderSum_def (p M K_ord ν_val : ℕ) :
    oddExpJetOrderSum p M K_ord ν_val =
      ∑ i ∈ (Finset.Icc 1 M).filter Odd, jetOrderMult K_ord p i ν_val :=
  rfl

/-- Monotonicity of `localJetOrderSum` in the exponent cutoff `M`. -/
theorem localJetOrderSum_mono_cut (p : ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (K_ord ν_val : ℕ) :
    localJetOrderSum p M₁ K_ord ν_val ≤ localJetOrderSum p M₂ K_ord ν_val :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM)

/-- Monotonicity of `oddExpJetOrderSum` in `K_ord` and antitonicity in `ν_val`. -/
theorem oddExpJetOrderSum_mono_and_anti (p M : ℕ) {K₁ K₂ ν₁ ν₂ : ℕ} (hK : K₁ ≤ K₂)
    (hν : ν₁ ≤ ν₂) :
    oddExpJetOrderSum p M K₁ ν₂ ≤ oddExpJetOrderSum p M K₂ ν₁ := by
  rw [oddExpJetOrderSum_def, oddExpJetOrderSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (jetOrderMult_mono_ord hK p i ν₂).trans (jetOrderMult_anti_threshold K₂ p i hν)

/-- The odd-exponent jet-order sum is bounded above by the full prime-`p` jet-order sum. -/
theorem oddExpJetOrderSum_le_localJetOrderSum (p M K_ord ν_val : ℕ) :
    oddExpJetOrderSum p M K_ord ν_val ≤ localJetOrderSum p M K_ord ν_val :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Exact count of odd integers in `[1, M]`: `((Finset.Icc 1 M).filter Odd).card = (M + 1) / 2`. -/
theorem card_Icc_filter_odd (M : ℕ) :
    ((Finset.Icc 1 M).filter Odd).card = (M + 1) / 2 := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.filter_insert]
    by_cases hodd : Odd (k + 1)
    · rw [ite_eq_left hodd, Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1),
        ih]
      rcases hodd with ⟨r, hr⟩
      omega
    · rw [ite_eq_right hodd, ih]
      rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | hcontr
      · omega
      · exact (hodd hcontr).elim

/-- **Sharp Odd-Exponent Vanishing-Order Lower Bound**: if `1 ≤ p`, `2 * r + 1 ≤ M`, and
`(ν_val + m) * p ^ (2 * r + 1) ≤ K_ord`, then every odd exponent `i ∈ [1, 2r + 1]` contributes at
least `m`, yielding `(r + 1) * m ≤ oddExpJetOrderSum p M K_ord ν_val`. -/
theorem le_oddExpJetOrderSum_of_pow_le {p M r K_ord ν_val m : ℕ} (hp : 1 ≤ p)
    (hM : 2 * r + 1 ≤ M) (hord : (ν_val + m) * p ^ (2 * r + 1) ≤ K_ord) :
    (r + 1) * m ≤ oddExpJetOrderSum p M K_ord ν_val := by
  have hsub : (Finset.Icc 1 (2 * r + 1)).filter Odd ⊆ (Finset.Icc 1 M).filter Odd :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM)
  have hstep1 :
      ∑ _i ∈ (Finset.Icc 1 (2 * r + 1)).filter Odd, m ≤
        ∑ i ∈ (Finset.Icc 1 (2 * r + 1)).filter Odd, jetOrderMult K_ord p i ν_val := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ 2 * r + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hpow_le : p ^ i ≤ p ^ (2 * r + 1) :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega)) hi_le
    exact le_jetOrderMult_of_mul_le hp
      ((Nat.mul_le_mul_left (ν_val + m) hpow_le).trans hord)
  have hcard : ((Finset.Icc 1 (2 * r + 1)).filter Odd).card = r + 1 := by
    rw [card_Icc_filter_odd]
    omega
  rw [Finset.sum_const, smul_eq_mul, hcard] at hstep1
  exact hstep1.trans (Finset.sum_le_sum_of_subset hsub)

/-- **Full Prime-Power Vanishing-Order Lower Bound**: if `1 ≤ p` and `(ν_val + m) * p ^ M ≤ K_ord`,
then `M * m ≤ localJetOrderSum p M K_ord ν_val`. -/
theorem le_localJetOrderSum_of_pow_le {p M K_ord ν_val m : ℕ} (hp : 1 ≤ p)
    (hord : (ν_val + m) * p ^ M ≤ K_ord) :
    M * m ≤ localJetOrderSum p M K_ord ν_val := by
  have hstep : ∑ _i ∈ Finset.Icc 1 M, m ≤ localJetOrderSum p M K_ord ν_val := by
    rw [localJetOrderSum_def]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ M := (Finset.mem_Icc.mp hi).2
    have hpow_le : p ^ i ≤ p ^ M := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega)) hi_le
    exact le_jetOrderMult_of_mul_le hp ((Nat.mul_le_mul_left (ν_val + m) hpow_le).trans hord)
  simpa [Finset.sum_const, Nat.card_Icc] using hstep

end JetOrderProfile

/-! ### Section 2: Inert-Prime Kudla–Rapoport Local Jet Profiles & Whittaker Multiplicity Bridge -/

section InertPrimeJetProfile

/-- Local prime-`p` `p`-adic jet divisibility profile averaged across `cmSet ιK` and weighted by
the Kudla–Rapoport Whittaker densities `krLocalWhittakerWeight ιK p i` for `1 ≤ i ≤ M`. -/
@[expose]
def inertPrimeJetProfile.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν

/-- Local prime-`p` Kronecker-density jet divisibility profile weighted by `krQuadDensity D hD p i`
for `1 ≤ i ≤ M`. -/
@[expose]
def quadDensityJetProfile.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M, krQuadDensity D hD p i * cmAvgJetMult ιK p i K_ord ν

/-- Sum expansion of `inertPrimeJetProfile`. -/
theorem inertPrimeJetProfile_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p M K_ord ν =
      ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν :=
  rfl

/-- Sum expansion of `quadDensityJetProfile`. -/
theorem quadDensityJetProfile_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    quadDensityJetProfile D hD ιK p M K_ord ν =
      ∑ i ∈ Finset.Icc 1 M, krQuadDensity D hD p i * cmAvgJetMult ιK p i K_ord ν :=
  rfl

/-- Nonnegativity of `inertPrimeJetProfile` for every `p : ℕ`. -/
theorem inertPrimeJetProfile_nonneg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p M K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ inertPrimeJetProfile ιK p M K_ord ν := by
  rw [inertPrimeJetProfile_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (LocalSplitWhittaker.krLocalWhittakerWeight_nonneg ιK p i)
      (cmAvgJetMult_nonneg ιK p i K_ord ν)

/-- Monotonicity of `inertPrimeJetProfile` in the vanishing order `K_ord` and antitonicity in the
derivative threshold profile `ν` on `cmInflatedSubgroup ιK`. -/
theorem inertPrimeJetProfile_mono_and_anti.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p M : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ} (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    inertPrimeJetProfile ιK p M K₁ ν₂ ≤ inertPrimeJetProfile ιK p M K₂ ν₁ := by
  rw [inertPrimeJetProfile_def, inertPrimeJetProfile_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmult := cmAvgJetMult_mono_and_anti ιK p i hK hν
  exact mul_le_mul_of_nonneg_left (hmult.1.trans hmult.2)
    (LocalSplitWhittaker.krLocalWhittakerWeight_nonneg ιK p i)

/-- Monotonicity of `inertPrimeJetProfile` in the exponent cutoff `M`. -/
theorem inertPrimeJetProfile_mono_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (p : ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p M₁ K_ord ν ≤ inertPrimeJetProfile ιK p M₂ K_ord ν := by
  rw [inertPrimeJetProfile_def, inertPrimeJetProfile_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM) fun i _ _ ↦
    mul_nonneg (LocalSplitWhittaker.krLocalWhittakerWeight_nonneg ιK p i)
      (cmAvgJetMult_nonneg ιK p i K_ord ν)

/-- **Split-Prime Vanishing of `inertPrimeJetProfile`**: at every unramified split prime `p ∤ D`
(`quadChar = 1`), the local `p`-adic jet divisibility profile vanishes identically. -/
theorem inertPrimeJetProfile_eq_zero_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    (M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p M K_ord ν = 0 := by
  rw [inertPrimeJetProfile_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(LocalInertWhittaker.frobOffCmSet_eq_empty_of_split hD hodd hdiscr ιK hp i hndvd hsplit).2,
    zero_mul]

/-- **Inert-Prime Odd-Exponent Localization Theorem**: at every unramified inert prime `p ∤ D`
(`quadChar = -1`) in an abelian CM extension `E / ℚ` containing `K`,
1. `inertPrimeJetProfile` matches `quadDensityJetProfile` identically;
2. every even exponent `i` contributes `0`, localizing `inertPrimeJetProfile` strictly to odd
   exponents `1 ≤ i ≤ M` with uniform factor `2 * Real.log p`. -/
theorem inertPrimeJetProfile_eq_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p M K_ord ν = quadDensityJetProfile D hD ιK p M K_ord ν ∧
    inertPrimeJetProfile ιK p M K_ord ν =
      (2 * Real.log (p : ℝ)) *
        ∑ i ∈ (Finset.Icc 1 M).filter Odd, cmAvgJetMult ιK p i K_ord ν := by
  refine ⟨?_, ?_⟩
  · rw [inertPrimeJetProfile_def, quadDensityJetProfile_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(LocalInertWhittaker.krLocalWhittakerWeight_eq_of_inert hD hodd hdiscr ιK hp
      (Finset.mem_Icc.mp hi).1 hndvd hinert).2]
  · rw [inertPrimeJetProfile_def, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.filter_subset Odd (Finset.Icc 1 M))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hodd_i : Odd i := (Finset.mem_filter.mp hi).2
      rw [(LocalInertWhittaker.card_frobOffCmSet_eq_of_inert_odd hD hodd hdiscr ιK hp hodd_i
        hndvd hinert).2.2]
    · intro i hi hnot
      have heven_i : Even i := by
        rcases Nat.even_or_odd i with hev | hod
        · exact hev
        · exact (hnot (Finset.mem_filter.mpr ⟨hi, hod⟩)).elim
      rw [(LocalInertWhittaker.frobOffCmSet_eq_empty_of_inert_even hD hodd hdiscr ιK hp heven_i
        hndvd hinert).2, zero_mul]

/-- **Constant-Threshold Inert-Prime Jet Profile Identity**: when `ν` takes constant value `ν₀`
across `cmInflatedSubgroup ιK`, `inertPrimeJetProfile` at an inert prime `p ∤ D` equals
`(2 * Real.log p) * (oddExpJetOrderSum p M K_ord ν₀ : ℝ)`. -/
theorem inertPrimeJetProfile_const_eq_oddExpJetOrderSum.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (M K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    inertPrimeJetProfile ιK p M K_ord ν =
      (2 * Real.log (p : ℝ)) * (oddExpJetOrderSum p M K_ord ν₀ : ℝ) := by
  rw [(inertPrimeJetProfile_eq_of_inert hD hodd hdiscr ιK hp hndvd hinert M K_ord ν).2,
    oddExpJetOrderSum_def, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cmAvgJetMult_const ιK p i K_ord ν₀ hν, jetOrderMult_def]

/-- **Sharp Inert-Prime `p`-Adic Jet Divisibility Lower Bound**: at an inert prime `p ∤ D`, if
`ν τ ≤ ν_max` across `cmInflatedSubgroup ιK`, `2 * r + 1 ≤ M`, and
`(ν_max + m) * p ^ (2 * r + 1) ≤ K_ord`, then
`(((r + 1) * m : ℕ) : ℝ) * (2 * Real.log p) ≤ inertPrimeJetProfile ιK p M K_ord ν`. -/
theorem inertPrimeJetProfile_ge_of_bound.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    {M r K_ord ν_max m : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (hM : 2 * r + 1 ≤ M) (hord : (ν_max + m) * p ^ (2 * r + 1) ≤ K_ord) :
    (((r + 1) * m : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) ≤
      inertPrimeJetProfile ιK p M K_ord ν := by
  have hmono :
      inertPrimeJetProfile ιK p M K_ord (fun _ ↦ ν_max) ≤
        inertPrimeJetProfile ιK p M K_ord ν :=
    inertPrimeJetProfile_mono_and_anti ιK p M le_rfl hν
  have hconst := inertPrimeJetProfile_const_eq_oddExpJetOrderSum hD hodd hdiscr ιK hp hndvd
    hinert M K_ord ν_max (ν := fun _ ↦ ν_max) (fun _ _ ↦ rfl)
  have hlog : 0 ≤ 2 * Real.log (p : ℝ) :=
    mul_nonneg two_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le))
  have hodd_le : (((r + 1) * m : ℕ) : ℝ) ≤ (oddExpJetOrderSum p M K_ord ν_max : ℝ) :=
    Nat.cast_le.mpr (le_oddExpJetOrderSum_of_pow_le hp.one_le hM hord)
  calc (((r + 1) * m : ℕ) : ℝ) * (2 * Real.log (p : ℝ))
      ≤ (oddExpJetOrderSum p M K_ord ν_max : ℝ) * (2 * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hodd_le hlog
    _ = inertPrimeJetProfile ιK p M K_ord (fun _ ↦ ν_max) := by rw [hconst, mul_comm]
    _ ≤ inertPrimeJetProfile ιK p M K_ord ν := hmono

/-- **Strict Positivity Criterion at Inert Primes**: at an inert prime `p ∤ D`,
`inertPrimeJetProfile` is strictly positive whenever `1 ≤ M` and at least one
`τ₀ ∈ cmInflatedSubgroup ιK` satisfies `(ν τ₀ + 1) * p ≤ K_ord`. -/
theorem inertPrimeJetProfile_pos_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p M K_ord : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (hM : 1 ≤ M) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    {τ₀ : E ≃ₐ[ℚ] E} (hτ₀ : τ₀ ∈ cmInflatedSubgroup ιK)
    (hord : (ν τ₀ + 1) * p ≤ K_ord) :
    0 < inertPrimeJetProfile ιK p M K_ord ν := by
  rw [(inertPrimeJetProfile_eq_of_inert hD hodd hdiscr ιK hp hndvd hinert M K_ord ν).2]
  have h1_mem : 1 ∈ (Finset.Icc 1 M).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, ⟨0, rfl⟩⟩
  have hlog_pos : 0 < 2 * Real.log (p : ℝ) :=
    mul_pos two_pos (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt))
  have havg_pos : 0 < cmAvgJetMult ιK p 1 K_ord ν := by
    rw [cmAvgJetMult_def]
    have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
    refine mul_pos (inv_pos.mpr hcard_pos) ?_
    refine Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨τ₀, (mem_cmSet ιK τ₀).mpr hτ₀, ?_⟩
    have hpos_nat : 0 < jetOrderMult K_ord p 1 (ν τ₀) :=
      (jetOrderMult_pos_iff hp.one_le).mpr (by simpa using hord)
    exact Nat.cast_pos.mpr hpos_nat
  exact mul_pos hlog_pos (Finset.sum_pos' (fun i _ ↦ cmAvgJetMult_nonneg ιK p i K_ord ν)
    ⟨1, h1_mem, havg_pos⟩)

/-- **Kudla–Rapoport Inert Multiplicity Coupling**: at an inert prime `p ∤ D`, coupling the
Chebyshev partial sum `∑_{1 ≤ i ≤ 2r + 1} krLocalWhittakerWeight = (r + 1) * (2 log p)` with
`LocalWhittakerInversion.krInertMult p r` yields the exact lower bound
`(krInertMult p r : ℝ) * ∑_{1 ≤ i ≤ 2r + 1} krLocalWhittakerWeight ιK p i ≤
  inertPrimeJetProfile ιK p M K_ord ν`
whenever `ν τ ≤ ν_max`, `2 * r + 1 ≤ M`, and `(ν_max + krInertMult p r) * p ^ (2 * r + 1) ≤ K_ord`,
and expresses the `(r + 1)`-th multiplicity jump via `localSiegelDensityFn p (r + 1) 0`. -/
theorem inertPrimeJetProfile_ge_krInertMult_of_pow_le.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    {M r K_ord ν_max : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (hM : 2 * r + 1 ≤ M)
    (hord : (ν_max + krInertMult p r) * p ^ (2 * r + 1) ≤ K_ord) :
    (krInertMult p r : ℝ) * (∑ i ∈ Finset.Icc 1 (2 * r + 1), krLocalWhittakerWeight ιK p i) ≤
      inertPrimeJetProfile ιK p M K_ord ν ∧
    (∑ i ∈ Finset.Icc 1 (2 * r + 1), krLocalWhittakerWeight ιK p i) =
      ((r + 1 : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) ∧
    ((krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ)) * Real.log (p : ℝ) =
      localSiegelDensityFn p (r + 1) 0 * Real.log (p : ℝ) := by
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 (2 * r + 1), krLocalWhittakerWeight ιK p i =
        ((r + 1 : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) := by
    rw [LocalInertWhittaker.sum_Icc_krLocalWhittakerWeight_of_inert hD hodd hdiscr ιK hp hndvd
      hinert (2 * r + 1)]
    have hd : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hd]
  have hge := inertPrimeJetProfile_ge_of_bound hD hodd hdiscr ιK hp hndvd hinert hν hM hord
  have hjump : (krInertMult p (r + 1) : ℝ) - (krInertMult p r : ℝ) =
      localSiegelDensityFn p (r + 1) 0 := by
    have hrec : ∀ n : ℕ,
        (krInertMult p (n + 1) : ℝ) - (krInertMult p n : ℝ) =
          weightedDivisorSum (1 : ℕ →* ℝ) 1 (p ^ (n + 1)) := by
      intro n
      induction n with
      | zero =>
        rw [zero_add, pow_one, krInertMult_succ, krInertMult_zero]
        have hp1 : p = p ^ (0 + 1) := (pow_one p).symm
        rw [hp1, weightedDivisorSum_prime_pow_succ (1 : ℕ →* ℝ) 1 hp 0]
        simp only [MonoidHom.one_apply, one_mul, pow_one, pow_zero, weightedDivisorSum_one,
          Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        ring
      | succ k ih =>
        have h2k : (krInertMult p (k + 2) : ℝ) =
            (p : ℝ) * (krInertMult p (k + 1) : ℝ) + ((k : ℝ) + 3) := by
          rw [krInertMult_succ p (k + 1)]
          push_cast
          ring
        have h1k : (krInertMult p (k + 1) : ℝ) =
            (p : ℝ) * (krInertMult p k : ℝ) + ((k : ℝ) + 2) := by
          rw [krInertMult_succ p k]
          push_cast
          ring
        rw [weightedDivisorSum_prime_pow_succ (1 : ℕ →* ℝ) 1 hp (k + 1)]
        simp only [MonoidHom.one_apply, one_mul, pow_one]
        rw [← ih, h2k, h1k]
        ring
    rw [hrec r, ← eval_one_localWhittakerPoly _ hp 1 (r + 1),
      eval_one_localWhittakerPoly_siegel rfl (r + 1)]
  refine ⟨?_, hsum_eq, congrArg (· * Real.log (p : ℝ)) hjump⟩
  rw [hsum_eq]
  have hrw : (krInertMult p r : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 * Real.log (p : ℝ))) =
      (((r + 1) * krInertMult p r : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) := by
    push_cast
    ring
  rw [hrw]
  exact hge

end InertPrimeJetProfile

/-! ### Section 3: Galois-Orbit Divisibility Profiles, Stabilization & Global Lower Bounds -/

section GaloisOrbitProfiles

/-- Subgroup-averaged prime-`p` Galois-orbit `p`-adic jet divisibility profile across an arbitrary
Galois subgroup `H_sub : Subgroup (E ≃ₐ[ℚ] E)` up to prime-power exponent cutoff `M`. -/
@[expose]
def galoisOrbitLocalProfile.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((subSet H_sub).card : ℝ)⁻¹ *
    ∑ u ∈ subSet H_sub,
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ∑ i ∈ Finset.Icc 1 M,
          ∑ σ ∈ frobOffCmSet ιK p i,
            (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ)

/-- Definitional unfolding of `galoisOrbitLocalProfile`. -/
theorem galoisOrbitLocalProfile_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    galoisOrbitLocalProfile ιK H_sub p M K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
        ∑ u ∈ subSet H_sub,
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ∑ i ∈ Finset.Icc 1 M,
              ∑ σ ∈ frobOffCmSet ιK p i,
                (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ) :=
  rfl

/-- Nonnegativity of `galoisOrbitLocalProfile` for every Galois subgroup `H_sub` and `1 ≤ p`. -/
theorem galoisOrbitLocalProfile_nonneg.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    {p : ℕ} (hp : 1 ≤ p) (M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ galoisOrbitLocalProfile ιK H_sub p M K_ord ν := by
  rw [galoisOrbitLocalProfile_def]
  have hc_nn : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hp))
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hc_nn
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Monotonicity of `galoisOrbitLocalProfile` in the exponent cutoff `M`. -/
theorem galoisOrbitLocalProfile_mono_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    {p M₁ M₂ : ℕ} (hp : 1 ≤ p) (hM : M₁ ≤ M₂) (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    galoisOrbitLocalProfile ιK H_sub p M₁ K_ord ν ≤
      galoisOrbitLocalProfile ιK H_sub p M₂ K_ord ν := by
  rw [galoisOrbitLocalProfile_def, galoisOrbitLocalProfile_def]
  have hc_nn : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hp))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_left ?_ hc_nn) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM) fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Monotonicity of `galoisOrbitLocalProfile` in `K_ord` and antitonicity in `ν` for any subgroup
`H_sub ≤ cmInflatedSubgroup ιK`. -/
theorem galoisOrbitLocalProfile_mono_and_anti.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {p : ℕ} (hp : 1 ≤ p) (M : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ} (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    galoisOrbitLocalProfile ιK H_sub p M K₁ ν₂ ≤
      galoisOrbitLocalProfile ιK H_sub p M K₂ ν₁ := by
  rw [galoisOrbitLocalProfile_def, galoisOrbitLocalProfile_def]
  have hc_nn : 0 ≤ (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (Nat.one_le_cast.mpr hp))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun σ hσ ↦ ?_) hc_nn) (by positivity)
  have hu_mem : u ∈ H_sub := (mem_subSet H_sub u).mp hu
  have hnot : σ ∉ cmInflatedSubgroup ιK := (mem_frobOffCmSet_iff ιK p i σ).mp hσ |>.2
  have hcm : u⁻¹ * cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
    reflex_mem_cm hneg ιK hH_sub hu_mem hnot
  exact Nat.cast_le.mpr
    ((jetOrderMult_mono_ord hK p i _).trans
      (jetOrderMult_anti_threshold K₂ p i (hν _ hcm)))

/-- **Subgroup-Universal Split-Prime Vanishing**: at every unramified split prime `p ∤ D`,
`galoisOrbitLocalProfile` vanishes for EVERY Galois subgroup `H_sub`. -/
theorem galoisOrbitLocalProfile_eq_zero_of_split.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hsplit :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1)
    (M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    galoisOrbitLocalProfile ιK H_sub p M K_ord ν = 0 := by
  rw [galoisOrbitLocalProfile_def]
  have hinner : ∀ u ∈ subSet H_sub,
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ∑ i ∈ Finset.Icc 1 M,
          ∑ σ ∈ frobOffCmSet ιK p i,
            (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ) = 0 := by
    intro u _
    have hzero : ∑ i ∈ Finset.Icc 1 M,
        ∑ σ ∈ frobOffCmSet ιK p i,
          (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(LocalInertWhittaker.frobOffCmSet_eq_empty_of_split hD hodd hdiscr ιK hp i hndvd
        hsplit).1, Finset.sum_empty]
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_zero hinner, mul_zero]

/-- **Subgroup-Universal Inert Odd-Exponent Localization**: at an inert prime `p ∤ D`, even
exponents vanish inside `galoisOrbitLocalProfile` for EVERY Galois subgroup `H_sub`. -/
theorem galoisOrbitLocalProfile_eq_odd_of_inert.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    galoisOrbitLocalProfile ιK H_sub p M K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
        ∑ u ∈ subSet H_sub,
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ∑ i ∈ (Finset.Icc 1 M).filter Odd,
              ∑ σ ∈ frobOffCmSet ιK p i,
                (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ) := by
  rw [galoisOrbitLocalProfile_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset Odd (Finset.Icc 1 M)) fun i hi hnot ↦ ?_
  have heven_i : Even i := by
    rcases Nat.even_or_odd i with hev | hod
    · exact hev
    · exact (hnot (Finset.mem_filter.mpr ⟨hi, hod⟩)).elim
  rw [(LocalInertWhittaker.frobOffCmSet_eq_empty_of_inert_even hD hodd hdiscr ιK hp heven_i hndvd
    hinert).1, Finset.sum_empty]

/-- **Full-CM Galois-Orbit Factorization**: over the full inflated CM subgroup
`H_sub = cmInflatedSubgroup ιK` in an abelian CM extension `E / ℚ` (`discr K < 0`),
`galoisOrbitLocalProfile` coincides identically with `inertPrimeJetProfile`. -/
theorem galoisOrbitLocalProfile_cmInflated_eq_inertPrimeJetProfile.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    galoisOrbitLocalProfile ιK (cmInflatedSubgroup ιK) p M K_ord ν =
      inertPrimeJetProfile ιK p M K_ord ν := by
  rw [galoisOrbitLocalProfile_def, subSet_cmInflated_eq_cmSet, inertPrimeJetProfile_def]
  have hdist :
      ∑ u ∈ cmSet ιK,
          (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
            ∑ i ∈ Finset.Icc 1 M,
              ∑ σ ∈ frobOffCmSet ιK p i,
                (((jetOrderMult K_ord p i (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) : ℕ)) : ℝ) =
        ∑ i ∈ Finset.Icc 1 M,
          ∑ u ∈ cmSet ιK,
            (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
              ∑ σ ∈ frobOffCmSet ιK p i,
                (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := by
    simp_rw [Finset.mul_sum, jetOrderMult_def]
    rw [Finset.sum_comm]
  rw [hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact local_serreTate_avg_eq_whittaker_mul hdiscr ιK p i K_ord ν

/-- **CM-Subgroup Translation Invariance of `inertPrimeJetProfile`**: in an abelian extension
`E / ℚ`, left-translating the threshold profile `ν` by any `g ∈ cmInflatedSubgroup ιK` leaves
`inertPrimeJetProfile` unchanged. -/
theorem inertPrimeJetProfile_translate_invariance.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsAbelianGalois ℚ E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {g : E ≃ₐ[ℚ] E} (hg : g ∈ cmInflatedSubgroup ιK)
    (p M K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p M K_ord (fun τ ↦ ν (g * τ)) =
      inertPrimeJetProfile ιK p M K_ord ν := by
  rw [inertPrimeJetProfile_def, inertPrimeJetProfile_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [cmAvgJetMult_def, cmAvgJetMult_def]
  congr 1
  have h1 :
      ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν (g * τ) : ℕ)) : ℝ) =
        ∑ u ∈ cmSet ιK, (((K_ord / p ^ i - ν (u⁻¹ * g) : ℕ)) : ℝ) := by
    have hinv := sum_cmSet_inv_mul_eq ιK (cmInflatedSubgroup ιK).one_mem
      (fun τ ↦ (((K_ord / p ^ i - ν (g * τ) : ℕ)) : ℝ))
    rw [← hinv]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_one, mul_comm' g u⁻¹]
  rw [h1]
  exact sum_cmSet_inv_mul_eq ιK hg (fun τ ↦ (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))

/-- **Sub-Threshold Cutoff Stabilization of `inertPrimeJetProfile`**: whenever `p.Prime`,
`1 ≤ ν τ`, and `K_ord ≤ N_cut * ν τ` on `cmInflatedSubgroup ιK`, both `N_cut` and `K_ord` exponent
truncations of `inertPrimeJetProfile` coincide with `min N_cut K_ord`. -/
theorem inertPrimeJetProfile_cutoff_eq_min.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {p K_ord N_cut : ℕ} (hp : p.Prime) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ τ, τ ∈ cmInflatedSubgroup ιK → 1 ≤ ν τ)
    (hν_cut : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν τ) :
    inertPrimeJetProfile ιK p N_cut K_ord ν =
      inertPrimeJetProfile ιK p (min N_cut K_ord) K_ord ν ∧
    inertPrimeJetProfile ιK p K_ord K_ord ν =
      inertPrimeJetProfile ιK p (min N_cut K_ord) K_ord ν := by
  have hfor_M : ∀ {M : ℕ}, min N_cut K_ord ≤ M →
      inertPrimeJetProfile ιK p M K_ord ν =
        inertPrimeJetProfile ιK p (min N_cut K_ord) K_ord ν := fun {M} hM ↦ by
    rw [inertPrimeJetProfile_def, inertPrimeJetProfile_def]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun i hi hni ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hout : min N_cut K_ord < i := by
      by_contra hle
      exact hni (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
    have hvan : cmAvgJetMult ιK p i K_ord ν = 0 :=
      cmAvgJetMult_vanish_of_le ιK p i K_ord fun τ hτ ↦
        (div_prime_pow_lt_of_gt_min (hν_pos τ hτ) (hν_cut τ hτ) hp hi1 (Or.inr hout)).1.le
    rw [hvan, mul_zero]
  exact ⟨hfor_M (min_le_left N_cut K_ord), hfor_M (min_le_right N_cut K_ord)⟩

/-- **Global-to-Local Prime Isolation**: for every prime `p ≤ N_cut`, the local `p`-adic jet
profile `inertPrimeJetProfile ιK p N_cut K_ord ν` is bounded above by the global Whittaker finite
jet pairing `krWhittakerFiniteJet ιK N_cut K_ord ν`. -/
theorem inertPrimeJetProfile_le_krWhittakerFiniteJet.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {p N_cut : ℕ} (hp : p.Prime) (hpN : p ≤ N_cut)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    inertPrimeJetProfile ιK p N_cut K_ord ν ≤ krWhittakerFiniteJet ιK N_cut K_ord ν := by
  rw [krWhittakerFiniteJet_def, inertPrimeJetProfile_def]
  have hp_mem : p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  exact Finset.single_le_sum
    (fun q _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (LocalSplitWhittaker.krLocalWhittakerWeight_nonneg ιK q i)
        (cmAvgJetMult_nonneg ιK q i K_ord ν))
    hp_mem

/-- **Single Inert-Prime Global Lower Bound on `jetAvg`**: in an abelian CM extension `E / ℚ`
containing `K` (`discr K = -D`, `Odd D`), isolating any single unramified inert prime `p ∤ D` with
`p ≤ N_cut`, `2 * r + 1 ≤ N_cut`, `ν τ ≤ ν_max` on `cmInflatedSubgroup ιK`, and
`(ν_max + m) * p ^ (2 * r + 1) ≤ K_ord` yields the explicit global lower bound
`(((r + 1) * m : ℕ) : ℝ) * (2 * Real.log p) ≤ jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν`. -/
theorem single_inert_prime_lower_bound_jetAvg.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p N_cut r K_ord ν_max m : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (hpN : p ≤ N_cut) (hN : 2 * r + 1 ≤ N_cut) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (hord : (ν_max + m) * p ^ (2 * r + 1) ≤ K_ord) :
    (((r + 1) * m : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) ≤
      jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν := by
  have hneg : NumberField.discr K < 0 := (discr_neg_of_fundamental hD hdiscr).2
  rw [jetAvg_cmInflated_eq_krWhittakerFiniteJet hneg ιK N_cut K_ord ν]
  exact (inertPrimeJetProfile_ge_of_bound hD hodd hdiscr ιK hp hndvd hinert hν hN hord).trans
    (inertPrimeJetProfile_le_krWhittakerFiniteJet ιK hp hpN K_ord ν)

/-- **Stabilized Sub-Order Global Inert-Prime Lower Bound**: under the cutoff stabilization
hypotheses `1 ≤ ν τ` and `K_ord ≤ N_cut * ν τ` on `cmInflatedSubgroup ιK`, `jetAvg` at cutoff
`N_cut` equals `jetAvg` at cutoff `K_ord`, so any single inert prime `p ∤ D` with `p ≤ K_ord` and
`2 * r + 1 ≤ K_ord` lower-bounds `jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν` directly. -/
theorem single_inert_prime_lower_bound_jetAvg_stabilized.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p N_cut r K_ord ν_max m : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D))
    (hinert :
      let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1)
    (hpK : p ≤ K_ord) (hK : 2 * r + 1 ≤ K_ord) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ τ, τ ∈ cmInflatedSubgroup ιK → 1 ≤ ν τ)
    (hν_cut : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν τ)
    (hν_max : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ ≤ ν_max)
    (hord : (ν_max + m) * p ^ (2 * r + 1) ≤ K_ord) :
    (((r + 1) * m : ℕ) : ℝ) * (2 * Real.log (p : ℝ)) ≤
      jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν := by
  have hstab := (jetAvg_and_krUniformFiniteJet_cutoff_eq hD hdiscr ιK le_rfl hν_pos hν_cut).1
  rw [hstab]
  exact single_inert_prime_lower_bound_jetAvg hD hodd hdiscr ιK hp hndvd hinert hpK hK hν_max hord

end GaloisOrbitProfiles

/-! ### Section 4: Closed Ground Non-Vacuity Witnesses on `CyclotomicField 12 ℚ` -/

section ConcreteWitnesses

local instance instKjoCycTwelveExt : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
  CyclotomicField.isCyclotomicExtension 12 ℚ

local instance instKjoCycTwelveAbGalois : IsAbelianGalois ℚ (CyclotomicField 12 ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {12} ℚ (CyclotomicField 12 ℚ)

local instance instKjoCycTwelveCM : IsCMField (CyclotomicField 12 ℚ) :=
  NumberField.IsCMField.of_cyclotomicField 12 (by omega)

/-- Closed ground realization on `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ` (`D = 3`): verifies exact
inert-prime jet evaluation `8 * log 5` at `p = 5` (`K_ord = 25, ν = 1`), strict positivity, global
`jetAvg` lower bound, split-prime vanishing at `p = 7`, and dyadic sub-order stabilized lower bound
`16 * log 2` at `p = 2` (`N_cut = 10 < K_ord = 20, ν = 2`). -/
private example :
    let ι := LocalInertWhittaker.quadNeg3ToCyc12
    inertPrimeJetProfile ι 5 3 25 (fun _ ↦ 1) = 8 * Real.log 5 ∧
      0 < inertPrimeJetProfile ι 5 3 25 (fun _ ↦ 1) ∧
      8 * Real.log 5 ≤ jetAvg ι (cmInflatedSubgroup ι) 10 25 (fun _ ↦ 1) ∧
      inertPrimeJetProfile ι 7 3 25 (fun _ ↦ 1) = 0 ∧
      inertPrimeJetProfile ι 2 10 20 (fun _ ↦ 2) = 16 * Real.log 2 ∧
      16 * Real.log 2 ≤ jetAvg ι (cmInflatedSubgroup ι) 10 20 (fun _ ↦ 2) := by
  intro ι
  obtain ⟨_, _, hD3, hodd3, hdiscr3⟩ := quadNeg3_discr_props
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hinert5 : _root_.UnitaryShimura.quadChar 3 hD3 (5 : ZMod 3) = -1 := by
    let _instP5 : Fact (Nat.Prime 5) := ⟨hp5⟩
    have hleg5 : legendreSym 5 (-((3 : ℕ) : ℤ)) = -1 := by norm_num
    have hcast5 : (5 : ZMod 3) = ((5 : ℕ) : ZMod 3) := by simp
    rw [hcast5, quadChar_odd_prime_eq_legendreSym hD3 hodd3 (by norm_num), hleg5, Int.cast_neg,
      Int.cast_one]
  have hsplit7 : _root_.UnitaryShimura.quadChar 3 hD3 (7 : ZMod 3) = 1 := by
    let _instP7 : Fact (Nat.Prime 7) := ⟨hp7⟩
    have hleg7 : legendreSym 7 (-((3 : ℕ) : ℤ)) = 1 := by norm_num
    have hcast7 : (7 : ZMod 3) = ((7 : ℕ) : ZMod 3) := by simp
    rw [hcast7, quadChar_odd_prime_eq_legendreSym hD3 hodd3 (by norm_num), hleg7, Int.cast_one]
  have hinert2 : _root_.UnitaryShimura.quadChar 3 hD3 (2 : ZMod 3) = -1 :=
    (quadChar_two_eq_neg_one_iff_mod_eight_eq_three hD3 hodd3).mpr (by norm_num)
  have hval5 : inertPrimeJetProfile ι 5 3 25 (fun _ ↦ 1) = 8 * Real.log 5 := by
    rw [inertPrimeJetProfile_const_eq_oddExpJetOrderSum hD3 hodd3 hdiscr3 ι hp5 (by norm_num)
      hinert5 3 25 1 (fun _ _ ↦ rfl)]
    have hodd5 : oddExpJetOrderSum 5 3 25 1 = 4 := by
      rw [oddExpJetOrderSum_def]
      decide
    rw [hodd5]
    norm_num
    ring
  have hpos5 : 0 < inertPrimeJetProfile ι 5 3 25 (fun _ ↦ 1) :=
    inertPrimeJetProfile_pos_of_inert hD3 hodd3 hdiscr3 ι hp5 (by norm_num) hinert5
      (M := 3) (K_ord := 25) (ν := fun _ ↦ 1) (by norm_num)
      (cmInflatedSubgroup ι).one_mem (by norm_num)
  have hglob5 : 8 * Real.log 5 ≤ jetAvg ι (cmInflatedSubgroup ι) 10 25 (fun _ ↦ 1) := by
    have h := single_inert_prime_lower_bound_jetAvg hD3 hodd3 hdiscr3 ι hp5 (by norm_num) hinert5
      (N_cut := 10) (r := 0) (K_ord := 25) (ν := fun _ ↦ 1) (ν_max := 1) (m := 4)
      (by norm_num) (by norm_num) (fun _ _ ↦ le_rfl) (by norm_num)
    norm_num at h
    linarith
  have hzero7 : inertPrimeJetProfile ι 7 3 25 (fun _ ↦ 1) = 0 :=
    inertPrimeJetProfile_eq_zero_of_split hD3 hodd3 hdiscr3 ι hp7 (by norm_num) hsplit7 3 25 _
  have hval2 : inertPrimeJetProfile ι 2 10 20 (fun _ ↦ 2) = 16 * Real.log 2 := by
    rw [inertPrimeJetProfile_const_eq_oddExpJetOrderSum hD3 hodd3 hdiscr3 ι Nat.prime_two
      (by norm_num) hinert2 10 20 2 (fun _ _ ↦ rfl)]
    have hodd2 : oddExpJetOrderSum 2 10 20 2 = 8 := by
      rw [oddExpJetOrderSum_def]
      decide
    rw [hodd2]
    norm_num
    ring
  have hglob2 : 16 * Real.log 2 ≤ jetAvg ι (cmInflatedSubgroup ι) 10 20 (fun _ ↦ 2) := by
    have h := single_inert_prime_lower_bound_jetAvg_stabilized hD3 hodd3 hdiscr3 ι Nat.prime_two
      (by norm_num) hinert2 (N_cut := 10) (r := 0) (K_ord := 20) (ν := fun _ ↦ 2) (ν_max := 2)
      (m := 8) (by norm_num) (by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ le_rfl) (by norm_num)
    norm_num at h
    linarith
  exact ⟨hval5, hpos5, hglob5, hzero7, hval2, hglob2⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaJetOrder
