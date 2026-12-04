/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ColmezFaltingsHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factors

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaged Colmez CM Faltings Height Formula, Ramification Shifts, and Kudla Zeta Bridge

This module formalizes the averaged Colmez CM Faltings height formula over a CM extension `E / E⁺`
of genus `g`, its prime-ramification and local Euler-factor correction terms, its functional-
equation `s = 0 ↔ s = 1` reflection via Deligne's archimedean Gamma factor `Γ_ℝ` and Kudla's
zeta constant term `-γ - log(2π)`, and its Arakelov height comparison, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Averaged Colmez CM Faltings height and discriminant–conductor towers (`cmAvgFaltingsHeight`,
   `ramificationLogTerm`)**: Proves exact equivalences between the discriminant form
   `-(1/2) (L'/L(0, χ) + (1/2) log |d_E|) + (1/4) log |d_{E⁺}| - (g/2) log(2π)`, the conductor
   ratio form `|d_E| / |d_{E⁺}|`, and the relative-conductor tower `|d_E| = |d_{E⁺}|² · f_{rel}`,
   direct-sum additivity, exact bridges to `avgColmezFaltingsHeight`, and `g = 1` Chowla–Selberg
   specialization.
2. **Prime-ramification decomposition and local Euler-factor shifts (`primeRamificationWeight`,
   `localEulerFactor`, `badPrimeEulerProduct`, `localEulerLogDerivShift`)**: Decomposes
   `(1/4) log(|d_E| / |d_{E⁺}|)` over prime divisors separating wild dyadic (`p = 2`) from tame
   odd ramified primes, proves exact analytic logarithmic derivatives of `1 - α p^{-s}` at `s = 0`
   (ramified `0` vs inert `-(1/2) log p`), and proves the exact finite-set imprimitive-to-primitive
   `L`-function height shift.
3. **Functional-equation `s = 0 ↔ s = 1` reflection and Kudla–Arakelov bridge (`completedHeckeL`)**:
   Proves `logDeriv Γ_ℝ 1 + logDeriv Γ_ℝ 2 = kudlaArchZetaConstTerm (2π) = -γ - log(2π)`, deduces
   the exact `s = 0 ↔ s = 1` reflection of `cmAvgFaltingsHeight` with cancellation of
   `kudlaLogConst = -γ`, and proves compatibility with `ArakelovPairing.ofGreenKernel` for
   `kudlaZetaGreenKernel`.

## References

* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), no. 3, 625–683.
* X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. (2) **187** (2018),
  no. 2, 533–638.
* F. Andreatta, E. Z. Goren, B. Howard, and K. Madapusi Pera, *Faltings heights of abelian
  varieties with complex multiplication*, Ann. of Math. (2) **187** (2018), no. 2, 391–531.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Colmez conjecture, Faltings height, CM field, Artin conductor, Euler factor, functional equation,
Kudla Green function, Arakelov height
-/

public noncomputable section

open Filter Finset Topology
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMHeightFormula

/-! ### 1. Averaged Colmez CM Faltings Height and Discriminant–Conductor Towers -/

section AveragedColmezHeight

/-- The **averaged Colmez CM Faltings height** of a CM extension `E / E⁺` of genus `g` with
quadratic Hecke/Dirichlet `L`-logarithmic derivative `lLogDerivZero = (L'/L)(0, χ_{E/E⁺})` and
absolute discriminants `dE = |d_E|`, `dEplus = |d_{E⁺}|`:
`h_Fal^{avg}(E) = -(1/2) (L'/L(0, χ) + (1/2) log |d_E|) + (1/4) log |d_{E⁺}| - (g/2) log (2π)`. -/
@[expose]
def cmAvgFaltingsHeight (g : ℕ) (lLogDerivZero : ℝ) (dE dEplus : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * (lLogDerivZero + (1 / 2 : ℝ) * Real.log (dE : ℝ)) +
    (1 / 4 : ℝ) * Real.log (dEplus : ℝ) - ((g : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Defining formula for `cmAvgFaltingsHeight`. -/
theorem cmAvgFaltingsHeight_def (g : ℕ) (lLogDerivZero : ℝ) (dE dEplus : ℕ) :
    cmAvgFaltingsHeight g lLogDerivZero dE dEplus =
      -(1 / 2 : ℝ) * (lLogDerivZero + (1 / 2 : ℝ) * Real.log (dE : ℝ)) +
        (1 / 4 : ℝ) * Real.log (dEplus : ℝ) - ((g : ℝ) / 2) * Real.log (2 * Real.pi) :=
  rfl

/-- Discriminant ramification logarithm `(1/4) (log |d_E| - log |d_{E⁺}|)` appearing in the
averaged Colmez CM Faltings height formula. -/
@[expose]
def ramificationLogTerm (dE dEplus : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (Real.log (dE : ℝ) - Real.log (dEplus : ℝ))

/-- Defining formula for `ramificationLogTerm`. -/
theorem ramificationLogTerm_def (dE dEplus : ℕ) :
    ramificationLogTerm dE dEplus = (1 / 4 : ℝ) * (Real.log (dE : ℝ) - Real.log (dEplus : ℝ)) :=
  rfl

/-- Separation of `cmAvgFaltingsHeight` into `L`-derivative, discriminant ramification, and
archimedean `2π`-period contributions. -/
theorem cmAvgFaltingsHeight_eq_sub_ramificationLogTerm (g : ℕ) (l : ℝ) (dE dEplus : ℕ) :
    cmAvgFaltingsHeight g l dE dEplus =
      -(1 / 2 : ℝ) * l - ramificationLogTerm dE dEplus -
        ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [cmAvgFaltingsHeight_def, ramificationLogTerm_def]
  ring

/-- Conductor-ratio form of `cmAvgFaltingsHeight` in terms of
`f(Ind(χ_{E/E⁺})) = |d_E| / |d_{E⁺}|`. -/
theorem cmAvgFaltingsHeight_eq_ratio (g : ℕ) (l : ℝ) {dE dEplus : ℕ}
    (hdE : 0 < dE) (hdEplus : 0 < dEplus) :
    cmAvgFaltingsHeight g l dE dEplus =
      -(1 / 2 : ℝ) * (l + (1 / 2 : ℝ) * Real.log ((dE : ℝ) / (dEplus : ℝ))) -
        ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hdE' : (dE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdE.ne'
  have hdEp' : (dEplus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEplus.ne'
  rw [cmAvgFaltingsHeight_def, Real.log_div hdE' hdEp']
  ring

/-- **Discriminant–Conductor Tower Equivalence**: under the relative discriminant tower law
`|d_E| = |d_{E⁺}|² · f_{rel}`, the Artin conductor is `|d_{E⁺}| · f_{rel}` and
`cmAvgFaltingsHeight` equals `-(1/2) (l + (1/2) log(|d_{E⁺}| · f_{rel})) - (g/2) log(2π)`. -/
theorem cmAvgFaltingsHeight_eq_artinConductor (g : ℕ) (l : ℝ) {dE dEplus relCond : ℕ}
    (hdEplus : 0 < dEplus) (hrel : 0 < relCond) (htower : dE = dEplus ^ 2 * relCond) :
    cmAvgFaltingsHeight g l dE dEplus =
      -(1 / 2 : ℝ) * (l + (1 / 2 : ℝ) * Real.log ((dEplus * relCond : ℕ) : ℝ)) -
        ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hdEp' : (dEplus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEplus.ne'
  have hrel' : (relCond : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrel.ne'
  rw [cmAvgFaltingsHeight_def, htower, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
    Real.log_mul (pow_ne_zero 2 hdEp') hrel', Real.log_pow, Real.log_mul hdEp' hrel']
  norm_num
  ring

/-- Splitting `cmAvgFaltingsHeight` into totally-real base discriminant `log |d_{E⁺}|` and relative
CM discriminant `log f_{rel}` under `|d_E| = |d_{E⁺}|² · f_{rel}`. -/
theorem cmAvgFaltingsHeight_eq_base_rel_split (g : ℕ) (l : ℝ) {dE dEplus relCond : ℕ}
    (hdEplus : 0 < dEplus) (hrel : 0 < relCond) (htower : dE = dEplus ^ 2 * relCond) :
    cmAvgFaltingsHeight g l dE dEplus =
      -(1 / 2 : ℝ) * l - (1 / 4 : ℝ) * Real.log (dEplus : ℝ) -
        (1 / 4 : ℝ) * Real.log (relCond : ℝ) - ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hdEp' : (dEplus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEplus.ne'
  have hrel' : (relCond : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrel.ne'
  rw [cmAvgFaltingsHeight_eq_artinConductor g l hdEplus hrel htower, Nat.cast_mul,
    Real.log_mul hdEp' hrel']
  ring

/-- **Direct-Sum / Product Additivity** of `cmAvgFaltingsHeight` under products of CM fields. -/
theorem cmAvgFaltingsHeight_add (g₁ g₂ : ℕ) (l₁ l₂ : ℝ) {dE₁ dE₂ dEplus₁ dEplus₂ : ℕ}
    (hdE₁ : 0 < dE₁) (hdE₂ : 0 < dE₂) (hdEp₁ : 0 < dEplus₁) (hdEp₂ : 0 < dEplus₂) :
    cmAvgFaltingsHeight (g₁ + g₂) (l₁ + l₂) (dE₁ * dE₂) (dEplus₁ * dEplus₂) =
      cmAvgFaltingsHeight g₁ l₁ dE₁ dEplus₁ + cmAvgFaltingsHeight g₂ l₂ dE₂ dEplus₂ := by
  have h1 : (dE₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdE₁.ne'
  have h2 : (dE₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdE₂.ne'
  have h3 : (dEplus₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEp₁.ne'
  have h4 : (dEplus₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEp₂.ne'
  rw [cmAvgFaltingsHeight_def, cmAvgFaltingsHeight_def, cmAvgFaltingsHeight_def,
    Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Real.log_mul h1 h2, Real.log_mul h3 h4]
  ring

/-- **Multi-Component Bridge to `ColmezFaltingsHeight.avgColmezFaltingsHeight`**: when the induced
quadratic character `cmQuadInducedChar A` of a finite Galois CM action `A` has inner product `1`
with every component `i ∈ I` of an Artin `L`-spectrum `L` and `0` with every `i ∉ I`, and the
product of component conductors equals `|d_E| / |d_{E⁺}|`, then `avgColmezFaltingsHeight A L`
coincides exactly with `cmAvgFaltingsHeight S.genus (∑ i ∈ I, L.logDerivZero i) dE dEplus`. -/
theorem avgColmezFaltingsHeight_eq_cmAvgFaltingsHeight_sum
    {G Ω ι : Type*} [Group G] [Fintype G] [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    {S : CmInvolution Ω} (A : GaloisCmAction G S) (L : ArtinCharacterSpectrum G ι)
    (I : Finset ι) (dE dEplus : ℕ) (hdE : 0 < dE) (hdEplus : 0 < dEplus)
    (hsum : ∀ i : ι, ∑ σ : G, L.char i σ = 0)
    (hip : ∀ i : ι,
      (((Fintype.card G : ℂ)⁻¹ *
        ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) = if i ∈ I then 1 else 0)
    (hcond : ∏ i ∈ I, L.conductor i = (dE : ℝ) / (dEplus : ℝ)) :
    avgColmezFaltingsHeight A L =
      cmAvgFaltingsHeight S.genus (∑ i ∈ I, L.logDerivZero i) dE dEplus := by
  rw [avg_colmezFaltingsHeight_eq A L hsum, cmAvgFaltingsHeight_eq_ratio _ _ hdE hdEplus]
  have hsum_split :
      (∑ i : ι,
        (((Fintype.card G : ℂ)⁻¹ *
          ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) *
          (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) =
        (∑ i ∈ I, L.logDerivZero i) +
          (1 / 2 : ℝ) * Real.log ((dE : ℝ) / (dEplus : ℝ)) := by
    have h1 :
        (∑ i : ι,
          (((Fintype.card G : ℂ)⁻¹ *
            ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) *
            (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) =
          ∑ i ∈ I, (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i)) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [hip i, hi, ↓reduceIte, one_mul]
      · intro i _ hi
        simp only [hip i, hi, ↓reduceIte, zero_mul]
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Real.log_prod (fun i _ ↦ (L.conductor_pos i).ne'), hcond]
  rw [hsum_split]

/-- **Single-Component Bridge to `ColmezFaltingsHeight.avgColmezFaltingsHeight`**: specialization
when `cmQuadInducedChar A` matches a single irreducible Artin component `i₀ : ι` with conductor
`|d_E| / |d_{E⁺}|`. -/
theorem avgColmezFaltingsHeight_eq_cmAvgFaltingsHeight_single
    {G Ω ι : Type*} [Group G] [Fintype G] [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    {S : CmInvolution Ω} (A : GaloisCmAction G S) (L : ArtinCharacterSpectrum G ι)
    (i₀ : ι) (dE dEplus : ℕ) (hdE : 0 < dE) (hdEplus : 0 < dEplus)
    (hsum : ∀ i : ι, ∑ σ : G, L.char i σ = 0)
    (hip : ∀ i : ι,
      (((Fintype.card G : ℂ)⁻¹ *
        ∑ σ : G, cmQuadInducedChar A σ * star (L.char i σ)).re) = if i = i₀ then 1 else 0)
    (hcond : L.conductor i₀ = (dE : ℝ) / (dEplus : ℝ)) :
    avgColmezFaltingsHeight A L =
      cmAvgFaltingsHeight S.genus (L.logDerivZero i₀) dE dEplus := by
  have h := avgColmezFaltingsHeight_eq_cmAvgFaltingsHeight_sum A L {i₀} dE dEplus hdE hdEplus
    hsum (fun i ↦ by simpa [Finset.mem_singleton] using hip i) (by simpa using hcond)
  simpa using h

/-- Exact `g = 1` specialization for an imaginary quadratic field `ℚ(√D)` (`d_{E⁺} = 1`,
`d_E = |D|`), coinciding with `colmezFaltingsHeight`. -/
theorem cmAvgFaltingsHeight_imagQuad (D : ℤ) (hD : D ≠ 0) (Φ : CmType quadCmInv) :
    cmAvgFaltingsHeight 1 (quadLogDerivZero D) D.natAbs 1 =
      colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum D hD) := by
  rw [cmAvgFaltingsHeight_def, colmezFaltingsHeight_imagQuad D hD Φ]
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  ring

/-- **Genus-1 Chowla–Selberg Identification**: for every fundamental discriminant `D` with
`L(0, χ_D) > 0`, `cmAvgFaltingsHeight 1 (quadLogDerivZero D) D.natAbs 1 = -log (2π Ω_K)`. -/
theorem cmAvgFaltingsHeight_imagQuad_eq_neg_log_period {D : ℤ}
    (hD : IsFundamentalDiscriminant D) (hL0 : 0 < quadDirichletLZero D) :
    cmAvgFaltingsHeight 1 (quadLogDerivZero D) D.natAbs 1 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod D) := by
  rw [cmAvgFaltingsHeight_imagQuad D hD.ne_zero quadCmType,
    colmezFaltingsHeight_imagQuad_eq_neg_log_period hD hL0 quadCmType]

end AveragedColmezHeight

/-! ### 2. Prime-Ramification Decomposition and Local Euler-Factor Shifts -/

section RamificationAndEulerShifts

/-- Local prime ramification weight `(v_p(|d_E|) - v_p(|d_{E⁺}|)) / 4` at a prime `p`. -/
@[expose]
def primeRamificationWeight (dE dEplus p : ℕ) : ℝ :=
  ((dE.factorization p : ℝ) - (dEplus.factorization p : ℝ)) / 4

/-- Defining formula for `primeRamificationWeight`. -/
theorem primeRamificationWeight_def (dE dEplus p : ℕ) :
    primeRamificationWeight dE dEplus p =
      ((dE.factorization p : ℝ) - (dEplus.factorization p : ℝ)) / 4 :=
  rfl

/-- Under the discriminant tower `dE = dEplus ^ 2 * relCond`, the local weight at every prime `p`
splits cleanly as `(v_p(|d_{E⁺}|) + v_p(f_{rel})) / 4`. -/
theorem primeRamificationWeight_tower {dE dEplus relCond : ℕ} (hdEplus : dEplus ≠ 0)
    (hrel : relCond ≠ 0) (htower : dE = dEplus ^ 2 * relCond) (p : ℕ) :
    primeRamificationWeight dE dEplus p =
      ((dEplus.factorization p : ℝ) + (relCond.factorization p : ℝ)) / 4 := by
  rw [primeRamificationWeight_def, htower,
    Nat.factorization_mul (pow_ne_zero 2 hdEplus) hrel, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Non-negativity of `primeRamificationWeight` whenever `dEplus ∣ dE` (`dE ≠ 0`). -/
theorem primeRamificationWeight_nonneg_of_dvd {dE dEplus : ℕ} (hdE : dE ≠ 0)
    (hdvd : dEplus ∣ dE) (p : ℕ) :
    0 ≤ primeRamificationWeight dE dEplus p := by
  rw [primeRamificationWeight_def]
  have hle : dEplus.factorization p ≤ dE.factorization p :=
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hdE hdvd) hdE).mpr hdvd p
  have hle' : (dEplus.factorization p : ℝ) ≤ (dE.factorization p : ℝ) := Nat.cast_le.mpr hle
  linarith

private theorem real_log_nat_eq_sum_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hsupp : n.factorization.support ⊆ S := by
    simpa [Nat.support_factorization] using hS
  have hprod : ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
    have hnat : ∏ p ∈ S, p ^ (n.factorization p) = n := by
      rw [← Finset.prod_subset hsupp fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]]
      exact Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hnat
  have hne : ∀ p ∈ S, ((p : ℝ) ^ (n.factorization p)) ≠ 0 := fun p _ ↦ by
    by_cases hp : n.factorization p = 0
    · simp [hp]
    · have hp_pos : 0 < p :=
        (Nat.prime_of_mem_primeFactors
          (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hp)).pos
      positivity
  rw [← hprod, Real.log_prod hne]
  exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)

/-- **Prime-Factorized Discriminant Ramification Decomposition**: whenever `dEplus ∣ dE`
(`dE ≠ 0`, `dEplus ≠ 0`), `(1/4) (log |d_E| - log |d_{E⁺}|)` expands as the exact finite sum over
ramified primes `p ∈ dE.primeFactors`. -/
theorem ramificationLogTerm_eq_sum_primeFactors {dE dEplus : ℕ} (hdE : dE ≠ 0)
    (hdEplus : dEplus ≠ 0) (hdvd : dEplus ∣ dE) :
    ramificationLogTerm dE dEplus =
      ∑ p ∈ dE.primeFactors, primeRamificationWeight dE dEplus p * Real.log (p : ℝ) := by
  have hsub : dEplus.primeFactors ⊆ dE.primeFactors :=
    Nat.primeFactors_mono hdvd hdE
  rw [ramificationLogTerm_def,
    real_log_nat_eq_sum_primeFactors_subset hdE Finset.Subset.rfl,
    real_log_nat_eq_sum_primeFactors_subset hdEplus hsub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [primeRamificationWeight_def]
  ring

/-- **Wild Dyadic (`p = 2`) vs. Tame Odd Ramified Prime Decomposition**: separates the dyadic
contribution `primeRamificationWeight dE dEplus 2 * log 2` from the odd ramified primes
`p ∈ dE.primeFactors.erase 2`, uniformly whether `2 ∣ dE` or `2 ∤ dE`. -/
theorem ramificationLogTerm_split_dyadic_odd {dE dEplus : ℕ} (hdE : dE ≠ 0)
    (hdEplus : dEplus ≠ 0) (hdvd : dEplus ∣ dE) :
    ramificationLogTerm dE dEplus =
      primeRamificationWeight dE dEplus 2 * Real.log 2 +
        ∑ p ∈ dE.primeFactors.erase 2,
          primeRamificationWeight dE dEplus p * Real.log (p : ℝ) := by
  rw [ramificationLogTerm_eq_sum_primeFactors hdE hdEplus hdvd]
  by_cases h2 : 2 ∈ dE.primeFactors
  · rw [← Finset.add_sum_erase _ _ h2]
    norm_num
  · have h2E : dE.factorization 2 = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact h2
    have h2Ep : dEplus.factorization 2 = 0 := by
      have hle := (Nat.factorization_le_iff_dvd hdEplus hdE).mpr hdvd 2
      omega
    have hw2 : primeRamificationWeight dE dEplus 2 = 0 := by
      rw [primeRamificationWeight_def, h2E, h2Ep]; norm_num
    rw [hw2, zero_mul, zero_add, Finset.erase_eq_of_notMem h2]

/-- **Averaged Colmez Height with Explicit Dyadic / Odd Prime-Ramification Separation**. -/
theorem cmAvgFaltingsHeight_eq_ramification_split (g : ℕ) (l : ℝ) {dE dEplus : ℕ}
    (hdE : dE ≠ 0) (hdEplus : dEplus ≠ 0) (hdvd : dEplus ∣ dE) :
    cmAvgFaltingsHeight g l dE dEplus =
      -(1 / 2 : ℝ) * l - primeRamificationWeight dE dEplus 2 * Real.log 2 -
        (∑ p ∈ dE.primeFactors.erase 2,
          primeRamificationWeight dE dEplus p * Real.log (p : ℝ)) -
        ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [cmAvgFaltingsHeight_eq_sub_ramificationLogTerm,
    ramificationLogTerm_split_dyadic_odd hdE hdEplus hdvd]
  ring

/-- Local Euler-factor inverse `E_p(s; α) = 1 - α · p^{-s}` attached to Satake/Dirichlet parameter
`α : ℂ` at a prime `p`. -/
@[expose]
def localEulerFactor (α : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - α * (p : ℂ) ^ (-s)

/-- Defining formula for `localEulerFactor`. -/
theorem localEulerFactor_def (α : ℂ) (p : ℕ) (s : ℂ) :
    localEulerFactor α p s = 1 - α * (p : ℂ) ^ (-s) :=
  rfl

/-- Value of `localEulerFactor` at `s = 0`: `1 - α`. -/
@[simp]
theorem localEulerFactor_zero (α : ℂ) (p : ℕ) : localEulerFactor α p 0 = 1 - α := by
  rw [localEulerFactor_def, neg_zero, Complex.cpow_zero, mul_one]

/-- Finite bad-prime Euler factor product `∏_{p ∈ S} (1 - α(p) p^{-s})` converting a primitive
`L`-function `L(s, χ)` to its imprimitive `S`-removed counterpart `L^S(s, χ)`. -/
@[expose]
def badPrimeEulerProduct (α : ℕ → ℂ) (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, localEulerFactor (α p) p s

/-- Defining formula for `badPrimeEulerProduct`. -/
theorem badPrimeEulerProduct_def (α : ℕ → ℂ) (S : Finset ℕ) (s : ℂ) :
    badPrimeEulerProduct α S s = ∏ p ∈ S, localEulerFactor (α p) p s :=
  rfl

/-- Exact logarithmic-derivative shift `(α / (1 - α)) log p` of `localEulerFactor α p`
at `s = 0`. -/
@[expose]
def localEulerLogDerivShift (α : ℂ) (p : ℕ) : ℂ :=
  (α / (1 - α)) * Complex.log (p : ℂ)

/-- Defining formula for `localEulerLogDerivShift`. -/
theorem localEulerLogDerivShift_def (α : ℂ) (p : ℕ) :
    localEulerLogDerivShift α p = (α / (1 - α)) * Complex.log (p : ℂ) :=
  rfl

/-- At a ramified prime (`α = 0`), the local Euler-factor shift vanishes identically. -/
@[simp]
theorem localEulerLogDerivShift_ramified (p : ℕ) : localEulerLogDerivShift 0 p = 0 := by
  rw [localEulerLogDerivShift_def]; simp

/-- At an inert quadratic prime (`α = -1`), removing the Euler factor `(1 + p^{-s})⁻¹` shifts
`(L'/L)(0)` by `-(1/2) log p`. -/
theorem localEulerLogDerivShift_inert (p : ℕ) :
    localEulerLogDerivShift (-1) p = -(1 / 2 : ℂ) * Complex.log (p : ℂ) := by
  rw [localEulerLogDerivShift_def]
  ring

/-- Analytic derivative of `localEulerFactor α p` at `s = 0`: `α * log p`. -/
theorem hasDerivAt_localEulerFactor_zero (α : ℂ) {p : ℕ} (hp : 0 < p) :
    HasDerivAt (localEulerFactor α p) (α * Complex.log (p : ℂ)) 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hcpow : HasDerivAt (fun s : ℂ ↦ (p : ℂ) ^ (-s)) (-Complex.log (p : ℂ)) 0 := by
    have h := (hasDerivAt_neg (0 : ℂ)).const_cpow (c := (p : ℂ)) (Or.inl hp_ne)
    refine h.congr_deriv ?_
    simp
  have hsub := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hcpow.const_mul α)
  refine hsub.congr_deriv ?_
  ring

/-- Exact logarithmic derivative of `localEulerFactor α p` at `s = 0` (`p > 0`, `α ≠ 1`). -/
theorem logDeriv_localEulerFactor_zero {α : ℂ} {p : ℕ} (hp : 0 < p) (hα : α ≠ 1) :
    logDeriv (localEulerFactor α p) 0 = localEulerLogDerivShift α p := by
  have h1α : (1 : ℂ) - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [logDeriv_apply, (hasDerivAt_localEulerFactor_zero α hp).deriv, localEulerFactor_zero,
    localEulerLogDerivShift_def]
  field_simp [h1α]

/-- **Imprimitive-to-Primitive `L`-Function Logarithmic-Derivative Shift**: removing the finite
set `S` of Euler factors (`α(p) ≠ 1`, `p > 0`) shifts `logDeriv L 0` by
`∑_{p ∈ S} (α(p) / (1 - α(p))) log p`. -/
theorem logDeriv_imprimitive_mul_badPrimeEulerProduct {L : ℂ → ℂ} {α : ℕ → ℂ} {S : Finset ℕ}
    (hL_diff : DifferentiableAt ℂ L 0) (hL_ne : L 0 ≠ 0)
    (hp_pos : ∀ p ∈ S, 0 < p) (hα_ne : ∀ p ∈ S, α p ≠ 1) :
    logDeriv (fun s : ℂ ↦ L s * badPrimeEulerProduct α S s) 0 =
      logDeriv L 0 + ∑ p ∈ S, localEulerLogDerivShift (α p) p := by
  have hprod_ne : badPrimeEulerProduct α S 0 ≠ 0 := by
    rw [badPrimeEulerProduct_def, Finset.prod_ne_zero_iff]
    intro p hp
    rw [localEulerFactor_zero]
    exact sub_ne_zero.mpr (hα_ne p hp).symm
  have hfun_prod : badPrimeEulerProduct α S = ∏ p ∈ S, localEulerFactor (α p) p := by
    funext s; simp [badPrimeEulerProduct_def]
  have hprod_diff : DifferentiableAt ℂ (badPrimeEulerProduct α S) 0 := by
    rw [hfun_prod]
    exact DifferentiableAt.finsetProd fun p hp ↦
      (hasDerivAt_localEulerFactor_zero (α p) (hp_pos p hp)).differentiableAt
  rw [logDeriv_fun_mul (0 : ℂ) hL_ne hprod_ne hL_diff hprod_diff]
  congr 1
  rw [hfun_prod, logDeriv_prod (fun p hp ↦ by
      rw [localEulerFactor_zero]; exact sub_ne_zero.mpr (hα_ne p hp).symm)
    (fun p hp ↦ (hasDerivAt_localEulerFactor_zero (α p) (hp_pos p hp)).differentiableAt)]
  exact Finset.sum_congr rfl fun p hp ↦ logDeriv_localEulerFactor_zero (hp_pos p hp) (hα_ne p hp)

/-- **Bad-Prime Imprimitive Height Shift**: shifting `lLogDerivZero` by the real part of the
finite bad-prime Euler logarithmic derivative shifts `cmAvgFaltingsHeight` by
`-(1/2) ∑_{p ∈ S} Re(localEulerLogDerivShift (α p) p)`. -/
theorem cmAvgFaltingsHeight_imprimitive_shift (g : ℕ) (l : ℝ) (dE dEplus : ℕ) (α : ℕ → ℂ)
    (S : Finset ℕ) :
    cmAvgFaltingsHeight g (l + ∑ p ∈ S, (localEulerLogDerivShift (α p) p).re) dE dEplus =
      cmAvgFaltingsHeight g l dE dEplus -
        (1 / 2 : ℝ) * ∑ p ∈ S, (localEulerLogDerivShift (α p) p).re := by
  rw [cmAvgFaltingsHeight_def, cmAvgFaltingsHeight_def]
  ring

/-- **Inert Prime-Set Height Shift**: omitting Euler factors at a finite set `S` of inert primes
(`α(p) = -1`) shifts `cmAvgFaltingsHeight` by `+(1/4) ∑_{p ∈ S} log p`. -/
theorem cmAvgFaltingsHeight_imprimitive_inert_shift (g : ℕ) (l : ℝ) (dE dEplus : ℕ)
    (S : Finset ℕ) :
    cmAvgFaltingsHeight g (l + ∑ p ∈ S, (localEulerLogDerivShift (-1) p).re) dE dEplus =
      cmAvgFaltingsHeight g l dE dEplus + (1 / 4 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [cmAvgFaltingsHeight_imprimitive_shift]
  have hsum :
      (∑ p ∈ S, (localEulerLogDerivShift (-1) p).re) =
        -(1 / 2 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [localEulerLogDerivShift_inert,
      show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.ofReal_re]
  rw [hsum]
  ring

end RamificationAndEulerShifts

/-! ### 3. Functional-Equation `s = 0 ↔ s = 1` Reflection and Kudla–Arakelov Bridge -/

section FunctionalEquationAndKudlaBridge

private theorem differentiableAt_Gammaℝ_two : DifferentiableAt ℂ Complex.Gammaℝ 2 := by
  have hdef : Complex.Gammaℝ = fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [hdef]
  have hd1 : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) 2 :=
    (differentiableAt_id.neg.div_const (2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s / 2)) 2 := by
    have hfun : (fun s : ℂ ↦ Complex.Gamma (s / 2)) = fun s : ℂ ↦ Complex.Gamma ((2 : ℂ)⁻¹ * s) :=
      funext fun s ↦ by rw [div_eq_inv_mul]
    rw [hfun]
    have hg1 : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant) ((2 : ℂ)⁻¹ * (2 : ℂ)) := by
      rw [inv_mul_cancel₀ two_ne_zero]
      exact Complex.hasDerivAt_Gamma_one
    exact (hg1.comp (2 : ℂ) ((hasDerivAt_id (2 : ℂ)).const_mul (2 : ℂ)⁻¹)).differentiableAt
  exact hd1.mul hd2

/-- **Archimedean Gamma-Factor Sum Identity**: Deligne's real Gamma factor satisfies
`logDeriv Γ_ℝ 1 + logDeriv Γ_ℝ 2 = kudlaArchZetaConstTerm (2π) = -γ - log(2π)`, linking the
archimedean functional-equation shift directly to Kudla's height zeta constant term at `α = 2π`. -/
theorem logDeriv_gammaR_one_add_two :
    logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2 =
      (kudlaArchZetaConstTerm (2 * Real.pi) : ℂ) := by
  have h1_diff : DifferentiableAt ℂ Complex.Gammaℝ 1 :=
    Complex.hasDerivAt_Gammaℝ_one.differentiableAt
  have h1_ne : Complex.Gammaℝ 1 ≠ 0 := by rw [Complex.Gammaℝ_one]; exact one_ne_zero
  have h2_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 1 := by
    have hG2 : DifferentiableAt ℂ Complex.Gammaℝ ((1 : ℂ) + 1) := by
      rw [show (1 : ℂ) + 1 = 2 by norm_num]
      exact differentiableAt_Gammaℝ_two
    exact (hG2.hasDerivAt.comp_add_const (1 : ℂ) (1 : ℂ)).differentiableAt
  have h2_ne : Complex.Gammaℝ ((1 : ℂ) + 1) ≠ 0 := by
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    norm_num
  have hmul :
      logDeriv (fun s : ℂ ↦ Complex.Gammaℝ s * Complex.Gammaℝ (s + 1)) 1 =
        logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2 := by
    rw [logDeriv_fun_mul (1 : ℂ) h1_ne h2_ne h1_diff h2_diff]
    congr 1
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const,
      show (1 : ℂ) + 1 = 2 by norm_num]
  have hfun : (fun s : ℂ ↦ Complex.Gammaℝ s * Complex.Gammaℝ (s + 1)) = Complex.Gammaℂ :=
    funext Complex.Gammaℝ_mul_Gammaℝ_add_one
  rw [← hmul, hfun, logDeriv_apply, Complex.hasDerivAt_Gammaℂ_one.deriv, Complex.Gammaℂ_one,
    kudlaArchZetaConstTerm_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog2pi : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hlog2pi]
  push_cast
  field_simp [hpi]
  ring

/-- Completed quadratic Hecke/Artin `L`-function
`Λ(s, χ) = cond^{s / 2} · Γ_ℝ(s + 1)^g · L(s, χ)` attached to a CM extension of genus `g` and
Artin conductor `cond`. -/
@[expose]
def completedHeckeL (g : ℕ) (cond : ℝ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g * L s

/-- Defining formula for `completedHeckeL`. -/
theorem completedHeckeL_def (g : ℕ) (cond : ℝ) (L : ℂ → ℂ) (s : ℂ) :
    completedHeckeL g cond L s = (cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g * L s :=
  rfl

private theorem hasDerivAt_cond_cpow_half {cond : ℝ} (hcond : 0 < cond) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2))
      ((cond : ℂ) ^ (s₀ / 2) * ((Real.log cond : ℂ) / 2)) s₀ := by
  have hc_ne : (cond : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.ne'
  have hd := ((hasDerivAt_id s₀).div_const (2 : ℂ)).const_cpow (c := (cond : ℂ)) (Or.inl hc_ne)
  refine hd.congr_deriv ?_
  rw [Complex.ofReal_log hcond.le]
  simp only [id_eq]
  ring

private theorem logDeriv_completedHeckeL_zero (g : ℕ) {cond : ℝ} (hcond : 0 < cond) {L : ℂ → ℂ}
    (hL_diff : DifferentiableAt ℂ L 0) (hL_ne : L 0 ≠ 0) :
    logDeriv (completedHeckeL g cond L) 0 =
      (Real.log cond : ℂ) / 2 + (g : ℂ) * logDeriv Complex.Gammaℝ 1 + logDeriv L 0 := by
  have h1_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2)) 0 :=
    (hasDerivAt_cond_cpow_half hcond 0).differentiableAt
  have h1_ne : (cond : ℂ) ^ ((0 : ℂ) / 2) ≠ 0 := by simp
  have hG1_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 0 := by
    have hG1 : DifferentiableAt ℂ Complex.Gammaℝ ((0 : ℂ) + 1) := by
      simpa only [zero_add] using Complex.hasDerivAt_Gammaℝ_one.differentiableAt
    exact (hG1.hasDerivAt.comp_add_const (0 : ℂ) (1 : ℂ)).differentiableAt
  have h2_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1) ^ g) 0 := hG1_diff.pow g
  have h2_ne : Complex.Gammaℝ ((0 : ℂ) + 1) ^ g ≠ 0 := by
    rw [zero_add, Complex.Gammaℝ_one, one_pow]; exact one_ne_zero
  have h12_ne : (cond : ℂ) ^ ((0 : ℂ) / 2) * Complex.Gammaℝ ((0 : ℂ) + 1) ^ g ≠ 0 :=
    mul_ne_zero h1_ne h2_ne
  have h12_diff :
      DifferentiableAt ℂ (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g) 0 :=
    h1_diff.mul h2_diff
  have hfun : completedHeckeL g cond L =
      fun s : ℂ ↦ ((cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g) * L s :=
    funext fun s ↦ completedHeckeL_def g cond L s
  rw [hfun,
    logDeriv_fun_mul (0 : ℂ) h12_ne hL_ne h12_diff hL_diff,
    logDeriv_fun_mul (0 : ℂ) h1_ne h2_ne h1_diff h2_diff,
    logDeriv_fun_pow hG1_diff g]
  have h1_ld : logDeriv (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2)) 0 = (Real.log cond : ℂ) / 2 := by
    rw [logDeriv_apply, (hasDerivAt_cond_cpow_half hcond 0).deriv]
    simp
  have hG1_ld : logDeriv (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 0 = logDeriv Complex.Gammaℝ 1 := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const, zero_add]
  rw [h1_ld, hG1_ld]

private theorem logDeriv_completedHeckeL_one (g : ℕ) {cond : ℝ} (hcond : 0 < cond) {L : ℂ → ℂ}
    (hL_diff : DifferentiableAt ℂ L 1) (hL_ne : L 1 ≠ 0) :
    logDeriv (completedHeckeL g cond L) 1 =
      (Real.log cond : ℂ) / 2 + (g : ℂ) * logDeriv Complex.Gammaℝ 2 + logDeriv L 1 := by
  have hc_ne : (cond : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcond.ne'
  have h1_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2)) 1 :=
    (hasDerivAt_cond_cpow_half hcond 1).differentiableAt
  have h1_ne : (cond : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc_ne)
  have hG2_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 1 := by
    have hG2 : DifferentiableAt ℂ Complex.Gammaℝ ((1 : ℂ) + 1) := by
      rw [show (1 : ℂ) + 1 = 2 by norm_num]
      exact differentiableAt_Gammaℝ_two
    exact (hG2.hasDerivAt.comp_add_const (1 : ℂ) (1 : ℂ)).differentiableAt
  have h2_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1) ^ g) 1 := hG2_diff.pow g
  have h2_ne : Complex.Gammaℝ ((1 : ℂ) + 1) ^ g ≠ 0 := by
    refine pow_ne_zero g (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    norm_num
  have h12_ne : (cond : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gammaℝ ((1 : ℂ) + 1) ^ g ≠ 0 :=
    mul_ne_zero h1_ne h2_ne
  have h12_diff :
      DifferentiableAt ℂ (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g) 1 :=
    h1_diff.mul h2_diff
  have hfun : completedHeckeL g cond L =
      fun s : ℂ ↦ ((cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g) * L s :=
    funext fun s ↦ completedHeckeL_def g cond L s
  rw [hfun,
    logDeriv_fun_mul (1 : ℂ) h12_ne hL_ne h12_diff hL_diff,
    logDeriv_fun_mul (1 : ℂ) h1_ne h2_ne h1_diff h2_diff,
    logDeriv_fun_pow hG2_diff g]
  have h1_ld : logDeriv (fun s : ℂ ↦ (cond : ℂ) ^ (s / 2)) 1 = (Real.log cond : ℂ) / 2 := by
    rw [logDeriv_apply, (hasDerivAt_cond_cpow_half hcond 1).deriv]
    field_simp [h1_ne]
  have hG2_ld : logDeriv (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 1 = logDeriv Complex.Gammaℝ 2 := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const, show (1 : ℂ) + 1 = 2 by norm_num]
  rw [h1_ld, hG2_ld]

/-- **Functional-Equation `s = 0 ↔ s = 1` Logarithmic-Derivative Reflection**: whenever
`Λ(s, χ) = completedHeckeL g cond L s` satisfies the symmetric functional equation
`Λ(1 - s, χ) = Λ(s, χ)` near `s = 0` (`cond > 0`), the logarithmic derivatives at `s = 0` and
`s = 1` satisfy `L'/L(0) + L'/L(1) = -g · kudlaArchZetaConstTerm (2π) - log cond`. -/
theorem logDeriv_functional_eq_zero_add_one (g : ℕ) {cond : ℝ} (hcond : 0 < cond) {L : ℂ → ℂ}
    (hL0_diff : DifferentiableAt ℂ L 0) (hL0_ne : L 0 ≠ 0)
    (hL1_diff : DifferentiableAt ℂ L 1) (hL1_ne : L 1 ≠ 0)
    (hfe : (fun s : ℂ ↦ completedHeckeL g cond L (1 - s)) =ᶠ[𝓝 0] completedHeckeL g cond L) :
    logDeriv L 0 + logDeriv L 1 =
      -(g : ℂ) * (kudlaArchZetaConstTerm (2 * Real.pi) : ℂ) - (Real.log cond : ℂ) := by
  have hld_eq :
      logDeriv (fun s : ℂ ↦ completedHeckeL g cond L (1 - s)) 0 =
        logDeriv (completedHeckeL g cond L) 0 :=
    (logDeriv_congr_nhds hfe).eq_of_nhds
  have hcomp_diff : DifferentiableAt ℂ (completedHeckeL g cond L) 1 := by
    have hfun : completedHeckeL g cond L =
        fun s : ℂ ↦ ((cond : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ g) * L s :=
      funext fun s ↦ completedHeckeL_def g cond L s
    rw [hfun]
    have h1 := (hasDerivAt_cond_cpow_half hcond 1).differentiableAt
    have hG2 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1)) 1 := by
      have hG2' : DifferentiableAt ℂ Complex.Gammaℝ ((1 : ℂ) + 1) := by
        rw [show (1 : ℂ) + 1 = 2 by norm_num]
        exact differentiableAt_Gammaℝ_two
      exact (hG2'.hasDerivAt.comp_add_const (1 : ℂ) (1 : ℂ)).differentiableAt
    exact (h1.mul (hG2.pow g)).mul hL1_diff
  have hchain :
      logDeriv (fun s : ℂ ↦ completedHeckeL g cond L (1 - s)) 0 =
        -logDeriv (completedHeckeL g cond L) 1 := by
    have hcomp :=
      logDeriv_fun_comp (f := completedHeckeL g cond L) (g := fun s : ℂ ↦ (1 : ℂ) - s) (x := 0)
        (by simpa only [sub_zero] using hcomp_diff)
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    have hsub_deriv : deriv (fun s : ℂ ↦ (1 : ℂ) - s) 0 = -1 := by
      have hd : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 :=
        (hasDerivAt_id (0 : ℂ)).const_sub 1
      exact hd.deriv
    rw [hcomp, sub_zero, hsub_deriv]
    ring
  rw [hchain, logDeriv_completedHeckeL_zero g hcond hL0_diff hL0_ne,
    logDeriv_completedHeckeL_one g hcond hL1_diff hL1_ne] at hld_eq
  have hsum_gamma := logDeriv_gammaR_one_add_two
  linear_combination -(hld_eq) - (g : ℂ) * hsum_gamma

/-- **Functional-Equation `s = 0 ↔ s = 1` Formula for `cmAvgFaltingsHeight`**: under the symmetric
functional equation for `completedHeckeL g (|d_E| / |d_{E⁺}|) L`, `cmAvgFaltingsHeight` at `s = 0`
rewrites in terms of `(L'/L)(1)` and Kudla's constant term `kudlaArchZetaConstTerm (2π)`. -/
theorem cmAvgFaltingsHeight_eq_at_one_of_functional_eq (g : ℕ) {dE dEplus : ℕ}
    (hdE : 0 < dE) (hdEplus : 0 < dEplus) {L : ℂ → ℂ}
    (hL0_diff : DifferentiableAt ℂ L 0) (hL0_ne : L 0 ≠ 0)
    (hL1_diff : DifferentiableAt ℂ L 1) (hL1_ne : L 1 ≠ 0)
    (hfe : (fun s : ℂ ↦ completedHeckeL g ((dE : ℝ) / (dEplus : ℝ)) L (1 - s)) =ᶠ[𝓝 0]
      completedHeckeL g ((dE : ℝ) / (dEplus : ℝ)) L) :
    cmAvgFaltingsHeight g (logDeriv L 0).re dE dEplus =
      (1 / 2 : ℝ) * (logDeriv L 1).re + ramificationLogTerm dE dEplus +
        ((g : ℝ) / 2) * kudlaArchZetaConstTerm (2 * Real.pi) -
        ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hcond : 0 < (dE : ℝ) / (dEplus : ℝ) :=
    div_pos (Nat.cast_pos.mpr hdE) (Nat.cast_pos.mpr hdEplus)
  have hre := congrArg Complex.re
    (logDeriv_functional_eq_zero_add_one g hcond hL0_diff hL0_ne hL1_diff hL1_ne hfe)
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
  have hmul_re :
      (-(g : ℂ) * (kudlaArchZetaConstTerm (2 * Real.pi) : ℂ)).re =
        -(g : ℝ) * kudlaArchZetaConstTerm (2 * Real.pi) := by
    rw [show (-(g : ℂ)) = ((-(g : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  rw [hmul_re] at hre
  have hdE' : (dE : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdE.ne'
  have hdEp' : (dEplus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdEplus.ne'
  rw [Real.log_div hdE' hdEp'] at hre
  rw [cmAvgFaltingsHeight_eq_sub_ramificationLogTerm, ramificationLogTerm_def]
  linarith

/-- **Cancellation of the Euler–Mascheroni Constant `kudlaLogConst = -γ`**: subtracting
`(g / 2) * kudlaLogConst` from the `s = 0` averaged Colmez Faltings height cancels `γ` identically
in the `s = 1` expression, leaving `(1/2) Re(L'/L(1)) + ramificationLogTerm - g log(2π)`. -/
theorem cmAvgFaltingsHeight_sub_kudlaLogConst_of_functional_eq (g : ℕ) {dE dEplus : ℕ}
    (hdE : 0 < dE) (hdEplus : 0 < dEplus) {L : ℂ → ℂ}
    (hL0_diff : DifferentiableAt ℂ L 0) (hL0_ne : L 0 ≠ 0)
    (hL1_diff : DifferentiableAt ℂ L 1) (hL1_ne : L 1 ≠ 0)
    (hfe : (fun s : ℂ ↦ completedHeckeL g ((dE : ℝ) / (dEplus : ℝ)) L (1 - s)) =ᶠ[𝓝 0]
      completedHeckeL g ((dE : ℝ) / (dEplus : ℝ)) L) :
    cmAvgFaltingsHeight g (logDeriv L 0).re dE dEplus - ((g : ℝ) / 2) * kudlaLogConst =
      (1 / 2 : ℝ) * (logDeriv L 1).re + ramificationLogTerm dE dEplus -
        (g : ℝ) * Real.log (2 * Real.pi) := by
  rw [cmAvgFaltingsHeight_eq_at_one_of_functional_eq g hdE hdEplus hL0_diff hL0_ne hL1_diff hL1_ne
      hfe,
    kudlaArchZetaConstTerm_def, kudlaLogConst_eq_neg_eulerMascheroniConstant]
  ring

/-- **Arakelov Height Comparison with Kudla Zeta Green Kernels**: for any `ArakelovPairing` built
from `kudlaZetaGreenKernel X v`, if a pair of disjoint canonical arithmetic divisors matches the
finite `L`-derivative plus discriminant ramification term and the archimedean `2π`-period term at
scale `v`, then its Arakelov pairing equals `cmAvgFaltingsHeight`, and scaling `v ↦ c * v` shifts
it by `-(deg D₁)(deg D₂) log c`. -/
theorem cmAvgFaltingsHeight_arakelovPairing_comparison
    {D X : Type*} [AddCommGroup D] [MetricSpace X]
    (finPair : D →+ D →+ ℝ) (hfin : ∀ d₁ d₂, finPair d₁ d₂ = finPair d₂ d₁) (genDeg : D →+ ℝ)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (x y : ArithmeticDivisor D (CanonicalArchDiv X))
    (hdisj : DisjointSupport x.archGreen.1 y.archGreen.1)
    (g : ℕ) (l : ℝ) (dE dEplus : ℕ)
    (hfin_eq : finPair x.finDiv y.finDiv = -(1 / 2 : ℝ) * l - ramificationLogTerm dE dEplus)
    (harch_eq :
      (kudlaZetaGreenKernel X v).canonicalArchPair x.archGreen y.archGreen =
        -((g : ℝ) / 2) * Real.log (2 * Real.pi)) :
    (ArakelovPairing.ofGreenKernel finPair hfin genDeg (kudlaZetaGreenKernel X v)).pair x y =
        cmAvgFaltingsHeight g l dE dEplus ∧
      (ArakelovPairing.ofGreenKernel finPair hfin genDeg
          (kudlaZetaGreenKernel X (c * v))).pair x y =
        cmAvgFaltingsHeight g l dE dEplus -
          (divisorDegree x.archGreen.1 : ℝ) * (divisorDegree y.archGreen.1 : ℝ) * Real.log c := by
  have hv_eq :
      (ArakelovPairing.ofGreenKernel finPair hfin genDeg (kudlaZetaGreenKernel X v)).pair x y =
        cmAvgFaltingsHeight g l dE dEplus := by
    rw [cmAvgFaltingsHeight_eq_sub_ramificationLogTerm]
    change finPair x.finDiv y.finDiv +
        (kudlaZetaGreenKernel X v).canonicalArchPair x.archGreen y.archGreen = _
    rw [hfin_eq, harch_eq]
    ring
  refine ⟨hv_eq, ?_⟩
  rw [kudlaZetaGreenKernel_arakelovPairing_scale finPair hfin genDeg hc hv x y hdisj, hv_eq]

end FunctionalEquationAndKudlaBridge

/-! ### 4. Closed Concrete Non-Vacuity Witnesses (`g = 1, 2`) -/

section ConcreteWitnesses

private example :
    cmAvgFaltingsHeight 1 (quadLogDerivZero (-3)) 3 1 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-3)) ∧
    cmAvgFaltingsHeight 1 (quadLogDerivZero (-4)) 4 1 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) ∧
    cmAvgFaltingsHeight 1 (quadLogDerivZero (-7)) 7 1 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-7)) ∧
    cmAvgFaltingsHeight 1 (quadLogDerivZero (-8)) 8 1 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-8)) ∧
    primeRamificationWeight 4 1 2 = 1 / 2 ∧
    primeRamificationWeight 8 1 2 = 3 / 4 ∧
    primeRamificationWeight 3 1 2 = 0 ∧
    primeRamificationWeight 3 1 3 = 1 / 4 ∧
    cmAvgFaltingsHeight 1
        (quadLogDerivZero (-3) + (localEulerLogDerivShift (-1) 2).re) 3 1 =
      cmAvgFaltingsHeight 1 (quadLogDerivZero (-3)) 3 1 + (1 / 4 : ℝ) * Real.log 2 := by
  have h3 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_three.1
    (by rw [quadDirichletLZero_neg_three]; norm_num)
  have h4 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_four.1
    (by rw [quadDirichletLZero_neg_four]; norm_num)
  have h7 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_seven.1
    (by rw [quadDirichletLZero_neg_seven]; norm_num)
  have h8 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_eight.1
    (by rw [quadDirichletLZero_neg_eight]; norm_num)
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hf8 : (8 : ℕ).factorization 2 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hf3_2 : (3 : ℕ).factorization 2 = 0 := by
    rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by norm_num)]
  have hf3_3 : (3 : ℕ).factorization 3 = 1 :=
    Nat.Prime.factorization_self Nat.prime_three
  have hshift := cmAvgFaltingsHeight_imprimitive_inert_shift 1 (quadLogDerivZero (-3)) 3 1 {2}
  simp only [Finset.sum_singleton, Nat.cast_ofNat] at hshift
  refine ⟨by simpa using h3, by simpa using h4, by simpa using h7, by simpa using h8, ?_, ?_, ?_,
    ?_, hshift⟩
  · rw [primeRamificationWeight_def, hf4, Nat.factorization_one]; norm_num
  · rw [primeRamificationWeight_def, hf8, Nat.factorization_one]; norm_num
  · rw [primeRamificationWeight_def, hf3_2, Nat.factorization_one]; norm_num
  · rw [primeRamificationWeight_def, hf3_3, Nat.factorization_one]; norm_num

private example (l₁ l₂ : ℝ) :
    avgColmezFaltingsHeight biquadGaloisAction
        (biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
          isImagQuadDisc_neg_four.1.ne_zero) =
      cmAvgFaltingsHeight 2 (quadLogDerivZero (-3) + quadLogDerivZero (-4)) 144 12 ∧
    cmAvgFaltingsHeight 2 (l₁ + l₂) 225 5 =
      cmAvgFaltingsHeight 1 l₁ 3 1 + cmAvgFaltingsHeight 1 l₂ 15 1 ∧
    primeRamificationWeight 225 5 3 = 1 / 2 ∧
    primeRamificationWeight 225 5 5 = 1 / 4 ∧
    primeRamificationWeight 225 5 2 = 0 := by
  have hbiquad :
      avgColmezFaltingsHeight biquadGaloisAction
          (biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
            isImagQuadDisc_neg_four.1.ne_zero) =
        cmAvgFaltingsHeight 2 (quadLogDerivZero (-3) + quadLogDerivZero (-4)) 144 12 := by
    have hreal := realization_g2_biquadratic_averaged.2.2
    have h3 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_three.1
      (by rw [quadDirichletLZero_neg_three]; norm_num)
    have h4 := cmAvgFaltingsHeight_imagQuad_eq_neg_log_period isImagQuadDisc_neg_four.1
      (by rw [quadDirichletLZero_neg_four]; norm_num)
    have hadd := cmAvgFaltingsHeight_add 1 1 (quadLogDerivZero (-3)) (quadLogDerivZero (-4))
      (by norm_num : 0 < 3) (by norm_num : 0 < 4) zero_lt_one zero_lt_one
    have htower := cmAvgFaltingsHeight_eq_artinConductor 2
      (quadLogDerivZero (-3) + quadLogDerivZero (-4)) (by norm_num : 0 < 12) zero_lt_one
      (by norm_num : (144 : ℕ) = 12 ^ 2 * 1)
    have h12 := cmAvgFaltingsHeight_eq_ratio 2
      (quadLogDerivZero (-3) + quadLogDerivZero (-4)) (by norm_num : 0 < 3 * 4)
      (by norm_num : 0 < 1 * 1)
    simp only [Nat.cast_mul, Nat.cast_one, mul_one, div_one] at h12 htower
    norm_num at hadd h3 h4 h12 htower
    linarith
  have h225 :
      cmAvgFaltingsHeight 2 (l₁ + l₂) 225 5 =
        cmAvgFaltingsHeight 1 l₁ 3 1 + cmAvgFaltingsHeight 1 l₂ 15 1 := by
    have hadd := cmAvgFaltingsHeight_add 1 1 l₁ l₂ (by norm_num : 0 < 3) (by norm_num : 0 < 15)
      zero_lt_one zero_lt_one
    have htower := cmAvgFaltingsHeight_eq_artinConductor 2 (l₁ + l₂) (by norm_num : 0 < 5)
      (by norm_num : 0 < 9) (by norm_num : (225 : ℕ) = 5 ^ 2 * 9)
    have h45 := cmAvgFaltingsHeight_eq_ratio 2 (l₁ + l₂) (by norm_num : 0 < 3 * 15)
      (by norm_num : 0 < 1 * 1)
    norm_num at hadd htower h45
    linarith
  have h225_tower : (225 : ℕ) = 5 ^ 2 * 9 := by norm_num
  have hw3 : primeRamificationWeight 225 5 3 = 1 / 2 := by
    rw [primeRamificationWeight_tower (by norm_num) (by norm_num) h225_tower 3,
      Nat.Prime.factorization Nat.prime_five,
      show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
    norm_num
  have hw5 : primeRamificationWeight 225 5 5 = 1 / 4 := by
    rw [primeRamificationWeight_tower (by norm_num) (by norm_num) h225_tower 5,
      Nat.Prime.factorization Nat.prime_five,
      show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
    norm_num
  have hw2 : primeRamificationWeight 225 5 2 = 0 := by
    rw [primeRamificationWeight_tower (by norm_num) (by norm_num) h225_tower 2,
      Nat.Prime.factorization Nat.prime_five,
      show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
    norm_num
  exact ⟨hbiquad, h225, hw3, hw5, hw2⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMHeightFormula
