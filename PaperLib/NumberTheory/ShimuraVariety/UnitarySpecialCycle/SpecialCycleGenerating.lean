/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DivisorCycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair

import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special-Cycle Generating Series, Formal Hecke Operators, and Cuspidal Modularity Pairings

This module develops the formal `q`-expansion theory of special-cycle generating series in Chow
and arithmetic Chow groups, formal prime Hecke operators and their Eisenstein Whittaker
eigenseries, and cuspidal Petersson modularity pairings (Kudla 1997, Kudla–Rapoport–Yang 2006,
Bruinier–Yang 2009, BHKRY 2020), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Formal `q`-expansion generating series in Chow and arithmetic Chow groups
   (`formalCycleQSeries`, `arithChowQSeries`)**:
   Packages any linear-functional pairing `m ↦ ℓ (Z m)` as a formal power series
   `formalCycleQSeries Z ℓ : PowerSeries ℂ`, proving bilinearity, Chow pushforward/pullback
   functoriality, and exact equivalence with `IsModularCycleGeneratingSeries` via `q`-expansion
   equality `UpperHalfPlane.qExpansion h ϕ = formalCycleQSeries Z ℓ`. For arithmetic divisors on
   `ArakelovPairing D G`, defines `arithChowQSeries P Z Y : PowerSeries ℝ`, proves biadditivity,
   finite/archimedean splitting, principal-divisor invariance under the Artin–Whaples product
   formula, and exact coefficient matching against `nonsingularIncoherentCoeff`.
2. **Formal prime Hecke operators, commutativity, and Eisenstein Whittaker eigenseries
   (`formalHeckePrime`, `cycleHeckePrime`, `eisensteinWhittakerQSeries`)**:
   Defines the weight-`k` nebentypus-`χ` prime Hecke operator `T_p` on formal `q`-series
   (`PowerSeries ℂ`) and on cycle families `ℕ → CH`. Proves `ℂ`-linearity, exact Hecke
   equivariance `formalCycleQSeries (cycleHeckePrime p k χ Z) ℓ = formalHeckePrime p k χ (...)`,
   commutativity `T_p ∘ T_q = T_q ∘ T_p` for coprime indices (in particular distinct primes), and
   the exact global `PowerSeries ℂ` eigenseries theorem
   `T_p (eisensteinWhittakerQSeries χ r a₀) = (1 + χ(p) p^r) • eisensteinWhittakerQSeries χ r a₀`
   for every prime `p`, weight parameter `r : ℕ`, completely multiplicative character `χ : ℕ →* ℤ`,
   and constant term `a₀ : ℂ`.
3. **Cuspidal Petersson modularity pairings and Bruinier–Funke projection
   (`cuspModularityPairing`)**:
   Pairs the canonical modular realization `cycleModularFormLinearMap hh hΓ hZ ℓ` against any
   weight-`k` cusp form `g : CuspForm Γ k` via `UpperHalfPlane.peterssonInner k ModularGroup.fd`.
   Proves sesquilinearity, Chow functoriality, exact identification with the zero-counterterm
   regularized Petersson pairing `regPeterssonPair`, and the Bruinier–Funke Stokes principal-part
   projection and holomorphic obstruction vanishing on `SL(2, ℤ)`.

## Main definitions

* `formalCycleQSeries`: formal `q`-expansion `∑_{m ≥ 0} ℓ(Z(m)) q^m : PowerSeries ℂ`.
* `arithChowQSeries`: arithmetic Chow pairing series `∑_{m ≥ 0} ⟨Ẑ(m), Ŷ⟩_Ar q^m : PowerSeries ℝ`.
* `formalHeckePrime`: weight-`k`, nebentypus-`χ` prime Hecke operator on `PowerSeries ℂ`.
* `cycleHeckePrime`: corresponding prime Hecke correspondence on cycle families `ℕ → CH`.
* `eisensteinWhittakerQSeries`: formal `q`-series with constant term `a₀` and positive
  coefficients `eisensteinDivisorWhittaker χ r m 0`.
* `cuspModularityPairing`: Petersson pairing of a modular cycle generating series realization
  against a weight-`k` cusp form.

## Main results

* `isModularCycleGeneratingSeries_iff_exists_qExpansion_eq`,
  `qExpansion_cycleModularFormLinearMap_eq_formalCycleQSeries`,
  `formalCycleQSeries_comp_linearMap`.
* `arithChowQSeries_fin_arch_split`, `arithChowQSeries_add_principal_right`,
  `arithChowQSeries_add_principal_of_log_sum_zero`,
  `coeff_arithChowQSeries_eq_nonsingularIncoherentCoeff`.
* `formalHeckePrime_comm`, `formalHeckePrime_comm_of_primes`, `formalCycleQSeries_cycleHeckePrime`,
  `cycleHeckePrime_comm`, `localUnitaryWhittaker_hecke_recurrence`,
  `formalHeckePrime_eisensteinWhittakerQSeries`.
* `cuspModularityPairing_add_cusp`, `cuspModularityPairing_add_functional`,
  `cuspModularityPairing_smul_cusp`, `cuspModularityPairing_smul_functional`,
  `cuspModularityPairing_eq_regPeterssonPair`, `cuspModularityPairing_eq_principalPartPairing`,
  `cuspModularityPairing_vanishes_of_holomorphic`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer (2002).
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

special cycle, generating series, formal power series, q-expansion, arithmetic Chow group,
Hecke operator, Eisenstein eigenseries, Petersson pairing, unitary Shimura variety
-/

public noncomputable section

open Complex Filter Finset Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup UpperHalfPlane
open PaperLib.SpecialCycleDegree
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.EisensteinFourierCoeff
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
open scoped BigOperators ComplexConjugate MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleGenerating

/-! ### 1. Formal `q`-Expansion Generating Series for Chow and Arithmetic-Chow Cycles -/

section FormalCycleGeneratingSeries

variable {CH CH₁ CH₂ : Type*} [AddCommGroup CH] [Module ℂ CH]
variable [AddCommGroup CH₁] [Module ℂ CH₁] [AddCommGroup CH₂] [Module ℂ CH₂]

/-- Formal `q`-expansion generating series `∑_{m ≥ 0} ℓ(Z(m)) q^m` in `PowerSeries ℂ` obtained by
pairing a cycle sequence `Z : ℕ → CH` against a linear functional `ℓ : CH →ₗ[ℂ] ℂ`. -/
@[expose]
def formalCycleQSeries (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ ℓ (Z m)

/-- The `m`-th coefficient of `formalCycleQSeries Z ℓ` is `ℓ (Z m)`. -/
@[simp]
theorem coeff_formalCycleQSeries (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) :
    (formalCycleQSeries Z ℓ).coeff m = ℓ (Z m) :=
  PowerSeries.coeff_mk m fun n ↦ ℓ (Z n)

/-- The zero cycle sequence has zero formal `q`-expansion generating series. -/
@[simp]
theorem formalCycleQSeries_zero_series (ℓ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries (0 : ℕ → CH) ℓ = 0 := by
  ext m
  simp

/-- Pairing any cycle sequence against the zero functional gives the zero formal `q`-series. -/
@[simp]
theorem formalCycleQSeries_zero_functional (Z : ℕ → CH) :
    formalCycleQSeries Z (0 : CH →ₗ[ℂ] ℂ) = 0 := by
  ext m
  simp

/-- Additivity of `formalCycleQSeries` in the cycle family `Z`. -/
theorem formalCycleQSeries_add_series (Z₁ Z₂ : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries (Z₁ + Z₂) ℓ =
      formalCycleQSeries Z₁ ℓ + formalCycleQSeries Z₂ ℓ := by
  ext m
  simp

/-- `ℂ`-scalar homogeneity of `formalCycleQSeries` in the cycle family `Z`. -/
theorem formalCycleQSeries_smul_series (c : ℂ) (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries (c • Z) ℓ = c • formalCycleQSeries Z ℓ := by
  ext m
  simp

/-- Additivity of `formalCycleQSeries` in the linear functional `ℓ`. -/
theorem formalCycleQSeries_add_functional (Z : ℕ → CH) (ℓ₁ ℓ₂ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries Z (ℓ₁ + ℓ₂) =
      formalCycleQSeries Z ℓ₁ + formalCycleQSeries Z ℓ₂ := by
  ext m
  simp

/-- `ℂ`-scalar homogeneity of `formalCycleQSeries` in the linear functional `ℓ`. -/
theorem formalCycleQSeries_smul_functional (Z : ℕ → CH) (c : ℂ) (ℓ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries Z (c • ℓ) = c • formalCycleQSeries Z ℓ := by
  ext m
  simp

/-- **Chow Pushforward / Pullback Functoriality**: pushing a cycle sequence forward along a linear
map `f : CH₁ →ₗ[ℂ] CH₂` corresponds to pulling the functional `ℓ` back along `f`. -/
theorem formalCycleQSeries_comp_linearMap (Z : ℕ → CH₁) (f : CH₁ →ₗ[ℂ] CH₂) (ℓ : CH₂ →ₗ[ℂ] ℂ) :
    formalCycleQSeries (fun m ↦ f (Z m)) ℓ = formalCycleQSeries Z (ℓ.comp f) := by
  ext m
  simp

/-- **Formal Power-Series Equivalence for Modular Generating Series**:
a cycle family `Z : ℕ → CH` satisfies `IsModularCycleGeneratingSeries Γ k h Z` iff for every
linear functional `ℓ : CH →ₗ[ℂ] ℂ` there exists a modular form `ϕ : ModularForm Γ k` whose
`h`-periodic `q`-expansion equals `formalCycleQSeries Z ℓ` in `PowerSeries ℂ`. -/
theorem isModularCycleGeneratingSeries_iff_exists_qExpansion_eq
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (k : ℤ) (h : ℝ) (Z : ℕ → CH) :
    IsModularCycleGeneratingSeries Γ k h Z ↔
      ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ ϕ : ModularForm Γ k,
        UpperHalfPlane.qExpansion h ϕ = formalCycleQSeries Z ℓ := by
  refine forall_congr' fun ℓ ↦ exists_congr fun ϕ ↦ ?_
  constructor
  · intro hϕ
    ext m
    rw [hϕ m, coeff_formalCycleQSeries]
  · intro hϕ m
    rw [hϕ, coeff_formalCycleQSeries]

/-- Exact `PowerSeries ℂ` identification of the `q`-expansion of `cycleModularFormLinearMap` with
`formalCycleQSeries Z ℓ`. -/
theorem qExpansion_cycleModularFormLinearMap_eq_formalCycleQSeries
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) (ℓ : CH →ₗ[ℂ] ℂ) :
    UpperHalfPlane.qExpansion h (cycleModularFormLinearMap hh hΓ hZ ℓ) =
      formalCycleQSeries Z ℓ := by
  ext m
  rw [qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, coeff_formalCycleQSeries]

end FormalCycleGeneratingSeries

section ArithmeticChowGeneratingSeries

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Arithmetic-Chow formal generating series `∑_{m ≥ 0} ⟨Ẑ(m), Ŷ⟩_Ar q^m` in `PowerSeries ℝ`
built from an `ArakelovPairing D G` and a family `Z : ℕ → ArithmeticDivisor D G` paired against a
test arithmetic divisor `Y`. -/
@[expose]
def arithChowQSeries (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ P.pair (Z m) Y

/-- The `m`-th coefficient of `arithChowQSeries P Z Y` is `P.pair (Z m) Y`. -/
@[simp]
theorem coeff_arithChowQSeries (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) :
    (arithChowQSeries P Z Y).coeff m = P.pair (Z m) Y :=
  PowerSeries.coeff_mk m fun n ↦ P.pair (Z n) Y

/-- Pairing the zero arithmetic cycle family produces the zero formal `q`-series. -/
@[simp]
theorem arithChowQSeries_zero_left (P : ArakelovPairing D G) (Y : ArithmeticDivisor D G) :
    arithChowQSeries P 0 Y = 0 := by
  ext m
  simp

/-- Pairing any arithmetic cycle family against `0` produces the zero formal `q`-series. -/
@[simp]
theorem arithChowQSeries_zero_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) :
    arithChowQSeries P Z 0 = 0 := by
  ext m
  simp

/-- Additivity of `arithChowQSeries` in the cycle family `Z`. -/
theorem arithChowQSeries_add_left (P : ArakelovPairing D G)
    (Z₁ Z₂ : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) :
    arithChowQSeries P (Z₁ + Z₂) Y =
      arithChowQSeries P Z₁ Y + arithChowQSeries P Z₂ Y := by
  ext m
  simp [P.pair_add_left]

/-- Additivity of `arithChowQSeries` in the test arithmetic divisor `Y`. -/
theorem arithChowQSeries_add_right (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y₁ Y₂ : ArithmeticDivisor D G) :
    arithChowQSeries P Z (Y₁ + Y₂) =
      arithChowQSeries P Z Y₁ + arithChowQSeries P Z Y₂ := by
  ext m
  simp [P.pair_add_right]

/-- `ℤ`-scalar homogeneity of `arithChowQSeries` in the test arithmetic divisor `Y`. -/
theorem arithChowQSeries_zsmul_right (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (n : ℤ) (Y : ArithmeticDivisor D G) :
    arithChowQSeries P Z (n • Y) = (n : ℝ) • arithChowQSeries P Z Y := by
  ext m
  simp [P.pair_zsmul_right]

/-- **Finite / Archimedean Splitting of `arithChowQSeries`**:
decomposes the arithmetic-Chow generating series into the sum of its finite-place intersection
series and its archimedean Green-pairing series. -/
theorem arithChowQSeries_fin_arch_split (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) :
    arithChowQSeries P Z Y =
      PowerSeries.mk (fun m ↦ P.finPair (Z m).finDiv Y.finDiv) +
        PowerSeries.mk (fun m ↦ P.archPair (Z m).archGreen Y.archGreen) := by
  ext m
  simp only [coeff_arithChowQSeries, map_add, PowerSeries.coeff_mk]
  rfl

/-- **Principal-Divisor Invariance of `arithChowQSeries`**: shifting the test arithmetic divisor
`Y` by any arithmetic divisor `prinD` orthogonal to every `Z m` leaves `arithChowQSeries P Z Y`
unchanged. -/
theorem arithChowQSeries_add_principal_right (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G)
    (hprin : ∀ m : ℕ, P.pair (Z m) prinD = 0) :
    arithChowQSeries P Z (Y + prinD) = arithChowQSeries P Z Y := by
  rw [arithChowQSeries_add_right]
  have hzero : arithChowQSeries P Z prinD = 0 := by
    ext m
    simp [hprin m]
  rw [hzero, add_zero]

/-- **Product-Formula Principal-Divisor Invariance**: if `prinD` is a principal arithmetic divisor
whose finite and archimedean pairings against every `Z m` satisfy the additive product formula
`∑ log |f|_v = 0`, then `arithChowQSeries P Z (Y + prinD) = arithChowQSeries P Z Y`. -/
theorem arithChowQSeries_add_principal_of_log_sum_zero {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G)
    (S_fin : ℕ → Finset V_fin) (S_arch : ℕ → Finset V_arch)
    (absFin : ℕ → V_fin → ℝ) (absArch : ℕ → V_arch → ℝ)
    (hfin : ∀ m : ℕ,
      P.finPair prinD.finDiv (Z m).finDiv = ∑ v ∈ S_fin m, -Real.log (absFin m v))
    (harch : ∀ m : ℕ,
      P.archPair prinD.archGreen (Z m).archGreen = ∑ v ∈ S_arch m, -Real.log (absArch m v))
    (hprod : ∀ m : ℕ,
      ∑ v ∈ S_fin m, Real.log (absFin m v) + ∑ v ∈ S_arch m, Real.log (absArch m v) = 0) :
    arithChowQSeries P Z (Y + prinD) = arithChowQSeries P Z Y := by
  refine arithChowQSeries_add_principal_right P Z Y prinD fun m ↦ ?_
  rw [P.pair_comm]
  exact P.principalDivisor_pair_eq_zero_of_log_sum_zero prinD (Z m) (S_fin m) (S_arch m)
    (absFin m) (absArch m) (hfin m) (harch m) (hprod m)

/-- **Exact Arithmetic-Eisenstein Coefficient Matching**: when the finite pairing of `Z m` against
`Y` equals `deriv (eisensteinDivisorWhittaker χ r m) 0` and the archimedean Green pairing equals
`-archWeight m * E₁(4π m y)`, the `m`-th coefficient of `arithChowQSeries P Z Y` equals
`nonsingularIncoherentCoeff χ r archWeight m y`. -/
theorem coeff_arithChowQSeries_eq_nonsingularIncoherentCoeff (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (χ : ℕ →* ℤ) (r : ℕ) (archWeight : ℕ → ℝ) (m : ℕ) (y : ℝ)
    (hfin : P.finPair (Z m).finDiv Y.finDiv = deriv (eisensteinDivisorWhittaker χ r m) 0)
    (harch : P.archPair (Z m).archGreen Y.archGreen =
      -(archWeight m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) :
    (arithChowQSeries P Z Y).coeff m = nonsingularIncoherentCoeff χ r archWeight m y := by
  rw [coeff_arithChowQSeries, nonsingularIncoherentCoeff_def]
  change P.finPair (Z m).finDiv Y.finDiv + P.archPair (Z m).archGreen Y.archGreen = _
  rw [hfin, harch]
  ring

end ArithmeticChowGeneratingSeries

/-! ### 2. Formal Prime Hecke Operators, Commutativity, and Eisenstein Eigenseries -/

section FormalHeckeAndEigenseries

/-- Formal weight-`k`, nebentypus-`χ` prime Hecke operator `T_p` acting on `PowerSeries ℂ`:
`(T_p F).coeff m = F.coeff (p * m) + χ(p) p^{k - 1} · (if p ∣ m then F.coeff (m / p) else 0)`. -/
@[expose]
def formalHeckePrime (p k : ℕ) (χ : ℕ → ℂ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦
    F.coeff (p * m) + (χ p * (p : ℂ) ^ (k - 1)) * (if p ∣ m then F.coeff (m / p) else 0)

/-- The `m`-th coefficient formula of `formalHeckePrime p k χ F`. -/
@[simp]
theorem coeff_formalHeckePrime (p k : ℕ) (χ : ℕ → ℂ) (F : PowerSeries ℂ) (m : ℕ) :
    (formalHeckePrime p k χ F).coeff m =
      F.coeff (p * m) + (χ p * (p : ℂ) ^ (k - 1)) * (if p ∣ m then F.coeff (m / p) else 0) :=
  PowerSeries.coeff_mk m _

/-- `formalHeckePrime` annihilates the zero power series. -/
@[simp]
theorem formalHeckePrime_zero (p k : ℕ) (χ : ℕ → ℂ) :
    formalHeckePrime p k χ 0 = 0 := by
  ext m
  simp

/-- Additivity of `formalHeckePrime`. -/
theorem formalHeckePrime_add (p k : ℕ) (χ : ℕ → ℂ) (F G : PowerSeries ℂ) :
    formalHeckePrime p k χ (F + G) =
      formalHeckePrime p k χ F + formalHeckePrime p k χ G := by
  ext m
  simp only [coeff_formalHeckePrime, map_add]
  split_ifs <;> ring

/-- `ℂ`-scalar homogeneity of `formalHeckePrime`. -/
theorem formalHeckePrime_smul (p k : ℕ) (χ : ℕ → ℂ) (c : ℂ) (F : PowerSeries ℂ) :
    formalHeckePrime p k χ (c • F) = c • formalHeckePrime p k χ F := by
  ext m
  simp only [coeff_formalHeckePrime, PowerSeries.coeff_smul, smul_eq_mul]
  split_ifs <;> ring

private lemma coprime_dvd_div_iff {p q m : ℕ} (hcop : Nat.Coprime p q) (hp : p ∣ m) :
    q ∣ m / p ↔ q ∣ m := by
  constructor
  · intro hq
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hp
    rw [← hmul]
    exact dvd_mul_of_dvd_right hq p
  · intro hq
    have hmul : q ∣ p * (m / p) := by rwa [Nat.mul_div_cancel' hp]
    exact hcop.symm.dvd_of_dvd_mul_left hmul

/-- **Commutativity of Coprime Hecke Operators on Formal `q`-Series**:
whenever `Nat.Coprime p q`, `T_p (T_q F) = T_q (T_p F)` identically in `PowerSeries ℂ`. -/
theorem formalHeckePrime_comm {p q : ℕ} (hcop : Nat.Coprime p q) (k : ℕ) (χ : ℕ → ℂ)
    (F : PowerSeries ℂ) :
    formalHeckePrime p k χ (formalHeckePrime q k χ F) =
      formalHeckePrime q k χ (formalHeckePrime p k χ F) := by
  ext m
  simp only [coeff_formalHeckePrime]
  have hqp_dvd : q ∣ p * m ↔ q ∣ m := hcop.symm.dvd_mul_left
  have hpq_dvd : p ∣ q * m ↔ p ∣ m := hcop.dvd_mul_left
  by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m
  · have hq_div : q ∣ m / p := (coprime_dvd_div_iff hcop hpm).mpr hqm
    have hp_div : p ∣ m / q := (coprime_dvd_div_iff hcop.symm hqm).mpr hpm
    simp only [hqp_dvd.mpr hqm, hpq_dvd.mpr hpm, hpm, hqm, hq_div, hp_div, ↓reduceIte]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h2 : p * m / q = p * (m / q) := Nat.mul_div_assoc p hqm
    have h3 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
    have h4 : m / p / q = m / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
    rw [h1, h2, h3, h4]
    ring
  · have hq_ndiv : ¬(q ∣ m / p) := fun h ↦ hqm ((coprime_dvd_div_iff hcop hpm).mp h)
    simp only [hqp_dvd.not.mpr hqm, hpq_dvd.mpr hpm, hpm, hqm, hq_ndiv, ↓reduceIte]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h3 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
    rw [h1, h3]
    ring
  · have hp_ndiv : ¬(p ∣ m / q) := fun h ↦ hpm ((coprime_dvd_div_iff hcop.symm hqm).mp h)
    simp only [hqp_dvd.mpr hqm, hpq_dvd.not.mpr hpm, hpm, hqm, hp_ndiv, ↓reduceIte]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h2 : p * m / q = p * (m / q) := Nat.mul_div_assoc p hqm
    rw [h1, h2]
    ring
  · simp only [hqp_dvd.not.mpr hqm, hpq_dvd.not.mpr hpm, hpm, hqm, ↓reduceIte]
    have h1 : q * (p * m) = p * (q * m) := by ring
    rw [h1]
    ring

/-- Commutativity `T_p ∘ T_q = T_q ∘ T_p` for any two distinct primes `p ≠ q`. -/
theorem formalHeckePrime_comm_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (k : ℕ) (χ : ℕ → ℂ) (F : PowerSeries ℂ) :
    formalHeckePrime p k χ (formalHeckePrime q k χ F) =
      formalHeckePrime q k χ (formalHeckePrime p k χ F) :=
  formalHeckePrime_comm ((Nat.coprime_primes hp hq).mpr hne) k χ F

section CycleHecke

variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]

/-- Formal prime Hecke correspondence `T_p` acting on a cycle sequence `Z : ℕ → CH`:
`(T_p Z)(m) = Z(p m) + χ(p) p^{k - 1} • (if p ∣ m then Z(m / p) else 0)`. -/
@[expose]
def cycleHeckePrime (p k : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) : CH :=
  Z (p * m) + (χ p * (p : ℂ) ^ (k - 1)) • (if p ∣ m then Z (m / p) else 0)

/-- The prime Hecke correspondence fixes the zero cycle family. -/
@[simp]
theorem cycleHeckePrime_zero_series (p k : ℕ) (χ : ℕ → ℂ) :
    cycleHeckePrime p k χ (0 : ℕ → CH) = 0 := by
  funext m
  simp [cycleHeckePrime]

/-- Additivity of `cycleHeckePrime` in the cycle family `Z`. -/
theorem cycleHeckePrime_add (p k : ℕ) (χ : ℕ → ℂ) (Z₁ Z₂ : ℕ → CH) :
    cycleHeckePrime p k χ (Z₁ + Z₂) =
      cycleHeckePrime p k χ Z₁ + cycleHeckePrime p k χ Z₂ := by
  funext m
  simp only [cycleHeckePrime, Pi.add_apply]
  split_ifs
  · rw [smul_add]
    abel
  · simp

/-- `ℂ`-scalar homogeneity of `cycleHeckePrime` in the cycle family `Z`. -/
theorem cycleHeckePrime_smul (p k : ℕ) (χ : ℕ → ℂ) (c : ℂ) (Z : ℕ → CH) :
    cycleHeckePrime p k χ (c • Z) = c • cycleHeckePrime p k χ Z := by
  funext m
  simp only [cycleHeckePrime, Pi.smul_apply]
  split_ifs
  · rw [smul_add, smul_comm]
  · simp

/-- **Exact Hecke Equivariance of Special-Cycle Generating Series**:
for every prime index `p`, weight `k`, nebentypus `χ`, cycle family `Z`, and linear functional
`ℓ : CH →ₗ[ℂ] ℂ`, forming the `q`-series after `cycleHeckePrime` equals applying
`formalHeckePrime` to `formalCycleQSeries Z ℓ`. -/
theorem formalCycleQSeries_cycleHeckePrime (p k : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) :
    formalCycleQSeries (cycleHeckePrime p k χ Z) ℓ =
      formalHeckePrime p k χ (formalCycleQSeries Z ℓ) := by
  ext m
  simp only [coeff_formalCycleQSeries, coeff_formalHeckePrime, cycleHeckePrime, map_add, map_smul,
    smul_eq_mul]
  split_ifs <;> simp

/-- **Commutativity of Coprime Hecke Correspondences on Cycle Families**:
whenever `Nat.Coprime p q`, `T_p (T_q Z) = T_q (T_p Z)` in `ℕ → CH`. -/
theorem cycleHeckePrime_comm {p q : ℕ} (hcop : Nat.Coprime p q) (k : ℕ) (χ : ℕ → ℂ)
    (Z : ℕ → CH) :
    cycleHeckePrime p k χ (cycleHeckePrime q k χ Z) =
      cycleHeckePrime q k χ (cycleHeckePrime p k χ Z) := by
  funext m
  simp only [cycleHeckePrime]
  have hqp_dvd : q ∣ p * m ↔ q ∣ m := hcop.symm.dvd_mul_left
  have hpq_dvd : p ∣ q * m ↔ p ∣ m := hcop.dvd_mul_left
  by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m
  · have hq_div : q ∣ m / p := (coprime_dvd_div_iff hcop hpm).mpr hqm
    have hp_div : p ∣ m / q := (coprime_dvd_div_iff hcop.symm hqm).mpr hpm
    simp only [hqp_dvd.mpr hqm, hpq_dvd.mpr hpm, hpm, hqm, hq_div, hp_div, ↓reduceIte]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h2 : p * m / q = p * (m / q) := Nat.mul_div_assoc p hqm
    have h3 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
    have h4 : m / p / q = m / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
    rw [h1, h2, h3, h4, smul_add, smul_add, smul_comm (χ p * (p : ℂ) ^ (k - 1))]
    abel
  · have hq_ndiv : ¬(q ∣ m / p) := fun h ↦ hqm ((coprime_dvd_div_iff hcop hpm).mp h)
    simp only [hqp_dvd.not.mpr hqm, hpq_dvd.mpr hpm, hpm, hqm, hq_ndiv, ↓reduceIte, smul_zero,
      add_zero]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h3 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
    rw [h1, h3]
  · have hp_ndiv : ¬(p ∣ m / q) := fun h ↦ hpm ((coprime_dvd_div_iff hcop.symm hqm).mp h)
    simp only [hqp_dvd.mpr hqm, hpq_dvd.not.mpr hpm, hpm, hqm, hp_ndiv, ↓reduceIte, smul_zero,
      add_zero]
    have h1 : q * (p * m) = p * (q * m) := by ring
    have h2 : p * m / q = p * (m / q) := Nat.mul_div_assoc p hqm
    rw [h1, h2]
  · simp only [hqp_dvd.not.mpr hqm, hpq_dvd.not.mpr hpm, hpm, hqm, ↓reduceIte, smul_zero,
      add_zero]
    have h1 : q * (p * m) = p * (q * m) := by ring
    rw [h1]

end CycleHecke

/-- Formal Eisenstein–Whittaker `q`-series with constant term `a₀ : ℂ` and `m`-th positive
coefficient `eisensteinDivisorWhittaker χ r m 0 = ∑_{d ∣ m} χ(d) d^r`. -/
@[expose]
def eisensteinWhittakerQSeries (χ : ℕ →* ℤ) (r : ℕ) (a₀ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ if m = 0 then a₀ else (eisensteinDivisorWhittaker χ r m 0 : ℂ)

/-- Constant term of `eisensteinWhittakerQSeries χ r a₀`. -/
@[simp]
theorem coeff_eisensteinWhittakerQSeries_zero (χ : ℕ →* ℤ) (r : ℕ) (a₀ : ℂ) :
    (eisensteinWhittakerQSeries χ r a₀).coeff 0 = a₀ := by
  simp [eisensteinWhittakerQSeries]

/-- Positive-index coefficients of `eisensteinWhittakerQSeries χ r a₀`. -/
theorem coeff_eisensteinWhittakerQSeries_pos (χ : ℕ →* ℤ) (r : ℕ) (a₀ : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (eisensteinWhittakerQSeries χ r a₀).coeff m = (eisensteinDivisorWhittaker χ r m 0 : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  simp [eisensteinWhittakerQSeries, hm0]

/-- **Local Prime-Power Hecke Recurrence** for `localUnitaryWhittaker χ r p k 0`:
`W_p^*(p^{k+2}; 0) + χ(p) p^r W_p^*(p^k; 0) = (1 + χ(p) p^r) W_p^*(p^{k+1}; 0)` for every
`χ : ℕ →* ℤ`, `r, p, k : ℕ`. -/
theorem localUnitaryWhittaker_hecke_recurrence (χ : ℕ →* ℤ) (r p k : ℕ) :
    localUnitaryWhittaker χ r p (k + 2) 0 +
        (χ p : ℝ) * (p : ℝ) ^ r * localUnitaryWhittaker χ r p k 0 =
      (1 + (χ p : ℝ) * (p : ℝ) ^ r) * localUnitaryWhittaker χ r p (k + 1) 0 := by
  rw [localUnitaryWhittaker_eval_zero, localUnitaryWhittaker_eval_zero,
    localUnitaryWhittaker_eval_zero]
  have hstep : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1 + 1), (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j =
        (∑ j ∈ Finset.range (n + 1), (χ (p ^ j) : ℝ) * ((p : ℝ) ^ r) ^ j) +
          ((χ p : ℝ) * (p : ℝ) ^ r) ^ (n + 1) := fun n ↦ by
    rw [Finset.sum_range_succ, map_pow, Int.cast_pow, mul_pow]
  have h1 := hstep (k + 1)
  have h2 := hstep k
  rw [show k + 2 + 1 = (k + 1) + 1 + 1 by omega, h1, h2]
  rw [pow_succ']
  ring

/-- **Exact Global Eisenstein Hecke Eigenseries Theorem**:
for every prime `p`, weight parameter `r : ℕ`, completely multiplicative character `χ : ℕ →* ℤ`,
and constant term `a₀ : ℂ`, the formal `q`-series `eisensteinWhittakerQSeries χ r a₀` is an exact
weight-`(r + 1)` Hecke eigenseries for `T_p` with eigenvalue `1 + χ(p) p^r`:
`formalHeckePrime p (r + 1) (fun d ↦ (χ d : ℂ)) (eisensteinWhittakerQSeries χ r a₀) =
  (1 + χ(p) p^r) • eisensteinWhittakerQSeries χ r a₀`. -/
theorem formalHeckePrime_eisensteinWhittakerQSeries (χ : ℕ →* ℤ) (r : ℕ) (a₀ : ℂ) {p : ℕ}
    (hp : p.Prime) :
    formalHeckePrime p (r + 1) (fun d ↦ (χ d : ℂ)) (eisensteinWhittakerQSeries χ r a₀) =
      (1 + (χ p : ℂ) * (p : ℂ) ^ r) • eisensteinWhittakerQSeries χ r a₀ := by
  ext m
  simp only [coeff_formalHeckePrime, PowerSeries.coeff_smul, smul_eq_mul, Nat.add_sub_cancel]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [mul_zero]
    ring
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hpm1 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hm0)
    rw [coeff_eisensteinWhittakerQSeries_pos χ r a₀ hpm1,
      coeff_eisensteinWhittakerQSeries_pos χ r a₀ hm1]
    set e : ℕ := m.factorization p
    set u : ℕ := m / p ^ e
    have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    have hm_eq : p ^ e * u = m := Nat.mul_div_cancel' hpe_dvd
    have hp_ndvd_u : ¬(p ∣ u) := by
      intro hpu
      have hsucc : p ^ (e + 1) ∣ m := by
        rcases hpu with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc m = p ^ e * u := hm_eq.symm
          _ = p ^ e * (p * t) := by rw [ht]
          _ = p ^ (e + 1) * t := by rw [pow_succ]; ring
      have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hsucc
      omega
    have hcop_pu : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hp_ndvd_u
    have hcop_pe : Nat.Coprime (p ^ e) u := hcop_pu.pow_left e
    have hcop_pe1 : Nat.Coprime (p ^ (e + 1)) u := hcop_pu.pow_left (e + 1)
    have hpm_eq : p * m = p ^ (e + 1) * u := by
      rw [← hm_eq, pow_succ']
      ring
    have hW_pm : eisensteinDivisorWhittaker χ r (p * m) 0 =
        localUnitaryWhittaker χ r p (e + 1) 0 * eisensteinDivisorWhittaker χ r u 0 := by
      rw [hpm_eq, eisensteinDivisorWhittaker_mul_of_coprime χ r hcop_pe1 0,
        eisensteinDivisorWhittaker_prime_pow χ r hp (e + 1) 0]
    have hW_m : eisensteinDivisorWhittaker χ r m 0 =
        localUnitaryWhittaker χ r p e 0 * eisensteinDivisorWhittaker χ r u 0 := by
      rw [← hm_eq, eisensteinDivisorWhittaker_mul_of_coprime χ r hcop_pe 0,
        eisensteinDivisorWhittaker_prime_pow χ r hp e 0]
    cases he : e with
    | zero =>
      rw [he] at hm_eq hW_pm hW_m
      have hp_ndvd_m : ¬(p ∣ m) := by
        have hu : u = m := by simp [he, u]
        rwa [← hu]
      simp only [hp_ndvd_m, ↓reduceIte, mul_zero, add_zero]
      rw [hW_pm, hW_m]
      have hW0 : localUnitaryWhittaker χ r p 0 0 = 1 := by simp
      have hW1 : localUnitaryWhittaker χ r p 1 0 = 1 + (χ p : ℝ) * (p : ℝ) ^ r := by
        rw [localUnitaryWhittaker_eval_zero, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      rw [hW0, hW1]
      push_cast
      ring
    | succ e' =>
      rw [he] at hm_eq hW_pm hW_m
      have hpm_dvd : p ∣ m := by
        rw [← hm_eq, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right p (p ^ e')) u
      have hdiv_eq : m / p = p ^ e' * u := by
        rw [← hm_eq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have hdiv_pos : 1 ≤ m / p := by
        have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm_dvd) hp.pos
        omega
      have hcop_pe' : Nat.Coprime (p ^ e') u := hcop_pu.pow_left e'
      have hW_div : eisensteinDivisorWhittaker χ r (m / p) 0 =
          localUnitaryWhittaker χ r p e' 0 * eisensteinDivisorWhittaker χ r u 0 := by
        rw [hdiv_eq, eisensteinDivisorWhittaker_mul_of_coprime χ r hcop_pe' 0,
          eisensteinDivisorWhittaker_prime_pow χ r hp e' 0]
      simp only [hpm_dvd, ↓reduceIte]
      rw [coeff_eisensteinWhittakerQSeries_pos χ r a₀ hdiv_pos, hW_pm, hW_div, hW_m]
      have hrec := localUnitaryWhittaker_hecke_recurrence χ r p e'
      have hrec_c :
          ((localUnitaryWhittaker χ r p (e' + 2) 0 : ℂ) +
              (χ p : ℂ) * (p : ℂ) ^ r * (localUnitaryWhittaker χ r p e' 0 : ℂ)) =
            (1 + (χ p : ℂ) * (p : ℂ) ^ r) * (localUnitaryWhittaker χ r p (e' + 1) 0 : ℂ) := by
        exact_mod_cast hrec
      push_cast
      linear_combination (eisensteinDivisorWhittaker χ r u 0 : ℂ) * hrec_c

end FormalHeckeAndEigenseries

/-! ### 3. Cuspidal Petersson Modularity Pairings and Bruinier–Funke Projection -/

section CuspidalModularityPairings

variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
variable {CH CH₁ CH₂ : Type*} [AddCommGroup CH] [Module ℂ CH]
variable [AddCommGroup CH₁] [Module ℂ CH₁] [AddCommGroup CH₂] [Module ℂ CH₂]

/-- **Cuspidal Petersson Modularity Pairing**: pairs the canonical modular realization
`cycleModularFormLinearMap hh hΓ hZ ℓ` of a modular special-cycle generating series against a
weight-`k` cusp form `g : CuspForm Γ k` over the standard fundamental domain `ModularGroup.fd`. -/
@[expose]
def cuspModularityPairing [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (g : CuspForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) : ℂ :=
  UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ)) (⇑g)

/-- Defining formula for `cuspModularityPairing`. -/
theorem cuspModularityPairing_def [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (g : CuspForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ g ℓ =
      UpperHalfPlane.peterssonInner k ModularGroup.fd
        (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ)) (⇑g) :=
  rfl

/-- Pairing against the zero cusp form vanishes. -/
@[simp]
theorem cuspModularityPairing_zero_cusp [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (ℓ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ 0 ℓ = 0 := by
  simp [cuspModularityPairing]

/-- Pairing against the zero linear functional vanishes. -/
@[simp]
theorem cuspModularityPairing_zero_functional [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z) (g : CuspForm Γ k) :
    cuspModularityPairing hh hΓ hZ g 0 = 0 := by
  simp [cuspModularityPairing]

/-- `ℂ`-linearity of `cuspModularityPairing` in the cusp form `g`. -/
theorem cuspModularityPairing_smul_cusp [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (c : ℂ) (g : CuspForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ (c • g) ℓ = c * cuspModularityPairing hh hΓ hZ g ℓ := by
  simp only [cuspModularityPairing_def, FunLike.coe_smul]
  exact UpperHalfPlane.peterssonInner_smul_right k ModularGroup.fd c _ _

/-- Conjugate-`ℂ`-linearity of `cuspModularityPairing` in the Chow functional `ℓ`. -/
theorem cuspModularityPairing_smul_functional [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (g : CuspForm Γ k) (c : ℂ) (ℓ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ g (c • ℓ) = conj c * cuspModularityPairing hh hΓ hZ g ℓ := by
  simp only [cuspModularityPairing_def, map_smul, FunLike.coe_smul]
  exact UpperHalfPlane.peterssonInner_smul_left k ModularGroup.fd c _ _

/-- Additivity of `cuspModularityPairing` in the cusp form `g` for arithmetic levels `Γ`. -/
theorem cuspModularityPairing_add_cusp [Γ.HasDetOne] [Γ.IsArithmetic]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (g₁ g₂ : CuspForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ (g₁ + g₂) ℓ =
      cuspModularityPairing hh hΓ hZ g₁ ℓ + cuspModularityPairing hh hΓ hZ g₂ ℓ := by
  simp only [cuspModularityPairing_def, FunLike.coe_add]
  exact UpperHalfPlane.peterssonInner_add_right k ModularGroup.fd _ _ _
    (UpperHalfPlane.integrableOn_petersson_fd_right k Γ (cycleModularFormLinearMap hh hΓ hZ ℓ) g₁)
    (UpperHalfPlane.integrableOn_petersson_fd_right k Γ (cycleModularFormLinearMap hh hΓ hZ ℓ) g₂)

/-- Additivity of `cuspModularityPairing` in the Chow functional `ℓ` for arithmetic levels `Γ`. -/
theorem cuspModularityPairing_add_functional [Γ.HasDetOne] [Γ.IsArithmetic]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (g : CuspForm Γ k) (ℓ₁ ℓ₂ : CH →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ hZ g (ℓ₁ + ℓ₂) =
      cuspModularityPairing hh hΓ hZ g ℓ₁ + cuspModularityPairing hh hΓ hZ g ℓ₂ := by
  simp only [cuspModularityPairing_def, map_add, FunLike.coe_add]
  calc UpperHalfPlane.peterssonInner k ModularGroup.fd
        (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₁) + ⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₂)) (⇑g)
      = conj (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑g)
          (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₁) + ⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₂))) :=
          (UpperHalfPlane.peterssonInner_conj_symm _ _ _ _).symm
    _ = conj (UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑g)
            (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₁)) +
          UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑g)
            (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₂))) := by
          rw [UpperHalfPlane.peterssonInner_add_right k ModularGroup.fd _ _ _
            (UpperHalfPlane.integrableOn_petersson_fd_left k Γ g
              (cycleModularFormLinearMap hh hΓ hZ ℓ₁))
            (UpperHalfPlane.integrableOn_petersson_fd_left k Γ g
              (cycleModularFormLinearMap hh hΓ hZ ℓ₂))]
    _ = UpperHalfPlane.peterssonInner k ModularGroup.fd
            (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₁)) (⇑g) +
          UpperHalfPlane.peterssonInner k ModularGroup.fd
            (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ₂)) (⇑g) := by
          rw [map_add, UpperHalfPlane.peterssonInner_conj_symm,
            UpperHalfPlane.peterssonInner_conj_symm]

/-- **Chow Pushforward / Pullback Compatibility for `cuspModularityPairing`**. -/
theorem cuspModularityPairing_comp_linearMap [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {Z : ℕ → CH₁} (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (f : CH₁ →ₗ[ℂ] CH₂) (g : CuspForm Γ k) (ℓ : CH₂ →ₗ[ℂ] ℂ) :
    cuspModularityPairing hh hΓ (hZ.comp_linearMap f) g ℓ =
      cuspModularityPairing hh hΓ hZ g (ℓ.comp f) := by
  rw [cuspModularityPairing_def, cuspModularityPairing_def,
    cycleModularFormLinearMap_comp_linearMap]

/-- **Regularized Petersson Identification**: for any arithmetic level `Γ`, the zero-counterterm
regularized Petersson pairing `regPeterssonPair` of `cycleModularFormLinearMap hh hΓ hZ ℓ` against
`g : CuspForm Γ k` converges to and equals `cuspModularityPairing hh hΓ hZ g ℓ`. -/
theorem cuspModularityPairing_eq_regPeterssonPair [Γ.HasDetOne] [Γ.IsArithmetic]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z) (g : CuspForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) :
    HasRegPeterssonPair k (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ)) (⇑g) 0
        (cuspModularityPairing hh hΓ hZ g ℓ) ∧
      regPeterssonPair k (⇑(cycleModularFormLinearMap hh hΓ hZ ℓ)) (⇑g) 0 =
        cuspModularityPairing hh hΓ hZ g ℓ :=
  hasRegPeterssonPair_of_cuspForm_right k Γ (cycleModularFormLinearMap hh hΓ hZ ℓ) g

/-- Period-`1` strict-period membership for the full modular group
`((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ))`. -/
theorem one_mem_strictPeriods_mapGL_top :
    (1 : ℝ) ∈ ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)).strictPeriods := by
  rw [Subgroup.map_top]
  exact one_mem_strictPeriods_SL

/-- **Bruinier–Funke Cuspidal Projection Identity for Modular Cycle Generating Series**:
on `SL(2, ℤ)`, pairing the weight-`(2 - k)` modular realization of `Z` against the cuspidal shadow
`g_xi` of a weight-`k` harmonic weak Maass form `f = f⁺ + f⁻` satisfying the truncated Stokes
boundary asymptotic reduces `cuspModularityPairing` to `principalPartPairing S cPlus b`. -/
theorem cuspModularityPairing_eq_principalPartPairing {k : ℤ} {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k) 1 Z)
    (ℓ : CH →ₗ[ℂ] ℂ) {f fPlus fMinus : ℍ → ℂ}
    {g_xi : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus fMinus)
    (hxi : HasCuspXiImage ⊤ k f g_xi)
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      truncatedPeterssonPair (2 - k) T
          (⇑(cycleModularFormLinearMap one_pos one_mem_strictPeriods_mapGL_top hZ ℓ))
          (ModularForm.xiOperator k f) =
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 T + err T) :
    cuspModularityPairing one_pos one_mem_strictPeriods_mapGL_top hZ g_xi ℓ =
      principalPartPairing S cPlus b :=
  (bruinierFunke_stokes_pairing_identity hsplit hxi hSM cPlus b err herr hstokes).2

/-- **Borcherds Obstruction Vanishing for Modular Cycle Generating Series**:
under the hypotheses of `cuspModularityPairing_eq_principalPartPairing`, if `f` is holomorphic
(`f⁻ = 0`), then `g_xi = 0`, `cuspModularityPairing` vanishes, and
`principalPartPairing S cPlus b = 0`. -/
theorem cuspModularityPairing_vanishes_of_holomorphic {k : ℤ} {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k) 1 Z)
    (ℓ : CH →ₗ[ℂ] ℂ) {f fPlus : ℍ → ℂ}
    {g_xi : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k f fPlus 0)
    (hxi : HasCuspXiImage ⊤ k f g_xi)
    {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ) (err : ℝ → ℂ)
    (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      truncatedPeterssonPair (2 - k) T
          (⇑(cycleModularFormLinearMap one_pos one_mem_strictPeriods_mapGL_top hZ ℓ))
          (ModularForm.xiOperator k f) =
        horizontalFourierCoeff
          (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 T + err T) :
    g_xi = 0 ∧
      cuspModularityPairing one_pos one_mem_strictPeriods_mapGL_top hZ g_xi ℓ = 0 ∧
      principalPartPairing S cPlus b = 0 := by
  obtain ⟨hg0, hpp⟩ :=
    bruinierFunke_pairing_vanishes_of_holomorphic hsplit hxi hSM cPlus b err herr hstokes
  refine ⟨hg0, ?_, hpp⟩
  rw [hg0]
  exact cuspModularityPairing_zero_cusp one_pos one_mem_strictPeriods_mapGL_top hZ ℓ

end CuspidalModularityPairings

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness 1: the weight-`3` (`r = 2`) Eisenstein–Whittaker series for `chiFour` is an
exact Hecke eigenseries under `T_2` (eigenvalue `1`), `T_3` (eigenvalue `-8`), and `T_5`
(eigenvalue `26`), with commuting operators `T_2 ∘ T_3 = T_3 ∘ T_2`. -/
private example :
    formalHeckePrime 2 3 (fun d ↦ (chiFour d : ℂ)) (eisensteinWhittakerQSeries chiFour 2 1) =
        (1 : ℂ) • eisensteinWhittakerQSeries chiFour 2 1 ∧
      formalHeckePrime 3 3 (fun d ↦ (chiFour d : ℂ)) (eisensteinWhittakerQSeries chiFour 2 1) =
        (-8 : ℂ) • eisensteinWhittakerQSeries chiFour 2 1 ∧
      formalHeckePrime 5 3 (fun d ↦ (chiFour d : ℂ)) (eisensteinWhittakerQSeries chiFour 2 1) =
        (26 : ℂ) • eisensteinWhittakerQSeries chiFour 2 1 ∧
      formalHeckePrime 2 3 (fun d ↦ (chiFour d : ℂ))
          (formalHeckePrime 3 3 (fun d ↦ (chiFour d : ℂ))
            (eisensteinWhittakerQSeries chiFour 2 1)) =
        formalHeckePrime 3 3 (fun d ↦ (chiFour d : ℂ))
          (formalHeckePrime 2 3 (fun d ↦ (chiFour d : ℂ))
            (eisensteinWhittakerQSeries chiFour 2 1)) := by
  have h2 := formalHeckePrime_eisensteinWhittakerQSeries chiFour 2 1 Nat.prime_two
  have h3 := formalHeckePrime_eisensteinWhittakerQSeries chiFour 2 1 Nat.prime_three
  have h5 := formalHeckePrime_eisensteinWhittakerQSeries chiFour 2 1 Nat.prime_five
  have hc2 : chiFour 2 = 0 := by decide
  have hc3 : chiFour 3 = -1 := by decide
  have hc5 : chiFour 5 = 1 := by decide
  rw [hc2] at h2
  rw [hc3] at h3
  rw [hc5] at h5
  refine ⟨?_, ?_, ?_,
    formalHeckePrime_comm_of_primes Nat.prime_two Nat.prime_three (by decide) 3 _ _⟩
  · simpa using h2
  · convert h3 using 2
    norm_num
  · convert h5 using 2
    norm_num

/-- Concrete witness 2: an explicit `ArakelovPairing ℤ ℝ` certifying principal-divisor invariance
of `arithChowQSeries` via the additive product formula `log 2 + log (1 / 2) = 0`. -/
private example :
    ∃ (P : ArakelovPairing ℤ ℝ) (Z : ℕ → ArithmeticDivisor ℤ ℝ)
      (Y prinD : ArithmeticDivisor ℤ ℝ),
      arithChowQSeries P Z (Y + prinD) = arithChowQSeries P Z Y ∧
      (arithChowQSeries P Z Y).coeff 3 = 3 := by
  let P : ArakelovPairing ℤ ℝ :=
    { finPair :=
        { toFun := fun a ↦
            { toFun := fun b ↦ (a : ℝ) * (b : ℝ)
              map_zero' := by simp
              map_add' := fun x y ↦ by push_cast; ring }
          map_zero' := by ext; simp
          map_add' := fun a₁ a₂ ↦ by ext; simp }
      finPair_symm := fun a b ↦ by simp [mul_comm]
      archPair :=
        { toFun := fun g₁ ↦
            { toFun := fun g₂ ↦ g₁ * g₂
              map_zero' := by simp
              map_add' := fun x y ↦ by ring }
          map_zero' := by ext g; simp
          map_add' := fun g₁ g₂ ↦ by ext g; simp; ring }
      archPair_symm := fun g₁ g₂ ↦ by simp [mul_comm]
      genDeg :=
        { toFun := fun a ↦ (a : ℝ)
          map_zero' := by simp
          map_add' := fun a b ↦ by push_cast; ring } }
  let Z : ℕ → ArithmeticDivisor ℤ ℝ := fun m ↦ ⟨(m : ℤ), (m : ℝ)⟩
  let Y : ArithmeticDivisor ℤ ℝ := ⟨1, 0⟩
  let prinD : ArithmeticDivisor ℤ ℝ := ⟨1, -1⟩
  refine ⟨P, Z, Y, prinD, ?_, ?_⟩
  · refine arithChowQSeries_add_principal_right P Z Y prinD fun m ↦ ?_
    change ((m : ℤ) : ℝ) * (1 : ℤ) + (m : ℝ) * (-1 : ℝ) = 0
    push_cast
    ring
  · rw [coeff_arithChowQSeries]
    change ((3 : ℤ) : ℝ) * (1 : ℤ) + (3 : ℝ) * (0 : ℝ) = 3
    norm_num

/-- Concrete witness 3: on `SL(2, ℤ)` in weight `12`, the cycle sequence
`Z m = (qExpansion 1 Δ).coeff m` in `CH = ℂ` satisfies `IsModularCycleGeneratingSeries`, its
formal `q`-series matches `qExpansion 1 Δ`, and its cuspidal Petersson pairing against
`CuspForm.discriminant` has non-negative real part and equals `regPeterssonPair`. -/
private example :
    let ϕ : ModularForm 𝒮ℒ 12 := CuspForm.toModularFormₗ CuspForm.discriminant
    let Z : ℕ → ℂ := fun m ↦ (UpperHalfPlane.qExpansion 1 ϕ).coeff m
    ∃ hZ : IsModularCycleGeneratingSeries 𝒮ℒ 12 1 Z,
      formalCycleQSeries Z LinearMap.id = UpperHalfPlane.qExpansion 1 ϕ ∧
      0 ≤ (cuspModularityPairing one_pos one_mem_strictPeriods_SL hZ
            CuspForm.discriminant LinearMap.id).re ∧
      regPeterssonPair 12
          (⇑(cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ LinearMap.id))
          (⇑CuspForm.discriminant) 0 =
        cuspModularityPairing one_pos one_mem_strictPeriods_SL hZ
          CuspForm.discriminant LinearMap.id := by
  let ϕ : ModularForm 𝒮ℒ 12 := CuspForm.toModularFormₗ CuspForm.discriminant
  let Z : ℕ → ℂ := fun m ↦ (UpperHalfPlane.qExpansion 1 ϕ).coeff m
  have hZ : IsModularCycleGeneratingSeries 𝒮ℒ 12 1 Z := fun ℓ ↦ by
    refine ⟨ℓ 1 • ϕ, fun m ↦ ?_⟩
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul]
    have hℓ : ℓ (Z m) = ℓ 1 * Z m := by
      calc ℓ (Z m) = ℓ (Z m • (1 : ℂ)) := by simp
        _ = Z m • ℓ 1 := map_smul ℓ (Z m) 1
        _ = ℓ 1 * Z m := by rw [smul_eq_mul, mul_comm]
    exact hℓ.symm
  have hmap : cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ LinearMap.id = ϕ :=
    ((eq_cycleModularFormLinearMap_iff one_pos one_mem_strictPeriods_SL hZ LinearMap.id ϕ).mpr
      fun _ ↦ rfl).symm
  refine ⟨hZ, ?_, ?_, ?_⟩
  · ext m
    simp
  · rw [cuspModularityPairing_def, hmap]
    exact UpperHalfPlane.peterssonInner_self_re_nonneg 12 ModularGroup.fd
      (⇑CuspForm.discriminant)
  · exact (cuspModularityPairing_eq_regPeterssonPair one_pos one_mem_strictPeriods_SL hZ
      CuspForm.discriminant LinearMap.id).2

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleGenerating
