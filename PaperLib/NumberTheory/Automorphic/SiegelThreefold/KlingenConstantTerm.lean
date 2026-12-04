/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.OddPart

/-!
# Klingen Eisenstein Constant Terms, CM Dirichlet $L$-Values, and Cohen--Carlitz Integrality

Establishes the arithmetic and algebraic constant-term infrastructure for genus-$2$ Klingen
Eisenstein series of holomorphic Siegel weight $(2 m + 2, 3)$ in the symplectic residue window
`11 ≤ ℓ`, `ℓ.totient ∣ 2 * (2 * m + 1)`, and `¬ (ℓ ∣ 210 * [E : ℚ] * N)`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic Residue Window and von Staudt--Clausen Bernoulli Uniformizers**: proves window
   arithmetic (`2 ≤ m`, `ℓ ≤ 4 * m + 3`, `ℓ % 4 = 3`, `¬ (ℓ ∣ 210)`), extracts exact `ℓ`-adic
   valuation `padicValRat ℓ (bernoulli (4 * m + 2)) = -1` from Mathlib's von Staudt--Clausen
   theorem, and constructs the exact inverse Bernoulli uniformizer `symplecticBernoulliInv` in
   `ℤ_[ℓ]` and every unramified `ℤ_[ℓ]`-DVR `R`, generating `IsLocalRing.maximalIdeal R` of
   colength `1` in `ℕ∞`.
2. **Abelian CM Characters, Cyclotomic Artin Frobenius, and Critical `L`-Values**: given an
   abelian CM number field `E` with `ι : E →ₐ[ℚ] CyclotomicField M ℚ` and an odd character
   `ψ : (E ≃ₐ[ℚ] E) →* Rˣ`, proves `3 ≤ M`, constructs the Galois restriction homomorphism
   `cmGalRestrict`, the concrete Artin Frobenius `cmArtinFrob`, the induced odd Dirichlet character
   `cmDirichletChar` (`cmDirichletChar (-1) = -1`), and the algebraic critical `L`-value
   `cmCriticalLValue = -B_{2m+1, χ_ψ} / (2m+1)` together with explicit denominator clearing.
3. **Genus-$1$ Eisenstein Series, Cohen's `H(2m+1, D)`, and Carlitz--von Staudt--Clausen
   Universal Integrality**: constructs the normalized weight-`k` Eisenstein series
   `gl2EisensteinQExp k : PowerSeries ℚ`, proves it is an exact `gl2HeckeOp`-eigenform with
   eigenvalue `1 + q ^ (k - 1)` for every prime `q` and matches TauCeti's analytic
   `normalizedCharEisensteinSeriesMF` over `ℂ`, defines Cohen's discriminant function
   `cohenH (2 * m + 1) D` via `TauCeti.kroneckerChar` and `DirichletCharacter.generalizedBernoulli`,
   proves Carlitz's universal discriminant-independent denominator bound across all positive
   discriminants `D`, and verifies exact ground evaluations at weight `4` (`m = 1`).

## Main definitions

* `symplecticBernoulliInv`, `symplecticBernoulliInvAlg`: inverse Bernoulli uniformizer
  `(bernoulli (4 * m + 2))⁻¹` realized integrally in `ℤ_[ℓ]` and any `ℤ_[ℓ]`-algebra `R`.
* `cmGalRestrict`, `cmArtinFrob`, `cmDirichletChar`, `cmCriticalLValue`: Galois restriction from
  `CyclotomicField M ℚ` to `E`, concrete Artin Frobenius, odd Dirichlet character mod `M`, and
  generalized Bernoulli critical `L`-value `L_alg(1 - (2 * m + 1), ψ)`.
* `bernoulliPolyDenom`, `clearedGenBernoulli`: explicit universal Bernoulli polynomial denominator
  and cleared integral generalized Bernoulli number.
* `gl2EisensteinQExp`, `cohenH`, `cohenUniversalDenom`: normalized weight-`k` genus-$1$
  Eisenstein `q`-expansion, Cohen's `H(r, D)` discriminant coefficient, and universal denominator
  for `cohenH (2 * m + 1) D`.

## Main results

* `symplecticResidueWindow_arithmetic`, `vonStaudt_symplecticBernoulli`,
  `symplecticBernoulliInvAlg_span_eq_maximalIdeal`: window arithmetic, von Staudt--Clausen
  valuation `-1`, and exact uniformizer colength `1` in every unramified `ℤ_[ℓ]`-DVR `R`.
* `three_le_of_cmField_embed_cyclotomic`, `cmDirichletChar_apply_of_coprime`,
  `cmDirichletChar_neg_one`, `clearedGenBernoulli_spec`, `cmCriticalLValue_integrality`:
  Dirichlet character realization of odd abelian CM characters and explicit `R`-integrality of
  cleared critical `L`-values.
* `gl2HeckeOp_gl2EisensteinQExp`, `map_gl2EisensteinQExp_eq_normalizedCharEisensteinSeriesMF`:
  exact `GL₂` Hecke eigenform law and match with analytic modular forms.
* `carlitz_primitiveQuad_generalizedBernoulli_denom`, `cohenH_universal_integrality`,
  `cohenH_weight_four_values`: Carlitz--von Staudt--Clausen universal integrality of
  `cohenH (2 * m + 1) D` and exact weight-`4` evaluations (`56` and `126`).

## References

* L. Carlitz, *Arithmetic properties of generalized Bernoulli numbers*, J. Reine Angew. Math.
  **202** (1959), 174--182.
* H. Cohen, *Sums involving the values at negative integers of $L$-functions of quadratic
  characters*, Math. Ann. **217** (1975), 271--285.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer, New York, 2005.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997.
-/

public section

noncomputable section

open Algebra Complex IsDiscreteValuationRing NumberField Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma
open scoped BigOperators ComplexConjugate NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm

/-! ### 1. Symplectic Residue Window and von Staudt--Clausen Bernoulli Uniformizers -/

section SymplecticBernoulliUniformizer

/-- **Symplectic Residue Window Arithmetic**: every prime `ℓ ≥ 11` with
`ℓ.totient ∣ 2 * (2 * m + 1)` automatically satisfies `2 ≤ m`, `ℓ ≤ 4 * m + 3`, `ℓ % 4 = 3`,
`Odd ((ℓ - 1) / 2)`, `¬ (ℓ ∣ 210)`, `¬ (ℓ.totient ∣ 2 * m + 1)`, and
`2 * m + 1 = k * ℓ.totient + ℓ.totient / 2` for some `k : ℕ`. -/
theorem symplecticResidueWindow_arithmetic {ℓ m : ℕ} (hℓ : ℓ.Prime) (h11 : 11 ≤ ℓ)
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    2 ≤ m ∧ ℓ ≤ 4 * m + 3 ∧ ℓ % 4 = 3 ∧ Odd ((ℓ - 1) / 2) ∧
      ¬ (ℓ ∣ 210) ∧ ¬ (ℓ.totient ∣ 2 * m + 1) ∧
      ∃ k : ℕ, 2 * m + 1 = k * ℓ.totient + ℓ.totient / 2 := by
  have hphi : ℓ.totient = ℓ - 1 := Nat.totient_prime hℓ
  rw [hphi] at htot ⊢
  have hle : ℓ - 1 ≤ 2 * (2 * m + 1) := Nat.le_of_dvd (by omega) htot
  have hm2 : 2 ≤ m := by omega
  have hℓle : ℓ ≤ 4 * m + 3 := by omega
  have hodd : ℓ % 2 = 1 := hℓ.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨q, hq⟩ := htot
  have hmod4 : ℓ % 4 = 3 := by
    have hrem : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by omega
    rcases hrem with h1 | h3
    · exfalso
      have h4 : 4 ∣ ℓ - 1 := by omega
      have h4r : 4 ∣ 2 * (2 * m + 1) := hq ▸ dvd_mul_of_dvd_left h4 q
      omega
    · exact h3
  have hhalf : Odd ((ℓ - 1) / 2) := ⟨(ℓ - 3) / 4, by omega⟩
  have hnd210 : ¬ (ℓ ∣ 210) := fun h210 ↦ by
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num] at h210
    rcases hℓ.dvd_mul.mp h210 with h30 | h7
    · rcases hℓ.dvd_mul.mp h30 with h6 | h5
      · rcases hℓ.dvd_mul.mp h6 with h2 | h3
        · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
        · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h7) (by omega)
  have hndhalf : ¬ (ℓ - 1 ∣ 2 * m + 1) := fun hd ↦ by
    have : 2 ∣ 2 * m + 1 := dvd_trans ⟨(ℓ - 1) / 2, by omega⟩ hd
    omega
  have hqodd : q % 2 = 1 := by
    by_contra hqev
    rcases (show 2 ∣ q by omega) with ⟨k, rfl⟩
    rcases (show 2 ∣ ℓ - 1 by omega) with ⟨j, hj⟩
    have h4 : 4 ∣ 2 * (2 * m + 1) := ⟨j * k, by rw [hq, hj]; ring⟩
    omega
  have hqdec : q = 2 * (q / 2) + 1 := by omega
  have hℓdec : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by omega
  exact ⟨hm2, hℓle, hmod4, hhalf, hnd210, hndhalf, q / 2, by nlinarith⟩

/-- **von Staudt--Clausen Theorem in the Symplectic Residue Window**: for every prime `ℓ` with
`ℓ.totient ∣ 2 * (2 * m + 1)`, the Bernoulli number `B_{4m+2}` has exact `ℓ`-adic valuation `-1`,
exact single factor `ℓ` in its reduced denominator, numerator prime to `ℓ`, and is nonzero. -/
theorem vonStaudt_symplecticBernoulli {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    padicValRat ℓ (_root_.bernoulli (4 * m + 2)) = -1 ∧
    ℓ ∣ (_root_.bernoulli (4 * m + 2)).den ∧
    ¬ ℓ ^ 2 ∣ (_root_.bernoulli (4 * m + 2)).den ∧
    ¬ (ℓ : ℤ) ∣ (_root_.bernoulli (4 * m + 2)).num ∧
    _root_.bernoulli (4 * m + 2) ≠ 0 := by
  have hpk : ℓ - 1 ∣ 2 * (2 * m + 1) := by rwa [Nat.totient_prime hℓ.out] at htot
  have hk : 0 < 2 * m + 1 := by omega
  have heq : 4 * m + 2 = 2 * (2 * m + 1) := by ring
  rw [heq]
  have hval := Bernoulli.padicValRat_bernoulli (p := ℓ) hk hpk
  have hden := Bernoulli.dvd_den_bernoulli (p := ℓ) hk hpk
  have hnsq := Bernoulli.not_sq_dvd_den_bernoulli (p := ℓ) hk hpk
  have hnnum := Bernoulli.not_dvd_num_bernoulli (p := ℓ) hk hpk
  have hne0 : _root_.bernoulli (2 * (2 * m + 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, Rat.num_zero] at hnnum
    exact hnnum (dvd_zero _)
  exact ⟨hval, hden, hnsq, hnnum, hne0⟩

/-- In the symplectic residue window `ℓ.totient ∣ 2 * (2 * m + 1)`, the reduced numerator of
`B_{4m+2}` is a `p`-adic unit in `ℤ_[ℓ]`. -/
theorem isUnit_bernoulli_num_padicInt {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    IsUnit ((_root_.bernoulli (4 * m + 2)).num : ℤ_[ℓ]) := by
  have hnnum := (vonStaudt_symplecticBernoulli htot).2.2.2.1
  have hcop : Nat.Coprime ℓ (_root_.bernoulli (4 * m + 2)).num.natAbs :=
    hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦ hnnum (Int.natCast_dvd.mpr hd)
  have huNat : IsUnit ((_root_.bernoulli (4 * m + 2)).num.natAbs : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  rcases Int.natAbs_eq (_root_.bernoulli (4 * m + 2)).num with hpos | hneg
  · have hcast : ((_root_.bernoulli (4 * m + 2)).num : ℤ_[ℓ]) =
        ((_root_.bernoulli (4 * m + 2)).num.natAbs : ℤ_[ℓ]) := by
      conv_lhs => rw [hpos]
      simp
    rwa [hcast]
  · have hcast : ((_root_.bernoulli (4 * m + 2)).num : ℤ_[ℓ]) =
        -((_root_.bernoulli (4 * m + 2)).num.natAbs : ℤ_[ℓ]) := by
      conv_lhs => rw [hneg]
      simp
    rw [hcast]
    exact huNat.neg

/-- Exact `ℤ_[ℓ]`-integral inverse Bernoulli uniformizer realizing `B_{4m+2}⁻¹ = den / num` in
`ℤ_[ℓ]` whenever `ℓ.totient ∣ 2 * (2 * m + 1)`. -/
@[expose]
def symplecticBernoulliInv (ℓ m : ℕ) [Fact ℓ.Prime]
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) : ℤ_[ℓ] :=
  ((_root_.bernoulli (4 * m + 2)).den : ℤ_[ℓ]) *
    ((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ)

/-- Fundamental identity `B_{4m+2}.num * η_B = B_{4m+2}.den` in `ℤ_[ℓ]`. -/
theorem bernoulli_num_mul_symplecticBernoulliInv {ℓ m : ℕ} [Fact ℓ.Prime]
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    ((_root_.bernoulli (4 * m + 2)).num : ℤ_[ℓ]) * symplecticBernoulliInv ℓ m htot =
      ((_root_.bernoulli (4 * m + 2)).den : ℤ_[ℓ]) := by
  dsimp only [symplecticBernoulliInv]
  have hu := (isUnit_bernoulli_num_padicInt htot).unit_spec
  calc
    ((_root_.bernoulli (4 * m + 2)).num : ℤ_[ℓ]) *
        (((_root_.bernoulli (4 * m + 2)).den : ℤ_[ℓ]) *
          (((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
      = ((_root_.bernoulli (4 * m + 2)).den : ℤ_[ℓ]) *
          ((((isUnit_bernoulli_num_padicInt htot).unit : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
            (((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
        rw [hu]; ring
    _ = ((_root_.bernoulli (4 * m + 2)).den : ℤ_[ℓ]) := by
        rw [Units.mul_inv, mul_one]

/-- Image of `symplecticBernoulliInv ℓ m htot` in any `ℤ_[ℓ]`-algebra `R`. -/
@[expose]
def symplecticBernoulliInvAlg (R : Type*) [CommRing R] {ℓ m : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] R] (htot : ℓ.totient ∣ 2 * (2 * m + 1)) : R :=
  algebraMap ℤ_[ℓ] R (symplecticBernoulliInv ℓ m htot)

/-- In any characteristic-zero field `K` extending `R` over `ℤ_[ℓ]`, `symplecticBernoulliInvAlg`
is literally the reciprocal `(bernoulli (4 * m + 2))⁻¹` of the Bernoulli number `B_{4m+2}`. -/
theorem algebraMap_symplecticBernoulliInvAlg_mul_bernoulli
    {R K : Type*} [CommRing R] [Field K] [CharZero K] {ℓ m : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] R] [Algebra R K] (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    algebraMap R K (symplecticBernoulliInvAlg R htot) *
        algebraMap ℚ K (_root_.bernoulli (4 * m + 2)) = 1 := by
  have hmul := congrArg (fun x : ℤ_[ℓ] ↦ algebraMap R K (algebraMap ℤ_[ℓ] R x))
    (bernoulli_num_mul_symplecticBernoulliInv htot)
  simp only [map_mul, map_intCast, map_natCast] at hmul
  have hB_eq : algebraMap ℚ K (_root_.bernoulli (4 * m + 2)) =
      ((_root_.bernoulli (4 * m + 2)).num : K) / ((_root_.bernoulli (4 * m + 2)).den : K) := by
    conv_lhs => rw [← Rat.num_div_den (_root_.bernoulli (4 * m + 2))]
    simp
  have hden0 : ((_root_.bernoulli (4 * m + 2)).den : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (_root_.bernoulli (4 * m + 2)).den_nz
  rw [hB_eq, symplecticBernoulliInvAlg, mul_div_assoc', mul_comm, hmul, div_self hden0]

/-- **Exact Uniformizer Property of `symplecticBernoulliInvAlg` in Unramified `ℤ_[ℓ]`-DVRs**:
in any discrete valuation ring `R` unramified over `ℤ_[ℓ]` (`Ideal.span {(ℓ : R)} = maximalIdeal
R`), the inverse Bernoulli element `η_B = B_{4m+2}⁻¹ ∈ R` is nonzero, generates
`Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R`, and has exact quotient colength `1` in `ℕ∞`. -/
theorem symplecticBernoulliInvAlg_span_eq_maximalIdeal
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ℓ m : ℕ} [hℓ : Fact ℓ.Prime] [Algebra ℤ_[ℓ] R]
    (hunram : Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R)
    (htot : ℓ.totient ∣ 2 * (2 * m + 1)) :
    let η : R := symplecticBernoulliInvAlg R htot
    η ≠ 0 ∧
    Ideal.span {η} = Ideal.span {(ℓ : R)} ∧
    Ideal.span {η} = IsLocalRing.maximalIdeal R ∧
    Module.length R (R ⧸ Ideal.span {η}) = 1 := by
  dsimp only
  obtain ⟨_, hden, hnsq, _, _⟩ := vonStaudt_symplecticBernoulli htot
  obtain ⟨q, hq⟩ := hden
  have hndvd_q : ¬ (ℓ ∣ q) := fun hd ↦ hnsq <| by
    obtain ⟨t, rfl⟩ := hd
    exact ⟨t, by rw [hq]; ring⟩
  have hcop_q : Nat.Coprime ℓ q := hℓ.out.coprime_iff_not_dvd.mpr hndvd_q
  have huq_Z : IsUnit (q : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop_q)
  have huq_R : IsUnit (q : R) := by
    simpa only [map_natCast] using huq_Z.map (algebraMap ℤ_[ℓ] R)
  have hunum_R : IsUnit (algebraMap ℤ_[ℓ] R
      (((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) :=
    (Units.isUnit _).map (algebraMap ℤ_[ℓ] R)
  have hη_fac : symplecticBernoulliInvAlg R htot =
      (ℓ : R) * ((q : R) * algebraMap ℤ_[ℓ] R
        (((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
    dsimp only [symplecticBernoulliInvAlg, symplecticBernoulliInv]
    rw [hq, Nat.cast_mul, map_mul, map_mul, map_natCast, map_natCast, mul_assoc]
  have hu_prod : IsUnit ((q : R) * algebraMap ℤ_[ℓ] R
      (((isUnit_bernoulli_num_padicInt htot).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) :=
    huq_R.mul hunum_R
  have hspan_eq : Ideal.span {symplecticBernoulliInvAlg R htot} = Ideal.span {(ℓ : R)} := by
    rw [hη_fac]
    exact Ideal.span_singleton_mul_right_unit hu_prod (ℓ : R)
  have hspan_max : Ideal.span {symplecticBernoulliInvAlg R htot} = IsLocalRing.maximalIdeal R :=
    hspan_eq.trans hunram
  have hne0 : symplecticBernoulliInvAlg R htot ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hspan_max
    exact IsDiscreteValuationRing.not_a_field' hspan_max.symm
  have hlen1 : Module.length R (R ⧸ Ideal.span {symplecticBernoulliInvAlg R htot}) = 1 := by
    rw [hspan_max]
    exact dvr_length_quot_maximalIdeal R
  exact ⟨hne0, hspan_eq, hspan_max, hlen1⟩

end SymplecticBernoulliUniformizer

/-! ### 2. Odd Abelian CM Characters, Cyclotomic Artin Frobenius, and Critical `L`-Values -/

section AbelianCmDirichletChar

/-- Every CM number field embedding into `CyclotomicField M ℚ` (`1 ≤ M`) forces `3 ≤ M`, since
`ℚ(ζ_1) = ℚ(ζ_2) = ℚ` has degree `1` while every CM field has degree `≥ 2`. -/
theorem three_le_of_cmField_embed_cyclotomic
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {M : ℕ} (hM : 1 ≤ M)
    (hembed : Nonempty (E →ₐ[ℚ] CyclotomicField M ℚ)) : 3 ≤ M := by
  obtain ⟨ι⟩ := hembed
  let _ : NeZero M := ⟨by omega⟩
  let _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have hdeg_cyc : Module.finrank ℚ (CyclotomicField M ℚ) = M.totient :=
    IsCyclotomicExtension.finrank (CyclotomicField M ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega))
  have hdeg_E_le : Module.finrank ℚ E ≤ Module.finrank ℚ (CyclotomicField M ℚ) :=
    LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
  have hdeg_E_ge2 : 2 ≤ Module.finrank ℚ E := by
    have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
    have hq : Module.finrank (maximalRealSubfield E) E = 2 :=
      Algebra.IsQuadraticExtension.finrank_eq_two _ E
    have hpos : 1 ≤ Module.finrank ℚ (maximalRealSubfield E) := Module.finrank_pos
    nlinarith
  rw [hdeg_cyc] at hdeg_E_le
  by_contra hlt
  have hM12 : M = 1 ∨ M = 2 := by omega
  rcases hM12 with rfl | rfl <;> norm_num at hdeg_E_le <;> omega

private theorem cmGalRestrict_exists (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {M : ℕ} (ι : E →ₐ[ℚ] CyclotomicField M ℚ)
    (σ : CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ) (a : E) :
    ∃ b : E, ι b = σ (ι a) := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hroot : aeval (σ (ι a)) (minpoly ℚ a) = 0 := by
    have h0 : aeval (ι a) (minpoly ℚ a) = 0 := by
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    have h1 := congrArg σ.toAlgHom h0
    rw [← aeval_algHom_apply, map_zero] at h1
    exact h1
  have hsplits : ((minpoly ℚ a).map (algebraMap ℚ E)).Splits :=
    (inferInstance : Normal ℚ E).splits a
  have hmap : ((minpoly ℚ a).map (algebraMap ℚ E)).map ι.toRingHom =
      (minpoly ℚ a).map (algebraMap ℚ (CyclotomicField M ℚ)) := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    simp
  have hmem : σ (ι a) ∈ ((minpoly ℚ a).map (algebraMap ℚ (CyclotomicField M ℚ))).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)), IsRoot.def,
      eval_map, ← aeval_def]
    exact hroot
  rw [← hmap] at hmem
  have hroots_eq : (((minpoly ℚ a).map (algebraMap ℚ E)).map ι.toRingHom).roots =
      ((minpoly ℚ a).map (algebraMap ℚ E)).roots.map ι.toRingHom :=
    hsplits.roots_map ι.toRingHom
  rw [hroots_eq, Multiset.mem_map] at hmem
  obtain ⟨b, _, hb⟩ := hmem
  exact ⟨b, hb⟩

/-- Galois restriction homomorphism `Gal(ℚ(ζ_M) / ℚ) →* Gal(E / ℚ)` induced by an embedding
`ι : E →ₐ[ℚ] CyclotomicField M ℚ` of a Galois number field `E / ℚ`. -/
def cmGalRestrict (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ}
    (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    (CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ) →* (E ≃ₐ[ℚ] E) where
  toFun σ :=
    let f : E →ₐ[ℚ] E :=
      { toFun := fun a ↦ (cmGalRestrict_exists E ι σ a).choose
        map_one' := ι.injective <| by
          change ι _ = ι 1
          rw [(cmGalRestrict_exists E ι σ 1).choose_spec, map_one, map_one]
        map_mul' := fun a b ↦ ι.injective <| by
          change ι _ = ι (_ * _)
          rw [(cmGalRestrict_exists E ι σ (a * b)).choose_spec, map_mul, map_mul, map_mul,
            (cmGalRestrict_exists E ι σ a).choose_spec,
            (cmGalRestrict_exists E ι σ b).choose_spec]
        map_zero' := ι.injective <| by
          change ι _ = ι 0
          rw [(cmGalRestrict_exists E ι σ 0).choose_spec, map_zero, map_zero]
        map_add' := fun a b ↦ ι.injective <| by
          change ι _ = ι (_ + _)
          rw [(cmGalRestrict_exists E ι σ (a + b)).choose_spec, map_add, map_add, map_add,
            (cmGalRestrict_exists E ι σ a).choose_spec,
            (cmGalRestrict_exists E ι σ b).choose_spec]
        commutes' := fun q ↦ ι.injective <| by
          change ι _ = ι (algebraMap ℚ E q)
          rw [(cmGalRestrict_exists E ι σ (algebraMap ℚ E q)).choose_spec,
            ι.commutes, σ.commutes] }
    AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  map_one' := AlgEquiv.ext fun a ↦ ι.injective <| by
    change ι ((cmGalRestrict_exists E ι 1 a).choose) = ι a
    exact (cmGalRestrict_exists E ι 1 a).choose_spec
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun a ↦ ι.injective <| by
    change ι ((cmGalRestrict_exists E ι (σ₁ * σ₂) a).choose) =
      ι ((cmGalRestrict_exists E ι σ₁ ((cmGalRestrict_exists E ι σ₂ a).choose)).choose)
    rw [(cmGalRestrict_exists E ι (σ₁ * σ₂) a).choose_spec,
      (cmGalRestrict_exists E ι σ₁ _).choose_spec,
      (cmGalRestrict_exists E ι σ₂ a).choose_spec]
    rfl

/-- Characteristic intertwining property `ι (cmGalRestrict E ι σ a) = σ (ι a)`. -/
@[simp]
theorem cmGalRestrict_spec (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ}
    (ι : E →ₐ[ℚ] CyclotomicField M ℚ) (σ : CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ)
    (a : E) :
    ι (cmGalRestrict E ι σ a) = σ (ι a) :=
  (cmGalRestrict_exists E ι σ a).choose_spec

/-- Canonical cyclotomic-to-`E` Galois homomorphism `(ZMod M)ˣ →* Gal(E / ℚ)` sending a unit `t`
to the restriction of `ζ_M ↦ ζ_M ^ t`. -/
def cmCyclotomicUnitHom (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ}
    (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    (ZMod M)ˣ →* (E ≃ₐ[ℚ] E) :=
  let _ : NeZero M := ⟨by omega⟩
  let _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  (cmGalRestrict E ι).comp
    (IsCyclotomicExtension.autEquivPow (CyclotomicField M ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega))).symm.toMonoidHom

/-- Concrete Artin Frobenius automorphism `Frob_q ∈ Gal(E / ℚ)` attached to `q : ℕ` via the
cyclotomic embedding `ι : E →ₐ[ℚ] CyclotomicField M ℚ` (equal to `1` when `¬ Coprime q M`). -/
def cmArtinFrob (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ}
    (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ) (q : ℕ) : E ≃ₐ[ℚ] E :=
  if hcop : Nat.Coprime q M then
    cmCyclotomicUnitHom E hM ι (ZMod.unitOfCoprime q hcop)
  else 1

/-- Explicit Dirichlet character `χ_ψ : DirichletCharacter R M` pulled back from a Galois character
`ψ : Gal(E / ℚ) →* Rˣ` along `ι : E →ₐ[ℚ] CyclotomicField M ℚ`. -/
def cmDirichletChar (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ}
    (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ) {R : Type*} [CommRing R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) : DirichletCharacter R M :=
  MulChar.ofUnitHom (ψ.comp (cmCyclotomicUnitHom E hM ι))

/-- At every integer `q` coprime to `M`, `cmDirichletChar E hM ι ψ q = ψ (cmArtinFrob E hM ι q)`. -/
theorem cmDirichletChar_apply_of_coprime (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {M : ℕ} (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ) {R : Type*} [CommRing R]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) {q : ℕ} (hcop : Nat.Coprime q M) :
    cmDirichletChar E hM ι ψ (q : ZMod M) = (ψ (cmArtinFrob E hM ι q) : R) := by
  have hunit : (q : ZMod M) = (ZMod.unitOfCoprime q hcop : ZMod M) :=
    (ZMod.coe_unitOfCoprime q hcop).symm
  rw [hunit, cmDirichletChar, MulChar.ofUnitHom_coe, cmArtinFrob, dite_eq_left hcop]
  rfl

/-- On any CM field `E ↪ CyclotomicField M ℚ`, the unit `-1 ∈ (ZMod M)ˣ` acts on `E` by
`IsCMField.complexConj E`. -/
theorem cmCyclotomicUnitHom_neg_one (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsGalois ℚ E] {M : ℕ} (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    cmCyclotomicUnitHom E hM ι (-1) = (IsCMField.complexConj E).restrictScalars ℚ := by
  have hM3 : 3 ≤ M := three_le_of_cmField_embed_cyclotomic E hM ⟨ι⟩
  let _ : NeZero M := ⟨by omega⟩
  let _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let _ : NumberField (CyclotomicField M ℚ) :=
    IsCyclotomicExtension.numberField {M} ℚ (CyclotomicField M ℚ)
  let hirr := Polynomial.cyclotomic.irreducible_rat (n := M) (by omega)
  let σ : CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ :=
    (IsCyclotomicExtension.autEquivPow (CyclotomicField M ℚ) hirr).symm (-1)
  let ζ : CyclotomicField M ℚ := IsCyclotomicExtension.zeta M ℚ (CyclotomicField M ℚ)
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)
  have hσ_ζ : σ ζ = ζ⁻¹ := by
    have h1 := IsCyclotomicExtension.autEquivPow_symm_apply_zeta
      (L := CyclotomicField M ℚ) hirr (-1)
    change σ ζ = ζ ^ ((-1 : (ZMod M)ˣ) : ZMod M).val at h1
    have hval : ((-1 : (ZMod M)ˣ) : ZMod M).val = M - 1 := by
      rw [Units.val_neg, Units.val_one]
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      simp [ZMod.val_neg_one k]
    rw [h1, hval]
    have hmul : ζ ^ (M - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
      exact hζ.pow_eq_one
    exact eq_inv_of_mul_eq_one_left hmul
  let φ : CyclotomicField M ℚ →+* ℂ := Classical.choice inferInstance
  have hφ_conj : ∀ x : CyclotomicField M ℚ, φ (σ x) = conj (φ x) := by
    have hnorm : ‖φ ζ‖ = 1 := by
      have hpow : (φ ζ) ^ M = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      have hnp : ‖φ ζ‖ ^ M = 1 := by rw [← norm_pow, hpow, norm_one]
      have h0 : 0 ≤ ‖φ ζ‖ := norm_nonneg _
      rcases lt_trichotomy ‖φ ζ‖ 1 with hlt | heq | hgt
      · exfalso; linarith [pow_lt_one₀ h0 hlt (by omega : M ≠ 0)]
      · exact heq
      · exfalso; linarith [one_lt_pow₀ hgt (by omega : M ≠ 0)]
    have hφζ_conj : φ (σ ζ) = conj (φ ζ) := by
      rw [hσ_ζ, map_inv₀]
      have hnsq : Complex.normSq (φ ζ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have hmul : φ ζ * conj (φ ζ) = 1 := by
        rw [Complex.mul_conj, hnsq, Complex.ofReal_one]
      exact eq_comm.mp (eq_inv_of_mul_eq_one_right hmul)
    let f₁ : CyclotomicField M ℚ →+* ℂ := φ.comp σ.toRingHom
    let f₂ : CyclotomicField M ℚ →+* ℂ := (starRingEnd ℂ).comp φ
    have hsub : Algebra.adjoin ℚ ({ζ} : Set (CyclotomicField M ℚ)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have heq_ring : f₁ = f₂ := by
      have hf₁ : f₁.comp (algebraMap ℚ (CyclotomicField M ℚ)) = algebraMap ℚ ℂ :=
        RingHom.ext fun q ↦ by simp [f₁]
      have hf₂ : f₂.comp (algebraMap ℚ (CyclotomicField M ℚ)) = algebraMap ℚ ℂ :=
        RingHom.ext fun q ↦ by simp [f₂]
      let A₁ : CyclotomicField M ℚ →ₐ[ℚ] ℂ :=
        { f₁ with commutes' := fun q ↦ RingHom.congr_fun hf₁ q }
      let A₂ : CyclotomicField M ℚ →ₐ[ℚ] ℂ :=
        { f₂ with commutes' := fun q ↦ RingHom.congr_fun hf₂ q }
      have hA : A₁ = A₂ := AlgHom.ext_of_adjoin_eq_top hsub fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hφζ_conj
      exact congrArg AlgHom.toRingHom hA
    intro x
    exact RingHom.congr_fun heq_ring x
  ext a
  apply (φ.comp ι.toRingHom).injective
  change φ (ι (cmGalRestrict E ι σ a)) = (φ.comp ι.toRingHom) (IsCMField.complexConj E a)
  rw [cmGalRestrict_spec, hφ_conj, IsCMField.complexEmbedding_complexConj]
  rfl

/-- An odd Galois character `ψ : Gal(E / ℚ) →* Rˣ` (`ψ c_E = -1`) pulls back to an odd Dirichlet
character `cmDirichletChar E hM ι ψ (-1) = -1`. -/
theorem cmDirichletChar_neg_one (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [IsGalois ℚ E] {M : ℕ} (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ)
    {R : Type*} [CommRing R] {ψ : (E ≃ₐ[ℚ] E) →* Rˣ}
    (hodd : ψ ((IsCMField.complexConj E).restrictScalars ℚ) = -1) :
    cmDirichletChar E hM ι ψ (-1 : ZMod M) = -1 := by
  have hunit : (-1 : ZMod M) = ((-1 : (ZMod M)ˣ) : ZMod M) := by simp
  rw [hunit, cmDirichletChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    cmCyclotomicUnitHom_neg_one, hodd, Units.val_neg, Units.val_one]

/-- Universal positive natural denominator `∏_{j=0}^k (bernoulli j).den` clearing all rational
coefficients of the `k`-th Bernoulli polynomial `Polynomial.bernoulli k`. -/
@[expose]
def bernoulliPolyDenom (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k + 1), (_root_.bernoulli j).den

/-- Positivity `1 ≤ bernoulliPolyDenom k` for all `k : ℕ`. -/
theorem one_le_bernoulliPolyDenom (k : ℕ) : 1 ≤ bernoulliPolyDenom k := by
  dsimp only [bernoulliPolyDenom]
  exact Finset.one_le_prod fun j _ ↦ Nat.pos_of_ne_zero (_root_.bernoulli j).den_nz

/-- Every Bernoulli number `bernoulli j` (`j ≤ k`) becomes an integer after multiplying by
`bernoulliPolyDenom k`. -/
theorem bernoulliPolyDenom_mul_bernoulli_int {j k : ℕ} (hjk : j ≤ k) :
    ∃ z : ℤ, (z : ℚ) = (bernoulliPolyDenom k : ℚ) * _root_.bernoulli j := by
  have hdvd : (_root_.bernoulli j).den ∣ bernoulliPolyDenom k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨(c : ℤ) * (_root_.bernoulli j).num, ?_⟩
  conv_rhs => rw [← Rat.num_div_den (_root_.bernoulli j), hc]
  have hden0 : ((_root_.bernoulli j).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (_root_.bernoulli j).den_nz
  push_cast
  field_simp

/-- Explicit integer numerator of `(bernoulliPolyDenom k) * bernoulli j` for `j ≤ k`. -/
@[expose]
def clearedBernoulliInt (k j : ℕ) : ℤ :=
  if _ : j ≤ k then
    ((bernoulliPolyDenom k / (_root_.bernoulli j).den : ℕ) : ℤ) * (_root_.bernoulli j).num
  else 0

/-- Specification `(clearedBernoulliInt k j : ℚ) = bernoulliPolyDenom k * bernoulli j`
for `j ≤ k`. -/
theorem clearedBernoulliInt_cast {k j : ℕ} (hjk : j ≤ k) :
    (clearedBernoulliInt k j : ℚ) = (bernoulliPolyDenom k : ℚ) * _root_.bernoulli j := by
  rw [clearedBernoulliInt, dite_eq_left hjk]
  have hdvd : (_root_.bernoulli j).den ∣ bernoulliPolyDenom k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  have hmul : (bernoulliPolyDenom k / (_root_.bernoulli j).den) * (_root_.bernoulli j).den =
      bernoulliPolyDenom k := Nat.div_mul_cancel hdvd
  have hden0 : ((_root_.bernoulli j).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (_root_.bernoulli j).den_nz
  conv_rhs => rw [← Rat.num_div_den (_root_.bernoulli j)]
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', eq_div_iff hden0]
  have hcast : ((bernoulliPolyDenom k / (_root_.bernoulli j).den : ℕ) : ℚ) *
      ((_root_.bernoulli j).den : ℚ) = (bernoulliPolyDenom k : ℚ) := by
    exact_mod_cast hmul
  linear_combination ((_root_.bernoulli j).num : ℚ) * hcast

/-- Explicit denominator-cleared generalized Bernoulli element in `R`, realizing
`M * bernoulliPolyDenom k * B_{k, χ}` integrally inside `R` for any `k ≥ 2` and any Dirichlet
character `χ : DirichletCharacter R M`. -/
@[expose]
def clearedGenBernoulli {R : Type*} [CommRing R] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter R M) (k : ℕ) : R :=
  ∑ a : ZMod M, χ a *
    ∑ i ∈ Finset.range (k + 1),
      (clearedBernoulliInt k i : R) * (k.choose i : R) *
        ((a.val : R) ^ (k - i) * (M : R) ^ i)

/-- **Explicit `R`-Integrality of Cleared Generalized Bernoulli Numbers**: for every `k ≥ 2`,
`[NeZero M]`, `χ : DirichletCharacter R M`, and `ℚ`-algebra `K` over `R`,
`algebraMap R K (clearedGenBernoulli χ k)` equals
`(M * bernoulliPolyDenom k : K) * (χ.ringHomComp (algebraMap R K)).generalizedBernoulli k`. -/
theorem clearedGenBernoulli_spec {R K : Type*} [CommRing R] [CommRing K] [Algebra ℚ K]
    [Algebra R K] {M : ℕ} [NeZero M] (χ : DirichletCharacter R M) {k : ℕ} (hk : 2 ≤ k) :
    algebraMap R K (clearedGenBernoulli χ k) =
      ((M : K) * (bernoulliPolyDenom k : K)) *
        DirichletCharacter.generalizedBernoulli
          (χ.ringHomComp (algebraMap R K) : DirichletCharacter K M) k := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk]
  dsimp only [clearedGenBernoulli]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, MulChar.ringHomComp_apply]
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have heval : (bernoulliPolyDenom k : ℚ) * (M : ℚ) ^ k *
      (Polynomial.bernoulli k).eval ((a.val : ℚ) / M) =
      ∑ i ∈ Finset.range (k + 1),
        (clearedBernoulliInt k i : ℚ) * (k.choose i : ℚ) *
          ((a.val : ℚ) ^ (k - i) * (M : ℚ) ^ i) := by
    rw [Polynomial.bernoulli, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coe_evalRingHom, eval_monomial, div_pow, clearedBernoulliInt_cast hik]
    have hpow : (M : ℚ) ^ k = (M : ℚ) ^ (k - i) * (M : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik]
    rw [hpow]
    have hMpow0 : (M : ℚ) ^ (k - i) ≠ 0 := pow_ne_zero _ hM0
    field_simp
  have hmap := congrArg (algebraMap ℚ K) heval
  simp only [map_sum, map_mul, map_pow, map_natCast, map_intCast] at hmap
  have hMpowK : (M : K) * (M : K) ^ (k - 1) = (M : K) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hrhs : ((M : K) * (bernoulliPolyDenom k : K)) * ((M : K) ^ (k - 1) *
      (algebraMap R K (χ a) * algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M)))) =
      algebraMap R K (χ a) * ((bernoulliPolyDenom k : K) * (M : K) ^ k *
        algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M))) := by
    linear_combination algebraMap R K (χ a) * (bernoulliPolyDenom k : K) *
      algebraMap ℚ K ((Polynomial.bernoulli k).eval ((a.val : ℚ) / M)) * hMpowK
  rw [hrhs, hmap, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_pow, map_natCast, map_intCast]

/-- Algebraic critical Dirichlet `L`-value `L_alg(1 - (2 * m + 1), ψ) = -B_{2m+1, χ_ψ} / (2m+1)`
in a `ℚ`-algebra `K` extending `R`. -/
@[expose]
def cmCriticalLValue (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {M : ℕ} [NeZero M] (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ)
    {R K : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) (m : ℕ) : K :=
  -DirichletCharacter.generalizedBernoulli
      ((cmDirichletChar E hM ι ψ).ringHomComp (algebraMap R K) : DirichletCharacter K M)
      (2 * m + 1) /
    ((2 * m + 1 : ℕ) : K)

/-- Explicit denominator-cleared integral critical `L`-value in `R`:
`algebraMap R K (-clearedGenBernoulli (cmDirichletChar E hM ι ψ) (2 * m + 1))` equals
`M * (2 * m + 1) * bernoulliPolyDenom (2 * m + 1) * cmCriticalLValue E hM ι ψ m`. -/
theorem cmCriticalLValue_integrality (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {M : ℕ} [NeZero M] (hM : 1 ≤ M) (ι : E →ₐ[ℚ] CyclotomicField M ℚ)
    {R K : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (ψ : (E ≃ₐ[ℚ] E) →* Rˣ) {m : ℕ} (hm : 1 ≤ m) :
    algebraMap R K (-clearedGenBernoulli (cmDirichletChar E hM ι ψ) (2 * m + 1)) =
      ((M * (2 * m + 1) * bernoulliPolyDenom (2 * m + 1) : ℕ) : K) *
        cmCriticalLValue E hM ι ψ m := by
  have hspec := clearedGenBernoulli_spec (K := K) (cmDirichletChar E hM ι ψ) (k := 2 * m + 1)
    (by omega)
  have h2m1 : ((2 * m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [cmCriticalLValue]
  rw [map_neg, hspec]
  push_cast at h2m1 ⊢
  field_simp

end AbelianCmDirichletChar

/-! ### 3. Normalized Genus-`1` Eisenstein Series and Carlitz--Cohen Discriminant Integrality -/

section GenusOneAndCohenH

/-- Normalized formal weight-`k` genus-`1` Eisenstein `q`-expansion
`-B_k / (2k) + ∑_{n ≥ 1} σ_{k-1}(n) q^n ∈ PowerSeries ℚ`. -/
@[expose]
def gl2EisensteinQExp (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then -_root_.bernoulli k / (2 * (k : ℚ))
    else ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℚ)

@[simp]
theorem coeff_gl2EisensteinQExp_zero (k : ℕ) :
    PowerSeries.coeff 0 (gl2EisensteinQExp k) = -_root_.bernoulli k / (2 * (k : ℚ)) := by
  change PowerSeries.coeff 0 (PowerSeries.mk _) = _
  rw [PowerSeries.coeff_mk]
  simp

@[simp]
theorem coeff_gl2EisensteinQExp_of_ne_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (gl2EisensteinQExp k) = ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℚ) := by
  change PowerSeries.coeff n (PowerSeries.mk _) = _
  rw [PowerSeries.coeff_mk]
  simp [hn]

private theorem sigma_prime_pow_hecke_rel {q : ℕ} (hq : q.Prime) (e a : ℕ) :
    ArithmeticFunction.sigma e (q ^ (a + 1)) +
      (if a = 0 then 0 else q ^ e * ArithmeticFunction.sigma e (q ^ (a - 1))) =
      (1 + q ^ e) * ArithmeticFunction.sigma e (q ^ a) := by
  have hpow_rw : ∀ i : ℕ, q ^ (i * e) = (q ^ e) ^ i := fun i ↦ by rw [mul_comm, pow_mul]
  cases a with
  | zero =>
    simp only [↓reduceIte, add_zero, pow_zero, ArithmeticFunction.sigma_one, mul_one,
      ArithmeticFunction.sigma_apply_prime_pow hq, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, zero_mul, one_mul]
  | succ b =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ArithmeticFunction.sigma_apply_prime_pow hq,
      ArithmeticFunction.sigma_apply_prime_pow hq,
      ArithmeticFunction.sigma_apply_prime_pow hq]
    simp_rw [hpow_rw]
    rw [Finset.sum_range_succ _ (b + 2), Finset.sum_range_succ _ (b + 1)]
    have hmul_b : (q ^ e) * (q ^ e) ^ (b + 1) = (q ^ e) ^ (b + 2) := (pow_succ' _ _).symm
    set S₀ := ∑ i ∈ Finset.range (b + 1), (q ^ e) ^ i
    calc
      S₀ + (q ^ e) ^ (b + 1) + (q ^ e) ^ (b + 2) + q ^ e * S₀
        = S₀ + (q ^ e) ^ (b + 1) + q ^ e * S₀ + q ^ e * (q ^ e) ^ (b + 1) := by rw [hmul_b]; ring
      _ = (1 + q ^ e) * (S₀ + (q ^ e) ^ (b + 1)) := by ring

private theorem sigma_hecke_rel {q : ℕ} (hq : q.Prime) (e : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.sigma e (q * n) +
      (if q ∣ n then q ^ e * ArithmeticFunction.sigma e (n / q) else 0) =
      (1 + q ^ e) * ArithmeticFunction.sigma e n := by
  set a := n.factorization q
  set m := ordCompl[q] n
  have hfact : n = q ^ a * m := (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hnd_m : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  have hcop_m : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hnd_m
  have hcop_pow : ∀ k : ℕ, Nat.Coprime (q ^ k) m := fun k ↦ hcop_m.pow_left k
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := e)
  have hqn : q * n = q ^ (a + 1) * m := by rw [hfact, pow_succ', mul_assoc]
  rw [hqn, hmult.map_mul_of_coprime (hcop_pow (a + 1))]
  conv_rhs => rw [hfact, hmult.map_mul_of_coprime (hcop_pow a)]
  by_cases hqn_dvd : q ∣ n
  · have ha_pos : 1 ≤ a := by
      have hne : a ≠ 0 := fun h0 ↦ hnd_m (by
        have : n = m := by rw [hfact, h0, pow_zero, one_mul]
        exact this ▸ hqn_dvd)
      omega
    have hdiv : n / q = q ^ (a - 1) * m := by
      rw [hfact, show q ^ a = q * q ^ (a - 1) by
        rw [← pow_succ', Nat.sub_add_cancel ha_pos], mul_assoc, Nat.mul_div_right _ hq.pos]
    rw [ite_eq_left hqn_dvd, hdiv, hmult.map_mul_of_coprime (hcop_pow (a - 1))]
    have hrel := sigma_prime_pow_hecke_rel hq e a
    rw [ite_eq_right (by omega : a ≠ 0)] at hrel
    linear_combination ArithmeticFunction.sigma e m * hrel
  · have ha0 : a = 0 := Nat.factorization_eq_zero_of_not_dvd hqn_dvd
    rw [ite_eq_right hqn_dvd, add_zero]
    have hrel := sigma_prime_pow_hecke_rel hq e a
    rw [ite_eq_left ha0, add_zero] at hrel
    linear_combination ArithmeticFunction.sigma e m * hrel

/-- **Exact `GL₂` Hecke Eigenform Theorem for `gl2EisensteinQExp`**: for every weight `k ≥ 1` and
every prime `q`, `gl2EisensteinQExp k` is an exact `gl2HeckeOp k 1 q`-eigenform with eigenvalue
`1 + q ^ (k - 1)`. -/
theorem gl2HeckeOp_gl2EisensteinQExp (k : ℕ) {q : ℕ} (hq : q.Prime) :
    gl2HeckeOp k (1 : ℚ) q (gl2EisensteinQExp k) =
      (1 + (q : ℚ) ^ (k - 1)) • gl2EisensteinQExp k := by
  ext n
  rw [coeff_gl2HeckeOp, map_smul, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div, coeff_gl2EisensteinQExp_zero]
    ring
  · have hqn : q * n ≠ 0 := mul_ne_zero hq.ne_zero hn
    rw [coeff_gl2EisensteinQExp_of_ne_zero k hqn, coeff_gl2EisensteinQExp_of_ne_zero k hn]
    have hrel := congrArg (Nat.cast (R := ℚ)) (sigma_hecke_rel hq (k - 1) hn)
    by_cases hdvd : q ∣ n
    · have hdiv0 : n / q ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
      rw [ite_eq_left hdvd, coeff_gl2EisensteinQExp_of_ne_zero k hdiv0]
      rw [ite_eq_left hdvd] at hrel
      push_cast at hrel
      linear_combination hrel
    · rw [ite_eq_right hdvd]
      rw [ite_eq_right hdvd] at hrel
      push_cast at hrel
      linear_combination hrel

/-- **Exact Correspondence with Analytic Eisenstein Series in TauCeti**: for every even `k ≥ 4`,
the base change of `gl2EisensteinQExp k` to `ℂ` agrees coefficient-by-coefficient with the
analytic `q`-expansion of `TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF`. -/
theorem map_gl2EisensteinQExp_eq_normalizedCharEisensteinSeriesMF
    {k : ℕ} (hk4 : 4 ≤ k) (heven : Even k) :
    PowerSeries.map (algebraMap ℚ ℂ) (gl2EisensteinQExp k) =
      UpperHalfPlane.qExpansion 1
        (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
          (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
          (N := 1) (k := k) (by omega) (by norm_num)) := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * (1 : DirichletCharacter ℂ 1) (-1) =
      (-1 : ℂ) ^ (k : ℤ) := by
    rw [MulChar.one_apply isUnit_one.neg, one_mul, zpow_natCast, heven.neg_one_pow]
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n = 0
  · subst hn
    rw [coeff_gl2EisensteinQExp_zero,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (by omega) (by norm_num)
        hpar hprim]
    simp only [↓reduceIte, DirichletCharacter.generalizedBernoulli_modOne,
      _root_.bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1), map_div₀, map_neg,
      map_mul, map_ofNat, map_natCast]
  · rw [coeff_gl2EisensteinQExp_of_ne_zero k hn,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff
        (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (by omega) (by norm_num)
        hpar hprim hn,
      DirichletCharacter.twistedDivisorSum_modOne_eq_sigma]
    simp

/-- **Cohen's Discriminant Function `H(r, D) ∈ ℚ`**: for odd `r ≥ 1` and positive `D` with
`D % 4 = 0 ∨ D % 4 = 3`, evaluates
`(-B_{r, χ_0} / r) * ∑_{d ∣ f} μ(d) χ_0(d) d^{r-1} σ_{2r-1}(f / d)`
where `χ_0` is the primitive Kronecker character of `-D` of conductor `d_0` and
`f = Nat.sqrt (D / d_0)`. Returns `0` outside `{D > 0 | D % 4 = 0 ∨ D % 4 = 3}`. -/
@[expose]
def cohenH (r D : ℕ) : ℚ :=
  if h : 0 < D ∧ (D % 4 = 0 ∨ D % 4 = 3) then
    let hne : -(D : ℤ) ≠ 0 := by omega
    let hmod4 : -(D : ℤ) ≡ 0 [ZMOD 4] ∨ -(D : ℤ) ≡ 1 [ZMOD 4] := by
      rcases h.2 with h0 | h3
      · left; change (-(D : ℤ)) % 4 = 0 % 4; omega
      · right; change (-(D : ℤ)) % 4 = 1 % 4; omega
    let χ : DirichletCharacter ℚ (-(D : ℤ)).natAbs :=
      TauCeti.kroneckerChar ℚ (-(D : ℤ)) hmod4 hne
    let d₀ : ℕ := χ.conductor
    let _ : NeZero d₀ := ⟨fun h0 ↦ by
      have hdvd := DirichletCharacter.conductor_dvd_level χ
      rw [show χ.conductor = 0 from h0, zero_dvd_iff] at hdvd; omega⟩
    let χ₀ : DirichletCharacter ℚ d₀ := χ.primitiveCharacter
    let f : ℕ := Nat.sqrt (D / d₀)
    (-χ₀.generalizedBernoulli r / (r : ℚ)) *
      ∑ d ∈ f.divisors,
        (ArithmeticFunction.moebius d : ℚ) * χ₀ (d : ZMod d₀) *
          (d : ℚ) ^ (r - 1) * ((ArithmeticFunction.sigma (2 * r - 1) (f / d) : ℕ) : ℚ)
  else 0

private theorem sum_zmod_pow_eq_zero_of_not_dvd {p k : ℕ} [hp : Fact p.Prime]
    (hnd : ¬ (p - 1 ∣ k)) :
    (∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k)) = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h1
    have hu : g ^ k = 1 := Units.ext (by simpa using h1)
    exact hnd (hord ▸ orderOf_dvd_of_pow_eq_one hu)
  have hshift : (g : ZMod p) ^ k * ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u ↦ ?_
    simp [mul_pow]
  have hmul : ((g : ZMod p) ^ k - 1) * ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hgk_ne)

private theorem sum_legendre_pow_eq_zero_mod_prime {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hnd : ¬ (p - 1 ∣ 2 * r)) :
    (∑ a : ZMod p, (legendreSym p a.val : ZMod p) * a ^ r) = 0 := by
  have hnd_half : ¬ (p - 1 ∣ (p - 1) / 2 + r) := fun hd ↦ by
    have h2 : p - 1 ∣ 2 * ((p - 1) / 2 + r) := dvd_mul_of_dvd_right hd 2
    have hev : 2 * ((p - 1) / 2) = p - 1 := by
      have hodd := hp.out.eq_two_or_odd.resolve_left hp2
      omega
    have hsplit : 2 * ((p - 1) / 2 + r) = (p - 1) + 2 * r := by omega
    rw [hsplit] at h2
    exact hnd ((Nat.dvd_add_right (dvd_refl (p - 1))).mp h2)
  have h0_eq : (legendreSym p (0 : ZMod p).val : ZMod p) * (0 : ZMod p) ^ r = 0 := by
    simp
  have hunits :
      (∑ a : ZMod p, (legendreSym p a.val : ZMod p) * a ^ r) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ ((p - 1) / 2 + r)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0_eq, zero_add]
    refine Finset.sum_nbij'
      (fun a ↦ if ha : a = 0 then 1 else Units.mk0 a ha)
      (fun u ↦ (u : ZMod p))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun a ha ↦ by
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        simp [ha0])
      (fun u _ ↦ by
        have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
        ext; simp [hu0])
      (fun a ha ↦ ?_)
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    simp only [ha0, ↓reduceDIte, Units.val_mk0]
    have hleg : (legendreSym p (a.val : ℤ) : ZMod p) = ((a.val : ℤ) : ZMod p) ^ (p / 2) :=
      legendreSym.eq_pow p (a.val : ℤ)
    have hcast : ((a.val : ℤ) : ZMod p) = a := by simp
    have hdiv : p / 2 = (p - 1) / 2 := by
      have hodd := hp.out.eq_two_or_odd.resolve_left hp2
      omega
    rw [hleg, hcast, hdiv, pow_add]
  rw [hunits]
  exact sum_zmod_pow_eq_zero_of_not_dvd hnd_half

/-- **Carlitz--von Staudt--Clausen Denominator Theorem for Primitive Odd Quadratic Characters**:
for every odd `r = 2 * m + 1 ≥ 3` and every primitive odd quadratic character
`χ : DirichletCharacter ℚ d₀` (`[NeZero d₀]`), the generalized Bernoulli number `B_{r, χ}`
becomes an exact integer after multiplying by the universal discriminant-independent denominator
`8 * (bernoulli (2 * r)).den * bernoulliPolyDenom r`. -/
theorem carlitz_primitiveQuad_generalizedBernoulli_denom {d₀ m : ℕ} [NeZero d₀] (hm : 1 ≤ m)
    {χ : DirichletCharacter ℚ d₀} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ (-1) = -1) :
    ∃ z : ℤ,
      (z : ℚ) =
        ((8 * (_root_.bernoulli (4 * m + 2)).den * bernoulliPolyDenom (2 * m + 1) : ℕ) : ℚ) *
          χ.generalizedBernoulli (2 * m + 1) := by
  classical
  set r : ℕ := 2 * m + 1
  have hr2 : 2 ≤ r := by omega
  have hr2eq : 2 * r = 4 * m + 2 := by dsimp only [r]; ring
  have hfd_ite : Int.IsFundamentalDiscr (if χ (-1) = 1 then (d₀ : ℤ) else -(d₀ : ℤ)) :=
    hprim.isFundamentalDiscr_ite hquad
  have hχneg_ne1 : χ (-1) ≠ 1 := by rw [hodd]; norm_num
  rw [ite_eq_right hχneg_ne1] at hfd_ite
  have hval_int : ∀ a : ZMod d₀, ∃ c : ℤ, χ a = (c : ℚ) := fun a ↦ by
    rcases hquad a with h0 | h1 | hm1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [hm1]⟩
  choose χZ hχZ using hval_int
  have hB := DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ hr2
  have hsplit : χ.generalizedBernoulli r =
      (∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ r) / (d₀ : ℚ) +
      ∑ i ∈ Finset.Ico 1 (r + 1),
        _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
          ∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ (r - i) := by
    rw [hB]
    have hsum_eval : ∀ a : ZMod d₀,
        (d₀ : ℚ) ^ (r - 1) * (χ a * (Polynomial.bernoulli r).eval ((a.val : ℚ) / d₀)) =
        (χZ a : ℚ) * (a.val : ℚ) ^ r / (d₀ : ℚ) +
          ∑ i ∈ Finset.Ico 1 (r + 1),
            _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
              ((χZ a : ℚ) * (a.val : ℚ) ^ (r - i)) := by
      intro a
      rw [hχZ a, Polynomial.bernoulli, ← Polynomial.coe_evalRingHom, map_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < r + 1))]
      simp only [Polynomial.coe_evalRingHom]
      have hsdiff : (Finset.range (r + 1)).erase 0 = Finset.Ico 1 (r + 1) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsdiff, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hd₀0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
      congr 1
      · simp only [Nat.sub_zero, _root_.bernoulli_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, eval_monomial, one_mul, div_pow]
        have hpow : (d₀ : ℚ) ^ r = (d₀ : ℚ) ^ (r - 1) * (d₀ : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
        rw [hpow]
        have hpow0 : (d₀ : ℚ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hd₀0
        field_simp
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
        rw [eval_monomial, div_pow]
        have hpow : (d₀ : ℚ) ^ (r - 1) = (d₀ : ℚ) ^ (r - i) * (d₀ : ℚ) ^ (i - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        have hpow0 : (d₀ : ℚ) ^ (r - i) ≠ 0 := pow_ne_zero _ hd₀0
        field_simp
    rw [Finset.mul_sum]
    calc
      ∑ a : ZMod d₀, (d₀ : ℚ) ^ (r - 1) * (χ a * (Polynomial.bernoulli r).eval ((a.val : ℚ) / d₀))
        = ∑ a : ZMod d₀, ((χZ a : ℚ) * (a.val : ℚ) ^ r / (d₀ : ℚ) +
            ∑ i ∈ Finset.Ico 1 (r + 1),
              _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
                ((χZ a : ℚ) * (a.val : ℚ) ^ (r - i))) := Finset.sum_congr rfl fun a _ ↦ hsum_eval a
      _ = (∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ r) / (d₀ : ℚ) +
            ∑ i ∈ Finset.Ico 1 (r + 1),
              _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
                ∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ (r - i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
  -- Part A: the i ≥ 1 sum is integral after multiplying by bernoulliPolyDenom r.
  have hpartA : ∃ zA : ℤ, (zA : ℚ) = (bernoulliPolyDenom r : ℚ) *
      ∑ i ∈ Finset.Ico 1 (r + 1),
        _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
          ∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ (r - i) := by
    refine ⟨∑ i ∈ Finset.Ico 1 (r + 1),
      clearedBernoulliInt r i * (r.choose i : ℤ) * (d₀ : ℤ) ^ (i - 1) *
        ∑ a : ZMod d₀, χZ a * (a.val : ℤ) ^ (r - i), ?_⟩
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    rw [clearedBernoulliInt_cast hir]
    ring
  -- Part B: S / d₀ has denominator dividing 8 * (bernoulli (2 * r)).den.
  set S : ℤ := ∑ a : ZMod d₀, χZ a * (a.val : ℤ) ^ r
  have hS_cast : (S : ℚ) = ∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ r := by
    dsimp only [S]; push_cast; rfl
  have hpartB : ∃ zB : ℤ, (zB : ℚ) =
      ((8 * (_root_.bernoulli (2 * r)).den : ℕ) : ℚ) * ((S : ℚ) / (d₀ : ℚ)) := by
    suffices hdvd_S : (d₀ : ℤ) ∣ ((8 * (_root_.bernoulli (2 * r)).den : ℕ) : ℤ) * S by
      obtain ⟨zB, hzB⟩ := hdvd_S
      refine ⟨zB, ?_⟩
      have hd₀0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
      have hq : (((8 * (_root_.bernoulli (2 * r)).den : ℕ) : ℚ) * (S : ℚ)) =
          (d₀ : ℚ) * (zB : ℚ) := by exact_mod_cast hzB
      rw [mul_div_assoc', hq, mul_div_cancel_left₀ _ hd₀0]
    rw [Int.natCast_dvd]
    set Mmul : ℕ := 8 * (_root_.bernoulli (2 * r)).den * S.natAbs
    have hM_eq : (((8 * (_root_.bernoulli (2 * r)).den : ℕ) : ℤ) * S).natAbs = Mmul := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hM_eq]
    by_cases hS0 : S = 0
    · simp [Mmul, hS0]
    · have hM0 : Mmul ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (_root_.bernoulli (2 * r)).den_nz)
          (Int.natAbs_ne_zero.mpr hS0)
      rw [← Nat.factorization_le_iff_dvd (NeZero.ne d₀) hM0]
      intro p
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ d₀
        · rcases eq_or_ne p 2 with rfl | hp2
          · have h16 : ¬ (16 : ℤ) ∣ -(d₀ : ℤ) := hfd_ite.not_sixteen_dvd
            have h16n : ¬ (16 ∣ d₀) := fun h ↦ h16 (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h))
            have hf2 : d₀.factorization 2 ≤ 3 := by
              by_contra hgt
              have h4 : 2 ^ 4 ∣ d₀ := (Nat.prime_two.pow_dvd_iff_le_factorization
                (NeZero.ne d₀)).mpr (by omega)
              exact h16n h4
            have h8dvd : 2 ^ 3 ∣ Mmul := ⟨(_root_.bernoulli (2 * r)).den * S.natAbs, by
              dsimp only [Mmul]; ring⟩
            have h3le : 3 ≤ Mmul.factorization 2 :=
              (Nat.prime_two.pow_dvd_iff_le_factorization hM0).mp h8dvd
            omega
          · have hf1 : d₀.factorization p ≤ 1 :=
              DirichletCharacter.IsPrimitive.factorization_le_one_of_sq_eq_one
                hprim hquad.sq_eq_one hp hp2
            have hge1 : 1 ≤ Mmul.factorization p := by
              refine (hp.pow_dvd_iff_le_factorization hM0).mp ?_
              rw [pow_one]
              by_cases hpr : p - 1 ∣ 2 * r
              · let _ : Fact p.Prime := ⟨hp⟩
                have hpden : p ∣ (_root_.bernoulli (2 * r)).den :=
                  Bernoulli.dvd_den_bernoulli (p := p) (k := r) (by omega) hpr
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpden 8) S.natAbs
              · suffices hpS : (p : ℤ) ∣ S by
                  exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp hpS) _
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                have hfp1 : d₀.factorization p = 1 :=
                  le_antisymm hf1 ((hp.dvd_iff_one_le_factorization (NeZero.ne d₀)).mp hpd)
                set d' : ℕ := d₀ / p
                have hd0_eq : d₀ = p * d' := (Nat.mul_div_cancel' hpd).symm
                have hnd_d' : ¬ (p ∣ d') := fun hd' ↦ by
                  have hp2d : p ^ 2 ∣ d₀ := by
                    obtain ⟨t, ht⟩ := hd'
                    exact ⟨t, by rw [hd0_eq, ht]; ring⟩
                  have h2le := (hp.pow_dvd_iff_le_factorization (NeZero.ne d₀)).mp hp2d
                  omega
                have hcop_pd' : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hnd_d'
                have hd'_ne0 : d' ≠ 0 := fun h0 ↦ NeZero.ne d₀ (by rw [hd0_eq, h0, mul_zero])
                let _ : NeZero p := ⟨hp.ne_zero⟩
                let _ : NeZero d' := ⟨hd'_ne0⟩
                let _ : Fact p.Prime := ⟨hp⟩
                let crt : ZMod d₀ ≃+* ZMod p × ZMod d' :=
                  (ZMod.ringEquivCongr hd0_eq).trans (ZMod.chineseRemainder hcop_pd')
                let lift1 : ZMod p →* ZMod d₀ :=
                  { toFun := fun x ↦ crt.symm (x, 1)
                    map_one' := map_one crt.symm
                    map_mul' := fun x y ↦ by rw [← map_mul crt.symm]; simp }
                let lift2 : ZMod d' →* ZMod d₀ :=
                  { toFun := fun y ↦ crt.symm (1, y)
                    map_one' := map_one crt.symm
                    map_mul' := fun y₁ y₂ ↦ by rw [← map_mul crt.symm]; simp }
                let χ1 : DirichletCharacter ℚ p :=
                  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map lift1))
                let χ2 : DirichletCharacter ℚ d' :=
                  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map lift2))
                have hχ1_eval : ∀ x : ZMod p, χ1 x = χ (lift1 x) := fun x ↦ by
                  by_cases hx : IsUnit x
                  · obtain ⟨u, rfl⟩ := hx
                    simp [χ1]
                  · have hnl : ¬ IsUnit (lift1 x) := fun hlu ↦
                      hx (by simpa [lift1] using (Prod.isUnit_iff.mp (hlu.map crt.toRingHom)).1)
                    rw [MulChar.map_nonunit χ1 hx, MulChar.map_nonunit χ hnl]
                have hχ2_eval : ∀ y : ZMod d', χ2 y = χ (lift2 y) := fun y ↦ by
                  by_cases hy : IsUnit y
                  · obtain ⟨u, rfl⟩ := hy
                    simp [χ2]
                  · have hnl : ¬ IsUnit (lift2 y) := fun hlu ↦
                      hy (by simpa [lift2] using (Prod.isUnit_iff.mp (hlu.map crt.toRingHom)).2)
                    rw [MulChar.map_nonunit χ2 hy, MulChar.map_nonunit χ hnl]
                have hχ_split : ∀ a : ZMod d₀, χ a = χ1 (crt a).1 * χ2 (crt a).2 := fun a ↦ by
                  have ha_eq : a = lift1 (crt a).1 * lift2 (crt a).2 := by
                    apply crt.injective
                    rw [map_mul]
                    simp [lift1, lift2]
                  rw [hχ1_eval, hχ2_eval, ← map_mul, ← ha_eq]
                have hχ1_int : ∀ x : ZMod p, ∃ c : ℤ, χ1 x = (c : ℚ) := fun x ↦
                  ⟨χZ (lift1 x), (hχ1_eval x).trans (hχZ (lift1 x))⟩
                have hχ2_int : ∀ y : ZMod d', ∃ c : ℤ, χ2 y = (c : ℚ) := fun y ↦
                  ⟨χZ (lift2 y), (hχ2_eval y).trans (hχZ (lift2 y))⟩
                choose χ1Z hχ1Z using hχ1_int
                choose χ2Z hχ2Z using hχ2_int
                have hZ_split : ∀ a : ZMod d₀, χZ a = χ1Z (crt a).1 * χ2Z (crt a).2 := fun a ↦ by
                  exact_mod_cast (show (χZ a : ℚ) = (χ1Z (crt a).1 : ℚ) * (χ2Z (crt a).2 : ℚ) by
                    rw [← hχZ a, ← hχ1Z, ← hχ2Z]; exact hχ_split a)
                have hcast_a : ∀ a : ZMod d₀, (a.val : ZMod p) = (crt a).1 := fun a ↦ by
                  have h1 : (a.val : ZMod d₀) = a := ZMod.natCast_zmod_val a
                  have h2 := congrArg (fun z : ZMod d₀ ↦ (crt z).1) h1
                  simpa only [map_natCast, Prod.fst_natCast] using h2
                have hS_mod : (S : ZMod p) =
                    (∑ x : ZMod p, (χ1Z x : ZMod p) * x ^ r) *
                      (∑ y : ZMod d', (χ2Z y : ZMod p)) := by
                  dsimp only [S]
                  rw [Int.cast_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
                  refine Fintype.sum_equiv crt.toEquiv _ _ fun a ↦ ?_
                  simp only [hZ_split a, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hcast_a a]
                  change (χ1Z (crt a).1 : ZMod p) * (χ2Z (crt a).2 : ZMod p) * (crt a).1 ^ r =
                    (χ1Z (crt a).1 : ZMod p) * (crt a).1 ^ r * (χ2Z (crt a).2 : ZMod p)
                  ring
                rw [hS_mod]
                by_cases hd'1 : d' = 1
                · -- Case 1: d₀ = p is prime, so χ1 = legendreSym p.
                  have hχ1_ne1 : χ1 ≠ 1 := by
                    intro h1
                    have hχ_eq1 : χ = 1 := by
                      ext u
                      have h1u := hχ_split (u : ZMod d₀)
                      have hu1 : IsUnit (crt (u : ZMod d₀)).1 :=
                        (Prod.isUnit_iff.mp (u.isUnit.map crt.toRingHom)).1
                      have hu2 : (crt (u : ZMod d₀)).2 = 1 := by
                        have hsub : Subsingleton (ZMod d') := hd'1 ▸ inferInstance
                        exact Subsingleton.elim _ _
                      rw [h1, MulChar.one_apply hu1, hu2, map_one, mul_one] at h1u
                      simpa [MulChar.one_apply u.isUnit] using h1u
                    have h1neg := congrArg (fun f : DirichletCharacter ℚ d₀ ↦ f (-1)) hχ_eq1
                    rw [hodd, MulChar.one_apply isUnit_one.neg] at h1neg
                    norm_num at h1neg
                  have hχ1_quad : χ1.IsQuadratic := by
                    rw [MulChar.isQuadratic_iff_sq_eq_one]
                    ext u
                    have hq := congrArg (fun f : DirichletCharacter ℚ d₀ ↦ f (lift1 u))
                      hquad.sq_eq_one
                    have hlu : IsUnit (lift1 u) := u.isUnit.map lift1
                    simpa [hχ1_eval, MulChar.pow_apply' _ two_ne_zero, MulChar.one_apply u.isUnit,
                      MulChar.one_apply hlu] using hq
                  have hχ1_eq : χ1 = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℚ) :=
                    ((DirichletCharacter.isQuadratic_iff_eq_one_or_eq_quadraticChar
                      (p := p) (R := ℚ) χ1).mp hχ1_quad).resolve_left hχ1_ne1
                  have hsum1 : (∑ x : ZMod p, (χ1Z x : ZMod p) * x ^ r) = 0 := by
                    have hcongr : ∀ x : ZMod p, χ1Z x = legendreSym p x.val := fun x ↦ by
                      apply Int.cast_injective (α := ℚ)
                      rw [← hχ1Z x, hχ1_eq, MulChar.ringHomComp_apply, Int.coe_castRingHom]
                      change ((quadraticChar (ZMod p) x : ℤ) : ℚ) =
                        ((legendreSym p x.val : ℤ) : ℚ)
                      rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
                    simp_rw [hcongr]
                    exact sum_legendre_pow_eq_zero_mod_prime hp2 hpr
                  rw [hsum1, zero_mul]
                · -- Case 2: d' > 1, so χ2 ≠ 1 (by primitivity of χ), hence ∑ χ2 = 0.
                  have hχ2_ne1 : χ2 ≠ 1 := by
                    intro h2
                    have hft : χ.FactorsThrough p := by
                      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap
                        (⟨d', hd0_eq⟩ : p ∣ d₀)]
                      intro u hu
                      have hc1 : (crt (u : ZMod d₀)).1 = 1 := by
                        have hmap :
                            ZMod.castHom (⟨d', hd0_eq⟩ : p ∣ d₀) (ZMod p) (u : ZMod d₀) = 1 :=
                          congrArg Units.val hu
                        have hcast_u :
                            ZMod.castHom (⟨d', hd0_eq⟩ : p ∣ d₀) (ZMod p) (u : ZMod d₀) =
                              ((u : ZMod d₀).val : ZMod p) := by
                          conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod d₀), map_natCast]
                        rw [← hcast_a (u : ZMod d₀), ← hcast_u, hmap]
                      have hsplit_u := hχ_split (u : ZMod d₀)
                      have hu2 : IsUnit (crt (u : ZMod d₀)).2 :=
                        (Prod.isUnit_iff.mp (u.isUnit.map crt.toRingHom)).2
                      rw [hc1, map_one, one_mul, h2, MulChar.one_apply hu2] at hsplit_u
                      exact Units.ext hsplit_u
                    have hcond_le : χ.conductor ≤ p :=
                      Nat.le_of_dvd hp.pos
                        (DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hft)
                    rw [(DirichletCharacter.isPrimitive_def χ).mp hprim] at hcond_le
                    have hd'2 : 2 ≤ d' := by
                      rcases d' with _ | _ | d''
                      · exact absurd rfl hd'_ne0
                      · exact absurd rfl hd'1
                      · omega
                    nlinarith [hp.two_le]
                  have hsum2_Q : (∑ y : ZMod d', (χ2Z y : ℚ)) = 0 := by
                    simp_rw [← hχ2Z]
                    exact MulChar.sum_eq_zero_of_ne_one hχ2_ne1
                  have hsum2_Z : (∑ y : ZMod d', χ2Z y) = 0 := by
                    exact_mod_cast hsum2_Q
                  have hsum2_p : (∑ y : ZMod d', (χ2Z y : ZMod p)) = 0 := by
                    rw [← Int.cast_sum, hsum2_Z, Int.cast_zero]
                  rw [hsum2_p, mul_zero]
            exact le_trans hf1 hge1
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime d₀ hp]; exact Nat.zero_le _
  obtain ⟨zA, hzA⟩ := hpartA
  obtain ⟨zB, hzB⟩ := hpartB
  refine ⟨(bernoulliPolyDenom r : ℤ) * zB + (8 * (_root_.bernoulli (4 * m + 2)).den : ℤ) * zA, ?_⟩
  rw [hsplit, mul_add, ← hS_cast]
  rw [hr2eq] at hzB
  push_cast at hzA hzB ⊢
  change (bernoulliPolyDenom r : ℚ) * (zB : ℚ) +
      8 * ((_root_.bernoulli (4 * m + 2)).den : ℚ) * (zA : ℚ) =
    8 * ((_root_.bernoulli (4 * m + 2)).den : ℚ) * (bernoulliPolyDenom r : ℚ) *
      ((S : ℚ) / (d₀ : ℚ)) +
    8 * ((_root_.bernoulli (4 * m + 2)).den : ℚ) * (bernoulliPolyDenom r : ℚ) *
      ∑ i ∈ Finset.Ico 1 (r + 1),
        _root_.bernoulli i * (r.choose i : ℚ) * (d₀ : ℚ) ^ (i - 1) *
          ∑ a : ZMod d₀, (χZ a : ℚ) * (a.val : ℚ) ^ (r - i)
  linear_combination (bernoulliPolyDenom r : ℚ) * hzB +
    (8 * ((_root_.bernoulli (4 * m + 2)).den : ℚ)) * hzA

/-- Universal positive natural denominator for `cohenH (2 * m + 1) D` independent of `D`:
`8 * (2 * m + 1) * (bernoulli (4 * m + 2)).den * bernoulliPolyDenom (2 * m + 1)`. -/
@[expose]
def cohenUniversalDenom (m : ℕ) : ℕ :=
  8 * (2 * m + 1) * (_root_.bernoulli (4 * m + 2)).den * bernoulliPolyDenom (2 * m + 1)

/-- Positivity `1 ≤ cohenUniversalDenom m` for every `m : ℕ`. -/
theorem one_le_cohenUniversalDenom (m : ℕ) : 1 ≤ cohenUniversalDenom m := by
  have hpos : 0 < cohenUniversalDenom m := by
    dsimp only [cohenUniversalDenom]
    have h1 : 0 < (_root_.bernoulli (4 * m + 2)).den :=
      Nat.pos_of_ne_zero (_root_.bernoulli (4 * m + 2)).den_nz
    have h2 : 0 < bernoulliPolyDenom (2 * m + 1) := one_le_bernoulliPolyDenom (2 * m + 1)
    positivity
  exact hpos

/-- **Carlitz--Cohen Universal Integrality Theorem**: for every weight parameter `m ≥ 1` and
every natural number `D`, `(cohenUniversalDenom m : ℚ) * cohenH (2 * m + 1) D` is an exact
integer, with denominator `cohenUniversalDenom m` completely independent of `D`. -/
theorem cohenH_universal_integrality {m : ℕ} (hm : 1 ≤ m) (D : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (cohenUniversalDenom m : ℚ) * cohenH (2 * m + 1) D := by
  dsimp only [cohenH]
  split_ifs with h
  · set hne : -(D : ℤ) ≠ 0 := by omega
    set hmod4 : -(D : ℤ) ≡ 0 [ZMOD 4] ∨ -(D : ℤ) ≡ 1 [ZMOD 4] := by
      rcases h.2 with h0 | h3
      · left; change (-(D : ℤ)) % 4 = 0 % 4; omega
      · right; change (-(D : ℤ)) % 4 = 1 % 4; omega
    set χ : DirichletCharacter ℚ (-(D : ℤ)).natAbs :=
      TauCeti.kroneckerChar ℚ (-(D : ℤ)) hmod4 hne
    set d₀ : ℕ := χ.conductor
    set χ₀ : DirichletCharacter ℚ d₀ := χ.primitiveCharacter
    set f : ℕ := Nat.sqrt (D / d₀)
    have hD_pos : 0 < (-(D : ℤ)).natAbs := Int.natAbs_pos.mpr hne
    let _ : NeZero (-(D : ℤ)).natAbs := ⟨hD_pos.ne'⟩
    have hd₀_ne0 : d₀ ≠ 0 := fun h0 ↦ by
      have hdvd : d₀ ∣ (-(D : ℤ)).natAbs := DirichletCharacter.conductor_dvd_level χ
      rw [h0, zero_dvd_iff] at hdvd; exact hD_pos.ne' hdvd
    let _ : NeZero d₀ := ⟨hd₀_ne0⟩
    have hprim : χ₀.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
    have hquad : χ₀.IsQuadratic := (TauCeti.kroneckerChar_isQuadratic _ _).primitiveCharacter
    have hodd : χ₀ (-1) = -1 := by
      have hcop : IsCoprime (-1 : ℤ) (-(D : ℤ)).natAbs := isCoprime_one_left.neg_left
      have h1 := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcop
      simp only [Int.cast_neg, Int.cast_one] at h1
      rw [h1, TauCeti.kroneckerChar_neg_one, Int.sign_eq_neg_one_of_neg (by omega : -(D : ℤ) < 0)]
      norm_num
    obtain ⟨zB, hzB⟩ := carlitz_primitiveQuad_generalizedBernoulli_denom hm hprim hquad hodd
    have hχ₀_int : ∀ d : ℕ, ∃ c : ℤ, χ₀ (d : ZMod d₀) = (c : ℚ) := fun d ↦ by
      rcases hquad (d : ZMod d₀) with h0 | h1 | hm1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [hm1]⟩
    choose c₀ hc₀ using hχ₀_int
    set S_f : ℤ := ∑ d ∈ f.divisors,
      ArithmeticFunction.moebius d * c₀ d * (d : ℤ) ^ (2 * m) *
        (ArithmeticFunction.sigma (2 * (2 * m + 1) - 1) (f / d) : ℤ)
    have hSf_cast : (S_f : ℚ) = ∑ d ∈ f.divisors,
        (ArithmeticFunction.moebius d : ℚ) * χ₀ (d : ZMod d₀) *
          (d : ℚ) ^ (2 * m + 1 - 1) *
          ((ArithmeticFunction.sigma (2 * (2 * m + 1) - 1) (f / d) : ℕ) : ℚ) := by
      dsimp only [S_f]
      push_cast
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hc₀ d]
    refine ⟨-zB * S_f, ?_⟩
    rw [← hSf_cast]
    have h2m1 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [cohenUniversalDenom]
    push_cast at hzB
    calc
      ((-zB * S_f : ℤ) : ℚ) = -(zB : ℚ) * (S_f : ℚ) := by push_cast; ring
      _ = -(8 * ((_root_.bernoulli (4 * m + 2)).den : ℚ) *
            (bernoulliPolyDenom (2 * m + 1) : ℚ) * χ₀.generalizedBernoulli (2 * m + 1)) *
            (S_f : ℚ) := by rw [hzB]
      _ = ((8 * (2 * m + 1) * (_root_.bernoulli (4 * m + 2)).den *
            bernoulliPolyDenom (2 * m + 1) : ℕ) : ℚ) *
            (-χ₀.generalizedBernoulli (2 * m + 1) / ((2 * m + 1 : ℕ) : ℚ) * (S_f : ℚ)) := by
          push_cast
          field_simp
  · exact ⟨0, by simp⟩

private theorem generalizedBernoulli_primitiveCharacter_eq {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (χ : DirichletCharacter ℚ N) [NeZero χ.conductor] (hcond : χ.conductor = N) :
    χ.primitiveCharacter.generalizedBernoulli k = χ.generalizedBernoulli k := by
  have hcast : ∀ n : ℕ, χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod N) := fun n ↦ by
    by_cases hcop : Nat.Coprime n N
    · have hcopZ : IsCoprime (n : ℤ) N := Nat.isCoprime_iff_coprime.mpr hcop
      simpa only [Int.cast_natCast] using
        DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
    · have hcop' : ¬ Nat.Coprime n χ.conductor := by rwa [hcond]
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n χ.conductor).mp hcop'),
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n N).mp hcop)]
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk,
    DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk]
  let ringEqv : ZMod χ.conductor ≃+* ZMod N := ZMod.ringEquivCongr hcond
  have hpow : (χ.conductor : ℚ) ^ (k - 1) = (N : ℚ) ^ (k - 1) := by rw [hcond]
  rw [hpow]
  congr 1
  refine Fintype.sum_equiv ringEqv.toEquiv _ _ fun a ↦ ?_
  have hval : (ringEqv a).val = a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast, ZMod.val_natCast_of_lt (Nat.lt_of_lt_of_eq a.val_lt hcond)]
  have hch : χ.primitiveCharacter a = χ (ringEqv a) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [hcast a.val, ← hval, ZMod.natCast_zmod_val]
  have hden : (χ.conductor : ℚ) = (N : ℚ) := congrArg Nat.cast hcond
  change χ.primitiveCharacter a *
      (algebraMap ℚ ℚ) ((Polynomial.bernoulli k).eval ((a.val : ℚ) / (χ.conductor : ℚ))) =
    χ (ringEqv a) *
      (algebraMap ℚ ℚ) ((Polynomial.bernoulli k).eval (((ringEqv a).val : ℚ) / (N : ℚ)))
  rw [hval, hch, hden]

/-- **Exact Weight-`4` (`m = 1`) Cohen--Igusa Evaluations**: evaluates `cohenH 3 3 = -2 / 9`,
`cohenH 3 4 = -1 / 2`, `-6 / bernoulli 6 * cohenH 3 3 = 56`, and
`-6 / bernoulli 6 * cohenH 3 4 = 126` (matching Igusa's `E_4^{(2)}` coefficients `240 * 56 = 13440`
and `240 * 126 = 30240`). -/
theorem cohenH_weight_four_values :
    cohenH 3 3 = -2 / 9 ∧
    cohenH 3 4 = -1 / 2 ∧
    -(6 : ℚ) / _root_.bernoulli 6 * cohenH 3 3 = 56 ∧
    -(6 : ℚ) / _root_.bernoulli 6 * cohenH 3 4 = 126 := by
  have hb3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have hb5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have hB3_eval : ∀ x : ℚ,
      (Polynomial.bernoulli 3).eval x = x ^ 3 - (3 / 2 : ℚ) * x ^ 2 + (1 / 2 : ℚ) * x := fun x ↦ by
    rw [Polynomial.bernoulli, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_monomial, _root_.bernoulli_zero,
      _root_.bernoulli_one, _root_.bernoulli_two, hb3]
    norm_num [Nat.choose]
    ring
  have hB6 : _root_.bernoulli 6 = 1 / 42 := by
    have hsum := _root_.sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, hb3, hb5,
      _root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4 : ℕ) ≠ 1),
      _root_.bernoulli'_four] at hsum
    norm_num [Nat.choose] at hsum
    linarith
  have hH3 : cohenH 3 3 = -2 / 9 := by
    have hcond : 0 < (3 : ℕ) ∧ ((3 : ℕ) % 4 = 0 ∨ (3 : ℕ) % 4 = 3) := ⟨by norm_num, Or.inr rfl⟩
    rw [cohenH, dite_eq_left hcond]
    dsimp only
    have hm3 : -(3 : ℤ) ≡ 0 [ZMOD 4] ∨ -(3 : ℤ) ≡ 1 [ZMOD 4] :=
      Or.inr (by change (-3 : ℤ) % 4 = 1 % 4; omega)
    let χ3 : DirichletCharacter ℚ 3 := TauCeti.kroneckerChar ℚ (-3 : ℤ) hm3 (by norm_num)
    have hc3 : χ3.conductor = 3 :=
      TauCeti.conductor_kroneckerChar_eq_natAbs_of_prime _ _ Nat.prime_three
    let _ : NeZero χ3.conductor := ⟨by rw [hc3]; norm_num⟩
    have hf3 : Nat.sqrt (3 / χ3.conductor) = 1 := by rw [hc3]; norm_num
    have hB_eq := generalizedBernoulli_primitiveCharacter_eq (by norm_num : 2 ≤ 3) χ3 hc3
    change (-χ3.primitiveCharacter.generalizedBernoulli 3 / (3 : ℚ)) *
        ∑ d ∈ (Nat.sqrt (3 / χ3.conductor)).divisors,
          (ArithmeticFunction.moebius d : ℚ) * χ3.primitiveCharacter (d : ZMod χ3.conductor) *
            (d : ℚ) ^ (3 - 1) *
            ((ArithmeticFunction.sigma (2 * 3 - 1) (Nat.sqrt (3 / χ3.conductor) / d) : ℕ) : ℚ) =
      -2 / 9
    rw [hf3, hB_eq,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by norm_num)]
    have h01 : (0 : ZMod 3) ≠ 1 := fun h ↦ Nat.zero_ne_one (congrArg ZMod.val h)
    let _ : Nontrivial (ZMod 3) := ⟨⟨0, 1, h01⟩⟩
    have hval3_2 : χ3 (2 : ZMod 3) = -1 := by
      rw [show (2 : ZMod 3) = -1 from rfl, TauCeti.kroneckerChar_neg_one,
        Int.sign_eq_neg_one_of_neg (by norm_num : (-3 : ℤ) < 0)]; norm_num
    have hsum3 :
        (∑ a : ZMod 3, χ3 a * (Polynomial.bernoulli 3).eval ((a.val : ℚ) / 3)) = 2 / 27 := by
      change (∑ a : Fin 3, χ3 a * (Polynomial.bernoulli 3).eval ((a.val : ℚ) / 3)) = 2 / 27
      rw [Fin.sum_univ_three]
      change χ3 0 * (Polynomial.bernoulli 3).eval (((0 : ZMod 3).val : ℚ) / 3) +
          χ3 1 * (Polynomial.bernoulli 3).eval (((1 : ZMod 3).val : ℚ) / 3) +
          χ3 2 * (Polynomial.bernoulli 3).eval (((2 : ZMod 3).val : ℚ) / 3) = 2 / 27
      rw [MulChar.map_zero χ3, map_one χ3, hval3_2]
      simp_rw [hB3_eval]
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      have hv2 : (2 : ZMod 3).val = 2 := rfl
      rw [hv1, hv2]; norm_num
    have hsum_div1 :
        (∑ d ∈ (1 : ℕ).divisors,
          (ArithmeticFunction.moebius d : ℚ) * χ3.primitiveCharacter (d : ZMod χ3.conductor) *
            (d : ℚ) ^ (3 - 1) * ((ArithmeticFunction.sigma (2 * 3 - 1) (1 / d) : ℕ) : ℚ)) = 1 := by
      simp [ArithmeticFunction.sigma_one]
    rw [hsum_div1, mul_one]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat]
    rw [hsum3]; norm_num
  have hH4 : cohenH 3 4 = -1 / 2 := by
    have hcond : 0 < (4 : ℕ) ∧ ((4 : ℕ) % 4 = 0 ∨ (4 : ℕ) % 4 = 3) := ⟨by norm_num, Or.inl rfl⟩
    rw [cohenH, dite_eq_left hcond]
    dsimp only
    have hm4 : -(4 : ℤ) ≡ 0 [ZMOD 4] ∨ -(4 : ℤ) ≡ 1 [ZMOD 4] :=
      Or.inl (by change (-4 : ℤ) % 4 = 0 % 4; omega)
    let χ4 : DirichletCharacter ℚ 4 := TauCeti.kroneckerChar ℚ (-4 : ℤ) hm4 (by norm_num)
    have hc4 : χ4.conductor = 4 := by
      have hdvd : χ4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ4
      have hne1 : χ4.conductor ≠ 1 :=
        TauCeti.conductor_kroneckerChar_ne_one_of_neg _ _ (by norm_num)
      have hne2 : χ4.conductor ≠ 2 := fun h2 ↦ by
        have hft : χ4.FactorsThrough 2 := h2 ▸ χ4.factorsThrough_conductor
        have hker : (-1 : (ZMod 4)ˣ) ∈ (ZMod.unitsMap (by norm_num : 2 ∣ 4)).ker := by
          rw [MonoidHom.mem_ker]; ext
          change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (-1 : ZMod 4) = 1
          rw [map_neg, map_one]; exact CharTwo.neg_eq 1
        have h1 : (-1 : (ZMod 4)ˣ) ∈ χ4.toUnitHom.ker :=
          (DirichletCharacter.factorsThrough_iff_ker_unitsMap (by norm_num : 2 ∣ 4)).mp hft hker
        have hval : χ4 (-1 : ZMod 4) = 1 := by
          simpa using congrArg Units.val (MonoidHom.mem_ker.mp h1)
        rw [TauCeti.kroneckerChar_neg_one,
          Int.sign_eq_neg_one_of_neg (by norm_num : (-4 : ℤ) < 0)] at hval
        norm_num at hval
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < χ4.conductor := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_dvd_iff] at hdvd; norm_num at hdvd
      have hne3 : χ4.conductor ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; norm_num at hdvd
      omega
    let _ : NeZero χ4.conductor := ⟨by rw [hc4]; norm_num⟩
    have hf4 : Nat.sqrt (4 / χ4.conductor) = 1 := by rw [hc4]; norm_num
    have hB_eq := generalizedBernoulli_primitiveCharacter_eq (by norm_num : 2 ≤ 3) χ4 hc4
    change (-χ4.primitiveCharacter.generalizedBernoulli 3 / (3 : ℚ)) *
        ∑ d ∈ (Nat.sqrt (4 / χ4.conductor)).divisors,
          (ArithmeticFunction.moebius d : ℚ) * χ4.primitiveCharacter (d : ZMod χ4.conductor) *
            (d : ℚ) ^ (3 - 1) *
            ((ArithmeticFunction.sigma (2 * 3 - 1) (Nat.sqrt (4 / χ4.conductor) / d) : ℕ) : ℚ) =
      -1 / 2
    rw [hf4, hB_eq,
      DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by norm_num)]
    have h01 : (0 : ZMod 4) ≠ 1 := fun h ↦ Nat.zero_ne_one (congrArg ZMod.val h)
    let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, h01⟩⟩
    have hval4_2 : χ4 (2 : ZMod 4) = 0 := MulChar.map_nonunit _ fun hu ↦ by
      have hcop := (ZMod.isUnit_iff_coprime 2 4).mp hu; norm_num at hcop
    have hval4_3 : χ4 (3 : ZMod 4) = -1 := by
      rw [show (3 : ZMod 4) = -1 from rfl, TauCeti.kroneckerChar_neg_one,
        Int.sign_eq_neg_one_of_neg (by norm_num : (-4 : ℤ) < 0)]; norm_num
    have hsum4 :
        (∑ a : ZMod 4, χ4 a * (Polynomial.bernoulli 3).eval ((a.val : ℚ) / 4)) = 3 / 32 := by
      change (∑ a : Fin 4, χ4 a * (Polynomial.bernoulli 3).eval ((a.val : ℚ) / 4)) = 3 / 32
      rw [Fin.sum_univ_four]
      change χ4 0 * (Polynomial.bernoulli 3).eval (((0 : ZMod 4).val : ℚ) / 4) +
          χ4 1 * (Polynomial.bernoulli 3).eval (((1 : ZMod 4).val : ℚ) / 4) +
          χ4 2 * (Polynomial.bernoulli 3).eval (((2 : ZMod 4).val : ℚ) / 4) +
          χ4 3 * (Polynomial.bernoulli 3).eval (((3 : ZMod 4).val : ℚ) / 4) = 3 / 32
      rw [MulChar.map_zero χ4, map_one χ4, hval4_2, hval4_3]
      simp_rw [hB3_eval]
      have hv1 : (1 : ZMod 4).val = 1 := rfl
      have hv3 : (3 : ZMod 4).val = 3 := rfl
      rw [hv1, hv3]; norm_num
    have hsum_div1 :
        (∑ d ∈ (1 : ℕ).divisors,
          (ArithmeticFunction.moebius d : ℚ) * χ4.primitiveCharacter (d : ZMod χ4.conductor) *
            (d : ℚ) ^ (3 - 1) * ((ArithmeticFunction.sigma (2 * 3 - 1) (1 / d) : ℕ) : ℚ)) = 1 := by
      simp [ArithmeticFunction.sigma_one]
    rw [hsum_div1, mul_one]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_ofNat]
    rw [hsum4]; norm_num
  refine ⟨hH3, hH4, ?_, ?_⟩
  · rw [hB6, hH3]; norm_num
  · rw [hB6, hH4]; norm_num

end GenusOneAndCohenH

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm

end
