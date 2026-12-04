/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Content and Rational Genus-2 Siegel Eisenstein $q$-Expansions

Defines the matrix content `matContent` on half-integral positive semidefinite binary quadratic
forms $\Lambda_2^+$ and the rational genus-$2$ Siegel Eisenstein $q$-expansion
`siegelEisensteinQExp m` via Cohen's class-number function, together with its boundary pullback
identities and weight-$4$ Igusa evaluations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open IsDedekindDomain IsDiscreteValuationRing NumberField Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenCongruenceIdeal
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.LyingSatakeLift
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.RadicalNormBound
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SpinorHeckeFree
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEisensteinQExp

/-- Content `c(T) = gcd(n, |r|, m)` of a half-integral symmetric matrix `T ∈ Λ₂⁺`. -/
@[expose]
def matContent (T : HalfIntSym2Pos) : ℕ :=
  Nat.gcd T.n (Nat.gcd T.r.natAbs T.m)

@[simp]
theorem matContent_zero : matContent (0 : HalfIntSym2Pos) = 0 := rfl

@[simp]
theorem matContent_klingenDiag (n : ℕ) : matContent (HalfIntSym2Pos.klingenDiag n) = n := by
  simp [matContent]

@[simp]
theorem matContent_diagOne : matContent HalfIntSym2Pos.diagOne = 1 := by
  simp [matContent]

/-- Every matrix `T ∈ Λ₂⁺` with `T.m = 1` is primitive (`matContent T = 1`). -/
theorem matContent_eq_one_of_m_eq_one {T : HalfIntSym2Pos} (hm : T.m = 1) :
    matContent T = 1 := by
  simp [matContent, hm]

/-- Every nonzero matrix `T ∈ Λ₂⁺` has positive content `1 ≤ matContent T`. -/
theorem one_le_matContent_of_ne_zero {T : HalfIntSym2Pos} (hT : T ≠ 0) :
    1 ≤ matContent T := by
  by_contra hlt
  have h0 : matContent T = 0 := by omega
  have h1 := Nat.gcd_eq_zero_iff.mp h0
  have h2 := Nat.gcd_eq_zero_iff.mp h1.2
  have hr0 : T.r = 0 := Int.natAbs_eq_zero.mp h2.1
  exact hT (HalfIntSym2Pos.ext h1.1 hr0 h2.2)

/-- Every divisor `d ∣ matContent T` satisfies `d ^ 2 ∣ T.disc4`. -/
theorem sq_dvd_disc4_of_dvd_matContent {T : HalfIntSym2Pos} {d : ℕ} (hd : d ∣ matContent T) :
    d ^ 2 ∣ T.disc4 := by
  have hdn : d ∣ T.n := hd.trans (Nat.gcd_dvd_left _ _)
  have hdg : d ∣ Nat.gcd T.r.natAbs T.m := hd.trans (Nat.gcd_dvd_right _ _)
  have hdr : d ∣ T.r.natAbs := hdg.trans (Nat.gcd_dvd_left _ _)
  have hdm : d ∣ T.m := hdg.trans (Nat.gcd_dvd_right _ _)
  have hdrZ : (d : ℤ) ∣ T.r := Int.natCast_dvd.mpr hdr
  have hdnZ : (d : ℤ) ∣ (T.n : ℤ) := Int.natCast_dvd_natCast.mpr hdn
  have hdmZ : (d : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hdm
  have hd2Z : ((d ^ 2 : ℕ) : ℤ) ∣ (T.disc4 : ℤ) := by
    rw [HalfIntSym2Pos.disc4_cast, Nat.cast_pow, sq, sq]
    refine dvd_sub ?_ (mul_dvd_mul hdrZ hdrZ)
    have hmul : (d : ℤ) * (d : ℤ) ∣ (T.n : ℤ) * (T.m : ℤ) := mul_dvd_mul hdnZ hdmZ
    simpa [mul_assoc] using dvd_mul_of_dvd_right hmul 4
  exact Int.natCast_dvd_natCast.mp hd2Z

/-- **Concrete Genus-$2$ Siegel Eisenstein Series `E_{2m+2}^{(2)} ∈ SiegelQExp ℚ`**:
at `T = 0` takes value `-B_{2m+2} / (2(2m+2))`; at nonzero degenerate `T` takes
`σ_{2m+1}(matContent T)`; and at strictly positive-definite `T` takes the Maass--Cohen--Böcherer
Fourier--Jacobi formula `-(4m+2) / B_{4m+2} * ∑_{d ∣ c(T)} d^{2m+1} H(2m+1, 4 det(T) / d^2)`. -/
@[expose]
def siegelEisensteinQExp (m : ℕ) : SiegelQExp ℚ :=
  ⟨fun T ↦
    if T = 0 then -_root_.bernoulli (2 * m + 2) / (2 * ((2 * m + 2 : ℕ) : ℚ))
    else if 0 < T.disc4 then
      (-((4 * m + 2 : ℕ) : ℚ) / _root_.bernoulli (4 * m + 2)) *
        ∑ d ∈ (matContent T).divisors,
          (d : ℚ) ^ (2 * m + 1) * cohenH (2 * m + 1) (T.disc4 / d ^ 2)
    else ((ArithmeticFunction.sigma (2 * m + 1) (matContent T) : ℕ) : ℚ)⟩

/-- Exact Klingen boundary pullback `Phi_1(siegelEisensteinQExp m) = gl2EisensteinQExp (2m+2)`. -/
theorem phi1_siegelEisensteinQExp (m : ℕ) :
    SiegelQExp.phi1 (siegelEisensteinQExp m) = gl2EisensteinQExp (2 * m + 2) := by
  ext n
  rw [SiegelQExp.coeff_phi1]
  by_cases hn : n = 0
  · subst hn
    simp [siegelEisensteinQExp]
  · have hk_ne : HalfIntSym2Pos.klingenDiag n ≠ 0 := fun h ↦
      hn (HalfIntSym2Pos.klingenDiag_injective h)
    have hnot : ¬ (0 < (HalfIntSym2Pos.klingenDiag n).disc4) := by
      rw [HalfIntSym2Pos.disc4_klingenDiag]; exact lt_irrefl 0
    rw [coeff_gl2EisensteinQExp_of_ne_zero (2 * m + 2) hn]
    change (if HalfIntSym2Pos.klingenDiag n = 0 then _
      else if 0 < (HalfIntSym2Pos.klingenDiag n).disc4 then _ else _) = _
    rw [ite_eq_right hk_ne, ite_eq_right hnot, matContent_klingenDiag]
    rfl

/-- Exact Siegel constant term `Phi_0(siegelEisensteinQExp m) = -B_{2m+2} / (2(2m+2))`. -/
theorem phi0_siegelEisensteinQExp (m : ℕ) :
    SiegelQExp.phi0 (siegelEisensteinQExp m) =
      -_root_.bernoulli (2 * m + 2) / (2 * ((2 * m + 2 : ℕ) : ℚ)) := by
  rw [← SiegelQExp.constantCoeff_phi1, phi1_siegelEisensteinQExp,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gl2EisensteinQExp_zero]

/-- **Exact Weight-`4` Igusa Evaluations for `240 • siegelEisensteinQExp 1`**:
`a(0) = 1`, `a(1, 0, 0) = 240`, `a(1, 1, 1) = 13440`, and `a(1, 0, 1) = 30240`. -/
theorem siegelEisensteinQExp_weight_four_values :
    let E4 : SiegelQExp ℚ := (240 : ℚ) • siegelEisensteinQExp 1
    let T3 : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
    SiegelQExp.phi0 E4 = 1 ∧
    E4.coeff (HalfIntSym2Pos.klingenDiag 1) = 240 ∧
    E4.coeff T3 = 13440 ∧
    E4.coeff HalfIntSym2Pos.diagOne = 30240 := by
  dsimp only
  obtain ⟨_, _, h56, h126⟩ := cohenH_weight_four_values
  have hB4 : _root_.bernoulli 4 = -1 / 30 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num), _root_.bernoulli'_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, phi0_siegelEisensteinQExp, hB4]; norm_num
  · rw [SiegelQExp.coeff_smul, ← SiegelQExp.coeff_phi1, phi1_siegelEisensteinQExp,
      coeff_gl2EisensteinQExp_of_ne_zero 4 (by norm_num), ArithmeticFunction.sigma_one]
    norm_num
  · set T3 : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
    have hT3_ne : T3 ≠ 0 := fun h ↦ by
      have hm : (1 : ℕ) = 0 := congrArg HalfIntSym2Pos.m h
      omega
    have hc3 : matContent T3 = 1 := matContent_eq_one_of_m_eq_one rfl
    have hd3 : T3.disc4 = 3 := by
      have hcast := HalfIntSym2Pos.disc4_cast T3
      have hT : 4 * (T3.n : ℤ) * (T3.m : ℤ) - T3.r ^ 2 = 3 := by norm_num [T3]
      omega
    have hT3_pos : 0 < T3.disc4 := by rw [hd3]; norm_num
    rw [SiegelQExp.coeff_smul]
    change (240 : ℚ) * (if T3 = 0 then _ else if 0 < T3.disc4 then _ else _) = 13440
    rw [ite_eq_right hT3_ne, ite_eq_left hT3_pos, hc3, hd3]
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, Nat.div_one]
    norm_num at h56 ⊢
    linarith
  · have hT4_ne : HalfIntSym2Pos.diagOne ≠ 0 := fun h ↦ by
      have hm : (1 : ℕ) = 0 := congrArg HalfIntSym2Pos.m h
      omega
    have hT4_pos : 0 < HalfIntSym2Pos.diagOne.disc4 := by
      rw [HalfIntSym2Pos.disc4_diagOne]; norm_num
    rw [SiegelQExp.coeff_smul]
    change (240 : ℚ) * (if HalfIntSym2Pos.diagOne = 0 then _
      else if 0 < HalfIntSym2Pos.diagOne.disc4 then _ else _) = 30240
    rw [ite_eq_right hT4_ne, ite_eq_left hT4_pos, matContent_diagOne,
      HalfIntSym2Pos.disc4_diagOne]
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, Nat.div_one]
    norm_num at h126 ⊢
    linarith

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEisensteinQExp

end
