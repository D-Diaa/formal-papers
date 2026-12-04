module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.PartialSum
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# Siegel–Pintz Subpolynomial Logarithmic Derivative Bounds for Odd Quadratic Characters

This module develops the quantitative real-zero spacing theory of Pintz (1974) and Siegel (1935),
Hadamard zero-sum pole repulsion near `s = 1`, the functional-equation logarithmic-derivative
reflection identity for primitive odd quadratic Dirichlet characters, and the simultaneous
subpolynomial bounds on `L'(1, χ) / L(1, χ)` and `L'(0, χ) / L(0, χ)`:

1. **Subpolynomial logarithmic absorption and Cauchy derivative control**:
   proves `log_le_rpow_div_pos`, `sq_log_le_subpoly_rpow`, `log_add_shift_le_subpoly_rpow`, and
   the uniform Cauchy integral derivative estimate `norm_deriv_LFunction_le_log_sq` bounding
   `‖deriv χ.LFunction σ‖ ≤ 128 * (Real.log D) ^ 2` near `s = 1` for nonprincipal characters of
   conductor `D ≥ 3`.
2. **Pintz's elementary real-zero spacing and Hadamard pole repulsion**:
   establishes the exact real mean-value link `real_zero_mean_value_link` for quadratic
   Dirichlet `L`-functions, deduces `pintz_real_zero_spacing` forcing `1 - β₁ ≥ c'(ε) D ^ (-ε)`
   from `‖L(1, χ)‖ ≥ c D ^ (-ε / 2)`, and proves the converse Hadamard zero-sum pole-repulsion
   estimate `hadamard_pole_repulsion_bound` together with `HadamardRepulsionScale` API.
3. **Functional-equation logarithmic derivative and simultaneous Siegel–Pintz bounds**:
   proves `odd_quad_nonvanishing_zero_one`, the exact completed-`L` reflection identity
   `odd_quad_logDeriv_zero_add_one_eq`, its norm bound `odd_quad_norm_logDeriv_sum_le`, and the
   simultaneous subpolynomial bounds `siegel_pintz_logDeriv_one_bound`,
   `siegel_pintz_simultaneous_bound`, `envelope_simultaneous_subpoly_bound`, and
   `odd_quad_subpoly_of_siegel_lower` on `L'(0, χ) / L(0, χ)`, `L'(1, χ) / L(1, χ)`, and
   `‖L'(0, χ)‖`.
4. **Concrete ground instances and sharpness**:
   constructs closed ground instances for conductors `D = 3, 4, 7, 11` and exponents
   `ε = 1 / 2, 1 / 4`, verifies their unconditional `L`-function bounds, and proves four
   hypothesis-sharpness theorems (`sharpness_hadamard_pole_without_spacing`,
   `sharpness_negative_epsilon_subpoly_fails`, `sharpness_epsilon_zero_constant_fails`, and
   `sharpness_siegel_positivity_necessary`).

## References

* C. L. Siegel, *Über die Classenzahl quadratischer Zahlkörper*, Acta Arith. 1 (1935), 83–86.
* J. Pintz, *Elementary methods in the theory of L-functions, I*, Acta Arith. 24 (1974), 541–553.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2007, Theorems 11.11 and 11.14.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace NumberTheory.Cyclotomic.SiegelPintzBound

/-! ### Part 1: Odd Quadratic Characters, Subpolynomial Coefficients, and Scale Envelopes -/

/-- Predicate asserting that `χ : DirichletCharacter ℂ D` is primitive, quadratic, and odd. -/
def IsOddQuadraticChar {D : ℕ} (χ : DirichletCharacter ℂ D) : Prop :=
  χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd

/-- Explicit subpolynomial absorption coefficient `4 / ε ^ 2` dominating `(log x) ^ 2` by
`(4 / ε ^ 2) * x ^ (ε / 2)` for `x ≥ 1` and `ε > 0`. -/
noncomputable def logSqSubpolyCoeff (ε : ℝ) : ℝ :=
  4 / ε ^ 2

/-- Pintz's explicit real-zero spacing constant `c * ε ^ 2 / (4 * B)` arising from mean-value
comparison of `L(1, χ)` with `L'(ξ, χ)`. -/
noncomputable def pintzSpacingCoeff (c B ε : ℝ) : ℝ :=
  c * ε ^ 2 / (4 * B)

/-- Hadamard zero-sum pole-repulsion constant `1 / c' + B₀ / ε` bounding `|L'(1, χ) / L(1, χ)|`
from `1 - β₁ ≥ c' * D ^ (-ε)` and a logarithmic zero-free remainder `B₀ * log D`. -/
noncomputable def hadamardQuotientCoeff (c' B₀ ε : ℝ) : ℝ :=
  1 / c' + B₀ / ε

/-- Direct Siegel–Pintz quotient constant `B * logSqSubpolyCoeff ε / c` bounding
`|L'(1, χ) / L(1, χ)| ≤ C₁(ε) * D ^ ε`. -/
noncomputable def siegelQuotientCoeff (c B ε : ℝ) : ℝ :=
  B * logSqSubpolyCoeff ε / c

/-- Universal archimedean Gamma-factor logarithmic-derivative shift constant
`‖(Γ_ℝ' / Γ_ℝ)(1) + (Γ_ℝ' / Γ_ℝ)(2)‖` in the odd functional equation. -/
noncomputable def oddGammaShiftConst : ℝ :=
  ‖logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2‖

/-- Functional-equation logarithmic shift absorption constant `1 / ε + A₀` dominating
`log x + A₀ ≤ (1 / ε + A₀) * x ^ ε` for `x ≥ 1`, `A₀ ≥ 0`, and `ε > 0`. -/
noncomputable def funcEqShiftCoeff (A₀ ε : ℝ) : ℝ :=
  1 / ε + A₀

/-- Quantitative parameter envelope for Siegel–Pintz subpolynomial bounds on an odd quadratic
Dirichlet character modulo `D`. -/
structure SiegelSubpolyEnvelope (D : ℕ) [NeZero D] where
  /-- The underlying complex Dirichlet character modulo `D`. -/
  char : DirichletCharacter ℂ D
  /-- The subpolynomial exponent `ε > 0`. -/
  exponent : ℝ
  /-- The Siegel lower-bound constant `c > 0` at exponent `ε / 2`. -/
  siegelLower : ℝ
  /-- The quadratic-logarithm derivative bound constant `B > 0`. -/
  derivScale : ℝ

/-- Admissibility predicate for a `SiegelSubpolyEnvelope`, requiring an odd primitive quadratic
character and strictly positive exponent, Siegel lower constant, and derivative scale. -/
def IsAdmissibleEnvelope {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D) : Prop :=
  IsOddQuadraticChar E.char ∧ 0 < E.exponent ∧ 0 < E.siegelLower ∧ 0 < E.derivScale

/-- Combined subpolynomial constant governing both `L'(1, χ) / L(1, χ)` and `L'(0, χ) / L(0, χ)`
for an envelope `E`. -/
noncomputable def envelopeCombinedCoeff {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D) : ℝ :=
  siegelQuotientCoeff E.siegelLower E.derivScale E.exponent +
    funcEqShiftCoeff oddGammaShiftConst E.exponent

/-- Quantitative scale parameters for Hadamard zero-sum pole repulsion near `s = 1`. -/
structure HadamardRepulsionScale (D : ℕ) [NeZero D] where
  /-- The underlying complex Dirichlet character modulo `D`. -/
  char : DirichletCharacter ℂ D
  /-- The subpolynomial exponent `ε > 0`. -/
  exponent : ℝ
  /-- Pintz's real-zero spacing constant `c' > 0` in `1 - β₁ ≥ c' * D ^ (-ε)`. -/
  spacingConst : ℝ
  /-- Logarithmic remainder scale `B₀ > 0` from non-exceptional zeros. -/
  zeroSumCoeff : ℝ

/-- Admissibility predicate for a `HadamardRepulsionScale`. -/
def IsAdmissibleRepulsion {D : ℕ} [NeZero D] (H : HadamardRepulsionScale D) : Prop :=
  IsOddQuadraticChar H.char ∧ 0 < H.exponent ∧ 0 < H.spacingConst ∧ 0 < H.zeroSumCoeff

/-- Canonical Hadamard pole-repulsion scale induced by a `SiegelSubpolyEnvelope` via Pintz's
spacing constant and zero-sum remainder coefficient `B₀`. -/
noncomputable def pintzRepulsionScale {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D)
    (B₀ : ℝ) : HadamardRepulsionScale D where
  char := E.char
  exponent := E.exponent
  spacingConst := pintzSpacingCoeff E.siegelLower E.derivScale E.exponent
  zeroSumCoeff := B₀

/-- Character projection of `pintzRepulsionScale`. -/
@[scoped simp]
theorem pintzRepulsionScale_char {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D) (B₀ : ℝ) :
    (pintzRepulsionScale E B₀).char = E.char :=
  rfl

/-- Exponent projection of `pintzRepulsionScale`. -/
@[scoped simp]
theorem pintzRepulsionScale_exponent {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D) (B₀ : ℝ) :
    (pintzRepulsionScale E B₀).exponent = E.exponent :=
  rfl

/-- Spacing-constant projection of `pintzRepulsionScale`. -/
@[scoped simp]
theorem pintzRepulsionScale_spacingConst {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D)
    (B₀ : ℝ) :
    (pintzRepulsionScale E B₀).spacingConst =
      pintzSpacingCoeff E.siegelLower E.derivScale E.exponent :=
  rfl

/-- Zero-sum remainder projection of `pintzRepulsionScale`. -/
@[scoped simp]
theorem pintzRepulsionScale_zeroSumCoeff {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D)
    (B₀ : ℝ) :
    (pintzRepulsionScale E B₀).zeroSumCoeff = B₀ :=
  rfl

/-! ### Part 2: Elementary Subpolynomial Absorption and Uniform Cauchy Derivative Bound -/

/-- For every `x > 0` and `δ > 0`, `Real.log x ≤ x ^ δ / δ`, proved directly from
`Real.add_one_le_exp`. -/
theorem log_le_rpow_div_pos (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hexp : δ * Real.log x + 1 ≤ Real.exp (δ * Real.log x) :=
    Real.add_one_le_exp (δ * Real.log x)
  have hrpow : Real.exp (δ * Real.log x) = x ^ δ := by
    rw [Real.rpow_def_of_pos hx]
    rw [mul_comm]
  rw [le_div_iff₀ hδ]
  rw [mul_comm]
  linarith

/-- Explicit subpolynomial absorption `(Real.log x) ^ 2 ≤ (4 / ε ^ 2) * x ^ (ε / 2)` for every
`x ≥ 1` and `ε > 0`. -/
theorem sq_log_le_subpoly_rpow (x ε : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) :
    (Real.log x) ^ 2 ≤ logSqSubpolyCoeff ε * x ^ (ε / 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  let u : ℝ := (ε / 2) * Real.log x
  have hu_nonneg : 0 ≤ u := mul_nonneg (by positivity) hlog_nonneg
  have hlog2_le : Real.log 2 ≤ 1 := by
    have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hhalf_exp : u ≤ Real.exp (u / 2) := by
    have h1 := Real.add_one_le_exp (u / 2 - Real.log 2)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hsq_exp : u ^ 2 ≤ x ^ (ε / 2) := by
    have hpow : u ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
      pow_le_pow_left₀ hu_nonneg hhalf_exp 2
    have hexp2 : (Real.exp (u / 2)) ^ 2 = x ^ (ε / 2) := by
      rw [sq, ← Real.exp_add, Real.rpow_def_of_pos hx_pos]
      congr 1
      dsimp only [u]
      ring
    exact hpow.trans_eq hexp2
  have hid : logSqSubpolyCoeff ε * u ^ 2 = (Real.log x) ^ 2 := by
    dsimp only [logSqSubpolyCoeff, u]
    field_simp [hε.ne']
    ring
  rw [← hid]
  have hcoeff_nonneg : 0 ≤ logSqSubpolyCoeff ε := by
    dsimp only [logSqSubpolyCoeff]
    positivity
  exact mul_le_mul_of_nonneg_left hsq_exp hcoeff_nonneg

/-- Subpolynomial absorption `Real.log x + A₀ ≤ (1 / ε + A₀) * x ^ ε` for `x ≥ 1`, `A₀ ≥ 0`,
and `ε > 0`. -/
theorem log_add_shift_le_subpoly_rpow (x A₀ ε : ℝ) (hx : 1 ≤ x) (hA₀ : 0 ≤ A₀) (hε : 0 < ε) :
    Real.log x + A₀ ≤ funcEqShiftCoeff A₀ ε * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log x ≤ x ^ ε / ε := log_le_rpow_div_pos x ε hx_pos hε
  have hrpow1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hmul : A₀ ≤ A₀ * x ^ ε := le_mul_of_one_le_right hA₀ hrpow1
  have hexpand : funcEqShiftCoeff A₀ ε * x ^ ε = x ^ ε / ε + A₀ * x ^ ε := by
    dsimp only [funcEqShiftCoeff]
    ring
  rw [hexpand]
  linarith

/-- Partial-summation strip bound `‖L(z, χ)‖ ≤ 8 * (1 + log D)` near `s = 1` for nonprincipal
characters modulo `D ≥ 2`. -/
private theorem norm_LFunction_le_eight_one_add_log {D : ℕ} [NeZero D] (hD : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} (hχ : χ ≠ 1) {z : ℂ}
    (hre : 1 - 1 / (2 * (1 + Real.log (D : ℝ))) ≤ z.re) (hnorm : ‖z‖ ≤ 2) :
    ‖χ.LFunction z‖ ≤ 8 * (1 + Real.log (D : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_pos : (0 : ℝ) < D := by linarith
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  let L : ℝ := 1 + Real.log (D : ℝ)
  have hL1 : 1 ≤ L := by linarith [show L = 1 + Real.log (D : ℝ) from rfl]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hre_half : 1 / 2 ≤ z.re := by
    have h1 : 1 / (2 * L) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hz_pos : 0 < z.re := by linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, χ k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨D, Eventually.of_forall fun n ↦ ?_⟩
    simpa using χ.norm_sum_Icc_le_level hχ n
  have hint : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun n ↦ χ n) hO hz_pos
  have hsplit : Ioi (1 : ℝ) = Ioc (1 : ℝ) (D : ℝ) ∪ Ioi (D : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hD1).symm
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioc (1 : ℝ) D) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) (Ioi (D : ℝ)) :=
    hint.mono_set (Set.Ioi_subset_Ioi hD1)
  have hD_pow : (D : ℝ) ^ (1 - z.re) ≤ 2 := by
    have hexp_le : (1 - z.re) * Real.log (D : ℝ) ≤ 1 / 2 := by
      have h1 : 1 - z.re ≤ 1 / (2 * L) := by linarith
      have h2 : (1 - z.re) * Real.log (D : ℝ) ≤ (1 / (2 * L)) * Real.log (D : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hlogD_nonneg
      have h3 : (1 / (2 * L)) * Real.log (D : ℝ) ≤ 1 / 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        dsimp only [L]
        linarith
      exact h2.trans h3
    calc (D : ℝ) ^ (1 - z.re) = Real.exp (Real.log (D : ℝ) * (1 - z.re)) :=
          Real.rpow_def_of_pos hD_pos _
      _ = Real.exp ((1 - z.re) * Real.log (D : ℝ)) := by ring_nf
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
            linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hbound1 :
      ‖∫ t in Ioc (1 : ℝ) D, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        2 * Real.log (D : ℝ) := by
    have hinv_int : IntegrableOn (fun t : ℝ ↦ 2 * t⁻¹) (Ioc (1 : ℝ) D) :=
      ((continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hD1] at hx
        exact (by linarith [hx.1] : x ≠ 0)).intervalIntegrable).1.const_mul 2
    have hle1 : ‖∫ t in Ioc (1 : ℝ) D,
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Ioc (1 : ℝ) D, 2 * t⁻¹ := by
      refine norm_integral_le_of_norm_le hinv_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤ t := by
        calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖
            ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ χ.norm_le_one k
          _ = (⌊t⌋₊ : ℝ) := by simp
          _ ≤ t := Nat.floor_le ht_pos.le
      have hcpow : ‖(t : ℂ) ^ (-(z + 1))‖ = t ^ (-(z.re + 1)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp
      have ht_pow : t * t ^ (-(z.re + 1)) = t ^ (1 - z.re) * t⁻¹ := by
        calc t * t ^ (-(z.re + 1))
            = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) := by rw [Real.rpow_one]
          _ = t ^ (1 + -(z.re + 1)) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ ((1 - z.re) + (-1 : ℝ)) := congrArg (t ^ ·) (by ring)
          _ = t ^ (1 - z.re) * t ^ (-1 : ℝ) := Real.rpow_add ht_pos _ _
          _ = t ^ (1 - z.re) * t⁻¹ := by rw [Real.rpow_neg_one]
      have ht_pow_le : t ^ (1 - z.re) ≤ 2 := by
        by_cases h1z : 0 ≤ 1 - z.re
        · exact (Real.rpow_le_rpow ht_pos.le ht.2 h1z).trans hD_pow
        · push Not at h1z
          have hle1' : t ^ (1 - z.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ht.1.le h1z.le
          linarith
      rw [norm_mul, hcpow]
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ * t ^ (-(z.re + 1))
          ≤ t * t ^ (-(z.re + 1)) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (1 - z.re) * t⁻¹ := ht_pow
        _ ≤ 2 * t⁻¹ := mul_le_mul_of_nonneg_right ht_pow_le (inv_nonneg.mpr ht_pos.le)
    have heval1 : ∫ t in Ioc (1 : ℝ) D, 2 * t⁻¹ = 2 * Real.log (D : ℝ) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hD1,
        integral_inv_of_pos zero_lt_one hD_pos, div_one]
    exact hle1.trans_eq heval1
  have hbound2 :
      ‖∫ t in Ioi (D : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤ 4 := by
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ (D : ℝ) * t ^ (-(z.re + 1))) (Ioi (D : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) hD_pos).const_mul _
    have hle2 : ‖∫ t in Ioi (D : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Ioi (D : ℝ), (D : ℝ) * t ^ (-(z.re + 1)) := by
      refine norm_integral_le_of_norm_le hrpow_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hD_pos.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hχ _)
        (Real.rpow_nonneg ht_pos.le _)
    have heval2 : ∫ t in Ioi (D : ℝ), (D : ℝ) * t ^ (-(z.re + 1)) =
        (D : ℝ) ^ (1 - z.re) / z.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) hD_pos]
      have hexp : -(z.re + 1) + 1 = -z.re := by ring
      rw [hexp, mul_div_assoc', mul_neg, neg_div_neg_eq]
      congr 1
      calc (D : ℝ) * (D : ℝ) ^ (-z.re)
          = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-z.re) := by rw [Real.rpow_one]
        _ = (D : ℝ) ^ (1 + -z.re) := (Real.rpow_add hD_pos _ _).symm
        _ = (D : ℝ) ^ (1 - z.re) := by rw [sub_eq_add_neg]
    have hdiv_le : (D : ℝ) ^ (1 - z.re) / z.re ≤ 4 := by
      rw [div_le_iff₀ hz_pos]
      linarith
    exact (hle2.trans_eq heval2).trans hdiv_le
  rw [χ.LFunction_eq_mul_integral hχ hz_pos, hsplit,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2, norm_mul]
  have hsum_norm : ‖(∫ t in Ioc (1 : ℝ) D,
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) +
      ∫ t in Ioi (D : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖ ≤
      2 * Real.log (D : ℝ) + 4 :=
    (norm_add_le _ _).trans (add_le_add hbound1 hbound2)
  calc ‖z‖ * ‖(∫ t in Ioc (1 : ℝ) D,
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))) +
        ∫ t in Ioi (D : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))‖
      ≤ 2 * (2 * Real.log (D : ℝ) + 4) :=
        mul_le_mul hnorm hsum_norm (norm_nonneg _) (by norm_num)
    _ ≤ 8 * (1 + Real.log (D : ℝ)) := by linarith

/-- Uniform Cauchy derivative bound `‖deriv χ.LFunction σ‖ ≤ 128 * (Real.log D) ^ 2` for every
level `D ≥ 3`, nonprincipal character `χ : DirichletCharacter ℂ D`, and real
`σ ∈ [1 - 1 / (4 * (1 + Real.log D)), 1]`. -/
theorem norm_deriv_LFunction_le_log_sq (D : ℕ) [NeZero D] (hD : 3 ≤ D)
    (χ : DirichletCharacter ℂ D) (hχ : χ ≠ 1) (σ : ℝ)
    (hlo : 1 - 1 / (4 * (1 + Real.log (D : ℝ))) ≤ σ) (hhi : σ ≤ 1) :
    ‖deriv χ.LFunction (σ : ℂ)‖ ≤ 128 * (Real.log (D : ℝ)) ^ 2 := by
  have hD2 : 2 ≤ D := by omega
  have hD3_real : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1_le_log : 1 ≤ Real.log (D : ℝ) := by
    have hexp_lt : Real.exp 1 ≤ (D : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at hlog
  let L : ℝ := 1 + Real.log (D : ℝ)
  have hL1 : 1 ≤ L := by linarith [show L = 1 + Real.log (D : ℝ) from rfl]
  let r : ℝ := 1 / (4 * L)
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  have hr_le : r ≤ 1 / 4 := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hdiff : DiffContOnCl ℂ χ.LFunction (ball (σ : ℂ) r) :=
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
  have hsph : ∀ z ∈ sphere (σ : ℂ) r, ‖χ.LFunction z‖ ≤ 8 * L := by
    intro z hz
    have hzn : ‖z - (σ : ℂ)‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    have hre : 1 - 1 / (2 * L) ≤ z.re := by
      have h1 : |(z - (σ : ℂ)).re| ≤ r := hzn ▸ Complex.abs_re_le_norm (z - (σ : ℂ))
      have h2 := neg_le_of_abs_le h1
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      have h3 : 2 * r = 1 / (2 * L) := by
        dsimp only [r]
        field_simp
        ring
      linarith
    have hnorm : ‖z‖ ≤ 2 := by
      have hσ_norm : ‖(σ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact hhi
      calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [hzn]
    exact norm_LFunction_le_eight_one_add_log hD2 hχ hre hnorm
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hsph
  have hcalc : 8 * L / r = 32 * L ^ 2 := by
    dsimp only [r]
    field_simp [show L ≠ 0 by linarith]
    ring
  rw [hcalc] at hbound
  have hL_le : L ≤ 2 * Real.log (D : ℝ) := by linarith
  have hL_sq : L ^ 2 ≤ 4 * (Real.log (D : ℝ)) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ L) hL_le 2]
  linarith

/-! ### Part 3: Pintz's Real-Zero Spacing and Hadamard Pole Repulsion -/

private theorem inv_eq_self_of_isQuadratic {D : ℕ} {χ : DirichletCharacter ℂ D}
    (hquad : χ.IsQuadratic) : χ⁻¹ = χ := by
  have hsq : χ ^ 2 = 1 := MulChar.isQuadratic_iff_sq_eq_one.mp hquad
  rw [sq, mul_eq_one_iff_eq_inv] at hsq
  exact hsq.symm

/-- Exact Lagrange mean-value link for real zeros of quadratic Dirichlet `L`-functions: if
`χ : DirichletCharacter ℂ D` is quadratic and nonprincipal and `L(β₁, χ) = 0` with
`β₁ ∈ (0, 1)`, there exists `ξ ∈ (β₁, 1)` with `L(1, χ) = (1 - β₁) * L'(ξ, χ)`. -/
theorem real_zero_mean_value_link (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D)
    (hquad : χ.IsQuadratic) (hχ : χ ≠ 1) (β₁ : ℝ) (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzero : χ.LFunction (β₁ : ℂ) = 0) :
    ∃ ξ : ℝ, β₁ < ξ ∧ ξ < 1 ∧
      χ.LFunction 1 = ((1 - β₁ : ℝ) : ℂ) * deriv χ.LFunction (ξ : ℂ) := by
  have hinv : χ⁻¹ = χ := inv_eq_self_of_isQuadratic hquad
  have him_zero : ∀ t : ℝ, (χ.LFunction (t : ℂ)).im = 0 := by
    intro t
    have hconj := χ.LFunction_inv_conj (s := (t : ℂ)) (Or.inr hχ)
    rw [hinv, Complex.conj_ofReal] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  let g : ℝ → ℝ := fun t ↦ (χ.LFunction (t : ℂ)).re
  let g' : ℝ → ℝ := fun t ↦ (deriv χ.LFunction (t : ℂ)).re
  have hc_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ χ.LFunction (x : ℂ)) (deriv χ.LFunction (t : ℂ)) t := by
    intro t
    simpa using (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt.comp_ofReal
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
  have hderiv_im : ∀ t : ℝ, (deriv χ.LFunction (t : ℂ)).im = 0 := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ ↦ (χ.LFunction (x : ℂ)).im)
        (deriv χ.LFunction (t : ℂ)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    have hfun : (fun x : ℝ ↦ (χ.LFunction (x : ℂ)).im) = fun _ : ℝ ↦ (0 : ℝ) :=
      funext him_zero
    rw [hfun] at hd1
    exact hd1.unique hd0
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hβ1
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  have hgβ : g β₁ = 0 := by simp [g, hzero]
  have h1mβ : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hg1 : g 1 = (1 - β₁) * g' ξ := by
    rw [hgβ, sub_zero, eq_div_iff h1mβ] at hslope
    linarith
  have hderiv_im_ξ : (deriv χ.LFunction (ξ : ℂ)).im = 0 := by
    have hξ_pos : 0 < ξ := hβ0.trans hξ.1
    have h := hderiv_im |ξ|
    rwa [abs_of_pos hξ_pos] at h
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa [g, g'] using hg1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, him_zero 1, hderiv_im_ξ, mul_zero]

/-- Pintz's elementary real-zero spacing theorem: if `L(β₁, χ) = 0` with `β₁ ∈ (0, 1)`,
`‖L(1, χ)‖ ≥ c * D ^ (-ε / 2)`, and `‖L'(ξ, χ)‖ ≤ B * (log D) ^ 2` on `[β₁, 1]`, then
`1 - β₁ ≥ pintzSpacingCoeff c B ε * D ^ (-ε)`. -/
theorem pintz_real_zero_spacing (D : ℕ) [NeZero D] (hD : 3 ≤ D) (χ : DirichletCharacter ℂ D)
    (hχ : χ ≠ 1) (ε c B β₁ : ℝ) (hε : 0 < ε) (hc : 0 < c) (hB : 0 < B) (hβ0 : 0 < β₁)
    (hβ1 : β₁ < 1) (hzero : χ.LFunction (β₁ : ℂ) = 0)
    (hsiegel : c * (D : ℝ) ^ (-(ε / 2)) ≤ ‖χ.LFunction 1‖)
    (hderiv : ∀ ξ : ℝ, β₁ ≤ ξ → ξ ≤ 1 → ‖deriv χ.LFunction (ξ : ℂ)‖ ≤ B * (Real.log (D : ℝ)) ^ 2) :
    pintzSpacingCoeff c B ε * (D : ℝ) ^ (-ε) ≤ 1 - β₁ := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hM : ∀ t ∈ Icc β₁ 1,
      ‖deriv (fun x : ℝ ↦ χ.LFunction (x : ℂ)) t‖ ≤ B * (Real.log (D : ℝ)) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := hβ0.trans_le ht.1
    have hhd : HasDerivAt (fun x : ℝ ↦ χ.LFunction (x : ℂ)) (deriv χ.LFunction (t : ℂ)) t := by
      simpa using (DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt.comp_ofReal
    rw [hhd.deriv]
    have hlo : β₁ ≤ |t| := by
      rw [abs_of_pos ht_pos]
      exact ht.1
    have hhi : |t| ≤ 1 := by
      rw [abs_of_pos ht_pos]
      exact ht.2
    have hbd := hderiv |t| hlo hhi
    rwa [abs_of_pos ht_pos] at hbd
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc β₁ 1)
    (fun t _ ↦
      ((DirichletCharacter.differentiable_LFunction hχ (t : ℂ)).hasDerivAt.comp_ofReal
        ).differentiableAt)
    hM (convex_Icc β₁ 1) (left_mem_Icc.mpr hβ1.le) (right_mem_Icc.mpr hβ1.le)
  rw [Complex.ofReal_one, hzero, sub_zero, Real.norm_eq_abs, abs_of_pos (by linarith)] at hmvt
  have hsq_log : (Real.log (D : ℝ)) ^ 2 ≤ logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) :=
    sq_log_le_subpoly_rpow (D : ℝ) ε hD1 hε
  have hprod_ub : ‖χ.LFunction 1‖ ≤
      (B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2)) * (1 - β₁) := by
    have h1 : B * (Real.log (D : ℝ)) ^ 2 ≤ B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_log hB.le
      linarith
    exact hmvt.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hcomb : c * (D : ℝ) ^ (-(ε / 2)) ≤
      (B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2)) * (1 - β₁) :=
    hsiegel.trans hprod_ub
  have hden_pos : 0 < B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) := by
    dsimp only [logSqSubpolyCoeff]
    positivity
  have hdiv : (c * (D : ℝ) ^ (-(ε / 2))) / (B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2)) ≤
      1 - β₁ :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have halg : (c * (D : ℝ) ^ (-(ε / 2))) / (B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2)) =
      pintzSpacingCoeff c B ε * (D : ℝ) ^ (-ε) := by
    rw [mul_div_mul_comm, ← Real.rpow_sub hD_pos]
    have hexp : -(ε / 2) - ε / 2 = -ε := by ring
    rw [hexp]
    congr 1
    dsimp only [logSqSubpolyCoeff, pintzSpacingCoeff]
    field_simp [hε.ne', hB.ne']
  rwa [halg] at hdiv

/-- Hadamard zero-sum pole-repulsion bound near `s = 1`: when the logarithmic derivative of
`L(s, χ)` at `s = 1` differs from `-(1 - β₁)⁻¹` by at most `B₀ * log D` and Pintz's spacing
`1 - β₁ ≥ c' * D ^ (-ε)` holds, we have `‖L'(1, χ) / L(1, χ)‖ ≤ (1 / c' + B₀ / ε) * D ^ ε`. -/
theorem hadamard_pole_repulsion_bound (D : ℕ) [NeZero D] (hD : 3 ≤ D) (χ : DirichletCharacter ℂ D)
    (hχ : χ ≠ 1) (ε c' B₀ β₁ : ℝ) (hε : 0 < ε) (hc' : 0 < c') (hB₀ : 0 ≤ B₀) (hβ1 : β₁ < 1)
    (hhad : ‖deriv χ.LFunction 1 / χ.LFunction 1 + ((1 - β₁ : ℝ) : ℂ)⁻¹‖ ≤
      B₀ * Real.log (D : ℝ))
    (hspac : c' * (D : ℝ) ^ (-ε) ≤ 1 - β₁) :
    χ.LFunction 1 ≠ 0 ∧
      ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤ hadamardQuotientCoeff c' B₀ ε * (D : ℝ) ^ ε := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have h1mβ_pos : 0 < 1 - β₁ := by linarith
  have hinv_le : (1 - β₁)⁻¹ ≤ (1 / c') * (D : ℝ) ^ ε := by
    have hlow_pos : 0 < c' * (D : ℝ) ^ (-ε) := by positivity
    have hinv := inv_anti₀ hlow_pos hspac
    have heq : (c' * (D : ℝ) ^ (-ε))⁻¹ = (1 / c') * (D : ℝ) ^ ε := by
      rw [mul_inv, Real.rpow_neg hD_pos.le, inv_inv, one_div]
    rwa [heq] at hinv
  have hlog_le : B₀ * Real.log (D : ℝ) ≤ (B₀ / ε) * (D : ℝ) ^ ε := by
    have h1 := mul_le_mul_of_nonneg_left (log_le_rpow_div_pos (D : ℝ) ε hD_pos hε) hB₀
    calc B₀ * Real.log (D : ℝ) ≤ B₀ * ((D : ℝ) ^ ε / ε) := h1
      _ = (B₀ / ε) * (D : ℝ) ^ ε := by ring
  have hpole_norm : ‖((1 - β₁ : ℝ) : ℂ)⁻¹‖ = (1 - β₁)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h1mβ_pos.le]
  have htri : ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
      ‖deriv χ.LFunction 1 / χ.LFunction 1 + ((1 - β₁ : ℝ) : ℂ)⁻¹‖ +
        ‖((1 - β₁ : ℝ) : ℂ)⁻¹‖ := by
    calc ‖deriv χ.LFunction 1 / χ.LFunction 1‖
        = ‖(deriv χ.LFunction 1 / χ.LFunction 1 + ((1 - β₁ : ℝ) : ℂ)⁻¹) -
            ((1 - β₁ : ℝ) : ℂ)⁻¹‖ := by ring_nf
      _ ≤ ‖deriv χ.LFunction 1 / χ.LFunction 1 + ((1 - β₁ : ℝ) : ℂ)⁻¹‖ +
            ‖((1 - β₁ : ℝ) : ℂ)⁻¹‖ := norm_sub_le _ _
  refine ⟨DirichletCharacter.LFunction_apply_one_ne_zero hχ, ?_⟩
  rw [hpole_norm] at htri
  have hsum : hadamardQuotientCoeff c' B₀ ε * (D : ℝ) ^ ε =
      (1 / c') * (D : ℝ) ^ ε + (B₀ / ε) * (D : ℝ) ^ ε := by
    dsimp only [hadamardQuotientCoeff]
    ring
  rw [hsum]
  linarith

/-- Any admissible `SiegelSubpolyEnvelope` and positive zero-sum constant `B₀ > 0` induce an
admissible `HadamardRepulsionScale` via `pintzRepulsionScale`. -/
theorem isAdmissibleRepulsion_pintz (D : ℕ) [NeZero D] (E : SiegelSubpolyEnvelope D)
    (hE : IsAdmissibleEnvelope E) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    IsAdmissibleRepulsion (pintzRepulsionScale E B₀) := by
  rcases hE with ⟨hchar, hε, hc, hB⟩
  refine ⟨hchar, hε, ?_, hB₀⟩
  dsimp only [pintzRepulsionScale, pintzSpacingCoeff]
  positivity

private theorem ne_one_and_three_le_of_odd {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}
    (ho : χ.Odd) : χ ≠ 1 ∧ 3 ≤ D := by
  have hne : χ ≠ 1 := by
    intro h1
    have hval : χ (-1) = 1 := by
      rw [h1]
      exact MulChar.one_apply isUnit_one.neg
    rw [ho] at hval
    norm_num at hval
  refine ⟨hne, ?_⟩
  by_contra hlt
  have hD0 : D ≠ 0 := NeZero.ne D
  have hcases : D = 1 ∨ D = 2 := by omega
  rcases hcases with rfl | rfl
  · have hneg1 : (-1 : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
    have hval : χ (-1) = 1 := by rw [hneg1, map_one]
    rw [ho] at hval
    norm_num at hval
  · have hneg1 : (-1 : ZMod 2) = (1 : ZMod 2) := by
      apply add_right_cancel (b := (1 : ZMod 2))
      rw [neg_add_cancel]
      have h2 : (1 : ZMod 2) + 1 = ((2 : ℕ) : ZMod 2) := by norm_num
      rw [h2, ZMod.natCast_self]
    have hval : χ (-1) = 1 := by rw [hneg1, map_one]
    rw [ho] at hval
    norm_num at hval

/-- Pole-repulsion logarithmic-derivative bound packaged over an admissible
`HadamardRepulsionScale`. -/
theorem repulsionScale_logDeriv_one_le (D : ℕ) [NeZero D] (H : HadamardRepulsionScale D)
    (hH : IsAdmissibleRepulsion H) (β₁ : ℝ) (hβ1 : β₁ < 1)
    (hhad : ‖deriv H.char.LFunction 1 / H.char.LFunction 1 + ((1 - β₁ : ℝ) : ℂ)⁻¹‖ ≤
      H.zeroSumCoeff * Real.log (D : ℝ))
    (hspac : H.spacingConst * (D : ℝ) ^ (-H.exponent) ≤ 1 - β₁) :
    3 ≤ D ∧ H.char.LFunction 1 ≠ 0 ∧
      ‖deriv H.char.LFunction 1 / H.char.LFunction 1‖ ≤
        hadamardQuotientCoeff H.spacingConst H.zeroSumCoeff H.exponent *
          (D : ℝ) ^ H.exponent := by
  rcases hH with ⟨⟨_, _, ho⟩, hε, hc', hB₀⟩
  obtain ⟨hne, hD3⟩ := ne_one_and_three_le_of_odd ho
  obtain ⟨hL1, hbd⟩ :=
    hadamard_pole_repulsion_bound D hD3 H.char hne H.exponent H.spacingConst H.zeroSumCoeff β₁
      hε hc' hB₀.le hβ1 hhad hspac
  exact ⟨hD3, hL1, hbd⟩

/-! ### Part 4: Functional Equation Reflection and Simultaneous Siegel–Pintz Bounds -/

/-- Every primitive odd quadratic character modulo `D` satisfies `3 ≤ D`, `χ ≠ 1`,
`L(0, χ) ≠ 0`, and `L(1, χ) ≠ 0`. -/
theorem odd_quad_nonvanishing_zero_one (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D)
    (hχ : IsOddQuadraticChar χ) :
    3 ≤ D ∧ χ ≠ 1 ∧ χ.LFunction 0 ≠ 0 ∧ χ.LFunction 1 ≠ 0 := by
  rcases hχ with ⟨hprim, _, ho⟩
  obtain ⟨hne, hD3⟩ := ne_one_and_three_le_of_odd ho
  have hL1 : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hne
  have hL0 : χ.LFunction 0 ≠ 0 := by
    intro h0
    have hγ := (DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hprim
      (by simp : (0 : ℂ).re ≤ 0)).mp h0
    obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd ho).mp hγ.1
    have hre : ((0 : ℂ) + 1).re = (-(2 * (n : ℂ))).re := congrArg Complex.re hn
    simp only [zero_add, Complex.one_re, Complex.neg_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    have h2 : (2 : ℂ).re = 2 := by norm_num
    rw [h2] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hD3, hne, hL0, hL1⟩

/-- Exact functional-equation logarithmic-derivative identity at `s = 0` and `s = 1` for any
primitive odd quadratic Dirichlet character modulo `D`:
`L'(0, χ) / L(0, χ) + L'(1, χ) / L(1, χ) = -log D - ((Γ_ℝ' / Γ_ℝ)(1) + (Γ_ℝ' / Γ_ℝ)(2))`. -/
theorem odd_quad_logDeriv_zero_add_one_eq (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D)
    (hχ : IsOddQuadraticChar χ) :
    deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1 =
      -(Real.log (D : ℝ) : ℂ) - (logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2) := by
  obtain ⟨hD3, hne, hL0, hL1⟩ := odd_quad_nonvanishing_zero_one D χ hχ
  rcases hχ with ⟨hprim, hquad, ho⟩
  have hD1 : D ≠ 1 := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_cne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hinv : χ⁻¹ = χ := inv_eq_self_of_isQuadratic hquad
  -- Step 1: Decompose `logDeriv χ.completedLFunction 1`.
  have hcomp1 : logDeriv χ.completedLFunction 1 =
      logDeriv Complex.Gammaℝ 2 + logDeriv χ.LFunction 1 := by
    rw [χ.logDeriv_completedLFunction (by norm_num : 0 < (1 : ℂ).re) (Or.inr hne) hL1,
      ho.logDeriv_gammaFactor 1]
    norm_num
  -- Step 2: Decompose `logDeriv χ.completedLFunction 0` on `Re(z) > -1 / 2`.
  have hcomp0 : logDeriv χ.completedLFunction 0 =
      logDeriv Complex.Gammaℝ 1 + logDeriv χ.LFunction 0 := by
    have hnhds : χ.completedLFunction =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ Complex.Gammaℝ (z + 1) * χ.LFunction z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (-1 / 2 : ℝ) < (0 : ℂ).re)] with z hz
      have hz1_pos : 0 < (z + 1).re := by
        have hre : (-1 / 2 : ℝ) < z.re := hz
        simp only [Complex.add_re, Complex.one_re]
        linarith
      have hGne : Complex.Gammaℝ (z + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hz1_pos
      have hdiv := χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hD1)
      rw [ho.gammaFactor_def] at hdiv
      rw [hdiv, mul_div_cancel₀ _ hGne]
    have hG1_ne : Complex.Gammaℝ 1 ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num : 0 < (1 : ℂ).re)
    have hG1_diff : DifferentiableAt ℂ Complex.Gammaℝ 1 := by
      have ha := (Complex.differentiable_Gammaℝ_inv.analyticAt 1).inv (inv_ne_zero hG1_ne)
      rw [show (fun w ↦ (Complex.Gammaℝ w)⁻¹)⁻¹ = Complex.Gammaℝ from
        funext fun w ↦ inv_inv _] at ha
      exact ha.differentiableAt
    have hG_shift_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ (z + 1)) 0 := by
      have h1 : DifferentiableAt ℂ Complex.Gammaℝ ((0 : ℂ) + 1) := by rwa [zero_add]
      exact h1.comp 0 (differentiableAt_id.add_const 1)
    rw [(logDeriv_congr_nhds hnhds).eq_of_nhds,
      logDeriv_fun_mul (f := fun z : ℂ ↦ Complex.Gammaℝ (z + 1)) (g := χ.LFunction) 0
        (by rwa [zero_add]) hL0 hG_shift_diff
        (DirichletCharacter.differentiable_LFunction hne 0)]
    have hshift : logDeriv (fun z : ℂ ↦ Complex.Gammaℝ (z + 1)) 0 =
        logDeriv Complex.Gammaℝ 1 := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const, zero_add]
    rw [hshift]
  -- Step 3: Differentiate the completed functional equation logarithmically at `s = 1`.
  have hfe_fun : (fun s : ℂ ↦ χ.completedLFunction (1 - s)) =
      fun s : ℂ ↦ χ.rootNumber * ((D : ℂ) ^ (s - 1 / 2) * χ.completedLFunction s) := by
    ext s
    rw [hprim.completedLFunction_one_sub s, hinv]
    ring
  have hlhs : logDeriv (fun s : ℂ ↦ χ.completedLFunction (1 - s)) 1 =
      -logDeriv χ.completedLFunction 0 := by
    have hcomp := logDeriv_comp (f := χ.completedLFunction) (g := fun s : ℂ ↦ 1 - s) (x := 1)
      (DirichletCharacter.differentiable_completedLFunction hne (1 - 1))
      (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id)
    have hder : deriv (fun s : ℂ ↦ (1 : ℂ) - s) 1 = -1 := by
      have hd : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) ((0 : ℂ) - 1) 1 :=
        (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
      rw [hd.deriv]
      norm_num
    change logDeriv (χ.completedLFunction ∘ fun s : ℂ ↦ 1 - s) 1 = _
    rw [hcomp, sub_self, hder]
    ring
  have hpow_eq : (fun s : ℂ ↦ (D : ℂ) ^ (s - 1 / 2)) =
      fun s : ℂ ↦ Complex.exp (Complex.log (D : ℂ) * (s - 1 / 2)) := by
    ext s
    rw [Complex.cpow_def_of_ne_zero hD_cne]
  have hpow_hd : HasDerivAt (fun s : ℂ ↦ (D : ℂ) ^ (s - 1 / 2))
      (Complex.log (D : ℂ) * Complex.exp (Complex.log (D : ℂ) * ((1 : ℂ) - 1 / 2))) 1 := by
    rw [hpow_eq]
    have hlin : HasDerivAt (fun s : ℂ ↦ Complex.log (D : ℂ) * (s - 1 / 2))
        (Complex.log (D : ℂ) * 1) 1 :=
      ((hasDerivAt_id (1 : ℂ)).sub_const (1 / 2 : ℂ)).const_mul (Complex.log (D : ℂ))
    rw [mul_one] at hlin
    simpa [mul_comm] using hlin.cexp
  have hpow_ne : (D : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hD_cne]
    exact Complex.exp_ne_zero _
  have hpow_ld : logDeriv (fun s : ℂ ↦ (D : ℂ) ^ (s - 1 / 2)) 1 = (Real.log (D : ℝ) : ℂ) := by
    rw [logDeriv_apply, hpow_hd.deriv, Complex.cpow_def_of_ne_zero hD_cne,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hD_pos.le]
  have hΛ1_ne : χ.completedLFunction 1 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re (χ := χ) (s := 1)
      (Or.inl hne) (by norm_num)
  have hrhs : logDeriv
      (fun s : ℂ ↦ χ.rootNumber * ((D : ℂ) ^ (s - 1 / 2) * χ.completedLFunction s)) 1 =
      (Real.log (D : ℝ) : ℂ) + logDeriv χ.completedLFunction 1 := by
    rw [logDeriv_const_mul 1 χ.rootNumber (DirichletCharacter.rootNumber_ne_zero hprim),
      logDeriv_fun_mul (f := fun s : ℂ ↦ (D : ℂ) ^ (s - 1 / 2)) (g := χ.completedLFunction) 1
        hpow_ne hΛ1_ne hpow_hd.differentiableAt
        (DirichletCharacter.differentiable_completedLFunction hne 1), hpow_ld]
  have hfe_ld : -logDeriv χ.completedLFunction 0 =
      (Real.log (D : ℝ) : ℂ) + logDeriv χ.completedLFunction 1 := by
    rw [← hlhs, hfe_fun, hrhs]
  rw [hcomp0, hcomp1] at hfe_ld
  simp only [logDeriv_apply] at hfe_ld ⊢
  linear_combination -hfe_ld

/-- Unconditional functional-equation norm bound on the sum of logarithmic derivatives at `0` and
`1` for any primitive odd quadratic character modulo `D`:
`‖L'(0, χ) / L(0, χ) + L'(1, χ) / L(1, χ)‖ ≤ log D + oddGammaShiftConst`. -/
theorem odd_quad_norm_logDeriv_sum_le (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D)
    (hχ : IsOddQuadraticChar χ) :
    ‖deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
      Real.log (D : ℝ) + oddGammaShiftConst := by
  obtain ⟨hD3, _, _, _⟩ := odd_quad_nonvanishing_zero_one D χ hχ
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hlog_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  rw [odd_quad_logDeriv_zero_add_one_eq D χ hχ]
  calc ‖-(Real.log (D : ℝ) : ℂ) - (logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2)‖
      = ‖(Real.log (D : ℝ) : ℂ) + (logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2)‖ := by
        rw [← norm_neg]
        ring_nf
    _ ≤ ‖(Real.log (D : ℝ) : ℂ)‖ +
          ‖logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2‖ := norm_add_le _ _
    _ = Real.log (D : ℝ) + oddGammaShiftConst := by
        rw [Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
        rfl

/-- Direct Siegel–Pintz subpolynomial bound at `s = 1`: from `‖L(1, χ)‖ ≥ c * D ^ (-ε / 2)` and
`‖L'(1, χ)‖ ≤ B * (log D) ^ 2` (`D ≥ 3`, `ε > 0`, `c > 0`, `B > 0`), one obtains `L(1, χ) ≠ 0`
and `‖L'(1, χ) / L(1, χ)‖ ≤ siegelQuotientCoeff c B ε * D ^ ε`. -/
theorem siegel_pintz_logDeriv_one_bound (D : ℕ) [NeZero D] (hD : 3 ≤ D)
    (χ : DirichletCharacter ℂ D) (ε c B : ℝ) (hε : 0 < ε) (hc : 0 < c) (hB : 0 < B)
    (hsiegel : c * (D : ℝ) ^ (-(ε / 2)) ≤ ‖χ.LFunction 1‖)
    (hderiv : ‖deriv χ.LFunction 1‖ ≤ B * (Real.log (D : ℝ)) ^ 2) :
    χ.LFunction 1 ≠ 0 ∧
      ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤ siegelQuotientCoeff c B ε * (D : ℝ) ^ ε := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hlow_pos : 0 < c * (D : ℝ) ^ (-(ε / 2)) := by positivity
  have hL1_pos : 0 < ‖χ.LFunction 1‖ := hlow_pos.trans_le hsiegel
  have hL1_ne : χ.LFunction 1 ≠ 0 := norm_pos_iff.mp hL1_pos
  have hsq_log : (Real.log (D : ℝ)) ^ 2 ≤ logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) :=
    sq_log_le_subpoly_rpow (D : ℝ) ε hD1 hε
  have hnum_le : ‖deriv χ.LFunction 1‖ ≤ B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq_log hB.le
    linarith
  have hnum_nonneg : 0 ≤ B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2) := by
    dsimp only [logSqSubpolyCoeff]
    positivity
  refine ⟨hL1_ne, ?_⟩
  rw [norm_div]
  calc ‖deriv χ.LFunction 1‖ / ‖χ.LFunction 1‖
      ≤ (B * logSqSubpolyCoeff ε * (D : ℝ) ^ (ε / 2)) / (c * (D : ℝ) ^ (-(ε / 2))) :=
        div_le_div₀ hnum_nonneg hnum_le hlow_pos hsiegel
    _ = siegelQuotientCoeff c B ε * (D : ℝ) ^ ε := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hD_pos]
        have hexp : ε / 2 - -(ε / 2) = ε := by ring
        rw [hexp]
        rfl

/-- Simultaneous Siegel–Pintz subpolynomial bounds at `s = 0` and `s = 1` together with
subpolynomial Stickelberger derivative growth `‖L'(0, χ)‖ ≤ ‖L(0, χ)‖ * C(ε) * D ^ ε`. -/
theorem siegel_pintz_simultaneous_bound (D : ℕ) [NeZero D] (hD : 3 ≤ D)
    (χ : DirichletCharacter ℂ D) (hL0 : χ.LFunction 0 ≠ 0) (ε c B A₀ : ℝ) (hε : 0 < ε)
    (hc : 0 < c) (hB : 0 < B) (hA₀ : 0 ≤ A₀)
    (hsiegel : c * (D : ℝ) ^ (-(ε / 2)) ≤ ‖χ.LFunction 1‖)
    (hderiv : ‖deriv χ.LFunction 1‖ ≤ B * (Real.log (D : ℝ)) ^ 2)
    (hfe : ‖deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
      Real.log (D : ℝ) + A₀) :
    ‖deriv χ.LFunction 0 / χ.LFunction 0‖ ≤
        (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε ∧
      ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
        (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε ∧
      ‖deriv χ.LFunction 0‖ ≤
        ‖χ.LFunction 0‖ *
          ((siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  obtain ⟨_, hbd1⟩ := siegel_pintz_logDeriv_one_bound D hD χ ε c B hε hc hB hsiegel hderiv
  have hshift_le : Real.log (D : ℝ) + A₀ ≤ funcEqShiftCoeff A₀ ε * (D : ℝ) ^ ε :=
    log_add_shift_le_subpoly_rpow (D : ℝ) A₀ ε hD1 hA₀ hε
  have hshift_nonneg : 0 ≤ funcEqShiftCoeff A₀ ε * (D : ℝ) ^ ε := by
    have hpos : 0 < funcEqShiftCoeff A₀ ε := by
      dsimp only [funcEqShiftCoeff]
      positivity
    exact mul_nonneg hpos.le (Real.rpow_nonneg hD_pos.le ε)
  have htri0 : ‖deriv χ.LFunction 0 / χ.LFunction 0‖ ≤
      ‖deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1‖ +
        ‖deriv χ.LFunction 1 / χ.LFunction 1‖ := by
    calc ‖deriv χ.LFunction 0 / χ.LFunction 0‖
        = ‖(deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1) -
            deriv χ.LFunction 1 / χ.LFunction 1‖ := by ring_nf
      _ ≤ ‖deriv χ.LFunction 0 / χ.LFunction 0 + deriv χ.LFunction 1 / χ.LFunction 1‖ +
            ‖deriv χ.LFunction 1 / χ.LFunction 1‖ := norm_sub_le _ _
  have hbd0 : ‖deriv χ.LFunction 0 / χ.LFunction 0‖ ≤
      (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε := by
    have hexpand : (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε =
        siegelQuotientCoeff c B ε * (D : ℝ) ^ ε + funcEqShiftCoeff A₀ ε * (D : ℝ) ^ ε := by ring
    rw [hexpand]
    linarith [htri0, hfe, hshift_le, hbd1]
  have hbd1_full : ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
      (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε := by
    have hexpand : (siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε =
        siegelQuotientCoeff c B ε * (D : ℝ) ^ ε + funcEqShiftCoeff A₀ ε * (D : ℝ) ^ ε := by ring
    rw [hexpand]
    linarith [hbd1, hshift_nonneg]
  have hstick : ‖deriv χ.LFunction 0‖ ≤
      ‖χ.LFunction 0‖ *
        ((siegelQuotientCoeff c B ε + funcEqShiftCoeff A₀ ε) * (D : ℝ) ^ ε) := by
    have hL0_pos : 0 < ‖χ.LFunction 0‖ := norm_pos_iff.mpr hL0
    rw [norm_div, div_le_iff₀ hL0_pos] at hbd0
    linarith
  exact ⟨hbd0, hbd1_full, hstick⟩

/-- Simultaneous Siegel–Pintz subpolynomial bounds packaged over an admissible
`SiegelSubpolyEnvelope`, automatically discharging nonvanishing at `s = 0` and the odd quadratic
functional-equation logarithmic-derivative estimate. -/
theorem envelope_simultaneous_subpoly_bound (D : ℕ) [NeZero D] (E : SiegelSubpolyEnvelope D)
    (hE : IsAdmissibleEnvelope E)
    (hsiegel : E.siegelLower * (D : ℝ) ^ (-(E.exponent / 2)) ≤ ‖E.char.LFunction 1‖)
    (hderiv : ‖deriv E.char.LFunction 1‖ ≤ E.derivScale * (Real.log (D : ℝ)) ^ 2) :
    E.char.LFunction 0 ≠ 0 ∧
      ‖deriv E.char.LFunction 0 / E.char.LFunction 0‖ ≤
        envelopeCombinedCoeff E * (D : ℝ) ^ E.exponent ∧
      ‖deriv E.char.LFunction 1 / E.char.LFunction 1‖ ≤
        envelopeCombinedCoeff E * (D : ℝ) ^ E.exponent ∧
      ‖deriv E.char.LFunction 0‖ ≤
        ‖E.char.LFunction 0‖ * (envelopeCombinedCoeff E * (D : ℝ) ^ E.exponent) := by
  rcases hE with ⟨hchar, hε, hc, hB⟩
  obtain ⟨hD3, _, hL0, _⟩ := odd_quad_nonvanishing_zero_one D E.char hchar
  have hfe := odd_quad_norm_logDeriv_sum_le D E.char hchar
  have hA0 : 0 ≤ oddGammaShiftConst := norm_nonneg _
  obtain ⟨hb0, hb1, hst⟩ := siegel_pintz_simultaneous_bound D hD3 E.char hL0 E.exponent
    E.siegelLower E.derivScale oddGammaShiftConst hε hc hB hA0 hsiegel hderiv hfe
  exact ⟨hL0, hb0, hb1, hst⟩

/-- Derivative-free and functional-equation-free Siegel–Pintz theorem for any primitive odd
quadratic character `χ` modulo `D`: given only Siegel's lower bound
`‖L(1, χ)‖ ≥ c * D ^ (-ε / 2)`, both `L'(0, χ) / L(0, χ)` and `L'(1, χ) / L(1, χ)` satisfy the
explicit subpolynomial bound with `B = 128` and `A₀ = oddGammaShiftConst`. -/
theorem odd_quad_subpoly_of_siegel_lower (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D)
    (hχ : IsOddQuadraticChar χ) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (hsiegel : c * (D : ℝ) ^ (-(ε / 2)) ≤ ‖χ.LFunction 1‖) :
    ‖deriv χ.LFunction 0 / χ.LFunction 0‖ ≤
        (siegelQuotientCoeff c 128 ε + funcEqShiftCoeff oddGammaShiftConst ε) * (D : ℝ) ^ ε ∧
      ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
        (siegelQuotientCoeff c 128 ε + funcEqShiftCoeff oddGammaShiftConst ε) * (D : ℝ) ^ ε ∧
      ‖deriv χ.LFunction 0‖ ≤
        ‖χ.LFunction 0‖ *
          ((siegelQuotientCoeff c 128 ε + funcEqShiftCoeff oddGammaShiftConst ε) *
            (D : ℝ) ^ ε) := by
  obtain ⟨hD3, hne, hL0, _⟩ := odd_quad_nonvanishing_zero_one D χ hχ
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hlo : 1 - 1 / (4 * (1 + Real.log (D : ℝ))) ≤ (1 : ℝ) := by
    have hpos : 0 < 1 / (4 * (1 + Real.log (D : ℝ))) := by
      have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
      positivity
    linarith
  have hderiv : ‖deriv χ.LFunction 1‖ ≤ 128 * (Real.log (D : ℝ)) ^ 2 := by
    simpa using norm_deriv_LFunction_le_log_sq D hD3 χ hne 1 hlo le_rfl
  have hfe := odd_quad_norm_logDeriv_sum_le D χ hχ
  exact siegel_pintz_simultaneous_bound D hD3 χ hL0 ε c 128 oddGammaShiftConst
    hε hc (by norm_num) (norm_nonneg _) hsiegel hderiv hfe

/-! ### Part 5: Closed Concrete Ground Instances (`D = 3, 4, 7, 11`, `ε = 1 / 2, 1 / 4`) -/

private theorem isFundDiscr_neg_prime_mod_four (p : ℕ) (hp : p.Prime)
    (hmod : (-(p : ℤ)) % 4 = 1) : Int.IsFundamentalDiscr (-(p : ℤ)) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hmod, ?_⟩)
  exact Int.squarefree_natAbs.mp (by simpa using hp.squarefree)

private theorem isOddQuadraticChar_fundDiscr_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hneg : D < 0) :
    IsOddQuadraticChar (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD) := by
  refine ⟨TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD, ?_⟩
  rw [DirichletCharacter.Odd]
  have happ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply (R := ℂ) hD
    ((-1 : ℤ) : ZMod D.natAbs)
  have hneg1 : ((-1 : ℤ) : ZMod D.natAbs) = (-1 : ZMod D.natAbs) := by norm_num
  rw [← hneg1, happ, hneg1, TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one hD,
    Int.sign_eq_neg_one_of_neg hneg]
  norm_num

/-- Concrete primitive odd quadratic Dirichlet character `χ_{-3}` modulo `3`. -/
noncomputable def oddQuadCharThree : DirichletCharacter ℂ 3 :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-3)
    (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
      Nat.prime_three (Nat.odd_iff.mpr rfl)).isFundamentalDiscr

/-- Concrete primitive odd quadratic Dirichlet character `χ_{-4}` modulo `4`. -/
noncomputable def oddQuadCharFour : DirichletCharacter ℂ 4 :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-4)
    TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr

/-- Concrete primitive odd quadratic Dirichlet character `χ_{-7}` modulo `7`. -/
noncomputable def oddQuadCharSeven : DirichletCharacter ℂ 7 :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-7)
    (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
      (by norm_num : Nat.Prime 7) (Nat.odd_iff.mpr rfl)).isFundamentalDiscr

/-- Concrete primitive odd quadratic Dirichlet character `χ_{-11}` modulo `11`. -/
noncomputable def oddQuadCharEleven : DirichletCharacter ℂ 11 :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-11)
    (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
      (by norm_num : Nat.Prime 11) (Nat.odd_iff.mpr rfl)).isFundamentalDiscr

/-- Concrete `SiegelSubpolyEnvelope` at conductor `D = 3` and exponent `ε = 1 / 2`. -/
noncomputable def envelopeThreeHalf : SiegelSubpolyEnvelope 3 where
  char := oddQuadCharThree
  exponent := 1 / 2
  siegelLower := ‖oddQuadCharThree.LFunction 1‖
  derivScale := 128

/-- Concrete `SiegelSubpolyEnvelope` at conductor `D = 4` and exponent `ε = 1 / 2`. -/
noncomputable def envelopeFourHalf : SiegelSubpolyEnvelope 4 where
  char := oddQuadCharFour
  exponent := 1 / 2
  siegelLower := ‖oddQuadCharFour.LFunction 1‖
  derivScale := 128

/-- Concrete `SiegelSubpolyEnvelope` at conductor `D = 7` and exponent `ε = 1 / 4`. -/
noncomputable def envelopeSevenQuarter : SiegelSubpolyEnvelope 7 where
  char := oddQuadCharSeven
  exponent := 1 / 4
  siegelLower := ‖oddQuadCharSeven.LFunction 1‖
  derivScale := 128

/-- Concrete `SiegelSubpolyEnvelope` at conductor `D = 11` and exponent `ε = 1 / 4`. -/
noncomputable def envelopeElevenQuarter : SiegelSubpolyEnvelope 11 where
  char := oddQuadCharEleven
  exponent := 1 / 4
  siegelLower := ‖oddQuadCharEleven.LFunction 1‖
  derivScale := 128

/-- Concrete `HadamardRepulsionScale` at conductor `D = 3` and exponent `ε = 1 / 2`. -/
noncomputable def repulsionThreeHalf : HadamardRepulsionScale 3 :=
  pintzRepulsionScale envelopeThreeHalf 1

/-- Concrete `HadamardRepulsionScale` at conductor `D = 7` and exponent `ε = 1 / 4`. -/
noncomputable def repulsionSevenQuarter : HadamardRepulsionScale 7 :=
  pintzRepulsionScale envelopeSevenQuarter 2

/-- Exponent evaluation of `envelopeThreeHalf`. -/
@[scoped simp]
theorem envelopeThreeHalf_exponent : envelopeThreeHalf.exponent = 1 / 2 :=
  rfl

/-- Exponent evaluation of `envelopeSevenQuarter`. -/
@[scoped simp]
theorem envelopeSevenQuarter_exponent : envelopeSevenQuarter.exponent = 1 / 4 :=
  rfl

private theorem verify_concrete_envelope {D : ℕ} [NeZero D] (E : SiegelSubpolyEnvelope D)
    (hchar : IsOddQuadraticChar E.char) (hε : 0 < E.exponent)
    (hc_eq : E.siegelLower = ‖E.char.LFunction 1‖) (hB_eq : E.derivScale = 128) :
    IsAdmissibleEnvelope E ∧
      ‖deriv E.char.LFunction 0 / E.char.LFunction 0‖ ≤
        envelopeCombinedCoeff E * (D : ℝ) ^ E.exponent ∧
      ‖deriv E.char.LFunction 1 / E.char.LFunction 1‖ ≤
        envelopeCombinedCoeff E * (D : ℝ) ^ E.exponent := by
  obtain ⟨hD3, hne, _, hL1⟩ := odd_quad_nonvanishing_zero_one D E.char hchar
  have hc_pos : 0 < E.siegelLower := by
    rw [hc_eq]
    exact norm_pos_iff.mpr hL1
  have hB_pos : 0 < E.derivScale := by
    rw [hB_eq]
    norm_num
  have hadm : IsAdmissibleEnvelope E := ⟨hchar, hε, hc_pos, hB_pos⟩
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hsiegel : E.siegelLower * (D : ℝ) ^ (-(E.exponent / 2)) ≤ ‖E.char.LFunction 1‖ := by
    have hrpow_le : (D : ℝ) ^ (-(E.exponent / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
    rw [hc_eq]
    calc ‖E.char.LFunction 1‖ * (D : ℝ) ^ (-(E.exponent / 2))
        ≤ ‖E.char.LFunction 1‖ * 1 := mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
      _ = ‖E.char.LFunction 1‖ := mul_one _
  have hlo : 1 - 1 / (4 * (1 + Real.log (D : ℝ))) ≤ (1 : ℝ) := by
    have hpos : 0 < 1 / (4 * (1 + Real.log (D : ℝ))) := by
      have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
      positivity
    linarith
  have hderiv : ‖deriv E.char.LFunction 1‖ ≤ E.derivScale * (Real.log (D : ℝ)) ^ 2 := by
    rw [hB_eq]
    simpa using norm_deriv_LFunction_le_log_sq D hD3 E.char hne 1 hlo le_rfl
  obtain ⟨_, hb0, hb1, _⟩ := envelope_simultaneous_subpoly_bound D E hadm hsiegel hderiv
  exact ⟨hadm, hb0, hb1⟩

/-- Unconditional verification of admissibility, Hadamard repulsion admissibility, and
simultaneous `L`-function logarithmic-derivative bounds at conductor `D = 3`, `ε = 1 / 2`. -/
theorem envelopeThreeHalf_subpoly_verified :
    IsAdmissibleEnvelope envelopeThreeHalf ∧
      IsAdmissibleRepulsion repulsionThreeHalf ∧
      ‖deriv oddQuadCharThree.LFunction 0 / oddQuadCharThree.LFunction 0‖ ≤
        envelopeCombinedCoeff envelopeThreeHalf * (3 : ℝ) ^ (1 / 2 : ℝ) ∧
      ‖deriv oddQuadCharThree.LFunction 1 / oddQuadCharThree.LFunction 1‖ ≤
        envelopeCombinedCoeff envelopeThreeHalf * (3 : ℝ) ^ (1 / 2 : ℝ) := by
  have hchar : IsOddQuadraticChar oddQuadCharThree :=
    isOddQuadraticChar_fundDiscr_neg
      (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
        Nat.prime_three (Nat.odd_iff.mpr rfl)).isFundamentalDiscr (by norm_num)
  have hexp : 0 < envelopeThreeHalf.exponent := by
    dsimp only [envelopeThreeHalf]
    norm_num
  obtain ⟨hadm, hb0, hb1⟩ :=
    verify_concrete_envelope envelopeThreeHalf hchar hexp rfl rfl
  have hrep : IsAdmissibleRepulsion repulsionThreeHalf :=
    isAdmissibleRepulsion_pintz 3 envelopeThreeHalf hadm 1 (by norm_num)
  exact ⟨hadm, hrep, hb0, hb1⟩

/-- Unconditional verification of admissibility, exact conductor `4`, and simultaneous
`L`-function logarithmic-derivative bounds at conductor `D = 4`, `ε = 1 / 2`. -/
theorem envelopeFourHalf_subpoly_verified :
    IsAdmissibleEnvelope envelopeFourHalf ∧
      oddQuadCharFour.conductor = 4 ∧
      ‖deriv oddQuadCharFour.LFunction 0 / oddQuadCharFour.LFunction 0‖ ≤
        envelopeCombinedCoeff envelopeFourHalf * (4 : ℝ) ^ (1 / 2 : ℝ) ∧
      ‖deriv oddQuadCharFour.LFunction 1 / oddQuadCharFour.LFunction 1‖ ≤
        envelopeCombinedCoeff envelopeFourHalf * (4 : ℝ) ^ (1 / 2 : ℝ) := by
  have hchar : IsOddQuadraticChar oddQuadCharFour :=
    isOddQuadraticChar_fundDiscr_neg
      TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr (by norm_num)
  have hexp : 0 < envelopeFourHalf.exponent := by
    dsimp only [envelopeFourHalf]
    norm_num
  obtain ⟨hadm, hb0, hb1⟩ :=
    verify_concrete_envelope envelopeFourHalf hchar hexp rfl rfl
  have hcond : oddQuadCharFour.conductor = 4 :=
    TauCeti.Multiquadratic.conductor_fundamentalDiscriminantCharCast (R := ℂ)
      TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr
  exact ⟨hadm, hcond, hb0, hb1⟩

/-- Unconditional verification of admissibility, Hadamard repulsion admissibility, and
simultaneous `L`-function logarithmic-derivative bounds at conductor `D = 7`, `ε = 1 / 4`. -/
theorem envelopeSevenQuarter_subpoly_verified :
    IsAdmissibleEnvelope envelopeSevenQuarter ∧
      IsAdmissibleRepulsion repulsionSevenQuarter ∧
      ‖deriv oddQuadCharSeven.LFunction 0 / oddQuadCharSeven.LFunction 0‖ ≤
        envelopeCombinedCoeff envelopeSevenQuarter * (7 : ℝ) ^ (1 / 4 : ℝ) ∧
      ‖deriv oddQuadCharSeven.LFunction 1 / oddQuadCharSeven.LFunction 1‖ ≤
        envelopeCombinedCoeff envelopeSevenQuarter * (7 : ℝ) ^ (1 / 4 : ℝ) := by
  have hchar : IsOddQuadraticChar oddQuadCharSeven :=
    isOddQuadraticChar_fundDiscr_neg
      (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
        (by norm_num : Nat.Prime 7) (Nat.odd_iff.mpr rfl)).isFundamentalDiscr (by norm_num)
  have hexp : 0 < envelopeSevenQuarter.exponent := by
    dsimp only [envelopeSevenQuarter]
    norm_num
  obtain ⟨hadm, hb0, hb1⟩ :=
    verify_concrete_envelope envelopeSevenQuarter hchar hexp rfl rfl
  have hrep : IsAdmissibleRepulsion repulsionSevenQuarter :=
    isAdmissibleRepulsion_pintz 7 envelopeSevenQuarter hadm 2 (by norm_num)
  exact ⟨hadm, hrep, hb0, hb1⟩

/-- Unconditional verification of admissibility, exact conductor `11`, and simultaneous
`L`-function logarithmic-derivative bounds at conductor `D = 11`, `ε = 1 / 4`. -/
theorem envelopeElevenQuarter_subpoly_verified :
    IsAdmissibleEnvelope envelopeElevenQuarter ∧
      oddQuadCharEleven.conductor = 11 ∧
      ‖deriv oddQuadCharEleven.LFunction 0 / oddQuadCharEleven.LFunction 0‖ ≤
        envelopeCombinedCoeff envelopeElevenQuarter * (11 : ℝ) ^ (1 / 4 : ℝ) ∧
      ‖deriv oddQuadCharEleven.LFunction 1 / oddQuadCharEleven.LFunction 1‖ ≤
        envelopeCombinedCoeff envelopeElevenQuarter * (11 : ℝ) ^ (1 / 4 : ℝ) := by
  have hchar : IsOddQuadraticChar oddQuadCharEleven :=
    isOddQuadraticChar_fundDiscr_neg
      (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
        (by norm_num : Nat.Prime 11) (Nat.odd_iff.mpr rfl)).isFundamentalDiscr (by norm_num)
  have hexp : 0 < envelopeElevenQuarter.exponent := by
    dsimp only [envelopeElevenQuarter]
    norm_num
  obtain ⟨hadm, hb0, hb1⟩ :=
    verify_concrete_envelope envelopeElevenQuarter hchar hexp rfl rfl
  have hcond : oddQuadCharEleven.conductor = 11 :=
    TauCeti.Multiquadratic.conductor_fundamentalDiscriminantCharCast (R := ℂ)
      (TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant
        (by norm_num : Nat.Prime 11) (Nat.odd_iff.mpr rfl)).isFundamentalDiscr
  exact ⟨hadm, hcond, hb0, hb1⟩

/-- Closed field-projection verification for `envelopeThreeHalf` exercising `char`, `exponent`,
`siegelLower`, and `derivScale`. -/
theorem envelopeThreeHalf_fields_verified :
    IsOddQuadraticChar envelopeThreeHalf.char ∧
      envelopeThreeHalf.exponent = 1 / 2 ∧
      0 < envelopeThreeHalf.siegelLower ∧
      envelopeThreeHalf.derivScale = 128 := by
  obtain ⟨⟨hchar, _, hc, _⟩, _, _, _⟩ := envelopeThreeHalf_subpoly_verified
  exact ⟨hchar, rfl, hc, rfl⟩

/-- Closed field-projection verification for `repulsionSevenQuarter` exercising `char`, `exponent`,
`spacingConst`, `zeroSumCoeff`, and `hadamardQuotientCoeff`. -/
theorem repulsionSevenQuarter_fields_verified :
    repulsionSevenQuarter.char = oddQuadCharSeven ∧
      repulsionSevenQuarter.exponent = 1 / 4 ∧
      0 < repulsionSevenQuarter.spacingConst ∧
      0 < hadamardQuotientCoeff repulsionSevenQuarter.spacingConst
        repulsionSevenQuarter.zeroSumCoeff repulsionSevenQuarter.exponent := by
  obtain ⟨_, ⟨_, hexp, hsp, hzs⟩, _, _⟩ := envelopeSevenQuarter_subpoly_verified
  refine ⟨rfl, rfl, hsp, ?_⟩
  dsimp only [hadamardQuotientCoeff]
  positivity

/-! ### Part 6: Hypothesis Sharpness Theorems -/

/-- Every integer `m ≡ 3 (mod 4)` admits a prime divisor `p ≡ 3 (mod 4)`. -/
private theorem exists_prime_dvd_mod_four_eq_three :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm_ne1 : m ≠ 1 := by omega
    let p : ℕ := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hm_ne1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with hp2 | hodd
      · obtain ⟨k, hk⟩ := hp_dvd
        rw [hp2] at hk
        omega
      · exact hodd
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp_mod4 with hp1 | hp3
    · obtain ⟨q, hmk⟩ := hp_dvd
      have hq_mod : q % 4 = 3 := by
        have hmul : (p * q) % 4 = 3 := hmk ▸ hm
        rw [Nat.mul_mod, hp1] at hmul
        omega
      have hp_gt1 : 1 < p := hp_prime.one_lt
      have hm_pos : 0 < m := by omega
      have hq_pos : 0 < q := by
        by_contra hq0
        have hq_eq : q = 0 := by omega
        rw [hq_eq, mul_zero] at hmk
        omega
      have hq_lt : q < m := by
        rw [hmk]
        exact lt_mul_of_one_lt_left hq_pos hp_gt1
      obtain ⟨r, hr_prime, hr_q, hr_mod⟩ := ih q hq_lt hq_mod
      exact ⟨r, hr_prime, hr_q.trans ⟨p, by rw [hmk, mul_comm]⟩, hr_mod⟩
    · exact ⟨p, hp_prime, hp_dvd, hp3⟩

/-- Arbitrarily large primes congruent to `3` modulo `4` yield primitive odd quadratic Dirichlet
characters of arbitrarily large conductor. -/
private theorem exists_odd_quad_char_ge (N : ℕ) :
    ∃ (D : ℕ+) (χ : DirichletCharacter ℂ D),
      N ≤ (D : ℕ) ∧ IsOddQuadraticChar χ := by
  let M : ℕ := 4 * Nat.factorial (N + 3) - 1
  have hfac_pos : 1 ≤ Nat.factorial (N + 3) := Nat.factorial_pos (N + 3)
  have hM_mod : M % 4 = 3 := by
    dsimp only [M]
    omega
  obtain ⟨p, hp_prime, hp_dvd, hp_mod⟩ := exists_prime_dvd_mod_four_eq_three M hM_mod
  have hp_gt : N < p := by
    by_contra hle
    have hp_le : p ≤ N + 3 := by omega
    have hdvd_fac : p ∣ 4 * Nat.factorial (N + 3) :=
      (Nat.dvd_factorial hp_prime.pos hp_le).mul_left 4
    have h4fac : 1 ≤ 4 * Nat.factorial (N + 3) := by omega
    have hdvd_one : p ∣ 1 := by
      have hsum : M + 1 = 4 * Nat.factorial (N + 3) := by
        dsimp only [M]
        omega
      exact (Nat.dvd_add_right hp_dvd).mp (hsum.symm ▸ hdvd_fac)
    have hp1 : p = 1 := Nat.eq_one_of_dvd_one hdvd_one
    exact hp_prime.ne_one hp1
  have hneg_mod : (-(p : ℤ)) % 4 = 1 := by omega
  have hfund : Int.IsFundamentalDiscr (-(p : ℤ)) :=
    isFundDiscr_neg_prime_mod_four p hp_prime hneg_mod
  have hneg_p : -(p : ℤ) < 0 := by
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_prime.pos
    linarith
  have hchar0 :
      IsOddQuadraticChar
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(p : ℤ)) hfund) :=
    isOddQuadraticChar_fundDiscr_neg hfund hneg_p
  have hnatAbs : (-(p : ℤ)).natAbs = p := Int.natAbs_neg (p : ℤ)
  let Dp : ℕ+ := ⟨(-(p : ℤ)).natAbs, hnatAbs.symm ▸ hp_prime.pos⟩
  have hND : N ≤ (Dp : ℕ) := by
    change N ≤ (-(p : ℤ)).natAbs
    rw [hnatAbs]
    omega
  exact ⟨Dp, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(p : ℤ)) hfund,
    hND, hchar0⟩

/-- **Sharpness of Pintz's real-zero spacing in Hadamard's pole decomposition**: without a lower
bound separating `β₁ < 1` from `1`, the Siegel-zero pole term `(1 - β₁)⁻¹` exceeds any prescribed
real threshold `M`. -/
theorem sharpness_hadamard_pole_without_spacing (M : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧ M < (1 - β₁)⁻¹ := by
  let K : ℝ := max M 1 + 1
  have hK_gt1 : 1 < K := by
    dsimp only [K]
    linarith [le_max_left M 1, le_max_right M 1]
  let δ : ℝ := (2 * K)⁻¹
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    rw [inv_lt_one_iff₀]
    right
    linarith
  refine ⟨1 - δ, by linarith, by linarith, ?_⟩
  have hsub : 1 - (1 - δ) = δ := by ring
  rw [hsub]
  dsimp only [δ, K]
  rw [inv_inv]
  linarith [le_max_left M 1, le_max_right M 1]

private theorem exists_odd_quad_logDeriv_sum_gt (M : ℝ) :
    ∃ (D : ℕ+) (χ : DirichletCharacter ℂ D),
      3 ≤ (D : ℕ) ∧ IsOddQuadraticChar χ ∧
        M < ‖deriv χ.LFunction 0 / χ.LFunction 0‖ + ‖deriv χ.LFunction 1 / χ.LFunction 1‖ := by
  let T : ℝ := max M 0 + oddGammaShiftConst + 1
  obtain ⟨D, χ, hND, hchar⟩ := exists_odd_quad_char_ge (max 3 ⌈Real.exp T⌉₊)
  obtain ⟨hD3, _, _, _⟩ := odd_quad_nonvanishing_zero_one (D : ℕ) χ hchar
  refine ⟨D, χ, hD3, hchar, ?_⟩
  have hD1 : (1 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (D : ℕ))
  have hexp_le_D : Real.exp T ≤ ((D : ℕ) : ℝ) :=
    (Nat.le_ceil (Real.exp T)).trans
      (by exact_mod_cast (le_max_right 3 ⌈Real.exp T⌉₊).trans hND)
  have hT_le_log : T ≤ Real.log ((D : ℕ) : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos T) hexp_le_D
    rwa [Real.log_exp] at hlog
  have hfe_eq := odd_quad_logDeriv_zero_add_one_eq (D : ℕ) χ hchar
  have h1 : ‖-(Real.log ((D : ℕ) : ℝ) : ℂ)‖ - oddGammaShiftConst ≤
      ‖-(Real.log ((D : ℕ) : ℝ) : ℂ) -
        (logDeriv Complex.Gammaℝ 1 + logDeriv Complex.Gammaℝ 2)‖ :=
    norm_sub_norm_le _ _
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hD1), ← hfe_eq] at h1
  have h2 := norm_add_le (deriv χ.LFunction 0 / χ.LFunction 0)
    (deriv χ.LFunction 1 / χ.LFunction 1)
  dsimp only [T] at hT_le_log
  linarith [le_max_left M 0]

/-- **Sharpness of `ε > 0` against negative exponents**: for every negative exponent `ε < 0` and
every constant `C`, there exists a primitive odd quadratic Dirichlet character `χ` modulo `D ≥ 3`
whose logarithmic-derivative sum exceeds `C * D ^ ε`. -/
theorem sharpness_negative_epsilon_subpoly_fails (ε C : ℝ) (hε : ε < 0) :
    ∃ (D : ℕ+) (χ : DirichletCharacter ℂ D),
      3 ≤ (D : ℕ) ∧ IsOddQuadraticChar χ ∧
        C * ((D : ℕ) : ℝ) ^ ε <
          ‖deriv χ.LFunction 0 / χ.LFunction 0‖ + ‖deriv χ.LFunction 1 / χ.LFunction 1‖ := by
  obtain ⟨D, χ, hD3, hchar, hgt⟩ := exists_odd_quad_logDeriv_sum_gt (max C 0)
  refine ⟨D, χ, hD3, hchar, ?_⟩
  have hD1 : (1 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (D : ℕ))
  have hrpow_le : ((D : ℕ) : ℝ) ^ ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 hε.le
  have hC_ub : C * ((D : ℕ) : ℝ) ^ ε ≤ max C 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by linarith) ε)).trans
      ((mul_le_mul_of_nonneg_left hrpow_le (le_max_right C 0)).trans_eq (mul_one _))
  exact hC_ub.trans_lt hgt

/-- **Sharpness at the boundary `ε = 0`**: no constant bound `C * D ^ 0 = C` can control
`‖L'(0, χ) / L(0, χ)‖ + ‖L'(1, χ) / L(1, χ)‖` uniformly over all primitive odd quadratic
Dirichlet characters `χ`, because the `log D` functional-equation term is unbounded. -/
theorem sharpness_epsilon_zero_constant_fails (C : ℝ) :
    ∃ (D : ℕ+) (χ : DirichletCharacter ℂ D),
      3 ≤ (D : ℕ) ∧ IsOddQuadraticChar χ ∧
        C * ((D : ℕ) : ℝ) ^ (0 : ℝ) <
          ‖deriv χ.LFunction 0 / χ.LFunction 0‖ + ‖deriv χ.LFunction 1 / χ.LFunction 1‖ := by
  obtain ⟨D, χ, hD3, hchar, hgt⟩ := exists_odd_quad_logDeriv_sum_gt C
  refine ⟨D, χ, hD3, hchar, ?_⟩
  rwa [Real.rpow_zero, mul_one]

/-- **Sharpness of strict positivity `c > 0` in Siegel's lower bound**: when `c ≤ 0`, the lower
bound `c * D ^ (-ε / 2) ≤ ‖v‖` fails to prevent arbitrarily small nonzero denominators `v`, so no
bound `K * D ^ ε` controls the quotient `‖1 / v‖`. -/
theorem sharpness_siegel_positivity_necessary (D : ℕ) (hD : 3 ≤ D) (ε c K : ℝ) (hε : 0 < ε)
    (hc : c ≤ 0) :
    ∃ v : ℂ, v ≠ 0 ∧ c * (D : ℝ) ^ (-(ε / 2)) ≤ ‖v‖ ∧ K * (D : ℝ) ^ ε < ‖(1 : ℂ) / v‖ := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hrpow_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ ε := Real.one_le_rpow hD1 hε.le
  let M : ℝ := max (K * (D : ℝ) ^ ε) ((D : ℝ) ^ ε) + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    linarith [le_max_right (K * (D : ℝ) ^ ε) ((D : ℝ) ^ ε)]
  let v : ℂ := ((M⁻¹ : ℝ) : ℂ)
  have hv_ne : v ≠ 0 := by
    dsimp only [v]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')
  have hv_norm : ‖v‖ = M⁻¹ := by
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  have hlow_nonpos : c * (D : ℝ) ^ (-(ε / 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hD_pos.le _)
  refine ⟨v, hv_ne, ?_, ?_⟩
  · rw [hv_norm]
    exact hlow_nonpos.trans (inv_nonneg.mpr hM_pos.le)
  · rw [norm_div, norm_one, hv_norm, one_div, inv_inv]
    dsimp only [M]
    linarith [le_max_left (K * (D : ℝ) ^ ε) ((D : ℝ) ^ ε)]

end NumberTheory.Cyclotomic.SiegelPintzBound

end
