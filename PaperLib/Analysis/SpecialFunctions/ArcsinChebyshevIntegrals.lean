module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicTangentIntegrals
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Arcsine Power Series, Reciprocal Chebyshev Laurent Extraction, and Hyperbolic Integrals

This module defines the formal power series $\arcsin X$ and $\sqrt{1 - X^2}$ over an arbitrary
commutative $\mathbb{Q}$-algebra $R$ under standard Lean axioms, proves their formal derivatives,
algebraic square and power relations, and compositional inversion identities with $\sin X$ and
$\cos X$, defines the reciprocal Chebyshev Laurent polynomial $U_m(1/X) \in R\⸨X\⸩$ and its
Laurent coefficient extraction functional $[X^r]\,U_m(1/X)F(X)$, and defines improper
shifted-hyperbolic, odd-$\sinh$-power, logarithmic-tangent, and logarithmic-polylogarithm
integrals together with their named conditional compact coefficient hypotheses from the literature.

## Main declarations

- `PowerSeries.arcsin`, `PowerSeries.derivative_arcsin`, `PowerSeries.arcsin_subst_sin`,
  `PowerSeries.sin_subst_arcsin`: formal power series $\arcsin X \in R\llbracket X \rrbracket$,
  its derivative $(1 - X^2)^{-1/2}$, and formal compositional inversion with $\sin X$
- `PowerSeries.sin_sq_add_cos_sq`: Pythagorean identity $\sin^2 X + \cos^2 X = 1$ in
  $R\llbracket X \rrbracket$
- `PowerSeries.sqrtOneSubSq`, `PowerSeries.sqrtOneSubSq_sq`,
  `PowerSeries.derivative_sqrtOneSubSq`, `PowerSeries.sqrtOneSubSq_subst_sin`: formal power series
  $\sqrt{1 - X^2} = (1 - X^2)(1 - X^2)^{-1/2} \in R\llbracket X \rrbracket$ and substitution
  $\sqrt{1 - (\sin X)^2} = \cos X$
- `Polynomial.Chebyshev.reciprocalULaurent`, `Polynomial.Chebyshev.reciprocalUCoeff`,
  `Polynomial.Chebyshev.reciprocalUCoeff_one_eq_sum`: reciprocal Chebyshev Laurent polynomial
  $U_m(1/X) \in R\⸨X\⸩$ and coefficient extraction $[X^r]\,U_m(1/X)F(X)$
- `HyperbolicIntegral.shiftedSinhCoshIntegral`, `HyperbolicIntegral.evenSinhCoshIntegral`,
  `HyperbolicIntegral.oddSinhPowCoshIntegral`, `HyperbolicIntegral.logTanSinIntegral`,
  `HyperbolicIntegral.logTanCosIntegral`, `HyperbolicIntegral.logTanUnifiedIntegral`,
  `HyperbolicIntegral.logPolylogBetaIntegral`, `HyperbolicIntegral.logPolylogZetaIntegral`,
  `HyperbolicIntegral.logPolylogUnifiedIntegral`: improper hyperbolic, logarithmic-tangent, and
  logarithmic-polylogarithm integrals
- `HyperbolicIntegral.ShiftedSinhChebyshevArcsinBetaHypothesis`,
  `HyperbolicIntegral.ShiftedSinhChebyshevArcsinZetaHypothesis`,
  `HyperbolicIntegral.OddSinhPowerArcsinBetaHypothesis`,
  `HyperbolicIntegral.OddSinhPowerArcsinZetaHypothesis`,
  `HyperbolicIntegral.LogTangentCosChebyshevArcsinHypothesis`,
  `HyperbolicIntegral.LogTangentSinChebyshevArcsinHypothesis`,
  `HyperbolicIntegral.LogPolylogIteratedLogBetaHypothesis`,
  `HyperbolicIntegral.LogPolylogIteratedLogZetaHypothesis`: named compact coefficient hypotheses
-/

public section

open scoped PowerSeries LaurentSeries

namespace PowerSeries

section ArcsinAndSqrt

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal power series
$\arcsin X = \sum_{k \ge 0} \frac{\binom{2k}{k}}{4^k (2k+1)} X^{2k+1} \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def arcsin : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Odd n then
      algebraMap ℚ R (((n - 1).choose ((n - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((n - 1) / 2) * (n : ℚ)))
    else 0

theorem arcsin_def :
    arcsin R = PowerSeries.mk fun n ↦
      if Odd n then
        algebraMap ℚ R (((n - 1).choose ((n - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((n - 1) / 2) * (n : ℚ)))
      else 0 := by
  rfl

@[simp]
theorem coeff_arcsin (n : ℕ) :
    coeff n (arcsin R) =
      if Odd n then
        algebraMap ℚ R (((n - 1).choose ((n - 1) / 2) : ℚ) / ((4 : ℚ) ^ ((n - 1) / 2) * (n : ℚ)))
      else 0 := by
  rw [arcsin_def, coeff_mk]

@[simp]
theorem constantCoeff_arcsin : constantCoeff (arcsin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_arcsin]
  simp

theorem coeff_one_arcsin : coeff 1 (arcsin R) = 1 := by
  rw [coeff_arcsin]
  simp

/-- Even-degree coefficients of $\arcsin X$ vanish: $[X^{2k}]\arcsin X = 0$. -/
theorem coeff_two_mul_arcsin (k : ℕ) : coeff (2 * k) (arcsin R) = 0 := by
  rw [coeff_arcsin, ite_eq_right_iff.mpr]
  intro hodd
  exact absurd (even_two_mul k) (Nat.not_even_iff_odd.mpr hodd)

/-- Odd-degree coefficients of $\arcsin X$:
$[X^{2k+1}]\arcsin X = \frac{\binom{2k}{k}}{4^k (2k+1)}$. -/
theorem coeff_two_mul_add_one_arcsin (k : ℕ) :
    coeff (2 * k + 1) (arcsin R) =
      algebraMap ℚ R (((2 * k).choose k : ℚ) / ((4 : ℚ) ^ k * (2 * (k : ℚ) + 1))) := by
  rw [coeff_arcsin, ite_eq_left_iff.mpr (fun h ↦ absurd (odd_two_mul_add_one k) h)]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hsub, hdiv]
  push_cast
  rfl

/-- Formal derivative $\frac{d}{dX}\arcsin X = (1 - X^2)^{-1/2}$ in $R\llbracket X \rrbracket$. -/
theorem derivative_arcsin : d⁄dX (arcsin R) = invSqrtOneSubSq R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_arcsin, coeff_invSqrtOneSubSq]
  rcases Nat.even_or_odd n with he | ho
  · have hodd : Odd (n + 1) := he.add_one
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h),
      ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    have hcast : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast, ← map_mul]
    congr 1
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]
  · have hnot_odd : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr ho.add_one
    have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even), zero_mul]

/-- Mapping $\arcsin X$ along a ring homomorphism between $\mathbb{Q}$-algebras preserves
$\arcsin X$. -/
@[simp]
theorem map_arcsin {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (arcsin R) = arcsin S := by
  ext n
  simp [arcsin_def, apply_ite f]

private theorem coeff_succ_eq_zero_of_coeff_derivative_eq_zero {f : R⟦X⟧} {m : ℕ}
    (hc : coeff m (d⁄dX f) = 0) : coeff (m + 1) f = 0 := by
  rw [coeff_derivative] at hc
  have hcast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by
    push_cast
    ring
  rw [hcast] at hc
  have hmul := congrArg (· * algebraMap ℚ R (1 / ((m : ℚ) + 1))) hc
  have hne : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [zero_mul, mul_assoc, ← map_mul, mul_one_div_cancel hne, map_one, mul_one] at hmul
  exact hmul

private theorem eq_of_derivative_eq {f g : R⟦X⟧}
    (hd : d⁄dX f = d⁄dX g) (h0 : constantCoeff f = constantCoeff g) : f = g := by
  suffices hsub : f - g = 0 from sub_eq_zero.mp hsub
  apply PowerSeries.ext
  intro n
  rcases n with _ | m
  · simpa [coeff_zero_eq_constantCoeff, sub_eq_zero] using h0
  · rw [map_zero]
    refine coeff_succ_eq_zero_of_coeff_derivative_eq_zero R ?_
    rw [map_sub, hd, sub_self, map_zero]

private theorem constantCoeff_sin : constantCoeff (PowerSeries.sin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.sin, coeff_mk]
  simp

private theorem constantCoeff_cos : constantCoeff (PowerSeries.cos R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.cos, coeff_mk]
  simp

private theorem derivative_sin : d⁄dX (PowerSeries.sin R) = PowerSeries.cos R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, PowerSeries.sin, PowerSeries.cos, coeff_mk, coeff_mk]
  rcases Nat.even_or_odd n with he | ho
  · have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr he.add_one
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    rcases he with ⟨k, rfl⟩
    have hdiv : (k + k + 1) / 2 = (k + k) / 2 := by omega
    have hcast : ((k + k : ℕ) : R) + 1 = algebraMap ℚ R ((k + k + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hdiv, hcast, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]
  · have hev : Even (n + 1) := ho.add_one
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]

private theorem derivative_cos : d⁄dX (PowerSeries.cos R) = -PowerSeries.sin R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, map_neg, PowerSeries.cos, PowerSeries.sin, coeff_mk, coeff_mk]
  rcases Nat.even_or_odd n with he | ho
  · have hnot : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr he.add_one
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd he h), zero_mul, neg_zero]
  · have hev : Even (n + 1) := ho.add_one
    have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    rcases ho with ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
    have hcast : ((2 * k + 1 : ℕ) : R) + 1 = algebraMap ℚ R ((2 * k + 1 + 1 : ℕ) : ℚ) := by
      simp [Nat.cast_add, Nat.cast_mul, map_ofNat]
    rw [hdiv, hcast, ← map_mul, ← map_neg]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((2 * k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hne]

/-- Formal Pythagorean identity $\sin^2 X + \cos^2 X = 1$ in $R\llbracket X \rrbracket$. -/
theorem sin_sq_add_cos_sq : PowerSeries.sin R ^ 2 + PowerSeries.cos R ^ 2 = 1 := by
  refine eq_of_derivative_eq R ?_ ?_
  · rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, derivative_sin, derivative_cos,
      Derivation.map_one_eq_zero]
    simp only [Nat.reduceSub, pow_one, two_smul]
    ring
  · simp [constantCoeff_sin, constantCoeff_cos]

private theorem cos_mul_invSqrtOneSubSq_subst_sin :
    PowerSeries.cos R * (invSqrtOneSubSq R).subst (PowerSeries.sin R) = 1 := by
  have hs : HasSubst (PowerSeries.sin R) := .of_constantCoeff_zero' (constantCoeff_sin R)
  have hode := congrArg (PowerSeries.subst (PowerSeries.sin R))
    (one_sub_X_sq_mul_derivative_invSqrtOneSubSq R)
  rw [subst_mul hs, subst_sub hs, subst_one, subst_pow hs, subst_X hs, subst_mul hs,
    subst_X hs] at hode
  have hcos_sq : (PowerSeries.cos R) ^ 2 = 1 - (PowerSeries.sin R) ^ 2 := by
    linear_combination sin_sq_add_cos_sq R
  refine eq_of_derivative_eq R ?_ ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst hs, derivative_sin,
      derivative_cos, Derivation.map_one_eq_zero]
    calc
      PowerSeries.cos R * ((d⁄dX (invSqrtOneSubSq R)).subst (PowerSeries.sin R) *
          PowerSeries.cos R) +
        (invSqrtOneSubSq R).subst (PowerSeries.sin R) * -PowerSeries.sin R
        = PowerSeries.cos R ^ 2 * (d⁄dX (invSqrtOneSubSq R)).subst (PowerSeries.sin R) -
            PowerSeries.sin R * (invSqrtOneSubSq R).subst (PowerSeries.sin R) := by ring
      _ = 0 := by rw [hcos_sq, hode, sub_self]
  · have h1 := constantCoeff_subst_of_constantCoeff_zero (constantCoeff_sin R)
      (invSqrtOneSubSq R)
    change constantCoeff ((invSqrtOneSubSq R).subst (PowerSeries.sin R)) =
      (algebraMap R R) (constantCoeff (invSqrtOneSubSq R)) at h1
    rw [map_mul, constantCoeff_cos, h1, constantCoeff_invSqrtOneSubSq, map_one, mul_one, map_one]

/-- Formal compositional inverse identity $\arcsin(\sin X) = X$ in $R\llbracket X \rrbracket$. -/
theorem arcsin_subst_sin : (arcsin R).subst (PowerSeries.sin R) = X := by
  have hs : HasSubst (PowerSeries.sin R) := .of_constantCoeff_zero' (constantCoeff_sin R)
  refine eq_of_derivative_eq R ?_ ?_
  · rw [derivative_subst hs, derivative_arcsin, derivative_sin, mul_comm,
      cos_mul_invSqrtOneSubSq_subst_sin R, derivative_X]
  · have h0 := constantCoeff_subst_of_constantCoeff_zero (constantCoeff_sin R) (arcsin R)
    change constantCoeff ((arcsin R).subst (PowerSeries.sin R)) =
      (algebraMap R R) (constantCoeff (arcsin R)) at h0
    rw [h0, constantCoeff_arcsin, map_zero, constantCoeff_X]

/-- The formal power series
$\sqrt{1 - X^2} = (1 - X^2)(1 - X^2)^{-1/2} \in R\llbracket X \rrbracket$. -/
noncomputable def sqrtOneSubSq : R⟦X⟧ :=
  (1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R

theorem sqrtOneSubSq_def :
    sqrtOneSubSq R = (1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R := by
  rfl

@[simp]
theorem constantCoeff_sqrtOneSubSq : constantCoeff (sqrtOneSubSq R) = 1 := by
  rw [sqrtOneSubSq_def, map_mul, map_sub, map_one, map_pow, constantCoeff_X,
    constantCoeff_invSqrtOneSubSq]
  simp

/-- Multiplicative inverse relation $\sqrt{1 - X^2}\,(1 - X^2)^{-1/2} = 1$ in
$R\llbracket X \rrbracket$. -/
theorem sqrtOneSubSq_mul_invSqrtOneSubSq :
    sqrtOneSubSq R * invSqrtOneSubSq R = 1 := by
  calc
    sqrtOneSubSq R * invSqrtOneSubSq R
      = (1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R ^ 2 := by
        rw [sqrtOneSubSq_def]
        ring
    _ = 1 := one_sub_X_sq_mul_invSqrtOneSubSq_sq R

/-- Square identity $\bigl(\sqrt{1 - X^2}\bigr)^2 = 1 - X^2$ in $R\llbracket X \rrbracket$. -/
theorem sqrtOneSubSq_sq : sqrtOneSubSq R ^ 2 = 1 - (X : R⟦X⟧) ^ 2 := by
  calc
    sqrtOneSubSq R ^ 2
      = (1 - (X : R⟦X⟧) ^ 2) * ((1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R ^ 2) := by
        rw [sqrtOneSubSq_def]
        ring
    _ = 1 - (X : R⟦X⟧) ^ 2 := by
        rw [one_sub_X_sq_mul_invSqrtOneSubSq_sq R, mul_one]

/-- Even powers of $\sqrt{1 - X^2}$ satisfy $\bigl(\sqrt{1 - X^2}\bigr)^{2k} = (1 - X^2)^k$ in
$R\llbracket X \rrbracket$. -/
theorem sqrtOneSubSq_pow_two_mul (k : ℕ) :
    sqrtOneSubSq R ^ (2 * k) = (1 - (X : R⟦X⟧) ^ 2) ^ k := by
  rw [pow_mul, sqrtOneSubSq_sq]

/-- Formal derivative $\frac{d}{dX}\sqrt{1 - X^2} = -X (1 - X^2)^{-1/2}$ in
$R\llbracket X \rrbracket$. -/
theorem derivative_sqrtOneSubSq :
    d⁄dX (sqrtOneSubSq R) = -(X : R⟦X⟧) * invSqrtOneSubSq R := by
  rw [sqrtOneSubSq_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    one_sub_X_sq_mul_derivative_invSqrtOneSubSq R, map_sub, Derivation.map_one_eq_zero,
    zero_sub, Derivation.leibniz_pow, derivative_X]
  simp only [Nat.reduceSub, pow_one, two_smul]
  ring

/-- Mapping $\sqrt{1 - X^2}$ along a ring homomorphism between $\mathbb{Q}$-algebras preserves
$\sqrt{1 - X^2}$. -/
@[simp]
theorem map_sqrtOneSubSq {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (sqrtOneSubSq R) = sqrtOneSubSq S := by
  have hinv : PowerSeries.map f (invSqrtOneSubSq R) = invSqrtOneSubSq S := by
    ext n
    simp [invSqrtOneSubSq_def, apply_ite f]
  rw [sqrtOneSubSq_def, sqrtOneSubSq_def, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X,
    hinv]

/-- Formal compositional inverse identity $\sin(\arcsin X) = X$ in $R\llbracket X \rrbracket$. -/
theorem sin_subst_arcsin : (PowerSeries.sin R).subst (arcsin R) = X := by
  have ha : HasSubst (arcsin R) := .of_constantCoeff_zero' (constantCoeff_arcsin R)
  let S : R⟦X⟧ := (PowerSeries.sin R).subst (arcsin R) - X
  let C : R⟦X⟧ := (PowerSeries.cos R).subst (arcsin R) - sqrtOneSubSq R
  have hdS : d⁄dX S = C * invSqrtOneSubSq R := by
    dsimp [S, C]
    rw [map_sub, derivative_subst ha, derivative_sin, derivative_arcsin, derivative_X,
      sub_mul, sqrtOneSubSq_mul_invSqrtOneSubSq R]
  have hdC : d⁄dX C = -S * invSqrtOneSubSq R := by
    have hneg : (-PowerSeries.sin R).subst (arcsin R) = -(PowerSeries.sin R).subst (arcsin R) := by
      rw [← zero_sub, subst_sub ha, subst_zero, zero_sub]
    dsimp [S, C]
    rw [map_sub, derivative_subst ha, derivative_cos, hneg, derivative_arcsin,
      derivative_sqrtOneSubSq]
    ring
  have hS0 : coeff 0 S = 0 := by
    rw [coeff_zero_eq_constantCoeff, map_sub, constantCoeff_X, sub_zero]
    have h0 := constantCoeff_subst_of_constantCoeff_zero (constantCoeff_arcsin R)
      (PowerSeries.sin R)
    change constantCoeff ((PowerSeries.sin R).subst (arcsin R)) =
      (algebraMap R R) (constantCoeff (PowerSeries.sin R)) at h0
    rw [h0, constantCoeff_sin, map_zero]
  have hC0 : coeff 0 C = 0 := by
    rw [coeff_zero_eq_constantCoeff, map_sub, constantCoeff_sqrtOneSubSq]
    have h0 := constantCoeff_subst_of_constantCoeff_zero (constantCoeff_arcsin R)
      (PowerSeries.cos R)
    change constantCoeff ((PowerSeries.cos R).subst (arcsin R)) =
      (algebraMap R R) (constantCoeff (PowerSeries.cos R)) at h0
    rw [h0, constantCoeff_cos, map_one, sub_self]
  have hboth : ∀ n : ℕ, coeff n S = 0 ∧ coeff n C = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | m
        · exact ⟨hS0, hC0⟩
        · refine ⟨coeff_succ_eq_zero_of_coeff_derivative_eq_zero R ?_,
            coeff_succ_eq_zero_of_coeff_derivative_eq_zero R ?_⟩
          · rw [hdS, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i k ↦ coeff i C * coeff k (invSqrtOneSubSq R))]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [(ih k (Finset.mem_range.mp hk)).2, zero_mul]
          · rw [hdC, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i k ↦ coeff i (-S) * coeff k (invSqrtOneSubSq R))]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [map_neg, (ih k (Finset.mem_range.mp hk)).1, neg_zero, zero_mul]
  have hS_zero : S = 0 := PowerSeries.ext fun n ↦ (hboth n).1
  exact sub_eq_zero.mp hS_zero

/-- Formal substitution identity $\sqrt{1 - (\sin X)^2} = \cos X$ in $R\llbracket X \rrbracket$. -/
theorem sqrtOneSubSq_subst_sin :
    (sqrtOneSubSq R).subst (PowerSeries.sin R) = PowerSeries.cos R := by
  have hs : HasSubst (PowerSeries.sin R) := .of_constantCoeff_zero' (constantCoeff_sin R)
  have hcos_sq : (1 - PowerSeries.sin R ^ 2 : R⟦X⟧) = PowerSeries.cos R ^ 2 := by
    linear_combination -(sin_sq_add_cos_sq R)
  calc
    (sqrtOneSubSq R).subst (PowerSeries.sin R)
      = (1 - PowerSeries.sin R ^ 2) * (invSqrtOneSubSq R).subst (PowerSeries.sin R) := by
        rw [sqrtOneSubSq_def, subst_mul hs, subst_sub hs, subst_one, subst_pow hs, subst_X hs]
    _ = PowerSeries.cos R *
          (PowerSeries.cos R * (invSqrtOneSubSq R).subst (PowerSeries.sin R)) := by
        rw [hcos_sq, sq, mul_assoc]
    _ = PowerSeries.cos R := by
        rw [cos_mul_invSqrtOneSubSq_subst_sin R, mul_one]

end ArcsinAndSqrt

end PowerSeries

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- The reciprocal Chebyshev Laurent polynomial
$U_m(1/X) = \sum_{j=0}^m ([X^j] U_m(X)) X^{-j} \in R\⸨X\⸩$. -/
noncomputable def reciprocalULaurent (m : ℕ) : R⸨X⸩ :=
  ∑ j ∈ Finset.range (m + 1),
    HahnSeries.single (-(j : ℤ)) ((Polynomial.Chebyshev.U R (m : ℤ)).coeff j)

theorem reciprocalULaurent_def (m : ℕ) :
    reciprocalULaurent R m =
      ∑ j ∈ Finset.range (m + 1),
        HahnSeries.single (-(j : ℤ)) ((Polynomial.Chebyshev.U R (m : ℤ)).coeff j) := by
  rfl

@[simp]
theorem reciprocalULaurent_zero : reciprocalULaurent R 0 = 1 := by
  simp [reciprocalULaurent_def]

/-- Laurent coefficient extraction $[X^r]\,U_m(1/X) F(X)$ for $F \in R\llbracket X \rrbracket$. -/
noncomputable def reciprocalUCoeff (m : ℕ) (F : R⟦X⟧) (r : ℤ) : R :=
  (reciprocalULaurent R m * (F : R⸨X⸩)).coeff r

theorem reciprocalUCoeff_def (m : ℕ) (F : R⟦X⟧) (r : ℤ) :
    reciprocalUCoeff R m F r = (reciprocalULaurent R m * (F : R⸨X⸩)).coeff r := by
  rfl

@[simp]
theorem reciprocalUCoeff_zero_right (m : ℕ) (r : ℤ) :
    reciprocalUCoeff R m 0 r = 0 := by
  simp [reciprocalUCoeff_def]

/-- Explicit finite-sum formula for the degree-$1$ reciprocal Chebyshev Laurent extraction:
$[X]\,U_m(1/X)F(X) = \sum_{j=0}^m ([X^j]U_m(X))[X^{j+1}]F(X)$. -/
theorem reciprocalUCoeff_one_eq_sum (m : ℕ) (F : R⟦X⟧) :
    reciprocalUCoeff R m F 1 =
      ∑ j ∈ Finset.range (m + 1),
        (Polynomial.Chebyshev.U R (m : ℤ)).coeff j * F.coeff (j + 1) := by
  rw [reciprocalUCoeff_def, reciprocalULaurent_def, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (1 : ℤ) - -(j : ℤ) = ((j + 1 : ℕ) : ℤ) := by omega
  rw [HahnSeries.coeff_single_mul, hidx, PowerSeries.coeff_coe,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ ((j + 1 : ℕ) : ℤ) < 0)),
    Int.natAbs_natCast]

end Polynomial.Chebyshev

namespace HyperbolicIntegral

open scoped PowerSeries

/-- Improper shifted hyperbolic integral
$\int_0^\infty \frac{\sinh((2k+1)x)}{x \cosh^N x}\,dx$. -/
noncomputable def shiftedSinhCoshIntegral (k N : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.sinh ((2 * (k : ℝ) + 1) * x) / (x * Real.cosh x ^ N)

theorem shiftedSinhCoshIntegral_def (k N : ℕ) :
    shiftedSinhCoshIntegral k N =
      ∫ x in Set.Ioi (0 : ℝ), Real.sinh ((2 * (k : ℝ) + 1) * x) / (x * Real.cosh x ^ N) := by
  rfl

/-- Improper even-frequency hyperbolic integral
$\int_0^\infty \frac{\sinh(2kx)}{x \cosh^N x}\,dx$. -/
noncomputable def evenSinhCoshIntegral (k N : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.sinh (2 * (k : ℝ) * x) / (x * Real.cosh x ^ N)

theorem evenSinhCoshIntegral_def (k N : ℕ) :
    evenSinhCoshIntegral k N =
      ∫ x in Set.Ioi (0 : ℝ), Real.sinh (2 * (k : ℝ) * x) / (x * Real.cosh x ^ N) := by
  rfl

/-- Improper odd hyperbolic-sine power integral
$\int_0^\infty \frac{\sinh^{2k+1} x}{x \cosh^N x}\,dx$. -/
noncomputable def oddSinhPowCoshIntegral (k N : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.sinh x ^ (2 * k + 1) / (x * Real.cosh x ^ N)

theorem oddSinhPowCoshIntegral_def (k N : ℕ) :
    oddSinhPowCoshIntegral k N =
      ∫ x in Set.Ioi (0 : ℝ), Real.sinh x ^ (2 * k + 1) / (x * Real.cosh x ^ N) := by
  rfl

/-- Improper logarithmic-tangent sine integral
$\int_0^{\pi/4} \frac{\sin(4nx)}{\ln(\tan x)}\,dx$. -/
noncomputable def logTanSinIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4), Real.sin (4 * (n : ℝ) * x) / Real.log (Real.tan x)

theorem logTanSinIntegral_def (n : ℕ) :
    logTanSinIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4), Real.sin (4 * (n : ℝ) * x) / Real.log (Real.tan x) := by
  rfl

/-- Improper logarithmic-tangent cosine integral
$\int_0^{\pi/4} \frac{\cos((4n-2)x)}{\ln(\tan x)}\,dx$. -/
noncomputable def logTanCosIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
    Real.cos ((4 * (n : ℝ) - 2) * x) / Real.log (Real.tan x)

theorem logTanCosIntegral_def (n : ℕ) :
    logTanCosIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
        Real.cos ((4 * (n : ℝ) - 2) * x) / Real.log (Real.tan x) := by
  rfl

/-- Unified logarithmic-tangent integral
$\int_0^{\pi/4} \frac{\cos((4n-2+2\varepsilon)x - \pi\varepsilon/2)}{\ln(\tan x)}\,dx$. -/
noncomputable def logTanUnifiedIntegral (n ε : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
    Real.cos ((4 * (n : ℝ) - 2 + 2 * (ε : ℝ)) * x - Real.pi * (ε : ℝ) / 2) /
      Real.log (Real.tan x)

theorem logTanUnifiedIntegral_def (n ε : ℕ) :
    logTanUnifiedIntegral n ε =
      ∫ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
        Real.cos ((4 * (n : ℝ) - 2 + 2 * (ε : ℝ)) * x - Real.pi * (ε : ℝ) / 2) /
          Real.log (Real.tan x) := by
  rfl

/-- Improper logarithmic-polylogarithm Dirichlet-beta integral
$\int_0^1 \frac{\mathrm{Im}\,\mathrm{Li}_{-2n}(ix)}{x}\,\ln\ln(1/x)\,dx$. -/
noncomputable def logPolylogBetaIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1,
    ((TauCeti.Polylog.polylog (-(2 * (n : ℤ))) (Complex.I * (x : ℂ))).im / x) *
      Real.log (Real.log (1 / x))

theorem logPolylogBetaIntegral_def (n : ℕ) :
    logPolylogBetaIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        ((TauCeti.Polylog.polylog (-(2 * (n : ℤ))) (Complex.I * (x : ℂ))).im / x) *
          Real.log (Real.log (1 / x)) := by
  rfl

/-- Improper logarithmic-polylogarithm Riemann-zeta integral
$\int_0^1 \frac{\mathrm{Re}\,\mathrm{Li}_{-(2n+1)}(-x^2)}{x}\,\ln\ln(1/x)\,dx$. -/
noncomputable def logPolylogZetaIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1,
    ((TauCeti.Polylog.polylog (-(2 * (n : ℤ) + 1)) (-(x : ℂ) ^ 2)).re / x) *
      Real.log (Real.log (1 / x))

theorem logPolylogZetaIntegral_def (n : ℕ) :
    logPolylogZetaIntegral n =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        ((TauCeti.Polylog.polylog (-(2 * (n : ℤ) + 1)) (-(x : ℂ) ^ 2)).re / x) *
          Real.log (Real.log (1 / x)) := by
  rfl

/-- Unified logarithmic-polylogarithm integral
$\int_0^1 (\mathrm{Im}(i^\varepsilon \mathrm{Li}_{-(2n+\varepsilon)}(i^{1+\varepsilon}
x^{1+\varepsilon})) / x)\,\ln\ln(1/x)\,dx$. -/
noncomputable def logPolylogUnifiedIntegral (n ε : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1,
    (((Complex.I ^ ε *
        TauCeti.Polylog.polylog (-(2 * (n : ℤ) + (ε : ℤ)))
          (Complex.I ^ (1 + ε) * (x : ℂ) ^ (1 + ε))).im) / x) *
      Real.log (Real.log (1 / x))

theorem logPolylogUnifiedIntegral_def (n ε : ℕ) :
    logPolylogUnifiedIntegral n ε =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (((Complex.I ^ ε *
            TauCeti.Polylog.polylog (-(2 * (n : ℤ) + (ε : ℤ)))
              (Complex.I ^ (1 + ε) * (x : ℂ) ^ (1 + ε))).im) / x) *
          Real.log (Real.log (1 / x)) := by
  rfl

/-- Compact Chebyshev-arcsine Dirichlet-beta coefficient formula for shifted hyperbolic integrals
$\int_0^\infty (\sinh((2k+1)x) / (x \cosh^{2n} x))\,dx$ (Talla Waffo, *Compact Coefficient Formulae
for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def ShiftedSinhChebyshevArcsinBetaHypothesis : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
    shiftedSinhCoshIntegral k (2 * n) =
      ∑ p ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (2 * p) *
          PowerSeries.coeff (2 * n - 1)
            ((Polynomial.Chebyshev.U ℝ (2 * (k : ℤ)) : ℝ⟦X⟧) *
              PowerSeries.arcsin ℝ ^ (2 * p - 1)) *
          ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re / Real.pi ^ (2 * p - 1))

@[simp]
theorem shiftedSinhChebyshevArcsinBetaHypothesis_iff :
    ShiftedSinhChebyshevArcsinBetaHypothesis ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
        shiftedSinhCoshIntegral k (2 * n) =
          ∑ p ∈ Finset.Icc 1 n,
            (2 : ℝ) ^ (2 * p) *
              PowerSeries.coeff (2 * n - 1)
                ((Polynomial.Chebyshev.U ℝ (2 * (k : ℤ)) : ℝ⟦X⟧) *
                  PowerSeries.arcsin ℝ ^ (2 * p - 1)) *
              ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re /
                Real.pi ^ (2 * p - 1)) := by
  exact Iff.rfl

/-- Compact Chebyshev-arcsine Riemann-zeta coefficient formula for shifted hyperbolic integrals
$\int_0^\infty (\sinh((2k+1)x) / (x \cosh^{2n+1} x))\,dx$ (Talla Waffo, *Compact Coefficient
Formulae for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def ShiftedSinhChebyshevArcsinZetaHypothesis : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
    shiftedSinhCoshIntegral k (2 * n + 1) =
      ∑ p ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ (2 * p + 1) - 1) *
          PowerSeries.coeff (2 * n)
            ((Polynomial.Chebyshev.U ℝ (2 * (k : ℤ)) : ℝ⟦X⟧) *
              PowerSeries.arcsin ℝ ^ (2 * p)) *
          ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p))

@[simp]
theorem shiftedSinhChebyshevArcsinZetaHypothesis_iff :
    ShiftedSinhChebyshevArcsinZetaHypothesis ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
        shiftedSinhCoshIntegral k (2 * n + 1) =
          ∑ p ∈ Finset.Icc 1 n,
            ((2 : ℝ) ^ (2 * p + 1) - 1) *
              PowerSeries.coeff (2 * n)
                ((Polynomial.Chebyshev.U ℝ (2 * (k : ℤ)) : ℝ⟦X⟧) *
                  PowerSeries.arcsin ℝ ^ (2 * p)) *
              ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p)) := by
  exact Iff.rfl

/-- Compact arcsine Dirichlet-beta coefficient formula for odd hyperbolic-sine power integrals
$\int_0^\infty (\sinh^{2k+1} x / (x \cosh^{2n} x))\,dx$ (Talla Waffo, *Compact Coefficient Formulae
for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def OddSinhPowerArcsinBetaHypothesis : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
    oddSinhPowCoshIntegral k (2 * n) =
      ∑ p ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (2 * p) *
          PowerSeries.coeff (2 * n - 1)
            (((PowerSeries.X : ℝ⟦X⟧) ^ 2 - 1) ^ k *
              PowerSeries.arcsin ℝ ^ (2 * p - 1)) *
          ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re / Real.pi ^ (2 * p - 1))

@[simp]
theorem oddSinhPowerArcsinBetaHypothesis_iff :
    OddSinhPowerArcsinBetaHypothesis ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
        oddSinhPowCoshIntegral k (2 * n) =
          ∑ p ∈ Finset.Icc 1 n,
            (2 : ℝ) ^ (2 * p) *
              PowerSeries.coeff (2 * n - 1)
                (((PowerSeries.X : ℝ⟦X⟧) ^ 2 - 1) ^ k *
                  PowerSeries.arcsin ℝ ^ (2 * p - 1)) *
              ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re /
                Real.pi ^ (2 * p - 1)) := by
  exact Iff.rfl

/-- Compact arcsine Riemann-zeta coefficient formula for odd hyperbolic-sine power integrals
$\int_0^\infty (\sinh^{2k+1} x / (x \cosh^{2n+1} x))\,dx$ (Talla Waffo, *Compact Coefficient
Formulae for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def OddSinhPowerArcsinZetaHypothesis : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
    oddSinhPowCoshIntegral k (2 * n + 1) =
      ∑ p ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ (2 * p + 1) - 1) *
          PowerSeries.coeff (2 * n)
            (((PowerSeries.X : ℝ⟦X⟧) ^ 2 - 1) ^ k *
              PowerSeries.arcsin ℝ ^ (2 * p)) *
          ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p))

@[simp]
theorem oddSinhPowerArcsinZetaHypothesis_iff :
    OddSinhPowerArcsinZetaHypothesis ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → k < n →
        oddSinhPowCoshIntegral k (2 * n + 1) =
          ∑ p ∈ Finset.Icc 1 n,
            ((2 : ℝ) ^ (2 * p + 1) - 1) *
              PowerSeries.coeff (2 * n)
                (((PowerSeries.X : ℝ⟦X⟧) ^ 2 - 1) ^ k *
                  PowerSeries.arcsin ℝ ^ (2 * p)) *
              ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p)) := by
  exact Iff.rfl

/-- Compact reciprocal Chebyshev-arcsine formula for logarithmic-tangent cosine integrals
$\int_0^{\pi/4} (\cos((4n-2)x) / \ln(\tan x))\,dx$ (Talla Waffo, *Compact Coefficient Formulae
for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def LogTangentCosChebyshevArcsinHypothesis : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n →
    logTanCosIntegral n =
      (-1 : ℝ) ^ n *
        ∑ p ∈ Finset.Icc 1 n,
          (2 : ℝ) ^ (2 * p - 1) *
            Polynomial.Chebyshev.reciprocalUCoeff ℝ (2 * n - 2)
              (PowerSeries.arcsin ℝ ^ (2 * p - 1)) 1 *
            ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re / Real.pi ^ (2 * p - 1))

@[simp]
theorem logTangentCosChebyshevArcsinHypothesis_iff :
    LogTangentCosChebyshevArcsinHypothesis ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        logTanCosIntegral n =
          (-1 : ℝ) ^ n *
            ∑ p ∈ Finset.Icc 1 n,
              (2 : ℝ) ^ (2 * p - 1) *
                Polynomial.Chebyshev.reciprocalUCoeff ℝ (2 * n - 2)
                  (PowerSeries.arcsin ℝ ^ (2 * p - 1)) 1 *
                ((PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re /
                  Real.pi ^ (2 * p - 1)) := by
  exact Iff.rfl

/-- Compact reciprocal Chebyshev-arcsine formula for logarithmic-tangent sine integrals
$\int_0^{\pi/4} (\sin(4nx) / \ln(\tan x))\,dx$ (Talla Waffo, *Compact Coefficient Formulae
for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def LogTangentSinChebyshevArcsinHypothesis : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n →
    logTanSinIntegral n =
      ((-1 : ℝ) ^ n / 2) *
        ∑ p ∈ Finset.Icc 1 n,
          ((2 : ℝ) ^ (2 * p + 1) - 1) *
            Polynomial.Chebyshev.reciprocalUCoeff ℝ (2 * n - 1)
              (PowerSeries.arcsin ℝ ^ (2 * p)) 1 *
            ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p))

@[simp]
theorem logTangentSinChebyshevArcsinHypothesis_iff :
    LogTangentSinChebyshevArcsinHypothesis ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        logTanSinIntegral n =
          ((-1 : ℝ) ^ n / 2) *
            ∑ p ∈ Finset.Icc 1 n,
              ((2 : ℝ) ^ (2 * p + 1) - 1) *
                Polynomial.Chebyshev.reciprocalUCoeff ℝ (2 * n - 1)
                  (PowerSeries.arcsin ℝ ^ (2 * p)) 1 *
                ((riemannZeta (2 * (p : ℂ) + 1)).re / Real.pi ^ (2 * p)) := by
  exact Iff.rfl

/-- Closed-form Dirichlet-beta evaluation for iterated-logarithm polylogarithm integrals
$\int_0^1 (\mathrm{Im}\,\mathrm{Li}_{-2n}(ix) / x)\,\ln\ln(1/x)\,dx$ (Talla Waffo, *Compact
Coefficient Formulae for Logarithmic Tangent and Hyperbolic Integrals*, 2026,
arXiv:2607.12306). -/
def LogPolylogIteratedLogBetaHypothesis : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n →
    logPolylogBetaIntegral n =
      (-1 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
        ((PaperLib.DirichletBeta.dirichletBeta (2 * (n : ℂ))).re / Real.pi ^ (2 * n - 1))

@[simp]
theorem logPolylogIteratedLogBetaHypothesis_iff :
    LogPolylogIteratedLogBetaHypothesis ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        logPolylogBetaIntegral n =
          (-1 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) *
            ((PaperLib.DirichletBeta.dirichletBeta (2 * (n : ℂ))).re /
              Real.pi ^ (2 * n - 1)) := by
  exact Iff.rfl

/-- Closed-form Riemann-zeta evaluation for iterated-logarithm polylogarithm integrals
$\int_0^1 (\mathrm{Re}\,\mathrm{Li}_{-(2n+1)}(-x^2) / x)\,\ln\ln(1/x)\,dx$ (Talla Waffo, *Compact
Coefficient Formulae for Logarithmic Tangent and Hyperbolic Integrals*, 2026,
arXiv:2607.12306). -/
def LogPolylogIteratedLogZetaHypothesis : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n →
    logPolylogZetaIntegral n =
      (-1 : ℝ) ^ n *
        ((((2 : ℝ) ^ (2 * n + 1) - 1) * ((2 * n).factorial : ℝ)) / (2 : ℝ) ^ (2 * n + 2)) *
        ((riemannZeta (2 * (n : ℂ) + 1)).re / Real.pi ^ (2 * n))

@[simp]
theorem logPolylogIteratedLogZetaHypothesis_iff :
    LogPolylogIteratedLogZetaHypothesis ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n →
        logPolylogZetaIntegral n =
          (-1 : ℝ) ^ n *
            ((((2 : ℝ) ^ (2 * n + 1) - 1) * ((2 * n).factorial : ℝ)) / (2 : ℝ) ^ (2 * n + 2)) *
            ((riemannZeta (2 * (n : ℂ) + 1)).re / Real.pi ^ (2 * n)) := by
  exact Iff.rfl

end HyperbolicIntegral
