module

public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic and Trigonometric Quotient Power Series and Tangent Integrals

This module defines the formal power series quotients $w \coth w$, $u \cot u$, $u / \sin u$, and
$(1 - T^2)^{-1/2}$ over an arbitrary commutative $\mathbb{Q}$-algebra $R$, proves their evenness,
algebraic factorization, and $w = i u$ sign-alternation identities, and defines the improper
hyperbolic tangent integrals
$$
  K(a, b) = \int_0^\infty \frac{\tanh^a x}{x^b}\,dx,
  \qquad
  I_{m,n}^{\beta} = \int_0^\infty \frac{\tanh^m x}{x^n \cosh x}\,dx
$$
together with the named conditional compact cotangent-coefficient hypotheses from the literature.

## Main declarations

- `PowerSeries.sinhDivX`, `PowerSeries.xCothX`: formal power series $\sinh(X)/X$ and $X \coth X$
- `PowerSeries.sinDivX`, `PowerSeries.xCotX`, `PowerSeries.xDivSinX`: formal power series
  $\sin(X)/X$, $X \cot X$, and $X / \sin X$
- `PowerSeries.coeff_two_mul_xCothX_pow_eq`, `PowerSeries.inv_cos_mul_xCotX_pow_succ`:
  sign-alternation between $(w \coth w)^n$ and $(u \cot u)^n$ and the factorization
  $\sec u\,(u \cot u)^{m+1} = (u / \sin u)(u \cot u)^m$
- `PowerSeries.invSqrtOneSubSq`, `PowerSeries.one_sub_X_sq_mul_invSqrtOneSubSq_sq`: formal
  binomial series $(1 - X^2)^{-1/2}$
- `HyperbolicIntegral.tanhPowerDivPowIntegral`,
  `HyperbolicIntegral.tanhPowerDivPowCoshIntegral`: improper hyperbolic tangent integrals
- `HyperbolicIntegral.TanhPowerIntegralCotangentHypothesis`,
  `HyperbolicIntegral.TanhPowerSechIntegralBetaHypothesis`: named compact cotangent-expansion
  hypotheses for $K(a, b)$ and $I_{m,n}^{\beta}$
-/

public section

open scoped PowerSeries

namespace PowerSeries

section HyperbolicAndTrigonometricQuotients

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal power series $\frac{\sinh X}{X} = \sum_{k \ge 0} \frac{X^{2k}}{(2k+1)!} \in
R\llbracket X \rrbracket$. -/
noncomputable def sinhDivX : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then algebraMap ℚ R (1 / (Nat.factorial (n + 1) : ℚ)) else 0

theorem sinhDivX_def :
    sinhDivX R = PowerSeries.mk fun n ↦
      if Even n then algebraMap ℚ R (1 / (Nat.factorial (n + 1) : ℚ)) else 0 := by
  rfl

@[simp]
theorem coeff_sinhDivX (n : ℕ) :
    coeff n (sinhDivX R) =
      if Even n then algebraMap ℚ R (1 / (Nat.factorial (n + 1) : ℚ)) else 0 := by
  rw [sinhDivX_def, coeff_mk]

@[simp]
theorem constantCoeff_sinhDivX : constantCoeff (sinhDivX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sinhDivX]
  simp

theorem isUnit_sinhDivX : IsUnit (sinhDivX R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_sinhDivX]
  exact isUnit_one

theorem X_mul_sinhDivX : (X : R⟦X⟧) * sinhDivX R = PowerSeries.sinh R := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | m
  · rw [coeff_zero_X_mul, coeff_sinh]
    simp
  · rw [coeff_succ_X_mul, coeff_sinhDivX, coeff_sinh]
    rcases Nat.even_or_odd m with hm | hm
    · have hm1 : Odd (m + 1) := hm.add_one
      simp [hm, hm1]
    · have hm1 : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr hm.add_one
      simp [Nat.not_even_iff_odd.mpr hm, hm1]

/-- The formal power series $X \coth X = \cosh X \cdot (\sinh X / X)^{-1} \in R\llbracket X
\rrbracket$. -/
noncomputable def xCothX : R⟦X⟧ :=
  PowerSeries.cosh R * ↑((isUnit_sinhDivX R).unit⁻¹)

theorem xCothX_def :
    xCothX R = PowerSeries.cosh R * ↑((isUnit_sinhDivX R).unit⁻¹) := by
  rfl

theorem sinhDivX_mul_xCothX : sinhDivX R * xCothX R = PowerSeries.cosh R := by
  rw [xCothX_def, mul_left_comm, (isUnit_sinhDivX R).mul_val_inv, mul_one]

@[simp]
theorem constantCoeff_xCothX : constantCoeff (xCothX R) = 1 := by
  have h := congrArg constantCoeff (sinhDivX_mul_xCothX R)
  rw [map_mul, constantCoeff_sinhDivX, one_mul, constantCoeff_cosh] at h
  exact h

theorem isUnit_xCothX : IsUnit (xCothX R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_xCothX]
  exact isUnit_one

/-- The formal power series $\frac{\sin X}{X} = \sum_{k \ge 0} \frac{(-1)^k X^{2k}}{(2k+1)!} \in
R\llbracket X \rrbracket$. -/
noncomputable def sinDivX : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (Nat.factorial (n + 1) : ℚ)) else 0

theorem sinDivX_def :
    sinDivX R = PowerSeries.mk fun n ↦
      if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (Nat.factorial (n + 1) : ℚ)) else 0 := by
  rfl

@[simp]
theorem coeff_sinDivX (n : ℕ) :
    coeff n (sinDivX R) =
      if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (Nat.factorial (n + 1) : ℚ)) else 0 := by
  rw [sinDivX_def, coeff_mk]

@[simp]
theorem constantCoeff_sinDivX : constantCoeff (sinDivX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sinDivX]
  simp

theorem isUnit_sinDivX : IsUnit (sinDivX R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_sinDivX]
  exact isUnit_one

theorem X_mul_sinDivX : (X : R⟦X⟧) * sinDivX R = PowerSeries.sin R := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.sin, coeff_mk]
  rcases n with _ | m
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_sinDivX]
    rcases Nat.even_or_odd m with hm | hm
    · have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
      rcases hm with ⟨k, rfl⟩
      have hdiv : (k + k + 1) / 2 = (k + k) / 2 := by omega
      simp [hnot, hdiv]
    · have hev : Even (m + 1) := hm.add_one
      simp [Nat.not_even_iff_odd.mpr hm, hev]

/-- The formal power series $X \cot X = \cos X \cdot (\sin X / X)^{-1} \in R\llbracket X
\rrbracket$. -/
noncomputable def xCotX : R⟦X⟧ :=
  PowerSeries.cos R * ↑((isUnit_sinDivX R).unit⁻¹)

theorem xCotX_def :
    xCotX R = PowerSeries.cos R * ↑((isUnit_sinDivX R).unit⁻¹) := by
  rfl

theorem sinDivX_mul_xCotX : sinDivX R * xCotX R = PowerSeries.cos R := by
  rw [xCotX_def, mul_left_comm, (isUnit_sinDivX R).mul_val_inv, mul_one]

@[simp]
theorem constantCoeff_xCotX : constantCoeff (xCotX R) = 1 := by
  have h := congrArg constantCoeff (sinDivX_mul_xCotX R)
  rw [map_mul, constantCoeff_sinDivX, one_mul, ← coeff_zero_eq_constantCoeff, PowerSeries.cos,
    coeff_mk] at h
  simpa using h

theorem isUnit_xCotX : IsUnit (xCotX R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_xCotX]
  exact isUnit_one

/-- The formal power series $\frac{X}{\sin X} = (\sin X / X)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def xDivSinX : R⟦X⟧ :=
  ↑((isUnit_sinDivX R).unit⁻¹)

theorem xDivSinX_def : xDivSinX R = ↑((isUnit_sinDivX R).unit⁻¹) := by
  rfl

theorem sinDivX_mul_xDivSinX : sinDivX R * xDivSinX R = 1 := by
  rw [xDivSinX_def]
  exact (isUnit_sinDivX R).mul_val_inv

theorem isUnit_cos : IsUnit (PowerSeries.cos R) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, PowerSeries.cos, coeff_mk]
  simp

/-- Algebraic identity $\sec u \cdot (u \cot u)^{m+1} = \frac{u}{\sin u} (u \cot u)^m$ in
$R\llbracket X \rrbracket$. -/
theorem inv_cos_mul_xCotX_pow_succ (m : ℕ) :
    (↑((isUnit_cos R).unit⁻¹) : R⟦X⟧) * xCotX R ^ (m + 1) = xDivSinX R * xCotX R ^ m := by
  rw [pow_succ', ← mul_assoc, xCotX_def, xDivSinX_def, ← mul_assoc]
  congr 1
  rw [(isUnit_cos R).val_inv_mul, one_mul]

private theorem even_series_mul_odd_coeff {A : Type*} [CommRing A] {f g : A⟦X⟧}
    (hf : ∀ j : ℕ, coeff (2 * j + 1) f = 0)
    (hg : ∀ j : ℕ, coeff (2 * j + 1) g = 0) (j : ℕ) :
    coeff (2 * j + 1) (f * g) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rcases Nat.even_or_odd ab.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hodd : ∃ m, ab.2 = 2 * m + 1 := ⟨j - k, by omega⟩
    rcases hodd with ⟨m, hm⟩
    rw [hm, hg m, mul_zero]
  · rw [hk, hf k, zero_mul]

theorem coeff_two_mul_add_one_xCothX (j : ℕ) :
    coeff (2 * j + 1) (xCothX R) = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      have hc := congrArg (coeff (2 * j + 1)) (sinhDivX_mul_xCothX R)
      rw [coeff_cosh, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩), coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (sinhDivX R) * coeff k (xCothX R)),
        Finset.sum_range_succ'] at hc
      have hzero :
          (∑ k ∈ Finset.range (2 * j + 1),
            coeff (k + 1) (sinhDivX R) * coeff (2 * j + 1 - (k + 1)) (xCothX R)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [coeff_sinhDivX,
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, by ring⟩), zero_mul]
        · have hsub : 2 * j + 1 - (2 * m + 1 + 1) = 2 * (j - 1 - m) + 1 := by omega
          have hlt : j - 1 - m < j := by omega
          rw [hsub, ih (j - 1 - m) hlt, mul_zero]
      rw [hzero, zero_add, Nat.sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_sinhDivX,
        one_mul] at hc
      exact hc

theorem coeff_two_mul_add_one_xCotX (j : ℕ) :
    coeff (2 * j + 1) (xCotX R) = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      have hc := congrArg (coeff (2 * j + 1)) (sinDivX_mul_xCotX R)
      rw [PowerSeries.cos, coeff_mk, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩),
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (sinDivX R) * coeff k (xCotX R)),
        Finset.sum_range_succ'] at hc
      have hzero :
          (∑ k ∈ Finset.range (2 * j + 1),
            coeff (k + 1) (sinDivX R) * coeff (2 * j + 1 - (k + 1)) (xCotX R)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [coeff_sinDivX,
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, by ring⟩), zero_mul]
        · have hsub : 2 * j + 1 - (2 * m + 1 + 1) = 2 * (j - 1 - m) + 1 := by omega
          have hlt : j - 1 - m < j := by omega
          rw [hsub, ih (j - 1 - m) hlt, mul_zero]
      rw [hzero, zero_add, Nat.sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_sinDivX,
        one_mul] at hc
      exact hc

/-- Every power $(w \coth w)^n$ is an even formal series: $[w^{2j+1}](w \coth w)^n = 0$. -/
theorem coeff_two_mul_add_one_xCothX_pow (n j : ℕ) :
    coeff (2 * j + 1) (xCothX R ^ n) = 0 := by
  induction n generalizing j with
  | zero =>
      rw [pow_zero, coeff_one, ite_eq_right (by omega)]
  | succ n ih =>
      rw [pow_succ']
      exact even_series_mul_odd_coeff (coeff_two_mul_add_one_xCothX R) ih j

/-- Sign-alternation identity $[w^{2j}](w \coth w) = (-1)^j [u^{2j}](u \cot u)$. -/
theorem coeff_two_mul_xCothX_eq (j : ℕ) :
    coeff (2 * j) (xCothX R) =
      algebraMap ℚ R ((-1 : ℚ) ^ j) * coeff (2 * j) (xCotX R) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      have hc1 := congrArg (coeff (2 * j)) (sinhDivX_mul_xCothX R)
      have hc2 := congrArg (coeff (2 * j)) (sinDivX_mul_xCotX R)
      rw [coeff_cosh, ite_eq_left (even_two_mul j), coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (sinhDivX R) * coeff k (xCothX R)),
        Finset.sum_range_succ'] at hc1
      rw [PowerSeries.cos, coeff_mk, ite_eq_left (even_two_mul j), coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (sinDivX R) * coeff k (xCotX R)),
        Finset.sum_range_succ'] at hc2
      have hsum :
          (∑ k ∈ Finset.range (2 * j),
            coeff (k + 1) (sinhDivX R) * coeff (2 * j - (k + 1)) (xCothX R)) =
          algebraMap ℚ R ((-1 : ℚ) ^ j) *
            (∑ k ∈ Finset.range (2 * j),
              coeff (k + 1) (sinDivX R) * coeff (2 * j - (k + 1)) (xCotX R)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [coeff_sinhDivX, coeff_sinDivX,
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, by ring⟩),
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, by ring⟩)]
          ring
        · have hsub : 2 * j - (2 * m + 1 + 1) = 2 * (j - 1 - m) := by omega
          have hlt : j - 1 - m < j := by omega
          have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
          rw [hsub, ih (j - 1 - m) hlt, coeff_sinhDivX, coeff_sinDivX,
            ite_eq_left hev, ite_eq_left hev]
          have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [hdiv]
          have hidx : m + 1 + (j - 1 - m) = j := by omega
          have hpow : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (j - 1 - m) = (-1 : ℚ) ^ j := by
            rw [← pow_add, hidx]
          calc
            algebraMap ℚ R (1 / (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) *
                (algebraMap ℚ R ((-1 : ℚ) ^ (j - 1 - m)) *
                  coeff (2 * (j - 1 - m)) (xCotX R))
              = algebraMap ℚ R ((-1 : ℚ) ^ (j - 1 - m) /
                  (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) *
                  coeff (2 * (j - 1 - m)) (xCotX R) := by
                  rw [← mul_assoc, ← map_mul]
                  ring_nf
            _ = algebraMap ℚ R ((-1 : ℚ) ^ j) *
                  (algebraMap ℚ R ((-1 : ℚ) ^ (m + 1) /
                    (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) *
                    coeff (2 * (j - 1 - m)) (xCotX R)) := by
                  rw [← mul_assoc, ← map_mul]
                  congr 2
                  have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
                    rw [← pow_add, ← two_mul, pow_mul]
                    norm_num
                  calc
                    (-1 : ℚ) ^ (j - 1 - m) / (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)
                      = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1)) *
                          ((-1 : ℚ) ^ (j - 1 - m) /
                            (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) := by
                          rw [hsq, one_mul]
                    _ = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (j - 1 - m)) *
                          ((-1 : ℚ) ^ (m + 1) /
                            (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) := by ring
                    _ = (-1 : ℚ) ^ j *
                          ((-1 : ℚ) ^ (m + 1) /
                            (Nat.factorial (2 * m + 1 + 1 + 1) : ℚ)) := by
                          rw [hpow]
      have hdivj : (2 * j) / 2 = j := Nat.mul_div_cancel_left j (by decide)
      rw [Nat.sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_sinhDivX, one_mul] at hc1
      rw [Nat.sub_zero, coeff_zero_eq_constantCoeff, constantCoeff_sinDivX, one_mul, hdivj] at hc2
      have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have hc2' := congrArg (algebraMap ℚ R ((-1 : ℚ) ^ j) * ·) hc2
      rw [mul_add, ← hsum, ← map_mul, ← mul_div_assoc, hsq] at hc2'
      linear_combination hc1 - hc2'

/-- Power sign-alternation identity $[w^{2j}](w \coth w)^n = (-1)^j [u^{2j}](u \cot u)^n$
corresponding to $(i u)\coth(i u) = u \cot u$. -/
theorem coeff_two_mul_xCothX_pow_eq (n j : ℕ) :
    coeff (2 * j) (xCothX R ^ n) =
      algebraMap ℚ R ((-1 : ℚ) ^ j) * coeff (2 * j) (xCotX R ^ n) := by
  induction n generalizing j with
  | zero =>
      rcases j with _ | j
      · simp
      · simp [coeff_one]
  | succ n ih =>
      rw [pow_succ', pow_succ', coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (xCothX R) * coeff k (xCothX R ^ n)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k ↦ coeff i (xCotX R) * coeff k (xCotX R ^ n)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hsub : 2 * j - (m + m) = 2 * (j - m) := by omega
        have hm2 : m + m = 2 * m := by ring
        rw [hsub, hm2, coeff_two_mul_xCothX_eq R m, ih (j - m)]
        have hpow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (j - m) = (-1 : ℚ) ^ j := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc
          algebraMap ℚ R ((-1 : ℚ) ^ m) * coeff (2 * m) (xCotX R) *
              (algebraMap ℚ R ((-1 : ℚ) ^ (j - m)) * coeff (2 * (j - m)) (xCotX R ^ n))
            = algebraMap ℚ R ((-1 : ℚ) ^ m * (-1 : ℚ) ^ (j - m)) *
                (coeff (2 * m) (xCotX R) * coeff (2 * (j - m)) (xCotX R ^ n)) := by
                rw [map_mul]
                ring
          _ = algebraMap ℚ R ((-1 : ℚ) ^ j) *
                (coeff (2 * m) (xCotX R) * coeff (2 * (j - m)) (xCotX R ^ n)) := by rw [hpow]
      · rw [coeff_two_mul_add_one_xCothX R m, coeff_two_mul_add_one_xCotX R m]
        ring

/-- Formal binomial power series $(1 - X^2)^{-1/2} = \sum_{k \ge 0} \frac{\binom{2k}{k}}{4^k}
X^{2k} \in R\llbracket X \rrbracket$. -/
noncomputable def invSqrtOneSubSq : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then algebraMap ℚ R (((n.choose (n / 2)) : ℚ) / (4 : ℚ) ^ (n / 2)) else 0

theorem invSqrtOneSubSq_def :
    invSqrtOneSubSq R = PowerSeries.mk fun n ↦
      if Even n then algebraMap ℚ R (((n.choose (n / 2)) : ℚ) / (4 : ℚ) ^ (n / 2)) else 0 := by
  rfl

@[simp]
theorem coeff_invSqrtOneSubSq (n : ℕ) :
    coeff n (invSqrtOneSubSq R) =
      if Even n then algebraMap ℚ R (((n.choose (n / 2)) : ℚ) / (4 : ℚ) ^ (n / 2)) else 0 := by
  rw [invSqrtOneSubSq_def, coeff_mk]

@[simp]
theorem constantCoeff_invSqrtOneSubSq : constantCoeff (invSqrtOneSubSq R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_invSqrtOneSubSq]
  simp

/-- Formal differential equation $(1 - X^2) \frac{d}{dX}(1 - X^2)^{-1/2} = X (1 - X^2)^{-1/2}$. -/
theorem one_sub_X_sq_mul_derivative_invSqrtOneSubSq :
    (1 - (X : R⟦X⟧) ^ 2) * d⁄dX (invSqrtOneSubSq R) =
      (X : R⟦X⟧) * invSqrtOneSubSq R := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, coeff_derivative]
  rcases n with _ | m
  · rw [coeff_zero_X_mul, coeff_invSqrtOneSubSq]
    simp
  · rw [coeff_X_pow_mul', coeff_succ_X_mul]
    rcases m with _ | m'
    · rw [ite_eq_right (by omega), sub_zero, coeff_invSqrtOneSubSq, coeff_invSqrtOneSubSq]
      simp only [Nat.reduceAdd, Nat.even_iff, Nat.reduceMod, ↓reduceIte,
        Nat.choose_self, Nat.cast_one, Nat.reduceDiv, pow_one, Even.zero,
        pow_zero, div_one]
      have h24 : ((2 : ℕ).choose 1 : ℚ) / 4 = 1 / 2 := by norm_num
      rw [h24]
      have h2 : (1 : R) + 1 = algebraMap ℚ R 2 := by rw [map_ofNat]; norm_num
      rw [h2, ← map_mul]
      norm_num
    · have hle : 2 ≤ m' + 1 + 1 := by omega
      have hsub : m' + 1 + 1 - 2 = m' := by omega
      rw [ite_eq_left hle, hsub, coeff_derivative]
      simp only [coeff_invSqrtOneSubSq]
      rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hnot1 : ¬ Even (k + k + 1 + 1 + 1) :=
          Nat.not_even_iff_odd.mpr ⟨k + 1, by ring⟩
        have hnot2 : ¬ Even (k + k + 1) :=
          Nat.not_even_iff_odd.mpr ⟨k, by ring⟩
        simp [hnot1, hnot2]
      · have he1 : Even (2 * k + 1 + 1 + 1 + 1) := ⟨k + 2, by ring⟩
        have he2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
        rw [ite_eq_left he1, ite_eq_left he2]
        have hdiv1 : (2 * k + 1 + 1 + 1 + 1) / 2 = k + 2 := by omega
        have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have hidx1 : 2 * k + 1 + 1 + 1 + 1 = 2 * (k + 2) := by omega
        have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hdiv1, hdiv2, hidx1, hidx2]
        have hcast1 :
            ((2 * (k + 1) + 1 : ℕ) : R) + 1 = algebraMap ℚ R ((2 * (k + 2) : ℕ) : ℚ) := by
          simp [Nat.cast_add, Nat.cast_mul, map_ofNat]; ring
        have hcast2 :
            ((2 * k + 1 : ℕ) : R) + 1 = algebraMap ℚ R ((2 * (k + 1) : ℕ) : ℚ) := by
          simp [Nat.cast_add, Nat.cast_mul, map_ofNat]; ring
        rw [hcast1, hcast2, ← map_mul, ← map_mul, ← map_sub]
        congr 1
        have hchoose :
            ((2 * (k + 2)).choose (k + 2) : ℚ) * (k + 2 : ℚ) =
              2 * (2 * k + 3 : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ) := by
          have hnat :
              (2 * (k + 2)).choose (k + 2) * (k + 2) =
                2 * (2 * k + 3) * (2 * (k + 1)).choose (k + 1) := by
            have h1 := Nat.choose_succ_succ (2 * k + 3) (k + 1)
            have h2 : (2 * k + 3).choose (k + 2) = (2 * k + 3).choose (k + 1) := by
              rw [← Nat.choose_symm (by omega : k + 2 ≤ 2 * k + 3)]
              congr 1
              omega
            have h3 := Nat.choose_succ_succ (2 * k + 2) k
            have h4 := Nat.choose_succ_right_eq (2 * k + 2) k
            have heq1 : 2 * (k + 2) = 2 * k + 3 + 1 := by omega
            have heq2 : 2 * (k + 1) = 2 * k + 2 := by omega
            have heq3 : 2 * k + 2 - k = k + 2 := by omega
            rw [heq1, heq2]
            rw [heq3] at h4
            nlinarith
          exact_mod_cast hnat
        have hpow4 : (4 : ℚ) ^ (k + 2) = 4 * (4 : ℚ) ^ (k + 1) := by ring
        rw [hpow4]
        have h4ne : (4 : ℚ) ^ (k + 1) ≠ 0 := by positivity
        field_simp [h4ne]
        push_cast at *
        linarith

/-- Square identity $(1 - X^2) \bigl((1 - X^2)^{-1/2}\bigr)^2 = 1$ in $R\llbracket X
\rrbracket$. -/
theorem one_sub_X_sq_mul_invSqrtOneSubSq_sq :
    (1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R ^ 2 = 1 := by
  let D : R⟦X⟧ := (1 - (X : R⟦X⟧) ^ 2) * invSqrtOneSubSq R ^ 2 - 1
  have hD0 : coeff 0 D = 0 := by
    simp [D, coeff_zero_eq_constantCoeff]
  have hdD : d⁄dX D = 0 := by
    dsimp [D]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
    have hd1 : d⁄dX (1 - (X : R⟦X⟧) ^ 2) = -((2 : R) • (X : R⟦X⟧)) := by
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz_pow, derivative_X]
      simp [two_smul]
    rw [hd1]
    calc
      (1 - (X : R⟦X⟧) ^ 2) • ((2 : ℕ) • (invSqrtOneSubSq R ^ (2 - 1) * d⁄dX (invSqrtOneSubSq R))) +
          invSqrtOneSubSq R ^ 2 • -((2 : R) • (X : R⟦X⟧))
        = (2 : R) • (invSqrtOneSubSq R *
            ((1 - (X : R⟦X⟧) ^ 2) * d⁄dX (invSqrtOneSubSq R) -
              (X : R⟦X⟧) * invSqrtOneSubSq R)) := by
            simp only [two_smul]
            ring
      _ = 0 := by
            rw [one_sub_X_sq_mul_derivative_invSqrtOneSubSq, sub_self, mul_zero, smul_zero]
  have hD_zero : D = 0 := by
    apply PowerSeries.ext
    intro n
    rcases n with _ | m
    · rw [map_zero]
      exact hD0
    · have hc := congrArg (coeff m) hdD
      rw [coeff_derivative, map_zero] at hc
      have hcast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by push_cast; ring
      rw [hcast] at hc
      have hmul := congrArg (· * algebraMap ℚ R (1 / ((m : ℚ) + 1))) hc
      rw [zero_mul, mul_assoc, ← map_mul, mul_one_div_cancel (by positivity),
        map_one, mul_one] at hmul
      exact hmul
  exact sub_eq_zero.mp hD_zero

end HyperbolicAndTrigonometricQuotients

end PowerSeries

namespace HyperbolicIntegral

open scoped PowerSeries

/-- Improper hyperbolic tangent integral $K(a, b) = \int_0^\infty \frac{\tanh^a x}{x^b}\,dx$. -/
noncomputable def tanhPowerDivPowIntegral (a b : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.tanh x ^ a / x ^ b

theorem tanhPowerDivPowIntegral_def (a b : ℕ) :
    tanhPowerDivPowIntegral a b = ∫ x in Set.Ioi (0 : ℝ), Real.tanh x ^ a / x ^ b := by
  rfl

/-- Improper hyperbolic tangent-secant integral
$I_{m,n}^{\beta} = \int_0^\infty \frac{\tanh^m x}{x^n \cosh x}\,dx$. -/
noncomputable def tanhPowerDivPowCoshIntegral (m n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.tanh x ^ m / (x ^ n * Real.cosh x)

theorem tanhPowerDivPowCoshIntegral_def (m n : ℕ) :
    tanhPowerDivPowCoshIntegral m n =
      ∫ x in Set.Ioi (0 : ℝ), Real.tanh x ^ m / (x ^ n * Real.cosh x) := by
  rfl

/-- Compact cotangent-coefficient formula for improper hyperbolic tangent integrals
$K(a,b) = \int_0^\infty (\tanh^a x / x^b)\,dx$ (Talla Waffo, *Compact Coefficient Formulae
for Logarithmic Tangent and Hyperbolic Integrals*, 2026, arXiv:2607.12306). -/
def TanhPowerIntegralCotangentHypothesis : Prop :=
  ∀ ⦃a b : ℕ⦄, 2 ≤ b → b ≤ a → a % 2 = b % 2 →
    tanhPowerDivPowIntegral a b =
      (-1 : ℝ) ^ ((a - b) / 2) *
        ∑ p ∈ Finset.Icc (b / 2) ((a + b - 2) / 2),
          ((2 * p).choose (b - 1) : ℝ) * ((2 : ℝ) ^ (2 * p + 1) - 1) *
            ((riemannZeta (2 * p + 1 : ℂ)).re / Real.pi ^ (2 * p)) *
            PowerSeries.coeff (a + b - 2 - 2 * p) (PowerSeries.xCotX ℝ ^ a)

@[simp]
theorem tanhPowerIntegralCotangentHypothesis_iff :
    TanhPowerIntegralCotangentHypothesis ↔
      ∀ ⦃a b : ℕ⦄, 2 ≤ b → b ≤ a → a % 2 = b % 2 →
        tanhPowerDivPowIntegral a b =
          (-1 : ℝ) ^ ((a - b) / 2) *
            ∑ p ∈ Finset.Icc (b / 2) ((a + b - 2) / 2),
              ((2 * p).choose (b - 1) : ℝ) * ((2 : ℝ) ^ (2 * p + 1) - 1) *
                ((riemannZeta (2 * p + 1 : ℂ)).re / Real.pi ^ (2 * p)) *
                PowerSeries.coeff (a + b - 2 - 2 * p) (PowerSeries.xCotX ℝ ^ a) := by
  exact Iff.rfl

/-- Compact cotangent-coefficient formula for improper hyperbolic tangent-secant integrals
$I_{m,n}^{\beta} = \int_0^\infty (\tanh^m x / (x^n \cosh x))\,dx$ (Talla Waffo, *Dirichlet Beta
Analogues, Sign Alternation, and Lerch Unification of Hyperbolic and Logarithmic Tangent
Integrals*, 2026, arXiv:2608.27717). -/
def TanhPowerSechIntegralBetaHypothesis : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ n → n ≤ m → (m + n) % 2 = 0 →
    tanhPowerDivPowCoshIntegral m n =
      (-1 : ℝ) ^ ((m - n) / 2) *
        ∑ p ∈ Finset.Icc ((n + 1) / 2) ((m + n) / 2),
          (2 : ℝ) ^ (2 * p) * (((2 * p - 1).choose (n - 1) : ℝ)) *
            ((PaperLib.DirichletBeta.dirichletBeta (2 * p : ℂ)).re / Real.pi ^ (2 * p - 1)) *
            PowerSeries.coeff (m + n - 2 * p) (PowerSeries.xDivSinX ℝ * PowerSeries.xCotX ℝ ^ m)

@[simp]
theorem tanhPowerSechIntegralBetaHypothesis_iff :
    TanhPowerSechIntegralBetaHypothesis ↔
      ∀ ⦃m n : ℕ⦄, 1 ≤ n → n ≤ m → (m + n) % 2 = 0 →
        tanhPowerDivPowCoshIntegral m n =
          (-1 : ℝ) ^ ((m - n) / 2) *
            ∑ p ∈ Finset.Icc ((n + 1) / 2) ((m + n) / 2),
              (2 : ℝ) ^ (2 * p) * (((2 * p - 1).choose (n - 1) : ℝ)) *
                ((PaperLib.DirichletBeta.dirichletBeta (2 * p : ℂ)).re / Real.pi ^ (2 * p - 1)) *
                PowerSeries.coeff (m + n - 2 * p)
                  (PowerSeries.xDivSinX ℝ * PowerSeries.xCotX ℝ ^ m) := by
  exact Iff.rfl

end HyperbolicIntegral
