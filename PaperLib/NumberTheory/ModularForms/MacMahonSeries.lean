/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.CentralFactorialFirst
public import PaperLib.Combinatorics.SymmetricFunction.PowerSeriesEval
public import PaperLib.NumberTheory.ModularForms.QuasiModularSeries

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# MacMahon Divisor-Sum $q$-Series and Central Factorial Quasimodular Expansion

This module constructs MacMahon's sums-of-divisors formal power series
$A_r(X) = \mathrm{evalSeq}(x)(e_r)$ and power-sum companions
$P_r(X) = \mathrm{evalSeq}(x)(p_r)$ via evaluation of symmetric functions at the
sublinear-vanishing sequence
$x_m(X) = X^{m+1} / (1 - X^{m+1})^2 = \sum_{c \ge 1} c\, X^{c(m+1)} \in R\llbracket X \rrbracket$,
and proves the closed central-factorial expansion of $P_r(X)$ in the rational quasimodular algebra
$\mathcal{M} = \mathbb{Q}[G_2, G_4, G_6]$, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MacMahonSeries.macMahonVar`: the $(m + 1)$-th MacMahon formal power series
  $x_m(X) = \sum_{c \ge 1} c\, X^{c(m+1)} \in R\llbracket X \rrbracket$.
- `MacMahonSeries.macMahonDivisorSum`: MacMahon's sums-of-divisors $q$-series
  $A_r(X) := \mathrm{evalSeq}(x)(e_r)$.
- `MacMahonSeries.macMahonPowerSum`: MacMahon's power-sum $q$-series
  $P_r(X) := \mathrm{evalSeq}(x)(p_r)$ for $r \ge 1$, with $P_0 = 0$.
- `MacMahonSeries.macMahonPowerSumSeries`: bundled element $P_r \in \mathcal{M}$.

## Main results

- `MacMahonSeries.isSublinearVanishing_macMahonVar`,
  `MacMahonSeries.one_sub_X_pow_sq_mul_macMahonVar`: sublinear vanishing of $x_m(X)$ and the
  rational-function identity $(1 - X^{m+1})^2 x_m(X) = X^{m+1}$.
- `MacMahonSeries.coeff_macMahonPowerSum`: divisor-sum Fourier expansion
  $[X^N] P_r = \sum_{d \mid N} \binom{d + r - 1}{2r - 1}$ for $r \ge 1$ and $N \ge 1$.
- `MacMahonSeries.macMahonPowerSum_eq_sum_evenFirst`,
  `MacMahonSeries.macMahonPowerSum_mem_quasimodularQAlg`,
  `MacMahonSeries.macMahonPowerSumSeries_mem_weightFiltration`: closed formula
  $P_r = \frac{1}{(2r-1)!} \sum_{j=1}^r t(2r, 2j)(2j - 1)!(G_{2j} - \beta_{2j})$ and
  filtration membership $P_r \in F_{\le 2r}\mathcal{M}$.

## References

- George E. Andrews, *The Theory of Partitions*, Cambridge University Press, Cambridge (1984),
  doi:10.1017/cbo9780511608650.
- George E. Andrews and Simon C. F. Rose, *MacMahon's sum-of-divisors functions, Chebyshev
  polynomials, and quasi-modular forms*, J. Reine Angew. Math. **676** (2013), 97–103,
  doi:10.1515/crelle.2011.179.
- Jan Hendrik Bruinier, Gerard van der Geer, Günter Harder, and Don Zagier, *The 1-2-3 of
  Modular Forms*, Universitext, Springer, Berlin (2008), doi:10.1007/978-3-540-74119-0.
- Masanobu Kaneko and Don Zagier, *A Generalized Jacobi Theta Function and Quasimodular Forms*,
  in *The Moduli Space of Curves*, Progr. Math. **129**, Birkhäuser, Boston (1995), 165–172,
  doi:10.1007/978-1-4612-4264-2_6.

## Tags

MacMahon divisor sums, q-series, symmetric functions, central factorial numbers, quasimodular forms
-/

public noncomputable section

namespace MacMahonSeries

open Finset QuasimodularSeries
open scoped DirectSum PowerSeries

/-- The $(m + 1)$-th MacMahon formal power series
$x_m(X) = \frac{X^{m+1}}{(1 - X^{m+1})^2} = \sum_{c \ge 1} c\, X^{c(m+1)} \in R\llbracket X
\rrbracket$. -/
def macMahonVar (R : Type*) [CommSemiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m + 1 ∣ n then ((n / (m + 1) : ℕ) : R) else 0

/-- Unfolding identity for `MacMahonSeries.macMahonVar`. -/
theorem macMahonVar_def (R : Type*) [CommSemiring R] (m : ℕ) :
    macMahonVar R m =
      PowerSeries.mk fun n ↦ if m + 1 ∣ n then ((n / (m + 1) : ℕ) : R) else 0 := by
  rw [macMahonVar]

@[simp, grind =]
theorem coeff_macMahonVar (R : Type*) [CommSemiring R] (m n : ℕ) :
    PowerSeries.coeff n (macMahonVar R m) =
      if m + 1 ∣ n then ((n / (m + 1) : ℕ) : R) else 0 := by
  rw [macMahonVar_def, PowerSeries.coeff_mk]

@[simp]
theorem map_macMahonVar {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (m : ℕ) :
    PowerSeries.map φ (macMahonVar R m) = macMahonVar S m := by
  ext n
  rw [PowerSeries.coeff_map, coeff_macMahonVar, coeff_macMahonVar]
  split_ifs <;> simp

/-- Sublinear vanishing $[X^n] x_m = 0$ for all $n \le m$. -/
theorem isSublinearVanishing_macMahonVar (R : Type*) [CommSemiring R] :
    SymPowerSeries.IsSublinearVanishing (macMahonVar R) := by
  intro m n hnm
  rw [coeff_macMahonVar]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    omega

private lemma macMahonVar_eq_expand_zero (R : Type*) [CommRing R] (m : ℕ) :
    macMahonVar R m = (macMahonVar R 0).expand (m + 1) (Nat.succ_ne_zero m) := by
  ext n
  rw [PowerSeries.coeff_expand, coeff_macMahonVar, coeff_macMahonVar]
  simp

private lemma one_sub_X_sq_mul_macMahonVar_zero (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧)) ^ 2 * macMahonVar R 0 = PowerSeries.X := by
  have hexp :
      (1 - (PowerSeries.X : R⟦X⟧)) ^ 2 * macMahonVar R 0 =
        macMahonVar R 0 - 2 * (PowerSeries.X * macMahonVar R 0) +
          PowerSeries.X * (PowerSeries.X * macMahonVar R 0) := by
    ring
  rw [hexp]
  ext n
  have hcoeff (m : ℕ) : PowerSeries.coeff m (macMahonVar R 0) = (m : R) := by
    rw [coeff_macMahonVar, zero_add, ite_eq_left (one_dvd m), Nat.div_one]
  rcases n with _ | _ | k
  · rw [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul, hcoeff 0, PowerSeries.coeff_X, ite_eq_right zero_ne_one]
    norm_num
  · rw [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, hcoeff 1, hcoeff 0,
      PowerSeries.coeff_X, ite_eq_left rfl]
    norm_num
  · rw [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      hcoeff (k + 2), hcoeff (k + 1), hcoeff k, PowerSeries.coeff_X,
      ite_eq_right (by omega : k + 2 ≠ 1)]
    push_cast
    ring

/-- Rational-function identity $(1 - X^{m+1})^2 x_m(X) = X^{m+1}$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_sq_mul_macMahonVar (R : Type*) [CommRing R] (m : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ 2 * macMahonVar R m =
      (PowerSeries.X : R⟦X⟧) ^ (m + 1) := by
  have h0 := congrArg (PowerSeries.expand (m + 1) (Nat.succ_ne_zero m))
    (one_sub_X_sq_mul_macMahonVar_zero R)
  simpa [← macMahonVar_eq_expand_zero] using h0

/-- MacMahon's sums-of-divisors $q$-series $A_r(X) := \mathrm{evalSeq}(x)(e_r) \in R\llbracket X
\rrbracket$. -/
def macMahonDivisorSum (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  SymPowerSeries.evalSeq (macMahonVar R) (isSublinearVanishing_macMahonVar R)
    (DirectSum.of _ r (TauCeti.stableEsymm R r))

/-- Unfolding identity for `MacMahonSeries.macMahonDivisorSum`. -/
theorem macMahonDivisorSum_def (R : Type*) [CommRing R] (r : ℕ) :
    macMahonDivisorSum R r =
      SymPowerSeries.evalSeq (macMahonVar R) (isSublinearVanishing_macMahonVar R)
        (DirectSum.of _ r (TauCeti.stableEsymm R r)) := by
  rw [macMahonDivisorSum]

@[simp, grind =]
theorem macMahonDivisorSum_zero (R : Type*) [CommRing R] : macMahonDivisorSum R 0 = 1 := by
  ext N
  rw [macMahonDivisorSum_def, SymPowerSeries.coeff_evalSeq_of_stableEsymm,
    MvPolynomial.esymm_zero, map_one]

/-- MacMahon power-sum $q$-series $P_r(X) := \mathrm{evalSeq}(x)(p_r) \in R\llbracket X \rrbracket$
for $r \ge 1$, with $P_0 = 0$. -/
def macMahonPowerSum (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  if hr : r = 0 then 0
  else SymPowerSeries.evalSeq (macMahonVar R) (isSublinearVanishing_macMahonVar R)
    (DirectSum.of _ r (TauCeti.stablePsum R hr))

/-- Unfolding identity for `MacMahonSeries.macMahonPowerSum`. -/
theorem macMahonPowerSum_def (R : Type*) [CommRing R] (r : ℕ) :
    macMahonPowerSum R r =
      if hr : r = 0 then 0
      else SymPowerSeries.evalSeq (macMahonVar R) (isSublinearVanishing_macMahonVar R)
        (DirectSum.of _ r (TauCeti.stablePsum R hr)) := by
  rw [macMahonPowerSum]

/-- Formula for `macMahonPowerSum R r` when `r ≠ 0`. -/
theorem macMahonPowerSum_of_ne_zero (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) :
    macMahonPowerSum R r =
      SymPowerSeries.evalSeq (macMahonVar R) (isSublinearVanishing_macMahonVar R)
        (DirectSum.of _ r (TauCeti.stablePsum R hr)) := by
  rw [macMahonPowerSum_def, dite_eq_right hr]

private def negBinomSeries (R : Type*) [CommRing R] (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ ((d + s).choose s : R)

private lemma one_sub_X_mul_negBinomSeries (R : Type*) [CommRing R] (s : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧)) * negBinomSeries R (s + 1) = negBinomSeries R s := by
  rw [sub_mul, one_mul]
  ext d
  rcases d with _ | d
  · simp [negBinomSeries]
  · simp only [map_sub, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
    have hpas : (d + 1 + (s + 1)).choose (s + 1) =
        (d + (s + 1)).choose (s + 1) + (d + 1 + s).choose s := by
      rw [show d + 1 + (s + 1) = (d + s + 1) + 1 by omega,
        show d + (s + 1) = d + s + 1 by omega,
        show d + 1 + s = d + s + 1 by omega, Nat.choose_succ_succ, add_comm]
    rw [hpas, Nat.cast_add]
    ring

private lemma one_sub_X_pow_mul_negBinomSeries (R : Type*) [CommRing R] (s : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧)) ^ (s + 1) * negBinomSeries R s = 1 := by
  induction s with
  | zero =>
    rw [pow_one, sub_mul, one_mul]
    ext d
    rcases d with _ | d <;> simp [negBinomSeries]
  | succ s ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_negBinomSeries, ih]

private lemma coeff_macMahonVar_zero_pow (R : Type*) [CommRing R] {r : ℕ} (hr : 0 < r) (d : ℕ) :
    PowerSeries.coeff d (macMahonVar R 0 ^ r) = ((d + r - 1).choose (2 * r - 1) : R) := by
  -- Step 1: Identify `x₀^r` with `X^r * negBinomSeries R (2r - 1)` by canceling `(1 - X)^(2r)`.
  have hu1 : IsUnit (1 - (PowerSeries.X : R⟦X⟧)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu : IsUnit ((1 - (PowerSeries.X : R⟦X⟧)) ^ (2 * r)) := hu1.pow (2 * r)
  set m := 2 * r - 1
  have hm : 2 * r = m + 1 := by omega
  have heq :
      macMahonVar R 0 ^ r =
        (PowerSeries.X : R⟦X⟧) ^ r * negBinomSeries R m := by
    refine hu.mul_left_cancel ?_
    have hL :
        (1 - (PowerSeries.X : R⟦X⟧)) ^ (2 * r) * macMahonVar R 0 ^ r =
          (PowerSeries.X : R⟦X⟧) ^ r := by
      rw [pow_mul, ← mul_pow, one_sub_X_sq_mul_macMahonVar_zero]
    have hR :
        (1 - (PowerSeries.X : R⟦X⟧)) ^ (2 * r) *
            ((PowerSeries.X : R⟦X⟧) ^ r * negBinomSeries R m) =
          (PowerSeries.X : R⟦X⟧) ^ r := by
      calc
        (1 - (PowerSeries.X : R⟦X⟧)) ^ (2 * r) *
            ((PowerSeries.X : R⟦X⟧) ^ r * negBinomSeries R m)
          = (PowerSeries.X : R⟦X⟧) ^ r *
              ((1 - (PowerSeries.X : R⟦X⟧)) ^ (m + 1) * negBinomSeries R m) := by
            rw [hm]; ring
        _ = (PowerSeries.X : R⟦X⟧) ^ r := by
            rw [one_sub_X_pow_mul_negBinomSeries, mul_one]
    exact hL.trans hR.symm
  -- Step 2: Read off the `X^d` coefficient after shifting by `X^r`.
  rw [heq, PowerSeries.coeff_X_pow_mul']
  split_ifs with hdr
  · rw [negBinomSeries, PowerSeries.coeff_mk, show d - r + m = d + r - 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Divisor-sum Fourier expansion $[X^N] P_r = \sum_{d \mid N} \binom{d + r - 1}{2r - 1}$ for
$r \ge 1$ and $N \ge 1$, with $[X^0] P_r = 0$. -/
theorem coeff_macMahonPowerSum (R : Type*) [CommRing R] {r : ℕ} (hr : 0 < r) (N : ℕ) :
    PowerSeries.coeff N (macMahonPowerSum R r) =
      if N = 0 then 0 else ∑ d ∈ N.divisors, ((d + r - 1).choose (2 * r - 1) : R) := by
  rw [macMahonPowerSum_of_ne_zero R hr.ne', SymPowerSeries.coeff_evalSeq_of_stablePsum]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [ite_eq_right hN]
    -- Step 1: Compute `[X^N] (x_m^r)` via expansion `X ↦ X^(m + 1)`.
    have hterm (m : ℕ) :
        PowerSeries.coeff N (macMahonVar R m ^ r) =
          if m + 1 ∣ N then ((N / (m + 1) + r - 1).choose (2 * r - 1) : R) else 0 := by
      rw [macMahonVar_eq_expand_zero, ← map_pow, PowerSeries.coeff_expand]
      split_ifs with hdvd
      · exact coeff_macMahonVar_zero_pow R hr _
      · rfl
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    -- Step 2: Reindex `{m < N | m + 1 ∣ N}` onto `N.divisors` via `m ↦ N / (m + 1)`.
    refine Finset.sum_nbij' (fun m ↦ N / (m + 1)) (fun d ↦ N / d - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hm
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hN⟩
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hd_dvd, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hN)
      have hq_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd_dvd) hd_pos
      have hq_le : N / d ≤ N := Nat.div_le_self N d
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hq_pos]
      exact Nat.div_dvd_of_dvd hd_dvd
    · intro m hm
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hm
      rw [Nat.div_div_self hdvd hN, Nat.add_sub_cancel]
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hd_dvd, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hN)
      have hq_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd_dvd) hd_pos
      rw [Nat.sub_add_cancel hq_pos, Nat.div_div_self hd_dvd hN]

private lemma eval_evenPoly_eq_mul_choose {r d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    Polynomial.eval (d : ℚ) (CentralFactorial.evenPoly ℚ r) =
      (d : ℚ) * ((2 * r - 1).factorial : ℚ) * ((d + r - 1).choose (2 * r - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction k with
  | zero =>
    simp [CentralFactorial.evenPoly_succ, pow_two]
  | succ k ih =>
    have hk_pos : 0 < k + 1 := Nat.succ_pos k
    by_cases hle : d ≤ k + 1
    · -- Step 1: Both sides vanish when `1 ≤ d ≤ k + 1`.
      have hL : Polynomial.eval (d : ℚ) (CentralFactorial.evenPoly ℚ (k + 2)) = 0 := by
        rw [CentralFactorial.evenPoly_eq_prod, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : d < k + 2)) ?_
        simp
      have hR : (d + (k + 2) - 1).choose (2 * (k + 2) - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hL, hR, Nat.cast_zero, mul_zero]
    · -- Step 2: For `d > k + 1`, absorb `(d^2 - (k + 1)^2)` into the binomial coefficient.
      push Not at hle
      rw [CentralFactorial.evenPoly_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ih hk_pos]
      have h1 :
          (d + k + 1).choose (2 * k + 3) * (2 * k + 3) =
            (d + k + 1) * (d + k).choose (2 * k + 2) :=
        (Nat.add_one_mul_choose_eq (d + k) (2 * k + 2)).symm
      have h2 :
          (d + k).choose (2 * k + 2) * (2 * k + 2) =
            (d + k).choose (2 * k + 1) * (d - (k + 1)) := by
        have hc := Nat.choose_succ_right_eq (d + k) (2 * k + 1)
        simpa [show d + k - (2 * k + 1) = d - (k + 1) by omega] using hc
      have h1q :
          ((d + k + 1).choose (2 * k + 3) : ℚ) * ((2 * k + 3 : ℕ) : ℚ) =
            ((d + k + 1 : ℕ) : ℚ) * ((d + k).choose (2 * k + 2) : ℚ) := by
        exact_mod_cast h1
      have h2q :
          ((d + k).choose (2 * k + 2) : ℚ) * ((2 * k + 2 : ℕ) : ℚ) =
            ((d + k).choose (2 * k + 1) : ℚ) * ((d : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
        rw [← Nat.cast_sub (by omega : k + 1 ≤ d)]
        exact_mod_cast h2
      have hfac :
          ((2 * k + 3).factorial : ℚ) =
            ((2 * k + 3 : ℕ) : ℚ) * ((2 * k + 2 : ℕ) : ℚ) * ((2 * k + 1).factorial : ℚ) := by
        rw [show (2 * k + 3).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) by
          simp [Nat.factorial_succ]]
        push_cast; ring
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show d + (k + 1) - 1 = d + k by omega,
        show d + (k + 2) - 1 = d + k + 1 by omega,
        show 2 * (k + 2) - 1 = 2 * k + 3 by omega, hfac]
      calc
        (d : ℚ) * ((2 * k + 1).factorial : ℚ) * ((d + k).choose (2 * k + 1) : ℚ) *
            ((d : ℚ) ^ 2 - ((k + 1 : ℕ) : ℚ) ^ 2)
          = (d : ℚ) * ((2 * k + 1).factorial : ℚ) * ((d + k + 1 : ℕ) : ℚ) *
              (((d + k).choose (2 * k + 1) : ℚ) * ((d : ℚ) - ((k + 1 : ℕ) : ℚ))) := by
              push_cast; ring
        _ = (d : ℚ) * ((2 * k + 1).factorial : ℚ) *
              (((d + k + 1 : ℕ) : ℚ) * ((d + k).choose (2 * k + 2) : ℚ)) *
              ((2 * k + 2 : ℕ) : ℚ) := by rw [← h2q]; ring
        _ = (d : ℚ) * (((2 * k + 3 : ℕ) : ℚ) * ((2 * k + 2 : ℕ) : ℚ) *
              ((2 * k + 1).factorial : ℚ)) * ((d + k + 1).choose (2 * k + 3) : ℚ) := by
              rw [← h1q]; ring

private lemma choose_eq_sum_evenFirst {r d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    ((d + r - 1).choose (2 * r - 1) : ℚ) =
      (1 / ((2 * r - 1).factorial : ℚ)) *
        ∑ j ∈ Finset.Icc 1 r,
          (CentralFactorial.evenFirst r j : ℚ) * (d : ℚ) ^ (2 * j - 1) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfac0 : ((2 * r - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  -- Step 1: Expand `evenPoly ℚ r` at `d` in terms of `evenFirst r j` and drop `j = 0`.
  have hev := eval_evenPoly_eq_mul_choose hr hd
  rw [CentralFactorial.evenPoly_eq_sum_evenFirst, Polynomial.eval_finsetSum] at hev
  have hrange :
      (∑ j ∈ Finset.range (r + 1),
          Polynomial.eval (d : ℚ)
            (Polynomial.C (CentralFactorial.evenFirst r j : ℚ) * Polynomial.X ^ (2 * j))) =
        ∑ j ∈ Finset.Icc 1 r,
          (CentralFactorial.evenFirst r j : ℚ) * (d : ℚ) ^ (2 * j) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Finset.sum_range_succ', CentralFactorial.evenFirst_succ_zero, Int.cast_zero,
      map_zero, zero_mul, Polynomial.eval_zero, add_zero]
    refine Finset.sum_nbij' (· + 1) (· - 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ ↦ by omega)
      (fun _ hj ↦ by have := Finset.mem_Icc.mp hj; omega)
      (fun k _ ↦ by simp)
  rw [hrange] at hev
  -- Step 2: Factor out `(d : ℚ)` and divide by `d * (2r - 1)!`.
  have hdiv :
      ∑ j ∈ Finset.Icc 1 r, (CentralFactorial.evenFirst r j : ℚ) * (d : ℚ) ^ (2 * j) =
        (d : ℚ) *
          ∑ j ∈ Finset.Icc 1 r,
            (CentralFactorial.evenFirst r j : ℚ) * (d : ℚ) ^ (2 * j - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
    conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ]
    ring
  rw [hdiv, mul_assoc (d : ℚ)] at hev
  have hcancel := mul_left_cancel₀ hd0 hev.symm
  field_simp [hfac0] at hcancel ⊢
  linarith

/-- **Closed central-factorial expansion of $P_r(q)$** ($r \ge 1$):
$P_r(q) = \frac{1}{(2r - 1)!} \sum_{j=1}^r t(2r, 2j) (2j - 1)!\, (G_{2j}(q) - \beta_{2j})$. -/
theorem macMahonPowerSum_eq_sum_evenFirst {r : ℕ} (hr : 0 < r) :
    macMahonPowerSum ℚ r =
      PowerSeries.C (1 / ((2 * r - 1).factorial : ℚ)) *
        ∑ j ∈ Finset.Icc 1 r,
          PowerSeries.C ((CentralFactorial.evenFirst r j : ℚ) * ((2 * j - 1).factorial : ℚ)) *
            (reNormEisensteinQ j - PowerSeries.C (bernoulliEisensteinConst j)) := by
  ext N
  rw [coeff_macMahonPowerSum ℚ hr N, PowerSeries.coeff_C_mul, map_sum]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right hN]
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    -- Step 1: Expand each binomial summand via `choose_eq_sum_evenFirst` and swap sums.
    have hchoose (d : ℕ) (hd : d ∈ N.divisors) :
        ((d + r - 1).choose (2 * r - 1) : ℚ) =
          (1 / ((2 * r - 1).factorial : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (CentralFactorial.evenFirst r j : ℚ) * (d : ℚ) ^ (2 * j - 1) := by
      rcases Nat.mem_divisors.mp hd with ⟨hd_dvd, _⟩
      exact choose_eq_sum_evenFirst hr (Nat.pos_of_dvd_of_pos hd_dvd hN_pos)
    rw [Finset.sum_congr rfl hchoose, ← Finset.mul_sum, Finset.sum_comm]
    -- Step 2: Match each `j`-summand with `[X^N] ((2j - 1)! * (G_{2j} - β_{2j})) = σ_{2j - 1}(N)`.
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj_pos, _⟩
    have hfacj : ((2 * j - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← Finset.mul_sum, PowerSeries.coeff_C_mul, map_sub,
      coeff_reNormEisensteinQ_of_pos hj_pos hN_pos, PowerSeries.coeff_C, ite_eq_right hN, sub_zero,
      ArithmeticFunction.sigma_apply, Nat.cast_sum]
    have hpow_cast :
        (∑ d ∈ N.divisors, ((d ^ (2 * j - 1) : ℕ) : ℚ)) =
          ∑ d ∈ N.divisors, (d : ℚ) ^ (2 * j - 1) :=
      Finset.sum_congr rfl fun _ _ ↦ Nat.cast_pow _ _
    rw [hpow_cast]
    field_simp [hfacj]

/-- For every $r \in \mathbb{N}$, $P_r(q) \in \mathcal{M}$. -/
theorem macMahonPowerSum_mem_quasimodularQAlg (r : ℕ) :
    macMahonPowerSum ℚ r ∈ quasimodularQAlg := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [macMahonPowerSum_def, dite_eq_left rfl]
    exact Subalgebra.zero_mem _
  · rw [macMahonPowerSum_eq_sum_evenFirst (Nat.pos_of_ne_zero hr)]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun j _ ↦ ?_)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.sub_mem _ (reNormEisensteinQ_mem_quasimodularQAlg j)
        (Subalgebra.algebraMap_mem _ _))

/-- Bundled MacMahon power-sum quasimodular series $P_r \in \mathcal{M}$. -/
def macMahonPowerSumSeries (r : ℕ) : ↥quasimodularQAlg :=
  ⟨macMahonPowerSum ℚ r, macMahonPowerSum_mem_quasimodularQAlg r⟩

/-- Underlying power series of `macMahonPowerSumSeries r`. -/
theorem macMahonPowerSumSeries_def (r : ℕ) :
    (macMahonPowerSumSeries r : ℚ⟦X⟧) = macMahonPowerSum ℚ r := by
  rw [macMahonPowerSumSeries]

@[simp, grind =]
theorem coe_macMahonPowerSumSeries (r : ℕ) :
    (macMahonPowerSumSeries r : ℚ⟦X⟧) = macMahonPowerSum ℚ r :=
  macMahonPowerSumSeries_def r

/-- For every $r \in \mathbb{N}$, $P_r \in F_{\le 2r}\mathcal{M}$. -/
theorem macMahonPowerSumSeries_mem_weightFiltration (r : ℕ) :
    macMahonPowerSumSeries r ∈ quasimodularWeightFiltration (2 * r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 : macMahonPowerSumSeries 0 = 0 := by
      ext : 1
      rw [coe_macMahonPowerSumSeries, macMahonPowerSum_def, dite_eq_left rfl,
        Subalgebra.coe_zero]
    rw [h0]
    exact Submodule.zero_mem _
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    have heq :
        macMahonPowerSumSeries r =
          (1 / ((2 * r - 1).factorial : ℚ)) •
            ∑ j ∈ Finset.Icc 1 r,
              ((CentralFactorial.evenFirst r j : ℚ) * ((2 * j - 1).factorial : ℚ)) •
                (reNormEisensteinSeries j -
                  bernoulliEisensteinConst j • (1 : ↥quasimodularQAlg)) := by
      ext : 1
      simpa [Algebra.smul_def] using macMahonPowerSum_eq_sum_evenFirst hpos
    rw [heq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_)
    rcases Finset.mem_Icc.mp hj with ⟨_, hjr⟩
    have hj_le : 2 * j ≤ 2 * r := by omega
    refine Submodule.sub_mem _
      (weightSubmodule_le_weightFiltration hj_le (reNormEisensteinSeries_mem_weightSubmodule j))
      (Submodule.smul_mem _ _
        (weightSubmodule_le_weightFiltration (Nat.zero_le _)
          one_mem_quasimodularWeightSubmodule_zero))

end MacMahonSeries
