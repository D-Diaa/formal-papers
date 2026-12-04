/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.PCurvature

import PaperLib.Meta.Megatheorem
import PaperLib.RingTheory.PowerSeries.Eisenstein

/-!
# Order-One Grothendieck–Katz Theorem and Bostan–Chudnovsky Equivalence

This module formalizes the order-one linear case of the Grothendieck–Katz $p$-curvature theorem
(Chudnovsky–Chudnovsky 1985, Theorem 8.1) and deduces Bostan's equivalence between algebraic
solutions of $y' = f y$, cofinite-prime Frobenius congruences, and the Gauss property, together
with unconditional necessities, base cases, and hypothesis-sharpness counterexamples under standard
Lean axioms:

1. **Necessities (under standard Lean axioms)**:
   - Combining Eisenstein's theorem with integral constant term
     (`PowerSeries.exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff`) and the Dieudonné–Dwork
     lemma (`PowerSeries.forall_coeff_exp_sum_mem_locSubring_iff`), if `odeFundSol f` is algebraic
     over `ℚ[X]`, then the shifted coefficient sequence satisfies `Rat.HasGaussProperty`,
     `Rat.HasFrobeniusProperty`, and `y' = f y` has zero $p$-curvature for all sufficiently large
     primes $p$.
   - Combining Eisenstein's theorem (`PowerSeries.IsAlgebraic.isEisensteinBounded`) with Jacobson's
     $p$-curvature characterization (`PowerSeries.hasZeroPCurvature_mk_succ_iff`), if
     $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ is algebraic over `ℚ[X]` and $a$ satisfies
     `Rat.HasFrobeniusProperty`, then `y' = f y` has zero $p$-curvature for all sufficiently large
     primes $p$.
2. **Base cases (under standard Lean axioms)**:
   - `PaperLib.PowerSeries.isAlgebraic_odeFundSol_zero` ($f = 0$, $y_0 = 1$) and
     `PaperLib.PowerSeries.isAlgebraic_odeFundSol_geom` ($f = (1 - X)^{-1}$,
     $y_f = (1 - X)^{-1}$), both proved unconditionally under standard Lean axioms.
3. **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - *Dropping cofinite primes* (`PaperLib.PowerSeries.arctanSeq`,
     `PaperLib.PowerSeries.arctanDerivSeries`): for
     $f(X) = (1 + X^2)^{-1} = \sum_{m \ge 0} (-1)^m X^{2 m}$, $f$ is algebraic over `ℚ[X]` and
     satisfies the Gauss congruence, Frobenius congruence, and zero $p$-curvature at every prime
     $p \equiv 1 \pmod 4$ (infinitely many primes), yet fails Frobenius congruence at every prime
     $p \equiv 3 \pmod 4$ (infinitely many primes), so $y_f = \exp(\arctan X)$ is transcendental
     over `ℚ[X]`.
   - *Dropping algebraicity of $f$* (`PaperLib.PowerSeries.nonAlgUnitSeries`,
     `PaperLib.PowerSeries.nonAlgLogDerivSeries`): setting
     $Y(X) = 1 + X \sum_{n \ge 0} 2^{n^2} X^n \in 1 + X \mathbb{Z}\llbracket X \rrbracket$ and
     $f = Y' / Y = \mathrm{logDeriv}(Y)$, we have $y_f = Y$ and zero $p$-curvature at *every*
     prime $p$, yet $y_f = Y$ is not D-finite (hence transcendental over `ℚ[X]`).
4. **Chudnovsky–Chudnovsky order-one theorem (canonical `megatheorem`)**:
   - `PaperLib.PowerSeries.chudnovsky_order_one`: if $f \in \mathbb{Q}\llbracket X \rrbracket$ is
     algebraic over $\mathbb{Q}[X]$ and $y' = f y$ has zero $p$-curvature for all sufficiently large
     primes $p$, then `odeFundSol f` is algebraic over $\mathbb{Q}[X]$.
5. **Bostan–Chudnovsky equivalence (`@[megatheorem_corollary]`)**:
   - `PaperLib.PowerSeries.chudnovsky_order_one_iff`, the seven-way equivalence
     `PaperLib.PowerSeries.bostan_isAlgebraic_ode_tfae`, pairwise rational equivalences, the
     integer-sequence specialization `PaperLib.PowerSeries.bostan_int_isAlgebraic_ode_iff`, and
     transcendence of `PaperLib.PowerSeries.nonAlgLogDerivSeries`.

## Main definitions

* `PaperLib.PowerSeries.arctanSeq`, `PaperLib.PowerSeries.arctanDerivSeries`: odd-alternating
  coefficient sequence and formal derivative $(1 + X^2)^{-1}$ of $\arctan X$.
* `PaperLib.PowerSeries.nonAlgUnitSeries`, `PaperLib.PowerSeries.nonAlgLogDerivSeries`:
  non-D-finite integer unit series $Y(X) = 1 + X \sum_{n \ge 0} 2^{n^2} X^n$ and its logarithmic
  derivative $Y' / Y$.

## Main results

* `PaperLib.PowerSeries.isAlgebraic_odeFundSol_mk_succ_imp_hasGaussProperty`,
  `PaperLib.PowerSeries.isAlgebraic_odeFundSol_imp_hasGaussProperty`,
  `PaperLib.PowerSeries.isAlgebraic_odeFundSol_imp_eventually_hasZeroPCurvature`,
  `PaperLib.PowerSeries.eventually_hasZeroPCurvature_of_isAlgebraic_of_hasFrobeniusProperty`.
* `PaperLib.PowerSeries.isAlgebraic_odeFundSol_zero`,
  `PaperLib.PowerSeries.isAlgebraic_odeFundSol_geom`.
* `PaperLib.PowerSeries.arctanSeq_def`, `PaperLib.PowerSeries.arctanSeq_apply`,
  `PaperLib.PowerSeries.arctanDerivSeries_def`, `PaperLib.PowerSeries.coeff_arctanDerivSeries`,
  `PaperLib.PowerSeries.one_add_X_sq_mul_arctanDerivSeries`,
  `PaperLib.PowerSeries.isAlgebraic_arctanDerivSeries`,
  `PaperLib.PowerSeries.gaussCongruence_arctanSeq_of_mod_four_eq_one`,
  `PaperLib.PowerSeries.frobeniusCongruence_arctanSeq_of_mod_four_eq_one`,
  `PaperLib.PowerSeries.hasZeroPCurvature_arctanDerivSeries_of_mod_four_eq_one`,
  `PaperLib.PowerSeries.exists_prime_ge_and_mod_four_eq_one`,
  `PaperLib.PowerSeries.exists_prime_ge_and_mod_four_eq_three`,
  `PaperLib.PowerSeries.not_frobeniusCongruence_arctanSeq_of_mod_four_eq_three`,
  `PaperLib.PowerSeries.not_hasFrobeniusProperty_arctanSeq`,
  `PaperLib.PowerSeries.not_hasGaussProperty_arctanSeq`,
  `PaperLib.PowerSeries.not_isAlgebraic_odeFundSol_arctanDerivSeries`.
* `PaperLib.PowerSeries.nonAlgUnitSeries_def`,
  `PaperLib.PowerSeries.constantCoeff_nonAlgUnitSeries`,
  `PaperLib.PowerSeries.nonAlgLogDerivSeries_def`,
  `PaperLib.PowerSeries.odeFundSol_nonAlgLogDerivSeries`,
  `PaperLib.PowerSeries.hasZeroPCurvature_nonAlgLogDerivSeries`,
  `PaperLib.PowerSeries.not_isAlgebraic_odeFundSol_nonAlgLogDerivSeries`.
* `PaperLib.PowerSeries.chudnovsky_order_one`.
* `PaperLib.PowerSeries.chudnovsky_order_one_iff`,
  `PaperLib.PowerSeries.bostan_isAlgebraic_ode_tfae`,
  `PaperLib.PowerSeries.bostan_isAlgebraic_ode_iff_hasFrobeniusProperty`,
  `PaperLib.PowerSeries.bostan_isAlgebraic_ode_iff_hasGaussProperty`,
  `PaperLib.PowerSeries.bostan_hasFrobeniusProperty_iff_hasGaussProperty`,
  `PaperLib.PowerSeries.bostan_isAlgebraic_exp_iff_hasFrobeniusProperty`,
  `PaperLib.PowerSeries.bostan_int_isAlgebraic_ode_iff`,
  `PaperLib.PowerSeries.not_isAlgebraic_nonAlgLogDerivSeries`.

## References

* Y. André, *G-Functions and Geometry*, Aspects of Mathematics **E13**, Vieweg, Braunschweig,
  1989, `doi:10.1007/978-3-663-14108-2`.
* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the Grothendieck
  conjecture on linear differential equations*, in *Number Theory (New York, 1983–84)*, Lecture
  Notes in Math. **1135**, Springer-Verlag, Berlin, 1985, pp. 52–100, Theorem 8.1,
  `doi:10.1007/bfb0074601`.
* N. M. Katz, *Algebraic solutions of differential equations ($p$-curvature and the Hodge
  filtration)*, *Invent. Math.* **18** (1972), 1–118, `doi:10.1007/bf01389714`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511609589`.

## Tags

Grothendieck–Katz conjecture, p-curvature, formal power series, algebraic functions,
Gauss congruences, Frobenius congruences
-/

public section

open _root_.PowerSeries
open scoped Polynomial _root_.PowerSeries LaurentSeries

namespace PaperLib.PowerSeries

/-! ### 1. Necessities from Eisenstein, Dieudonné–Dwork, and Jacobson
(under standard Lean axioms) -/

private lemma mem_locSubring_of_pow_mul_eq_intCast {c k p : ℕ} {x : ℚ} (hp : p.Prime)
    (hc : 1 ≤ c) (hcp : c < p) (hz : ∃ z : ℤ, (c : ℚ) ^ k * x = (z : ℚ)) :
    x ∈ Rat.locSubring p := by
  obtain ⟨z, hz⟩ := hz
  have hndvd : ¬ p ∣ c := fun hdvd ↦ by
    have hle : p ≤ c := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcop : c.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hndvd)
  have hcinv : (c : ℚ)⁻¹ ∈ Rat.locSubring p := Rat.inv_natCast_mem_locSubring hcop
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxeq : x = ((c : ℚ)⁻¹) ^ k * (z : ℚ) := by
    rw [inv_pow, ← hz, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hc0), one_mul]
  rw [hxeq]
  exact (Rat.locSubring p).mul_mem ((Rat.locSubring p).pow_mem hcinv k)
    (intCast_mem (Rat.locSubring p) z)

/-- Necessity (sequence form, under standard Lean axioms): if
`odeFundSol (mk fun n ↦ a (n + 1))` is algebraic over `ℚ[X]`, then `a` has the Gauss property
(`Rat.HasGaussProperty a`). -/
theorem isAlgebraic_odeFundSol_mk_succ_imp_hasGaussProperty {a : ℕ → ℚ}
    (halg : IsAlgebraic ℚ[X] (odeFundSol (mk fun n ↦ a (n + 1)))) :
    Rat.HasGaussProperty a := by
  obtain ⟨c, hc, hpow⟩ := exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff halg
    ⟨1, by simp⟩
  refine ⟨c + 1, fun p hp hcp ↦ ?_⟩
  have hmem : ∀ k : ℕ, coeff k ((exp ℚ).subst (expDivisorLog a)) ∈ Rat.locSubring p := by
    intro k
    rw [← odeFundSol_mk_succ a]
    exact mem_locSubring_of_pow_mul_eq_intCast hp hc (by omega) (hpow k)
  exact ((forall_coeff_exp_sum_mem_locSubring_iff hp a).mp hmem).2

/-- Necessity (series form, under standard Lean axioms): if `odeFundSol f` is algebraic over
`ℚ[X]`, then the shifted coefficient sequence `fun n ↦ if n = 0 then 0 else coeff (n - 1) f`
has the Gauss property. -/
theorem isAlgebraic_odeFundSol_imp_hasGaussProperty {f : ℚ⟦X⟧}
    (halg : IsAlgebraic ℚ[X] (odeFundSol f)) :
    Rat.HasGaussProperty (fun n ↦ if n = 0 then 0 else coeff (n - 1) f) := by
  have hf_eq : (mk fun n ↦ if n + 1 = 0 then 0 else coeff (n + 1 - 1) f) = f := by
    ext n; simp
  exact isAlgebraic_odeFundSol_mk_succ_imp_hasGaussProperty (by rwa [hf_eq])

/-- Necessity (zero $p$-curvature, under standard Lean axioms): if `odeFundSol f` is algebraic over
`ℚ[X]`, then the first-order equation $y' = f y$ has zero $p$-curvature for all sufficiently large
primes $p$. -/
theorem isAlgebraic_odeFundSol_imp_eventually_hasZeroPCurvature {f : ℚ⟦X⟧}
    (halg : IsAlgebraic ℚ[X] (odeFundSol f)) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p f := by
  let a : ℕ → ℚ := fun n ↦ if n = 0 then 0 else coeff (n - 1) f
  have hf_eq : f = mk fun n ↦ a (n + 1) := by ext n; simp [a]
  obtain ⟨c, hc, hpow⟩ := exists_pos_pow_mul_coeff_eq_intCast_of_constantCoeff halg
    ⟨1, by simp⟩
  refine ⟨c + 1, fun p hp hcp ↦ ?_⟩
  have hmem : ∀ k : ℕ, coeff k ((exp ℚ).subst (expDivisorLog a)) ∈ Rat.locSubring p := by
    intro k
    rw [← odeFundSol_mk_succ a, ← hf_eq]
    exact mem_locSubring_of_pow_mul_eq_intCast hp hc (by omega) (hpow k)
  obtain ⟨ha_loc, hgauss⟩ := (forall_coeff_exp_sum_mem_locSubring_iff hp a).mp hmem
  rw [hf_eq]
  exact (hasZeroPCurvature_mk_succ_iff hp a).mpr ⟨ha_loc, hgauss.frobeniusCongruence⟩

/-- Bridge (under standard Lean axioms) from algebraicity of $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$
and `Rat.HasFrobeniusProperty a` to eventual zero $p$-curvature, combining Eisenstein's theorem
with Jacobson's $p$-curvature characterization. -/
theorem eventually_hasZeroPCurvature_of_isAlgebraic_of_hasFrobeniusProperty {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) (hfrob : Rat.HasFrobeniusProperty a) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p (mk fun n ↦ a (n + 1)) := by
  obtain ⟨c, hc, hpow⟩ := IsAlgebraic.isEisensteinBounded hf
  obtain ⟨B, hB⟩ := (Rat.hasFrobeniusProperty_def a).mp hfrob
  refine ⟨max (c + 1) B, fun p hp hBp ↦ ?_⟩
  have hcp : c < p := by have := (le_max_left (c + 1) B).trans hBp; omega
  have hBp' : B ≤ p := (le_max_right (c + 1) B).trans hBp
  refine (hasZeroPCurvature_mk_succ_iff hp a).mpr ⟨fun n hn ↦ ?_, hB p hp hBp'⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hm := hpow m
  rw [coeff_mk] at hm
  exact mem_locSubring_of_pow_mul_eq_intCast hp hc hcp hm

/-! ### 2. Base cases (under standard Lean axioms) -/

/-- Unconditional base case (under standard Lean axioms) $f = 0$: `odeFundSol 0 = 1` is algebraic
over `ℚ[X]`. -/
theorem isAlgebraic_odeFundSol_zero : IsAlgebraic ℚ[X] (odeFundSol (0 : ℚ⟦X⟧)) := by
  rw [odeFundSol_zero, ← map_one (algebraMap ℚ[X] ℚ⟦X⟧)]
  exact isAlgebraic_algebraMap (1 : ℚ[X])

/-- Unconditional base case (under standard Lean axioms)
$f(X) = \sum_{n \ge 0} X^n = (1 - X)^{-1}$: the normalized fundamental solution satisfies
$(1 - X) y_f = 1$ and is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_odeFundSol_geom :
    IsAlgebraic ℚ[X] (odeFundSol (mk fun _ ↦ (1 : ℚ))) := by
  let g : ℚ⟦X⟧ := mk fun _ ↦ (1 : ℚ)
  have hmul_g : (1 - X) * g = 1 := by
    ext (_ | n) <;> simp [g, sub_mul, coeff_succ_X_mul]
  have hd0 : d⁄dX ((1 - X) * odeFundSol g) = 0 := by
    rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, derivative_odeFundSol,
      smul_eq_mul, smul_eq_mul, zero_sub, ← mul_assoc, hmul_g, one_mul, mul_neg_one,
      add_neg_cancel]
  have hprod : (1 - X) * odeFundSol g = 1 := by
    have hconst := eq_C_of_derivative_eq_zero hd0
    simpa [map_mul, map_sub, constantCoeff_one, constantCoeff_X, constantCoeff_odeFundSol] using
      hconst
  have h1X_alg : IsAlgebraic ℚ[X] (1 - X : ℚ⟦X⟧) := by
    rw [show (1 - X : ℚ⟦X⟧) = algebraMap ℚ[X] ℚ⟦X⟧ (1 - Polynomial.X) by
      rw [map_sub, map_one, algebraMap_apply', Polynomial.coe_X, map_X]]
    exact isAlgebraic_algebraMap (1 - Polynomial.X)
  have hinv_eq : odeFundSol g = (1 - X : ℚ⟦X⟧)⁻¹ := by
    have hu : IsUnit (1 - X : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    apply hu.mul_left_cancel
    rw [hprod, _root_.PowerSeries.mul_inv_cancel _ (by simp)]
  rw [hinv_eq]
  exact isAlgebraic_inv_of_isAlgebraic h1X_alg (by simp)

/-! ### 3. Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- The odd-alternating sequence $a_{2 m + 1} = (-1)^m$, $a_{2 m} = 0$ attached to
$f(X) = (1 + X^2)^{-1} = \sum_{n \ge 1} a_n X^{n - 1}$. -/
def arctanSeq (n : ℕ) : ℚ :=
  if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) else 0

/-- Unfolding lemma for `PaperLib.PowerSeries.arctanSeq`. -/
theorem arctanSeq_def (n : ℕ) :
    arctanSeq n = if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) else 0 := by
  rw [arctanSeq]

@[grind =]
theorem arctanSeq_apply (n : ℕ) :
    arctanSeq n = if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) else 0 := by
  rw [arctanSeq]

/-- The formal derivative of $\arctan(X)$,
$(1 + X^2)^{-1} = \sum_{n = 0}^\infty a_{n + 1} X^n \in \mathbb{Q}\llbracket X \rrbracket$. -/
def arctanDerivSeries : ℚ⟦X⟧ :=
  mk fun n ↦ arctanSeq (n + 1)

/-- Unfolding lemma for `PaperLib.PowerSeries.arctanDerivSeries`. -/
theorem arctanDerivSeries_def :
    arctanDerivSeries = mk fun n ↦ arctanSeq (n + 1) := by
  rw [arctanDerivSeries]

@[simp, grind =]
theorem coeff_arctanDerivSeries (n : ℕ) :
    coeff n arctanDerivSeries = arctanSeq (n + 1) := by
  rw [arctanDerivSeries_def, coeff_mk]

/-- The series `arctanDerivSeries` is the multiplicative inverse of $1 + X^2$ in `ℚ⟦X⟧`. -/
theorem one_add_X_sq_mul_arctanDerivSeries : (1 + X ^ 2) * arctanDerivSeries = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_arctanDerivSeries, coeff_X_pow_mul', coeff_one]
  rcases n with _ | _ | k
  · simp [arctanSeq_apply]
  · simp [arctanSeq_apply]
  · have hle : 2 ≤ k + 1 + 1 := by omega
    have hne : k + 1 + 1 ≠ 0 := by omega
    have hsub : k + 1 + 1 - 2 = k := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hsub,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, coeff_arctanDerivSeries]
    simp only [arctanSeq_apply]
    have hmod : (k + 1 + 1 + 1) % 2 = (k + 1) % 2 := by omega
    rw [hmod]
    split_ifs with hodd
    · have hdiv : (k + 1 + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      ring
    · ring

/-- The series `arctanDerivSeries` is rational (hence algebraic over `ℚ[X]`). -/
theorem isAlgebraic_arctanDerivSeries : IsAlgebraic ℚ[X] arctanDerivSeries := by
  have h1X2_alg : IsAlgebraic ℚ[X] (1 + X ^ 2 : ℚ⟦X⟧) := by
    rw [show (1 + X ^ 2 : ℚ⟦X⟧) = algebraMap ℚ[X] ℚ⟦X⟧ (1 + Polynomial.X ^ 2) by
      rw [map_add, map_one, map_pow, algebraMap_apply', Polynomial.coe_X, map_X]]
    exact isAlgebraic_algebraMap (1 + Polynomial.X ^ 2)
  have hinv_eq : arctanDerivSeries = (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ := by
    have hu : IsUnit (1 + X ^ 2 : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    apply hu.mul_left_cancel
    rw [one_add_X_sq_mul_arctanDerivSeries, _root_.PowerSeries.mul_inv_cancel _ (by simp)]
  rw [hinv_eq]
  exact isAlgebraic_inv_of_isAlgebraic h1X2_alg (by simp)

private lemma arctanSeq_mul_eq_self_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) (n : ℕ) :
    arctanSeq (n * p) = arctanSeq n := by
  simp only [arctanSeq_apply]
  have hp_mod2 : p % 2 = 1 := by omega
  have hmod : (n * p) % 2 = n % 2 := by rw [Nat.mul_mod, hp_mod2, mul_one, Nat.mod_mod]
  rw [hmod]
  split_ifs with hodd
  · have hq : ∃ k : ℕ, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    obtain ⟨k, rfl⟩ := hq
    have hm : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    have hprod : (2 * m + 1) * (4 * k + 1) = 2 * (m + 2 * (2 * m * k + k)) + 1 := by ring
    have hdiv1 : ((2 * m + 1) * (4 * k + 1)) / 2 = m + 2 * (2 * m * k + k) := by
      rw [hprod]; omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv1, hdiv2, pow_add, pow_mul, show ((-1 : ℚ) ^ 2) = 1 by norm_num, one_pow, mul_one]
  · rfl

/-- At every natural number $p \equiv 1 \pmod 4$, `arctanSeq` satisfies the exact identity
$a_{n p} = a_n$ and hence `Rat.GaussCongruence p arctanSeq`. -/
theorem gaussCongruence_arctanSeq_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    Rat.GaussCongruence p arctanSeq := by
  intro n _
  rw [arctanSeq_mul_eq_self_of_mod_four_eq_one hp n, sub_self]
  exact Rat.memLocMultiple_zero_right p (n * p)

/-- At every natural number $p \equiv 1 \pmod 4$, `arctanSeq` satisfies
`Rat.FrobeniusCongruence p arctanSeq`. -/
theorem frobeniusCongruence_arctanSeq_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    Rat.FrobeniusCongruence p arctanSeq :=
  (gaussCongruence_arctanSeq_of_mod_four_eq_one hp).frobeniusCongruence

/-- For every prime $p \equiv 1 \pmod 4$, the differential equation $y' = (1 + X^2)^{-1} y$ has
zero $p$-curvature. -/
theorem hasZeroPCurvature_arctanDerivSeries_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) : HasZeroPCurvature p arctanDerivSeries := by
  rw [arctanDerivSeries_def]
  refine (hasZeroPCurvature_mk_succ_iff hp arctanSeq).mpr ⟨fun n _ ↦ ?_,
    frobeniusCongruence_arctanSeq_of_mod_four_eq_one hp4⟩
  rw [arctanSeq_apply]
  split_ifs
  · exact (Rat.locSubring p).pow_mem ((Rat.locSubring p).neg_mem (Rat.locSubring p).one_mem) _
  · exact (Rat.locSubring p).zero_mem

/-- Euclid-style proof that there are arbitrarily large primes $p \equiv 1 \pmod 4$. -/
theorem exists_prime_ge_and_mod_four_eq_one (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M ≤ p ∧ p % 4 = 1 := by
  let a : ℕ := 2 * M.factorial
  let N : ℕ := a ^ 2 + 1
  have hN1 : N ≠ 1 := by
    have hfac : 1 ≤ M.factorial := Nat.factorial_pos M
    have ha : 2 ≤ a := by omega
    have hsq : 4 ≤ a ^ 2 := by nlinarith
    omega
  let p : ℕ := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp_odd : p ≠ 2 := by
    intro hp2
    have h2N : 2 ∣ N := hp2 ▸ hpN
    have h2a : 2 ∣ a ^ 2 := by
      refine dvd_pow ?_ (by decide : 2 ≠ 0)
      exact dvd_mul_right 2 M.factorial
    exact absurd ((Nat.dvd_add_right h2a).mp h2N) (by decide)
  have hMp : M ≤ p := by
    by_contra hlt
    have hp_le_M : p ≤ M := by omega
    have hp_dvd_fac : p ∣ M.factorial := Nat.dvd_factorial hp.pos hp_le_M
    have hp_dvd_a : p ∣ a := dvd_mul_of_dvd_right hp_dvd_fac 2
    have hp_dvd_sq : p ∣ a ^ 2 := dvd_pow hp_dvd_a (by decide : 2 ≠ 0)
    have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_sq).mp hpN
    exact hp.not_dvd_one hp_dvd_1
  have hp4 : p % 4 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hzero : ((a : ZMod p) ^ 2 + 1) = 0 := by
      have hcast : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
      simpa [N] using hcast
    have hsq : (a : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hzero
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
      have h10 : (1 : ZMod p) = 0 := neg_eq_zero.mp hsq.symm
      exact one_ne_zero h10
    have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
    have hrem : p % 4 = 1 ∨ p % 4 = 3 := by
      have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
      omega
    rcases hrem with h1 | h3
    · exact h1
    · exfalso
      have hexp : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
      rw [hexp, pow_mul, hsq, pow_add, pow_mul, show ((-1 : ZMod p) ^ 2) = 1 by ring, one_pow,
        one_mul, pow_one] at hfermat
      have h2zero : (2 : ZMod p) = 0 := by
        have h : (1 : ZMod p) + 1 = 0 := by linear_combination -hfermat
        simpa [one_add_one_eq_two] using h
      have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
      have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
      exact hp_odd (le_antisymm hp_le_2 hp.two_le)
  exact ⟨p, hp, hMp, hp4⟩

/-- Euclid-style proof that there are arbitrarily large primes $p \equiv 3 \pmod 4$. -/
theorem exists_prime_ge_and_mod_four_eq_three (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M ≤ p ∧ p % 4 = 3 := by
  let m : ℕ := max M 2
  have hm2 : 2 ≤ m := le_max_right M 2
  have hfac_ge : 2 ≤ m.factorial := by
    calc 2 = (2 : ℕ).factorial := rfl
      _ ≤ m.factorial := Nat.factorial_le hm2
  let N : ℕ := 4 * m.factorial - 1
  have hN_mod : N % 4 = 3 := by omega
  have hgt_M : ∀ q : ℕ, q.Prime → q ∣ N → M ≤ q := fun q hq hqN ↦ by
    by_contra hlt
    have hqm : q ≤ m := by omega
    have hq_fac : q ∣ m.factorial := Nat.dvd_factorial hq.pos hqm
    have hq_4fac : q ∣ 4 * m.factorial := dvd_mul_of_dvd_right hq_fac 4
    have hsub : 4 * m.factorial = N + 1 := by omega
    rw [hsub] at hq_4fac
    exact hq.not_dvd_one ((Nat.dvd_add_right hqN).mp hq_4fac)
  have hex_mod3 : ∀ n : ℕ, n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hn1 : n ≠ 1 := by omega
      let q : ℕ := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      have hqn : q ∣ n := Nat.minFac_dvd n
      have hq_odd : q ≠ 2 := by
        intro hq2
        have h2n : 2 ∣ n := hq2 ▸ hqn
        omega
      have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by
        have h2 : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_odd
        omega
      rcases hq_mod with hq1 | hq3
      · rcases hqn with ⟨r, hr⟩
        have hr_lt : r < n := by
          have hr_pos : 0 < r := by
            rcases r with _ | r
            · simp at hr; omega
            · exact Nat.succ_pos r
          have hq1_lt : 1 < q := hq.one_lt
          nlinarith
        have hr_mod : r % 4 = 3 := by
          have hmul : (q * r) % 4 = 3 := hr ▸ hn
          rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod] at hmul
          exact hmul
        obtain ⟨p, hp, hpr, hp3⟩ := ih r hr_lt hr_mod
        exact ⟨p, hp, hpr.trans ⟨q, by rw [hr, mul_comm]⟩, hp3⟩
      · exact ⟨q, hq, hqn, hq3⟩
  obtain ⟨p, hp, hpN, hp3⟩ := hex_mod3 N hN_mod
  exact ⟨p, hp, hgt_M p hp hpN, hp3⟩

/-- At every prime $p \equiv 3 \pmod 4$, `arctanSeq` fails `Rat.FrobeniusCongruence p` at $n = 1$,
since $a_p - a_1 = -2 \notin p \mathbb{Z}_{(p)}$. -/
theorem not_frobeniusCongruence_arctanSeq_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) : ¬ Rat.FrobeniusCongruence p arctanSeq := by
  intro hfrob
  have h1 := hfrob (le_refl 1)
  rw [one_mul] at h1
  have hp_odd : p % 2 = 1 := by omega
  have ha1 : arctanSeq 1 = 1 := by simp [arctanSeq_apply]
  have hap : arctanSeq p = -1 := by
    rw [arctanSeq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp_odd h]
    have hq : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    obtain ⟨k, rfl⟩ := hq
    have hdiv : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    rw [hdiv, pow_succ, pow_mul, show ((-1 : ℚ) ^ 2) = 1 by norm_num, one_pow, one_mul]
  rw [hap, ha1] at h1
  have hcast : (-1 - 1 : ℚ) = ((-2 : ℤ) : ℚ) := by norm_num
  rw [hcast, Rat.intCast_memLocMultiple_self_iff] at h1
  have hp_dvd_2 : p ∣ 2 := by
    have h := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h
  have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
  omega

/-- The sequence `arctanSeq` does not satisfy `Rat.HasFrobeniusProperty`. -/
theorem not_hasFrobeniusProperty_arctanSeq : ¬ Rat.HasFrobeniusProperty arctanSeq := by
  intro h
  obtain ⟨B, hB⟩ := (Rat.hasFrobeniusProperty_def arctanSeq).mp h
  obtain ⟨p, hp, hBp, hp3⟩ := exists_prime_ge_and_mod_four_eq_three B
  exact not_frobeniusCongruence_arctanSeq_of_mod_four_eq_three hp hp3 (hB p hp hBp)

/-- The sequence `arctanSeq` does not satisfy `Rat.HasGaussProperty`. -/
theorem not_hasGaussProperty_arctanSeq : ¬ Rat.HasGaussProperty arctanSeq :=
  fun h ↦ not_hasFrobeniusProperty_arctanSeq h.hasFrobeniusProperty

/-- Hypothesis-sharpness counterexample (under standard Lean axioms) (dropping cofinite primes):
$y_f = \exp(\arctan X)$ for $f(X) = (1 + X^2)^{-1}$ is transcendental over `ℚ[X]`, even though $f$
is algebraic over `ℚ[X]` and $y' = f y$ has zero $p$-curvature (and Gauss congruence) for
infinitely many primes $p \equiv 1 \pmod 4$. -/
theorem not_isAlgebraic_odeFundSol_arctanDerivSeries :
    ¬ IsAlgebraic ℚ[X] (odeFundSol arctanDerivSeries) := by
  intro halg
  rw [arctanDerivSeries_def] at halg
  exact not_hasGaussProperty_arctanSeq
    (isAlgebraic_odeFundSol_mk_succ_imp_hasGaussProperty halg)

/-- The non-D-finite integer unit power series
$Y(X) = 1 + X \sum_{n = 0}^\infty 2^{n^2} X^n \in 1 + X \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def nonAlgUnitSeries : ℚ⟦X⟧ :=
  1 + X * superExpSeries

/-- Unfolding lemma for `PaperLib.PowerSeries.nonAlgUnitSeries`. -/
theorem nonAlgUnitSeries_def : nonAlgUnitSeries = 1 + X * superExpSeries := by
  rw [nonAlgUnitSeries]

@[simp]
theorem constantCoeff_nonAlgUnitSeries : constantCoeff nonAlgUnitSeries = 1 := by
  rw [nonAlgUnitSeries_def]
  simp

/-- The formal logarithmic derivative $f = Y' / Y = \mathrm{logDeriv}(Y)$ of
`PaperLib.PowerSeries.nonAlgUnitSeries`. -/
noncomputable def nonAlgLogDerivSeries : ℚ⟦X⟧ :=
  logDeriv nonAlgUnitSeries

/-- Unfolding lemma for `PaperLib.PowerSeries.nonAlgLogDerivSeries`. -/
theorem nonAlgLogDerivSeries_def :
    nonAlgLogDerivSeries = logDeriv nonAlgUnitSeries := by
  rw [nonAlgLogDerivSeries]

/-- The normalized fundamental solution attached to `nonAlgLogDerivSeries` is `nonAlgUnitSeries`. -/
@[simp]
theorem odeFundSol_nonAlgLogDerivSeries :
    odeFundSol nonAlgLogDerivSeries = nonAlgUnitSeries := by
  rw [← logOf_inj (constantCoeff_odeFundSol _) constantCoeff_nonAlgUnitSeries, logOf_odeFundSol,
    nonAlgLogDerivSeries_def]
  exact (eq_integralZero_of_derivative_eq (logDeriv_def nonAlgUnitSeries).symm
    (constantCoeff_logOf constantCoeff_nonAlgUnitSeries)).symm

/-- For *every* prime $p$, the first-order equation $y' = f y$ with $f = \mathrm{logDeriv}(Y)$
(`nonAlgLogDerivSeries`) has zero $p$-curvature, because $y_f = Y \in \mathbb{Z}\llbracket X
\rrbracket \subseteq \mathbb{Z}_{(p)}\llbracket X \rrbracket$. -/
theorem hasZeroPCurvature_nonAlgLogDerivSeries {p : ℕ} (hp : p.Prime) :
    HasZeroPCurvature p nonAlgLogDerivSeries := by
  let a : ℕ → ℚ := fun n ↦ if n = 0 then 0 else coeff (n - 1) nonAlgLogDerivSeries
  have hf_eq : nonAlgLogDerivSeries = mk fun n ↦ a (n + 1) := by ext n; simp [a]
  have hY_loc : ∀ k : ℕ, coeff k nonAlgUnitSeries ∈ Rat.locSubring p := by
    intro k
    rw [nonAlgUnitSeries_def]
    rcases k with _ | k
    · simp [(Rat.locSubring p).one_mem]
    · simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul,
        coeff_superExpSeries]
      exact (Rat.locSubring p).pow_mem (natCast_mem (Rat.locSubring p) 2) (k ^ 2)
  have hmem : ∀ k : ℕ, coeff k ((exp ℚ).subst (expDivisorLog a)) ∈ Rat.locSubring p := by
    intro k
    rw [← odeFundSol_mk_succ a, ← hf_eq, odeFundSol_nonAlgLogDerivSeries]
    exact hY_loc k
  obtain ⟨ha_loc, hgauss⟩ := (forall_coeff_exp_sum_mem_locSubring_iff hp a).mp hmem
  rw [hf_eq]
  exact (hasZeroPCurvature_mk_succ_iff hp a).mpr ⟨ha_loc, hgauss.frobeniusCongruence⟩

/-- Hypothesis-sharpness counterexample (under standard Lean axioms, dropping algebraicity of
$f$): the normalized fundamental solution `odeFundSol nonAlgLogDerivSeries = nonAlgUnitSeries` is
not algebraic over `ℚ[X]`, even though $y' = f y$ has zero $p$-curvature at every prime $p$. -/
theorem not_isAlgebraic_odeFundSol_nonAlgLogDerivSeries :
    ¬ IsAlgebraic ℚ[X] (odeFundSol nonAlgLogDerivSeries) := by
  rw [odeFundSol_nonAlgLogDerivSeries]
  intro halg
  have h1_alg : IsAlgebraic ℚ[X] (-1 : ℚ⟦X⟧) := by
    rw [show (-1 : ℚ⟦X⟧) = algebraMap ℚ[X] ℚ⟦X⟧ (-1 : ℚ[X]) by simp]
    exact isAlgebraic_algebraMap (-1 : ℚ[X])
  have hX_super_alg : IsAlgebraic ℚ[X] (X * superExpSeries) := by
    have heq : X * superExpSeries = nonAlgUnitSeries + (-1 : ℚ⟦X⟧) := by
      rw [nonAlgUnitSeries_def]; ring
    rw [heq]
    exact isAlgebraic_add_of_isAlgebraic halg h1_alg
  exact not_isAlgebraic_superExpSeries ((isAlgebraic_X_mul_iff superExpSeries).mp hX_super_alg)

/-! ### 4. Chudnovsky–Chudnovsky order-one Grothendieck–Katz theorem (`megatheorem`) -/

/-- **Chudnovsky–Chudnovsky order-one Grothendieck–Katz theorem**:
if $f \in \mathbb{Q}\llbracket X \rrbracket$ is algebraic over $\mathbb{Q}[X]$ and the first-order
differential equation $y' = f y$ has zero $p$-curvature for all sufficiently large primes $p$, then
the normalized fundamental solution $y_f = \exp(\int_0^X f)$ is algebraic over $\mathbb{Q}[X]$.

References:
* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the Grothendieck
  conjecture on linear differential equations*, in *Number Theory (New York, 1983–84)*, Lecture
  Notes in Math. **1135**, Springer-Verlag, Berlin, 1985, pp. 52–100, Theorem 8.1,
  `doi:10.1007/bfb0074601`.
* N. M. Katz, *Algebraic solutions of differential equations ($p$-curvature and the Hodge
  filtration)*, *Invent. Math.* **18** (1972), 1–118, `doi:10.1007/bf01389714`.
* Y. André, *G-Functions and Geometry*, Aspects of Mathematics **E13**, Vieweg, Braunschweig,
  1989, `doi:10.1007/978-3-663-14108-2`. -/
megatheorem chudnovsky_order_one {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f)
    (hcurv : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p f) :
    IsAlgebraic ℚ[X] (odeFundSol f)

/-! ### 5. Bostan–Chudnovsky equivalence (`@[megatheorem_corollary]`) -/

/-- Bidirectional order-one Grothendieck–Katz criterion: for $f \in \mathbb{Q}\llbracket X
\rrbracket$ algebraic over $\mathbb{Q}[X]$, the normalized fundamental solution $y_f$ is algebraic
over $\mathbb{Q}[X]$ if and only if $y' = f y$ has zero $p$-curvature for all sufficiently large
primes $p$. -/
@[megatheorem_corollary]
theorem chudnovsky_order_one_iff {f : ℚ⟦X⟧} (hf : IsAlgebraic ℚ[X] f) :
    IsAlgebraic ℚ[X] (odeFundSol f) ↔
      ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p f :=
  ⟨isAlgebraic_odeFundSol_imp_eventually_hasZeroPCurvature, chudnovsky_order_one hf⟩

/-- **Bostan–Chudnovsky seven-way equivalence for algebraic order-one equations**: for a rational
sequence $a : \mathbb{N} \to \mathbb{Q}$ such that $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ is
algebraic over $\mathbb{Q}[X]$, the following seven conditions are equivalent:
1. every power-series solution $y \in \mathbb{Q}\llbracket X \rrbracket$ of $y' = f y$ is algebraic
   over $\mathbb{Q}[X]$;
2. every Laurent-series solution $y \in \mathbb{Q}(\!(X)\!)$ of $y' = f y$ is algebraic over
   $\mathbb{Q}(X)$;
3. the normalized fundamental solution `odeFundSol f` is algebraic over $\mathbb{Q}[X]$;
4. $\exp(\sum_{n \ge 1} a_n X^n / n)$ is algebraic over $\mathbb{Q}[X]$;
5. $y' = f y$ has zero $p$-curvature for all sufficiently large primes $p$;
6. $a$ has the Frobenius congruence property (`Rat.HasFrobeniusProperty a`);
7. $a$ has the Gauss property (`Rat.HasGaussProperty a`). -/
@[megatheorem_corollary]
theorem bostan_isAlgebraic_ode_tfae {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) :
    List.TFAE
      [ ∀ y : ℚ⟦X⟧, d⁄dX y = (mk fun n ↦ a (n + 1)) * y → IsAlgebraic ℚ[X] y,
        ∀ y : ℚ⸨X⸩, LaurentSeries.derivative ℚ y =
            ((mk fun n ↦ a (n + 1) : ℚ⟦X⟧) : ℚ⸨X⸩) * y →
          IsAlgebraic (RatFunc ℚ) y,
        IsAlgebraic ℚ[X] (odeFundSol (mk fun n ↦ a (n + 1))),
        IsAlgebraic ℚ[X] ((exp ℚ).subst (expDivisorLog a)),
        ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → HasZeroPCurvature p (mk fun n ↦ a (n + 1)),
        Rat.HasFrobeniusProperty a,
        Rat.HasGaussProperty a ] := by
  tfae_have 1 ↔ 3 := forall_ode_powerSeries_isAlgebraic_iff (mk fun n ↦ a (n + 1))
  tfae_have 2 ↔ 3 := forall_ode_laurentSeries_isAlgebraic_iff (mk fun n ↦ a (n + 1))
  tfae_have 3 ↔ 4 := by rw [odeFundSol_mk_succ a]
  tfae_have 3 → 7 := isAlgebraic_odeFundSol_mk_succ_imp_hasGaussProperty
  tfae_have 7 → 6 := Rat.HasGaussProperty.hasFrobeniusProperty
  tfae_have 6 → 5 := eventually_hasZeroPCurvature_of_isAlgebraic_of_hasFrobeniusProperty hf
  tfae_have 5 → 3 := chudnovsky_order_one hf
  tfae_finish

/-- For $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ algebraic over $\mathbb{Q}[X]$, every power-series
solution of $y' = f y$ is algebraic over $\mathbb{Q}[X]$ if and only if $a$ satisfies the Frobenius
congruence property (`Rat.HasFrobeniusProperty a`). -/
@[megatheorem_corollary]
theorem bostan_isAlgebraic_ode_iff_hasFrobeniusProperty {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) :
    (∀ y : ℚ⟦X⟧, d⁄dX y = (mk fun n ↦ a (n + 1)) * y → IsAlgebraic ℚ[X] y) ↔
      Rat.HasFrobeniusProperty a :=
  (bostan_isAlgebraic_ode_tfae hf).out 1 6

/-- For $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ algebraic over $\mathbb{Q}[X]$, every power-series
solution of $y' = f y$ is algebraic over $\mathbb{Q}[X]$ if and only if $a$ satisfies the Gauss
property (`Rat.HasGaussProperty a`). -/
@[megatheorem_corollary]
theorem bostan_isAlgebraic_ode_iff_hasGaussProperty {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) :
    (∀ y : ℚ⟦X⟧, d⁄dX y = (mk fun n ↦ a (n + 1)) * y → IsAlgebraic ℚ[X] y) ↔
      Rat.HasGaussProperty a :=
  (bostan_isAlgebraic_ode_tfae hf).out 1 7

/-- **Frobenius-to-Gauss upgrade for algebraic generating functions**: if
$f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ is algebraic over $\mathbb{Q}[X]$, then $a$ satisfies the
Frobenius congruence property if and only if $a$ satisfies the Gauss property. -/
@[megatheorem_corollary]
theorem bostan_hasFrobeniusProperty_iff_hasGaussProperty {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) :
    Rat.HasFrobeniusProperty a ↔ Rat.HasGaussProperty a :=
  (bostan_isAlgebraic_ode_tfae hf).out 6 7

/-- For $f(X) = \sum_{n \ge 1} a_n X^{n - 1}$ algebraic over $\mathbb{Q}[X]$, the exponential series
$\exp(\sum_{n \ge 1} a_n X^n / n)$ is algebraic over $\mathbb{Q}[X]$ if and only if $a$ satisfies
the Frobenius congruence property (`Rat.HasFrobeniusProperty a`). -/
@[megatheorem_corollary]
theorem bostan_isAlgebraic_exp_iff_hasFrobeniusProperty {a : ℕ → ℚ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ a (n + 1))) :
    IsAlgebraic ℚ[X] ((exp ℚ).subst (expDivisorLog a)) ↔ Rat.HasFrobeniusProperty a :=
  (bostan_isAlgebraic_ode_tfae hf).out 4 6

/-- **Bostan's integer-sequence equivalence**: for an integer sequence $z : \mathbb{N} \to
\mathbb{Z}$ whose generating function $f(X) = \sum_{n \ge 1} z_n X^{n - 1} \in
\mathbb{Q}\llbracket X \rrbracket$ is algebraic over $\mathbb{Q}[X]$, every power-series solution
of $y' = f y$ is algebraic over $\mathbb{Q}[X]$ if and only if for all sufficiently large primes
$p$, $p \mid (z_{n p} - z_n)$ for all $n \ge 1$. -/
@[megatheorem_corollary]
theorem bostan_int_isAlgebraic_ode_iff {z : ℕ → ℤ}
    (hf : IsAlgebraic ℚ[X] (mk fun n ↦ (z (n + 1) : ℚ))) :
    (∀ y : ℚ⟦X⟧, d⁄dX y = (mk fun n ↦ (z (n + 1) : ℚ)) * y → IsAlgebraic ℚ[X] y) ↔
      ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → ∀ ⦃n : ℕ⦄, 1 ≤ n → (p : ℤ) ∣ z (n * p) - z n := by
  rw [bostan_isAlgebraic_ode_iff_hasFrobeniusProperty (a := fun n ↦ (z n : ℚ)) hf,
    Rat.hasFrobeniusProperty_def]
  exact exists_congr fun B ↦ forall_congr' fun p ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ Rat.frobeniusCongruence_intCast_iff

/-- Transcendence of `nonAlgLogDerivSeries`: the logarithmic derivative $f = Y' / Y$ of
$Y(X) = 1 + X \sum_{n \ge 0} 2^{n^2} X^n$ is transcendental over $\mathbb{Q}[X]$, since $y' = f y$
has zero $p$-curvature at every prime $p$ while $y_f = Y$ is transcendental. -/
@[megatheorem_corollary]
theorem not_isAlgebraic_nonAlgLogDerivSeries : ¬ IsAlgebraic ℚ[X] nonAlgLogDerivSeries :=
  fun hf ↦ not_isAlgebraic_odeFundSol_nonAlgLogDerivSeries
    (chudnovsky_order_one hf ⟨0, fun _ hp _ ↦ hasZeroPCurvature_nonAlgLogDerivSeries hp⟩)

end PaperLib.PowerSeries
