/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Primorial Wheel Sieves, Non-Coprime Progressions, and Finite-Range Brun–Titchmarsh Bounds

This module establishes the unconditional elementary and wheel-sieve components of the
constant-free Montgomery–Vaughan Brun–Titchmarsh theorem (Montgomery & Vaughan 1973,
*Mathematika* 20, Theorem 2 and §4; Friedlander & Iwaniec, *Opera de Cribro*, Chapter 7):

1. **Non-coprime progressions across all `y > q ≥ 1`**:
   When `gcd(a, q) > 1`, at most one prime in `ℕ` satisfies `p ≡ a [MOD q]` (`p = gcd(a, q)`
   itself when `gcd(a, q)` is prime), yielding `primeCountProg q a x ≤ 1` and
   `primeCountInterval q a x y ≤ 1`. Combined with the universal logarithmic convexity bound
   `5 < 2 * e ≤ 2 * u / log u` for all `u > 1` (`five_lt_two_mul_div_log`), this proves the strict
   Brun–Titchmarsh inequality `primeCountInterval q a x y < 2 * y / (φ(q) * log (y / q))` for every
   non-coprime residue class across the entire domain `y > q ≥ 1` and arbitrary `x : ℝ`.
2. **Trivial progression bound and the ultra-short regime `1 < y / q < 5`**:
   Any interval `(x, x + y]` with `x ≥ 0` and `y > 0` contains at most `⌊y / q⌋₊ + 1` integers in
   any arithmetic progression modulo `q ≥ 1` (`primeCountInterval_le_floor_div_add_one`). For
   `1 < y / q < 5`, this gives `primeCountInterval q a x y ≤ 5 < 2 * y / (φ(q) * log (y / q))`.
3. **Universal squarefree primorial wheel sieve on progressions**:
   For any squarefree modulus `P₀ ≥ 1` and any coprime progression `gcd(a, q) = 1` (`q ≥ 1`),
   factoring `P₀ = g * W` with `g = gcd(P₀, q)` and `gcd(q, W) = 1` shows that every block of `W`
   consecutive progression terms traverses each residue class modulo `W` once and retains at most
   `φ(W)` terms coprime to `W`. Monotonicity of `n / φ(n)` along `g ∣ q` yields the universal wheel
   bound `squarefree_wheel_primeCountInterval_le` together with its specializations to the primorial
   moduli `P₀ ∈ {6, 30, 210}`.
4. **Concave dyadic log-tangent certificates across `5 ≤ y / q ≤ 3000`**:
   Bounding `log u ≤ k * log 2 + (u / 2 ^ k - 1)` at dyadic anchor points `2 ^ k` turns the wheel
   margin `2 * u - (c * (u + 1) + B) * L_k(u)` into a concave quadratic polynomial in `u`, closing
   every `u = y / q ∈ [5, 3000]` by exact rational endpoint positivity and yielding the full
   finite-range Brun–Titchmarsh theorem `primeCountInterval_lt_brunTitchmarsh_le_3000` for all
   `1 < y / q ≤ 3000`.
5. **Sharpness at the boundary `y ≤ q`**:
   Explicit coprime counterexamples at `0 < y < q` (`brunTitchmarsh_fails_at_y_lt_q`) and at the
   logarithmic singularity `y = q` (`brunTitchmarsh_singular_at_y_eq_q`), summarized in
   `brunTitchmarsh_fails_at_y_le_q`, show that the hypothesis `y > q` cannot be weakened.

## Main declarations

* `ProgressionSieve.primeCountProg_le_one_of_not_coprime`,
  `ProgressionSieve.primeCountInterval_le_one_of_not_coprime`,
  `ProgressionSieve.five_lt_two_mul_div_log`,
  `ProgressionSieve.primeCountInterval_lt_of_not_coprime`.
* `ProgressionSieve.primeCountInterval_le_floor_div_add_one`,
  `ProgressionSieve.primeCountInterval_lt_of_u_lt_five`.
* `ProgressionSieve.squarefree_wheel_primeCountInterval_le`,
  `ProgressionSieve.wheel_six_primeCountInterval_le`,
  `ProgressionSieve.wheel_thirty_primeCountInterval_le`,
  `ProgressionSieve.wheel_twoHundredTen_primeCountInterval_le`.
* `ProgressionSieve.primeCountInterval_lt_brunTitchmarsh_five_to_twoHundred`,
  `ProgressionSieve.primeCountInterval_lt_brunTitchmarsh_twoHundred_to_elevenHundred`,
  `ProgressionSieve.primeCountInterval_lt_brunTitchmarsh_elevenHundred_to_3000`,
  `ProgressionSieve.primeCountInterval_lt_brunTitchmarsh_le_3000`.
* `ProgressionSieve.brunTitchmarsh_fails_at_y_lt_q`,
  `ProgressionSieve.brunTitchmarsh_singular_at_y_eq_q`,
  `ProgressionSieve.brunTitchmarsh_fails_at_y_le_q`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 0. Internal Definitional Bridges for Progression Prime Counts -/

private lemma pw_primeCountProg_eq (q a : ℕ) (x : ℝ) :
    primeCountProg q a x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card :=
  rfl

private lemma pw_primeCountInterval_eq (q a : ℕ) (x y : ℝ) :
    primeCountInterval q a x y =
      primeCountProg q a (x + y) - primeCountProg q a x :=
  rfl

/-! ### 1. Non-Coprime Arithmetic Progressions Across All `y > q ≥ 1` -/

/-- When `1 ≤ q` and `¬ Nat.Coprime a q`, at most one prime `p` in `[1, ⌊x⌋₊]` can satisfy
`p ≡ a [MOD q]`, because `g = gcd(a, q) > 1` divides every integer congruent to `a` modulo `q`,
forcing `p = g`. -/
theorem primeCountProg_le_one_of_not_coprime
    {q a : ℕ} (hq : 1 ≤ q) (hcop : ¬ Nat.Coprime a q) (x : ℝ) :
    primeCountProg q a x ≤ 1 := by
  rw [pw_primeCountProg_eq]
  set g : ℕ := Nat.gcd a q
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a hq
  have hg_ne_one : g ≠ 1 := fun hg1 ↦ hcop (Nat.coprime_iff_gcd_eq_one.mpr hg1)
  have hg_gt_one : 1 < g := lt_of_le_of_ne hg_pos hg_ne_one.symm
  have hsub :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q]) ⊆ {g} := by
    intro p hp_mem
    rw [Finset.mem_filter] at hp_mem
    obtain ⟨_, hp_prime, hp_mod⟩ := hp_mem
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right a q
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a q
    have hg_dvd_p : g ∣ p := (hp_mod.dvd_iff hg_dvd_q).mpr hg_dvd_a
    rcases hp_prime.eq_one_or_self_of_dvd g hg_dvd_p with hg1 | hgp
    · exact absurd hg1 hg_gt_one.ne'
    · exact Finset.mem_singleton.mpr hgp.symm
  have hcard :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card ≤
        ({g} : Finset ℕ).card :=
    Finset.card_le_card hsub
  simpa using hcard

/-- When `1 ≤ q` and `¬ Nat.Coprime a q`, any interval `(x, x + y]` contains at most one prime
congruent to `a` modulo `q`. -/
theorem primeCountInterval_le_one_of_not_coprime
    {q a : ℕ} (hq : 1 ≤ q) (hcop : ¬ Nat.Coprime a q) (x y : ℝ) :
    primeCountInterval q a x y ≤ 1 := by
  rw [pw_primeCountInterval_eq]
  have hsub :
      primeCountProg q a (x + y) - primeCountProg q a x ≤ primeCountProg q a (x + y) :=
    Nat.sub_le _ _
  exact hsub.trans (primeCountProg_le_one_of_not_coprime hq hcop (x + y))

private lemma pw_log_le_div_exp_one {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u / Real.exp 1 := by
  have hexp : (Real.log u - 1) + 1 ≤ Real.exp (Real.log u - 1) :=
    Real.add_one_le_exp (Real.log u - 1)
  have hrew : Real.exp (Real.log u - 1) = u / Real.exp 1 := by
    rw [Real.exp_sub, Real.exp_log hu]
  linarith

/-- For every real `u > 1`, convexity of the exponential function yields `log u ≤ u / e`, hence
`5 < 2 * e ≤ 2 * u / log u`. -/
theorem five_lt_two_mul_div_log (u : ℝ) (hu : 1 < u) :
    5 < 2 * u / Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_le : Real.log u ≤ u / Real.exp 1 := pw_log_le_div_exp_one hu_pos
  have hmul : Real.log u * Real.exp 1 ≤ u :=
    (le_div_iff₀ hexp_pos).mp hlog_le
  have htwo_e_le : 2 * Real.exp 1 ≤ 2 * u / Real.log u := by
    rw [le_div_iff₀ hlog_pos]
    linarith
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  linarith

private lemma pw_q_div_totient_mul_two_div_log_eq
    {q : ℕ} (hq : 1 ≤ q) (y : ℝ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) * (2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ))) =
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  calc
    ((q : ℝ) / (Nat.totient q : ℝ)) * (2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)))
      = ((q : ℝ) * (2 * (y / (q : ℝ)))) /
          ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
        rw [div_mul_div_comm]
    _ = 2 * ((q : ℝ) * (y / (q : ℝ))) /
          ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
        ring
    _ = 2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
        rw [mul_div_cancel₀ y hq_ne]

private lemma pw_one_le_q_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
  have hphi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr hphi_pos_nat
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  exact (one_le_div hphi_pos).mpr hphi_le

private lemma pw_two_mul_div_log_le_brunTitchmarsh
    {q : ℕ} (hq : 1 ≤ q) {y : ℝ} (hy : (q : ℝ) < y) :
    2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) ≤
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu_gt_one : 1 < y / (q : ℝ) := (one_lt_div hq_pos).mpr hy
  have hlog_pos : 0 < Real.log (y / (q : ℝ)) := Real.log_pos hu_gt_one
  have hy_pos : 0 < y := lt_trans hq_pos hy
  have hquot_nonneg : 0 ≤ 2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) := by
    positivity
  have hratio : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := pw_one_le_q_div_totient hq
  have hmul :
      1 * (2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ))) ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ))) :=
    mul_le_mul_of_nonneg_right hratio hquot_nonneg
  rw [one_mul, pw_q_div_totient_mul_two_div_log_eq hq y] at hmul
  exact hmul

/-- Unconditional non-coprime Brun–Titchmarsh bound across all `y > q ≥ 1` and all `x : ℝ`:
when `¬ Nat.Coprime a q`, `(primeCountInterval q a x y : ℝ) ≤ 1 < 5 < 2 * y / (φ(q) * log (y / q))`
(Montgomery & Vaughan 1973, Theorem 2). -/
theorem primeCountInterval_lt_of_not_coprime
    {q a : ℕ} (hq : 1 ≤ q) (hcop : ¬ Nat.Coprime a q) (x : ℝ) {y : ℝ} (hy : (q : ℝ) < y) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu_gt_one : 1 < y / (q : ℝ) := (one_lt_div hq_pos).mpr hy
  have hcnt_le_one : (primeCountInterval q a x y : ℝ) ≤ 1 := by
    exact_mod_cast primeCountInterval_le_one_of_not_coprime hq hcop x y
  have hfive_lt : 5 < 2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) :=
    five_lt_two_mul_div_log (y / (q : ℝ)) hu_gt_one
  have hbt_ge :
      2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) :=
    pw_two_mul_div_log_le_brunTitchmarsh hq hy
  linarith

/-! ### 2. Interval Progression Parametrization and the Regime `1 < y / q < 5` -/

/-- Set of integers in `Ioc ⌊x⌋₊ ⌊x + y⌋₊` belonging to the residue class `a mod q`. -/
private def pw_progIoc (q a : ℕ) (x y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun n : ℕ ↦ n ≡ a [MOD q])

private lemma pw_primeCountInterval_le_card_primes_in_progIoc
    (q a : ℕ) {x y : ℝ} (hy : 0 ≤ y) :
    primeCountInterval q a x y ≤ ((pw_progIoc q a x y).filter Nat.Prime).card := by
  rw [pw_primeCountInterval_eq, pw_primeCountProg_eq, pw_primeCountProg_eq]
  set P : ℕ → Prop := fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q]
  have hfloor_mono : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hsub_s12 :
      (Finset.Icc 1 ⌊x⌋₊).filter P ⊆ (Finset.Icc 1 ⌊x + y⌋₊).filter P :=
    Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hfloor_mono)
  have hsdiff_eq :
      ((Finset.Icc 1 ⌊x + y⌋₊).filter P).card - ((Finset.Icc 1 ⌊x⌋₊).filter P).card =
        ((Finset.Icc 1 ⌊x + y⌋₊).filter P \ (Finset.Icc 1 ⌊x⌋₊).filter P).card :=
    (Finset.card_sdiff_of_subset hsub_s12).symm
  rw [hsdiff_eq]
  apply Finset.card_le_card
  intro p hp_mem
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hp_mem
  obtain ⟨⟨hp_icc2, hp_P⟩, hp_not⟩ := hp_mem
  rw [Finset.mem_Icc] at hp_icc2
  have hp_gt : ⌊x⌋₊ < p := by
    by_contra hle
    exact hp_not ⟨Finset.mem_Icc.mpr ⟨hp_icc2.1, not_lt.mp hle⟩, hp_P⟩
  rw [Finset.mem_filter, pw_progIoc, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨⟨hp_gt, hp_icc2.2⟩, hp_P.2⟩, hp_P.1⟩

/-- Every element `n ∈ pw_progIoc q a x y` above the minimum `n₀ = F.min' hne` has the form
`n = n₀ + ((n - n₀) / q) * q` with quotient `(n - n₀) / q < ⌊y / q⌋₊ + 1`. -/
private lemma pw_progIoc_step_lt_and_eq
    {q a : ℕ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hne : (pw_progIoc q a x y).Nonempty) {n : ℕ} (hn : n ∈ pw_progIoc q a x y) :
    let n₀ := (pw_progIoc q a x y).min' hne
    n = n₀ + ((n - n₀) / q) * q ∧ (n - n₀) / q < ⌊y / (q : ℝ)⌋₊ + 1 := by
  intro n₀
  have hn₀_mem : n₀ ∈ pw_progIoc q a x y := Finset.min'_mem (pw_progIoc q a x y) hne
  have hn₀_le : n₀ ≤ n := Finset.min'_le (pw_progIoc q a x y) n hn
  have hn_filt : n ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun m ↦ m ≡ a [MOD q]) := hn
  have hn₀_filt : n₀ ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun m ↦ m ≡ a [MOD q]) := hn₀_mem
  rw [Finset.mem_filter, Finset.mem_Ioc] at hn_filt hn₀_filt
  have hmod_eq : n₀ ≡ n [MOD q] := hn₀_filt.2.trans hn_filt.2.symm
  have hdvd : q ∣ n - n₀ := (Nat.modEq_iff_dvd' hn₀_le).mp hmod_eq
  have hdecomp : n = n₀ + ((n - n₀) / q) * q := by
    have hmul : ((n - n₀) / q) * q = n - n₀ := Nat.div_mul_cancel hdvd
    omega
  refine ⟨hdecomp, ?_⟩
  have hxy_nonneg : 0 ≤ x + y := by linarith
  have hn_upper : (n : ℝ) ≤ x + y := by
    have hn_le_fl : (n : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast hn_filt.1.2
    exact hn_le_fl.trans (Nat.floor_le hxy_nonneg)
  have hn₀_lower : x < (n₀ : ℝ) := by
    have hn₀_ge : ⌊x⌋₊ + 1 ≤ n₀ := hn₀_filt.1.1
    have hfl_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn₀_cast : (⌊x⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge
    exact lt_of_lt_of_le hfl_lt hn₀_cast
  have hdiff_lt : ((n - n₀ : ℕ) : ℝ) < y := by
    rw [Nat.cast_sub hn₀_le]
    linarith
  set k : ℕ := (n - n₀) / q
  have hkq_eq : k * q = n - n₀ := Nat.div_mul_cancel hdvd
  have hkq_real : (k : ℝ) * (q : ℝ) < y := by
    have hcast : ((k * q : ℕ) : ℝ) = (k : ℝ) * (q : ℝ) := Nat.cast_mul k q
    rw [← hcast, hkq_eq]
    exact hdiff_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk_lt_div : (k : ℝ) < y / (q : ℝ) := (lt_div_iff₀ hq_pos).mpr hkq_real
  by_contra hk_ge
  have hk_ge_nat : ⌊y / (q : ℝ)⌋₊ + 1 ≤ k := not_lt.mp hk_ge
  have hdiv_lt_fl : y / (q : ℝ) < (⌊y / (q : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (y / (q : ℝ))
  have hfl_le_k : (⌊y / (q : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge_nat
  linarith

/-- Trivial progression prime bound: for every `1 ≤ q`, `a : ℕ`, `0 ≤ x`, and `0 < y`, the interval
`(x, x + y]` contains at most `⌊y / q⌋₊ + 1` primes congruent to `a` modulo `q`
(Montgomery & Vaughan 1973, §4). -/
theorem primeCountInterval_le_floor_div_add_one
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    primeCountInterval q a x y ≤ ⌊y / (q : ℝ)⌋₊ + 1 := by
  have h_le_primes :
      primeCountInterval q a x y ≤ ((pw_progIoc q a x y).filter Nat.Prime).card :=
    pw_primeCountInterval_le_card_primes_in_progIoc q a hy.le
  have h_primes_le_ioc :
      ((pw_progIoc q a x y).filter Nat.Prime).card ≤ (pw_progIoc q a x y).card :=
    Finset.card_filter_le _ _
  have h_ioc_le : (pw_progIoc q a x y).card ≤ ⌊y / (q : ℝ)⌋₊ + 1 := by
    by_cases hne : (pw_progIoc q a x y).Nonempty
    · set n₀ : ℕ := (pw_progIoc q a x y).min' hne
      set K : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
      have hcard_range : (Finset.range K).card = K := Finset.card_range K
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn (fun n ↦ (n - n₀) / q) ?_ ?_
      · intro n hn
        have hstep := pw_progIoc_step_lt_and_eq hq hx hy hne hn
        exact Finset.mem_range.mpr hstep.2
      · intro n₁ hn₁ n₂ hn₂ h_eq
        have hstep₁ := (pw_progIoc_step_lt_and_eq hq hx hy hne hn₁).1
        have hstep₂ := (pw_progIoc_step_lt_and_eq hq hx hy hne hn₂).1
        dsimp at h_eq
        rw [hstep₁, hstep₂, h_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  exact (h_le_primes.trans h_primes_le_ioc).trans h_ioc_le

/-- Unconditional Brun–Titchmarsh bound in the ultra-short regime `1 < y / q < 5`:
`primeCountInterval q a x y ≤ ⌊y / q⌋₊ + 1 ≤ 5 < 2 * y / (φ(q) * log (y / q))`
for every residue class `a : ℕ` without needing coprimality. -/
theorem primeCountInterval_lt_of_u_lt_five
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) (hu5 : y / (q : ℝ) < 5) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hy_pos : 0 < y := lt_trans hq_pos hy
  have hu_gt_one : 1 < y / (q : ℝ) := (one_lt_div hq_pos).mpr hy
  have hu_nonneg : 0 ≤ y / (q : ℝ) := by positivity
  have hfl_le_four : ⌊y / (q : ℝ)⌋₊ ≤ 4 := by
    by_contra hge5
    have h5_le_nat : 5 ≤ ⌊y / (q : ℝ)⌋₊ := Nat.lt_of_not_le hge5
    have hfl_le_u : (⌊y / (q : ℝ)⌋₊ : ℝ) ≤ y / (q : ℝ) := Nat.floor_le hu_nonneg
    have h5_le_fl : (5 : ℝ) ≤ (⌊y / (q : ℝ)⌋₊ : ℝ) := by exact_mod_cast h5_le_nat
    linarith
  have hcnt_nat : primeCountInterval q a x y ≤ 5 := by
    have htriv := primeCountInterval_le_floor_div_add_one hq a hx hy_pos
    omega
  have hcnt_real : (primeCountInterval q a x y : ℝ) ≤ 5 := by exact_mod_cast hcnt_nat
  have hfive_lt : 5 < 2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) :=
    five_lt_two_mul_div_log (y / (q : ℝ)) hu_gt_one
  have hbt_ge :
      2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ)) ≤
        2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) :=
    pw_two_mul_div_log_le_brunTitchmarsh hq hy
  linarith

/-! ### 3. Universal Squarefree Primorial Wheel Sieve on Arithmetic Progressions -/

/-- Monotonicity of `n / φ(n)` under divisibility: if `g ∣ q` and `1 ≤ q`, then
`g * φ(q) ≤ q * φ(g)`, proved via Euler's prime-factor product
`φ(n) = n * ∏_{p ∈ n.primeFactors} (1 - p⁻¹)` on `ℚ`. -/
private lemma pw_mul_totient_le_of_dvd
    {g q : ℕ} (hq : 1 ≤ q) (hdvd : g ∣ q) :
    g * Nat.totient q ≤ q * Nat.totient g := by
  have hq_ne : q ≠ 0 := by omega
  have hsub : g.primeFactors ⊆ q.primeFactors := Nat.primeFactors_mono hdvd hq_ne
  set f : ℕ → ℚ := fun p ↦ 1 - (p : ℚ)⁻¹
  have hf_bounds : ∀ p ∈ q.primeFactors, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge_one : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.one_lt.le
    have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
    have hinv_pos : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have hinv_le_one : (p : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge_one
    exact ⟨by linarith, by linarith⟩
  have hunion : g.primeFactors ∪ (q.primeFactors \ g.primeFactors) = q.primeFactors :=
    Finset.union_sdiff_of_subset hsub
  have hprod_split :
      (∏ p ∈ q.primeFactors, f p) =
        (∏ p ∈ g.primeFactors, f p) * (∏ p ∈ q.primeFactors \ g.primeFactors, f p) := by
    conv_lhs => rw [← hunion]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hprod_g_nonneg : 0 ≤ ∏ p ∈ g.primeFactors, f p :=
    Finset.prod_nonneg (fun p hp ↦ (hf_bounds p (hsub hp)).1)
  have hprod_sdiff_le_one : (∏ p ∈ q.primeFactors \ g.primeFactors, f p) ≤ 1 := by
    refine Finset.prod_le_one₀ ?_ ?_
    · intro p hp
      exact (hf_bounds p (Finset.sdiff_subset hp)).1
    · intro p hp
      exact (hf_bounds p (Finset.sdiff_subset hp)).2
  have hprod_le : (∏ p ∈ q.primeFactors, f p) ≤ ∏ p ∈ g.primeFactors, f p := by
    rw [hprod_split]
    exact mul_le_of_le_one_right hprod_g_nonneg hprod_sdiff_le_one
  have hgq_nonneg : (0 : ℚ) ≤ (g : ℚ) * (q : ℚ) := by positivity
  have hmul_q :
      ((g : ℚ) * (q : ℚ)) * (∏ p ∈ q.primeFactors, f p) ≤
        ((g : ℚ) * (q : ℚ)) * (∏ p ∈ g.primeFactors, f p) :=
    mul_le_mul_of_nonneg_left hprod_le hgq_nonneg
  have hlhs :
      ((g : ℚ) * (q : ℚ)) * (∏ p ∈ q.primeFactors, f p) =
        (g : ℚ) * (Nat.totient q : ℚ) := by
    rw [Nat.totient_eq_mul_prod_factors q]
    ring
  have hrhs :
      ((g : ℚ) * (q : ℚ)) * (∏ p ∈ g.primeFactors, f p) =
        (q : ℚ) * (Nat.totient g : ℚ) := by
    rw [Nat.totient_eq_mul_prod_factors g]
    ring
  rw [hlhs, hrhs] at hmul_q
  exact_mod_cast hmul_q

private lemma pw_ratio_totient_le_of_dvd
    {g q : ℕ} (hg : 1 ≤ g) (hq : 1 ≤ q) (hdvd : g ∣ q) :
    (g : ℝ) / (Nat.totient g : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
  have hphi_g_pos : (0 : ℝ) < (Nat.totient g : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hg)
  have hphi_q_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [div_le_div_iff₀ hphi_g_pos hphi_q_pos]
  exact_mod_cast pw_mul_totient_le_of_dvd hq hdvd

/-- Core modular wheel counting lemma: for `1 ≤ W` with `Nat.Coprime W q`, among the first `K`
terms `n₀ + k * q` (`k ∈ Finset.range K`) of an arithmetic progression of common difference `q`,
at most `(K / W + 1) * φ(W)` indices satisfy `Nat.Coprime W (n₀ + k * q)`. -/
private lemma pw_card_range_coprime_prog_le
    {W q : ℕ} (hW : 1 ≤ W) (hcop_Wq : Nat.Coprime W q) (n₀ K : ℕ) :
    ((Finset.range K).filter (fun k : ℕ ↦ W.Coprime (n₀ + k * q))).card ≤
      (K / W + 1) * Nat.totient W := by
  set S : Finset ℕ := (Finset.range K).filter (fun k : ℕ ↦ W.Coprime (n₀ + k * q))
  have hmaps_quot : ∀ k ∈ S, k / W ∈ Finset.range (K / W + 1) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hdiv_le : k / W ≤ K / W := Nat.div_le_div_right hk.1.le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le)
  have hfiber_sum :
      S.card = ∑ j ∈ Finset.range (K / W + 1), (S.filter (fun k ↦ k / W = j)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_quot
  rw [hfiber_sum]
  have hfiber_le :
      ∀ j ∈ Finset.range (K / W + 1),
        (S.filter (fun k ↦ k / W = j)).card ≤ Nat.totient W := by
    intro j _
    rw [Nat.totient_eq_card_coprime W]
    refine Finset.card_le_card_of_injOn (fun k ↦ (n₀ + k * q) % W) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      have hkS : k ∈ S := hk.1
      rw [Finset.mem_filter] at hkS
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hW, ?_⟩
      have hgcd : W.gcd ((n₀ + k * q) % W) = 1 := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec]
        exact hkS.2.gcd_eq_one
      exact Nat.coprime_iff_gcd_eq_one.mpr hgcd
    · intro k₁ hk₁ k₂ hk₂ hmod_eq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp at hmod_eq
      have hcongr_add : n₀ + k₁ * q ≡ n₀ + k₂ * q [MOD W] := hmod_eq
      have hcongr_mul : k₁ * q ≡ k₂ * q [MOD W] :=
        Nat.ModEq.add_left_cancel' n₀ hcongr_add
      have hcongr_k : k₁ ≡ k₂ [MOD W] :=
        Nat.ModEq.cancel_right_of_coprime hcop_Wq.gcd_eq_one hcongr_mul
      have hrem_eq : k₁ % W = k₂ % W := hcongr_k
      have hdiv_eq : k₁ / W = k₂ / W := hk₁.2.trans hk₂.2.symm
      calc
        k₁ = W * (k₁ / W) + k₁ % W := (Nat.div_add_mod k₁ W).symm
        _ = W * (k₂ / W) + k₂ % W := by rw [hdiv_eq, hrem_eq]
        _ = k₂ := Nat.div_add_mod k₂ W
  calc
    (∑ j ∈ Finset.range (K / W + 1), (S.filter (fun k ↦ k / W = j)).card)
      ≤ ∑ _j ∈ Finset.range (K / W + 1), Nat.totient W :=
        Finset.sum_le_sum hfiber_le
    _ = (K / W + 1) * Nat.totient W := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Universal squarefree wheel bound on primes in a coprime arithmetic progression
(Montgomery & Vaughan 1973, §4; Friedlander & Iwaniec 2010, Ch. 7): for every squarefree wheel
modulus `P₀ ≥ 1`, modulus `q ≥ 1`, coprime residue `gcd(a, q) = 1`, `x ≥ 0`, and `y > 0`,
`primeCountInterval q a x y ≤ (q / φ(q)) * ((φ(P₀) / P₀) * (y / q + 1) + φ(P₀) + ω(P₀))`. -/
theorem squarefree_wheel_primeCountInterval_le
    {P₀ q : ℕ} (hP₀_pos : 1 ≤ P₀) (hP₀_sq : Squarefree P₀)
    (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (primeCountInterval q a x y : ℝ) ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) *
        (((Nat.totient P₀ : ℝ) / (P₀ : ℝ)) * (y / (q : ℝ) + 1) +
          (Nat.totient P₀ : ℝ) + (P₀.primeFactors.card : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge_phi : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := pw_one_le_q_div_totient hq
  by_cases hne : (pw_progIoc q a x y).Nonempty
  · set g : ℕ := Nat.gcd P₀ q
    set W : ℕ := P₀ / g
    have hg_dvd_P₀ : g ∣ P₀ := Nat.gcd_dvd_left P₀ q
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right P₀ q
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q hP₀_pos
    have hgW_eq : g * W = P₀ := Nat.mul_div_cancel' hg_dvd_P₀
    have hW_pos : 1 ≤ W := by
      rcases Nat.eq_zero_or_pos W with hW0 | hWp
      · exfalso
        have hP₀_zero : P₀ = 0 := by rw [← hgW_eq, hW0, mul_zero]
        omega
      · exact hWp
    have hcop_gW : Nat.Coprime g W :=
      Nat.coprime_of_squarefree_mul (hgW_eq.symm ▸ hP₀_sq)
    have hcop_Wq : Nat.Coprime W q :=
      Nat.coprime_div_gcd_of_squarefree hP₀_sq
    set F : Finset ℕ := pw_progIoc q a x y
    set Pset : Finset ℕ := F.filter Nat.Prime
    have hcnt_le_Pset : primeCountInterval q a x y ≤ Pset.card :=
      pw_primeCountInterval_le_card_primes_in_progIoc q a hy.le
    have hsplit_card :
        Pset.card =
          (Pset.filter (fun p ↦ p ∣ P₀)).card + (Pset.filter (fun p ↦ ¬ p ∣ P₀)).card :=
      (Finset.card_filter_add_card_filter_not (fun p ↦ p ∣ P₀)).symm
    have hexc_sub : Pset.filter (fun p ↦ p ∣ P₀) ⊆ P₀.primeFactors \ q.primeFactors := by
      intro p hp_mem
      rw [Finset.mem_filter] at hp_mem
      obtain ⟨hp_Pset, hp_dvd_P₀⟩ := hp_mem
      rw [Finset.mem_filter] at hp_Pset
      obtain ⟨hp_F, hp_prime⟩ := hp_Pset
      have hp_F' : p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun m ↦ m ≡ a [MOD q]) := hp_F
      rw [Finset.mem_filter] at hp_F'
      rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
      refine ⟨⟨hp_prime, hp_dvd_P₀, by omega⟩, ?_⟩
      intro hp_q_fac
      have hp_dvd_q : p ∣ q := hp_q_fac.2.1
      have hp_dvd_a : p ∣ a := (hp_F'.2.dvd_iff hp_dvd_q).mp (dvd_refl p)
      exact Nat.not_coprime_of_dvd_of_dvd hp_prime.one_lt hp_dvd_a hp_dvd_q hcop
    have hexc_le : (Pset.filter (fun p ↦ p ∣ P₀)).card ≤ P₀.primeFactors.card :=
      (Finset.card_le_card hexc_sub).trans (Finset.card_le_card Finset.sdiff_subset)
    set n₀ : ℕ := F.min' hne
    set K : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
    have hW_dvd_P₀ : W ∣ P₀ := ⟨g, by rw [mul_comm, hgW_eq]⟩
    have hsift_le_prog :
        (Pset.filter (fun p ↦ ¬ p ∣ P₀)).card ≤
          ((Finset.range K).filter (fun k : ℕ ↦ W.Coprime (n₀ + k * q))).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p - n₀) / q) ?_ ?_
      · intro p hp_mem
        rw [Finset.mem_coe, Finset.mem_filter] at hp_mem
        obtain ⟨hp_Pset, hp_ndvd_P₀⟩ := hp_mem
        rw [Finset.mem_filter] at hp_Pset
        obtain ⟨hp_F, hp_prime⟩ := hp_Pset
        have hstep := pw_progIoc_step_lt_and_eq hq hx hy hne hp_F
        have hp_ndvd_W : ¬ p ∣ W := fun h_pw ↦ hp_ndvd_P₀ (dvd_trans h_pw hW_dvd_P₀)
        have hp_cop_W : W.Coprime p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_W).symm
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨hstep.2, ?_⟩
        rw [← hstep.1]
        exact hp_cop_W
      · intro p₁ hp₁ p₂ hp₂ h_eq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
        have hstep₁ := (pw_progIoc_step_lt_and_eq hq hx hy hne hp₁.1.1).1
        have hstep₂ := (pw_progIoc_step_lt_and_eq hq hx hy hne hp₂.1.1).1
        dsimp at h_eq
        rw [hstep₁, hstep₂, h_eq]
    have hprog_le_wheel :
        ((Finset.range K).filter (fun k : ℕ ↦ W.Coprime (n₀ + k * q))).card ≤
          (K / W + 1) * Nat.totient W :=
      pw_card_range_coprime_prog_le hW_pos hcop_Wq n₀ K
    have hnat_total :
        primeCountInterval q a x y ≤
          (K / W + 1) * Nat.totient W + P₀.primeFactors.card := by
      have hsift_le : (Pset.filter (fun p ↦ ¬ p ∣ P₀)).card ≤ (K / W + 1) * Nat.totient W :=
        hsift_le_prog.trans hprog_le_wheel
      omega
    have hreal_total :
        (primeCountInterval q a x y : ℝ) ≤
          (((K / W : ℕ) : ℝ) + 1) * (Nat.totient W : ℝ) + (P₀.primeFactors.card : ℝ) := by
      exact_mod_cast hnat_total
    have hW_real_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    have hK_le : (K : ℝ) ≤ y / (q : ℝ) + 1 := by
      have hu_nonneg : 0 ≤ y / (q : ℝ) := by positivity
      have hfl_le : (⌊y / (q : ℝ)⌋₊ : ℝ) ≤ y / (q : ℝ) := Nat.floor_le hu_nonneg
      have hK_cast : (K : ℝ) = (⌊y / (q : ℝ)⌋₊ : ℝ) + 1 := Nat.cast_add_one _
      linarith
    have hdiv_le_real : ((K / W : ℕ) : ℝ) ≤ (y / (q : ℝ) + 1) / (W : ℝ) := by
      rw [le_div_iff₀ hW_real_pos]
      have hmul_le_K : (K / W) * W ≤ K := Nat.div_mul_le_self K W
      have hmul_cast : ((K / W : ℕ) : ℝ) * (W : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmul_le_K
      linarith
    have hstep_real :
        (((K / W : ℕ) : ℝ) + 1) * (Nat.totient W : ℝ) ≤
          ((Nat.totient W : ℝ) / (W : ℝ)) * (y / (q : ℝ) + 1) + (Nat.totient W : ℝ) := by
      have hphiW_nonneg : (0 : ℝ) ≤ (Nat.totient W : ℝ) := Nat.cast_nonneg _
      have hmul :=
        mul_le_mul_of_nonneg_right (add_le_add_right hdiv_le_real 1) hphiW_nonneg
      have hrew :
          ((y / (q : ℝ) + 1) / (W : ℝ) + 1) * (Nat.totient W : ℝ) =
            ((Nat.totient W : ℝ) / (W : ℝ)) * (y / (q : ℝ) + 1) + (Nat.totient W : ℝ) := by
        ring
      linarith
    have hphi_P₀_eq : Nat.totient P₀ = Nat.totient g * Nat.totient W := by
      rw [← hgW_eq, Nat.totient_mul hcop_gW]
    have hphiW_div_W :
        (Nat.totient W : ℝ) / (W : ℝ) =
          ((g : ℝ) / (Nat.totient g : ℝ)) * ((Nat.totient P₀ : ℝ) / (P₀ : ℝ)) := by
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have hW_ne : (W : ℝ) ≠ 0 := hW_real_pos.ne'
      have hphig_ne : (Nat.totient g : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg_pos).ne'
      have hP₀_cast : (P₀ : ℝ) = (g : ℝ) * (W : ℝ) := by exact_mod_cast hgW_eq.symm
      have hphiP₀_cast :
          (Nat.totient P₀ : ℝ) = (Nat.totient g : ℝ) * (Nat.totient W : ℝ) := by
        exact_mod_cast hphi_P₀_eq
      rw [hP₀_cast, hphiP₀_cast]
      field_simp
    have hratio_gq :
        (g : ℝ) / (Nat.totient g : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) :=
      pw_ratio_totient_le_of_dvd hg_pos hq hg_dvd_q
    have hmain_term_le :
        ((Nat.totient W : ℝ) / (W : ℝ)) * (y / (q : ℝ) + 1) ≤
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            (((Nat.totient P₀ : ℝ) / (P₀ : ℝ)) * (y / (q : ℝ) + 1)) := by
      rw [hphiW_div_W, mul_assoc]
      have hfac_nonneg :
          0 ≤ ((Nat.totient P₀ : ℝ) / (P₀ : ℝ)) * (y / (q : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_right hratio_gq hfac_nonneg
    have hphiW_le_P₀ : (Nat.totient W : ℝ) ≤ (Nat.totient P₀ : ℝ) := by
      have hphig_ge_one : 1 ≤ Nat.totient g := Nat.totient_pos.mpr hg_pos
      have hnat_le : 1 * Nat.totient W ≤ Nat.totient g * Nat.totient W :=
        Nat.mul_le_mul_right _ hphig_ge_one
      rw [one_mul, ← hphi_P₀_eq] at hnat_le
      exact_mod_cast hnat_le
    have hphi_term_le :
        (Nat.totient W : ℝ) ≤
          ((q : ℝ) / (Nat.totient q : ℝ)) * (Nat.totient P₀ : ℝ) := by
      have h1 :
          1 * (Nat.totient P₀ : ℝ) ≤
            ((q : ℝ) / (Nat.totient q : ℝ)) * (Nat.totient P₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hq_ge_phi (Nat.cast_nonneg _)
      linarith
    have hexc_term_le :
        (P₀.primeFactors.card : ℝ) ≤
          ((q : ℝ) / (Nat.totient q : ℝ)) * (P₀.primeFactors.card : ℝ) := by
      have h1 :
          1 * (P₀.primeFactors.card : ℝ) ≤
            ((q : ℝ) / (Nat.totient q : ℝ)) * (P₀.primeFactors.card : ℝ) :=
        mul_le_mul_of_nonneg_right hq_ge_phi (Nat.cast_nonneg _)
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : primeCountInterval q a x y = 0 := by
      have hle := pw_primeCountInterval_le_card_primes_in_progIoc (x := x) q a hy.le
      rw [hne, Finset.filter_empty, Finset.card_empty] at hle
      omega
    rw [hzero, Nat.cast_zero]
    positivity

/-! ### 4. Primorial Wheel Specializations (`P₀ ∈ {6, 30, 210}`) -/

private lemma pw_wheel_six_arith :
    Squarefree 6 ∧ Nat.totient 6 = 2 ∧
      (6 : ℕ).primeFactors = {2, 3} ∧ (6 : ℕ).primeFactors.card = 2 := by
  have hsq2 : Squarefree 2 := Nat.prime_two.squarefree
  have hsq3 : Squarefree 3 := Nat.prime_three.squarefree
  have hcop23 : Nat.Coprime 2 3 := by decide
  have hsq6 : Squarefree 6 := by
    change Squarefree (2 * 3)
    exact Nat.squarefree_mul hcop23 |>.mpr ⟨hsq2, hsq3⟩
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    change (2 * 3).primeFactors = {2, 3}
    rw [Nat.Coprime.primeFactors_mul hcop23, Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    decide
  refine ⟨hsq6, by decide, hpf6, ?_⟩
  rw [hpf6]
  decide

private lemma pw_wheel_thirty_arith :
    Squarefree 30 ∧ Nat.totient 30 = 8 ∧
      (30 : ℕ).primeFactors = {2, 3, 5} ∧ (30 : ℕ).primeFactors.card = 3 := by
  obtain ⟨hsq6, hphi6, hpf6, _⟩ := pw_wheel_six_arith
  have hprime5 : Nat.Prime 5 := by decide
  have hcop6_5 : Nat.Coprime 6 5 := by decide
  have hsq30 : Squarefree 30 := by
    change Squarefree (6 * 5)
    exact Nat.squarefree_mul hcop6_5 |>.mpr ⟨hsq6, hprime5.squarefree⟩
  have hphi30 : Nat.totient 30 = 8 := by
    change Nat.totient (6 * 5) = 8
    rw [Nat.totient_mul hcop6_5, hphi6, Nat.totient_prime hprime5]
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    change (6 * 5).primeFactors = {2, 3, 5}
    rw [Nat.Coprime.primeFactors_mul hcop6_5, hpf6, hprime5.primeFactors]
    decide
  refine ⟨hsq30, hphi30, hpf30, ?_⟩
  rw [hpf30]
  decide

private lemma pw_wheel_twoHundredTen_arith :
    Squarefree 210 ∧ Nat.totient 210 = 48 ∧ (210 : ℕ).primeFactors.card = 4 := by
  obtain ⟨hsq30, hphi30, hpf30, _⟩ := pw_wheel_thirty_arith
  have hprime7 : Nat.Prime 7 := by decide
  have hcop30_7 : Nat.Coprime 30 7 := by decide
  have hsq210 : Squarefree 210 := by
    change Squarefree (30 * 7)
    exact Nat.squarefree_mul hcop30_7 |>.mpr ⟨hsq30, hprime7.squarefree⟩
  have hphi210 : Nat.totient 210 = 48 := by
    change Nat.totient (30 * 7) = 48
    rw [Nat.totient_mul hcop30_7, hphi30, Nat.totient_prime hprime7]
  have hpf210 : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    change (30 * 7).primeFactors = {2, 3, 5, 7}
    rw [Nat.Coprime.primeFactors_mul hcop30_7, hpf30, hprime7.primeFactors]
    decide
  refine ⟨hsq210, hphi210, ?_⟩
  rw [hpf210]
  decide

/-- Mod-`6` primorial wheel specialization (`φ(6) / 6 = 1 / 3`, `φ(6) + ω(6) = 4`). -/
theorem wheel_six_primeCountInterval_le
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (primeCountInterval q a x y : ℝ) ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 3 : ℝ) * (y / (q : ℝ) + 1) + 4) := by
  obtain ⟨hsq6, hphi6, _, hcard6⟩ := pw_wheel_six_arith
  have hgen :=
    squarefree_wheel_primeCountInterval_le (by norm_num : 1 ≤ 6) hsq6 hq a hcop hx hy
  rw [hphi6, hcard6] at hgen
  norm_num at hgen
  linarith

/-- Mod-`30` primorial wheel specialization (`φ(30) / 30 = 4 / 15`, `φ(30) + ω(30) = 11`). -/
theorem wheel_thirty_primeCountInterval_le
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (primeCountInterval q a x y : ℝ) ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) * ((4 / 15 : ℝ) * (y / (q : ℝ) + 1) + 11) := by
  obtain ⟨hsq30, hphi30, _, hcard30⟩ := pw_wheel_thirty_arith
  have hgen :=
    squarefree_wheel_primeCountInterval_le (by norm_num : 1 ≤ 30) hsq30 hq a hcop hx hy
  rw [hphi30, hcard30] at hgen
  norm_num at hgen
  linarith

/-- Mod-`210` primorial wheel specialization (`φ(210) / 210 = 8 / 35`, `φ(210) + ω(210) = 52`). -/
theorem wheel_twoHundredTen_primeCountInterval_le
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (primeCountInterval q a x y : ℝ) ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) * ((8 / 35 : ℝ) * (y / (q : ℝ) + 1) + 52) := by
  obtain ⟨hsq210, hphi210, hcard210⟩ := pw_wheel_twoHundredTen_arith
  have hgen :=
    squarefree_wheel_primeCountInterval_le (by norm_num : 1 ≤ 210) hsq210 hq a hcop hx hy
  rw [hphi210, hcard210] at hgen
  norm_num at hgen
  linarith

/-! ### 5. Concave Dyadic Log-Tangent Certificates Closing `5 ≤ y / q ≤ 3000` -/

/-- Rational dyadic tangent majorant of `Real.log u` anchored at `2 ^ k`:
`L_k(u) = k * (69315 / 100000) + (u / 2 ^ k - 1)`. -/
private def pw_dyadicLogUpper (k : ℕ) (u : ℝ) : ℝ :=
  (k : ℝ) * (69315 / 100000 : ℝ) + (u / (2 : ℝ) ^ k - 1)

/-- Concave quadratic certificate margin `2 * u - (c * (u + 1) + B) * L_k(u)`. -/
private def pw_dyadicWheelMargin (c B : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  2 * u - (c * (u + 1) + B) * pw_dyadicLogUpper k u

private lemma pw_log_le_dyadicLogUpper (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ pw_dyadicLogUpper k u := by
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hquot_pos : 0 < u / (2 : ℝ) ^ k := div_pos hu ha_pos
  have hsplit : Real.log u = Real.log ((2 : ℝ) ^ k) + Real.log (u / (2 : ℝ) ^ k) := by
    have hmul : (2 : ℝ) ^ k * (u / (2 : ℝ) ^ k) = u := mul_div_cancel₀ u ha_pos.ne'
    conv_lhs => rw [← hmul]
    exact Real.log_mul ha_pos.ne' hquot_pos.ne'
  have hlog_pow : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) * (69315 / 100000 : ℝ) := by
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
      have hd9 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  have hlog_div : Real.log (u / (2 : ℝ) ^ k) ≤ u / (2 : ℝ) ^ k - 1 :=
    Real.log_le_sub_one_of_pos hquot_pos
  rw [pw_dyadicLogUpper, hsplit]
  linarith

/-- Universal concave-quadratic certificate on `[u_lo, u_hi]`: because `pw_dyadicWheelMargin c B k`
has leading quadratic coefficient `-(c / 2 ^ k) < 0`, strict positivity at both endpoints `u_lo` and
`u_hi` implies `c * (u + 1) + B < 2 * u / Real.log u` across the entire closed interval
`[u_lo, u_hi]`. -/
private lemma pw_dyadic_concave_wheel_lt
    {c B u_lo u_hi u : ℝ} {k : ℕ}
    (hc : 0 < c) (hB : 0 ≤ B) (hspan : u_lo < u_hi)
    (h_end_lo : 0 < pw_dyadicWheelMargin c B k u_lo)
    (h_end_hi : 0 < pw_dyadicWheelMargin c B k u_hi)
    (hu_gt_one : 1 < u) (hlo : u_lo ≤ u) (hhi : u ≤ u_hi) :
    c * (u + 1) + B < 2 * u / Real.log u := by
  have h_ident :
      (u_hi - u_lo) * pw_dyadicWheelMargin c B k u =
        (u_hi - u) * pw_dyadicWheelMargin c B k u_lo +
          (u - u_lo) * pw_dyadicWheelMargin c B k u_hi +
          (c / (2 : ℝ) ^ k) * (u_hi - u_lo) * (u - u_lo) * (u_hi - u) := by
    dsimp [pw_dyadicWheelMargin, pw_dyadicLogUpper]
    ring
  set m : ℝ := min (pw_dyadicWheelMargin c B k u_lo) (pw_dyadicWheelMargin c B k u_hi)
  have hm_pos : 0 < m := lt_min h_end_lo h_end_hi
  have hm_le_lo : m ≤ pw_dyadicWheelMargin c B k u_lo := min_le_left _ _
  have hm_le_hi : m ≤ pw_dyadicWheelMargin c B k u_hi := min_le_right _ _
  have hsecant_ge :
      (u_hi - u_lo) * m ≤
        (u_hi - u) * pw_dyadicWheelMargin c B k u_lo +
          (u - u_lo) * pw_dyadicWheelMargin c B k u_hi := by
    have h1 : (u_hi - u) * m ≤ (u_hi - u) * pw_dyadicWheelMargin c B k u_lo :=
      mul_le_mul_of_nonneg_left hm_le_lo (by linarith)
    have h2 : (u - u_lo) * m ≤ (u - u_lo) * pw_dyadicWheelMargin c B k u_hi :=
      mul_le_mul_of_nonneg_left hm_le_hi (by linarith)
    linarith
  have hquad_nonneg :
      0 ≤ (c / (2 : ℝ) ^ k) * (u_hi - u_lo) * (u - u_lo) * (u_hi - u) := by
    have ha_nonneg : 0 ≤ c / (2 : ℝ) ^ k := by positivity
    have hd_nonneg : 0 ≤ u_hi - u_lo := by linarith
    have hl_nonneg : 0 ≤ u - u_lo := by linarith
    have hr_nonneg : 0 ≤ u_hi - u := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg ha_nonneg hd_nonneg) hl_nonneg) hr_nonneg
  have hprod_pos : 0 < (u_hi - u_lo) * pw_dyadicWheelMargin c B k u := by
    have hbase_pos : 0 < (u_hi - u_lo) * m := mul_pos (by linarith) hm_pos
    linarith [h_ident]
  have hmargin_pos : 0 < pw_dyadicWheelMargin c B k u :=
    pos_of_mul_pos_right hprod_pos (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt_one
  have hlog_upper : Real.log u ≤ pw_dyadicLogUpper k u := pw_log_le_dyadicLogUpper k hu_pos
  have hw_pos : 0 < c * (u + 1) + B := by positivity
  have hmul_log :
      (c * (u + 1) + B) * Real.log u ≤ (c * (u + 1) + B) * pw_dyadicLogUpper k u :=
    mul_le_mul_of_nonneg_left hlog_upper hw_pos.le
  have hstrict_mul : (c * (u + 1) + B) * Real.log u < 2 * u := by
    dsimp [pw_dyadicWheelMargin] at hmargin_pos
    linarith
  exact (lt_div_iff₀ hlog_pos).mpr hstrict_mul

private lemma pw_pos_of_one_lt_div_nat
    {q : ℕ} (hq : 1 ≤ q) {y : ℝ} (hu : 1 < y / (q : ℝ)) :
    0 < y := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact lt_trans hq_pos ((one_lt_div hq_pos).mp hu)

private lemma pw_scale_wheel_to_brunTitchmarsh
    {q a : ℕ} (hq : 1 ≤ q) {x y W_val : ℝ}
    (hcnt : (primeCountInterval q a x y : ℝ) ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * W_val)
    (hlt : W_val < 2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ))) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hratio_pos : 0 < (q : ℝ) / (Nat.totient q : ℝ) := div_pos hq_pos hphi_pos
  have hmul_lt :
      ((q : ℝ) / (Nat.totient q : ℝ)) * W_val <
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          (2 * (y / (q : ℝ)) / Real.log (y / (q : ℝ))) :=
    mul_lt_mul_of_pos_left hlt hratio_pos
  rw [pw_q_div_totient_mul_two_div_log_eq hq y] at hmul_lt
  exact lt_of_le_of_lt hcnt hmul_lt

private lemma pw_wheel_six_lt_two_mul_div_log
    {u : ℝ} (hlo : 5 ≤ u) (hhi : u ≤ 200) :
    (1 / 3 : ℝ) * (u + 1) + 4 < 2 * u / Real.log u := by
  have hu1 : 1 < u := by linarith
  rcases le_total u 6 with hu6 | hu6
  · exact pw_dyadic_concave_wheel_lt (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hlo hu6
  · rcases le_total u 13 with hu13 | hu13
    · exact pw_dyadic_concave_wheel_lt (k := 3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu6 hu13
    · rcases le_total u 26 with hu26 | hu26
      · exact pw_dyadic_concave_wheel_lt (k := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
          (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu13 hu26
      · rcases le_total u 52 with hu52 | hu52
        · exact pw_dyadic_concave_wheel_lt (k := 5) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
            (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu26 hu52
        · rcases le_total u 104 with hu104 | hu104
          · exact pw_dyadic_concave_wheel_lt (k := 6) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
              (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu52 hu104
          · exact pw_dyadic_concave_wheel_lt (k := 7) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
              (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu104 hhi

private lemma pw_wheel_thirty_lt_two_mul_div_log
    {u : ℝ} (hlo : 200 ≤ u) (hhi : u ≤ 1100) :
    (4 / 15 : ℝ) * (u + 1) + 11 < 2 * u / Real.log u := by
  have hu1 : 1 < u := by linarith
  rcases le_total u 400 with hu400 | hu400
  · exact pw_dyadic_concave_wheel_lt (k := 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hlo hu400
  · rcases le_total u 800 with hu800 | hu800
    · exact pw_dyadic_concave_wheel_lt (k := 9) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu400 hu800
    · exact pw_dyadic_concave_wheel_lt (k := 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu800 hhi

private lemma pw_wheel_twoHundredTen_lt_two_mul_div_log
    {u : ℝ} (hlo : 1100 ≤ u) (hhi : u ≤ 3000) :
    (8 / 35 : ℝ) * (u + 1) + 52 < 2 * u / Real.log u := by
  have hu1 : 1 < u := by linarith
  rcases le_total u 1600 with hu1600 | hu1600
  · exact pw_dyadic_concave_wheel_lt (k := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
      (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hlo hu1600
  · rcases le_total u 2600 with hu2600 | hu2600
    · exact pw_dyadic_concave_wheel_lt (k := 11) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu1600 hu2600
    · exact pw_dyadic_concave_wheel_lt (k := 12) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper])
        (by norm_num [pw_dyadicWheelMargin, pw_dyadicLogUpper]) hu1 hu2600 hhi

/-- Mod-`6` primorial wheel Brun–Titchmarsh bound across `5 ≤ y / q ≤ 200`. -/
theorem primeCountInterval_lt_brunTitchmarsh_five_to_twoHundred
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hlo : 5 ≤ y / (q : ℝ)) (hhi : y / (q : ℝ) ≤ 200) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hy_pos : 0 < y := pw_pos_of_one_lt_div_nat hq (by linarith)
  exact pw_scale_wheel_to_brunTitchmarsh hq
    (wheel_six_primeCountInterval_le hq a hcop hx hy_pos)
    (pw_wheel_six_lt_two_mul_div_log hlo hhi)

/-- Mod-`30` primorial wheel Brun–Titchmarsh bound across `200 ≤ y / q ≤ 1100`. -/
theorem primeCountInterval_lt_brunTitchmarsh_twoHundred_to_elevenHundred
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hlo : 200 ≤ y / (q : ℝ)) (hhi : y / (q : ℝ) ≤ 1100) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hy_pos : 0 < y := pw_pos_of_one_lt_div_nat hq (by linarith)
  exact pw_scale_wheel_to_brunTitchmarsh hq
    (wheel_thirty_primeCountInterval_le hq a hcop hx hy_pos)
    (pw_wheel_thirty_lt_two_mul_div_log hlo hhi)

/-- Mod-`210` primorial wheel Brun–Titchmarsh bound across `1100 ≤ y / q ≤ 3000`. -/
theorem primeCountInterval_lt_brunTitchmarsh_elevenHundred_to_3000
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (hcop : Nat.Coprime a q)
    {x y : ℝ} (hx : 0 ≤ x) (hlo : 1100 ≤ y / (q : ℝ)) (hhi : y / (q : ℝ) ≤ 3000) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  have hy_pos : 0 < y := pw_pos_of_one_lt_div_nat hq (by linarith)
  exact pw_scale_wheel_to_brunTitchmarsh hq
    (wheel_twoHundredTen_primeCountInterval_le hq a hcop hx hy_pos)
    (pw_wheel_twoHundredTen_lt_two_mul_div_log hlo hhi)

/-- Unconditional finite-range Brun–Titchmarsh inequality across the entire regime
`1 < y / q ≤ 3000` (for all `1 ≤ q`, all `a : ℕ` whether coprime or not, and all `x ≥ 0`),
combining the non-coprime bound, the trivial bound on `(1, 5)`, and the primorial wheel
certificates `P₀ ∈ {6, 30, 210}` on `[5, 3000]` (Montgomery & Vaughan 1973, Theorem 2 & §4). -/
theorem primeCountInterval_lt_brunTitchmarsh_le_3000
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : (q : ℝ) < y) (hu : y / (q : ℝ) ≤ 3000) :
    (primeCountInterval q a x y : ℝ) <
      2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))) := by
  by_cases hcop : Nat.Coprime a q
  · rcases lt_or_ge (y / (q : ℝ)) 5 with hu5 | hu5
    · exact primeCountInterval_lt_of_u_lt_five hq a hx hy hu5
    · rcases le_total (y / (q : ℝ)) 200 with hu200 | hu200
      · exact primeCountInterval_lt_brunTitchmarsh_five_to_twoHundred hq a hcop hx hu5 hu200
      · rcases le_total (y / (q : ℝ)) 1100 with hu1100 | hu1100
        · exact primeCountInterval_lt_brunTitchmarsh_twoHundred_to_elevenHundred
            hq a hcop hx hu200 hu1100
        · exact primeCountInterval_lt_brunTitchmarsh_elevenHundred_to_3000
            hq a hcop hx hu1100 hu
  · exact primeCountInterval_lt_of_not_coprime hq hcop x hy

/-! ### 6. Sharpness of the Regime Threshold `y > q` (`y < q` Reversal and `y = q` Singularity) -/

private lemma pw_primeCountInterval_two_two_eq (q a : ℕ) :
    primeCountInterval q a 2 2 =
      ((Finset.Icc 1 4).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card -
        ((Finset.Icc 1 2).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ a [MOD q])).card := by
  rw [pw_primeCountInterval_eq, pw_primeCountProg_eq, pw_primeCountProg_eq]
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by
    exact_mod_cast Nat.floor_natCast 2
  have hfl4 : ⌊(2 : ℝ) + (2 : ℝ)⌋₊ = 4 := by
    have h22 : (2 : ℝ) + (2 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h22]
    exact Nat.floor_natCast 4
  rw [hfl2, hfl4]

/-- Explicit coprime counterexample for `0 < y < q` (`q = 4`, `a = 3`, `x = 2`, `y = 2`):
the interval `(2, 4]` contains the prime `3 ≡ 3 [MOD 4]`, so `primeCountInterval 4 3 2 2 = 1`,
whereas `log(2 / 4) < 0` makes `2 * y / (φ(q) * log(y / q)) < 0 < 1`, strictly reversing the
Brun–Titchmarsh inequality. -/
theorem brunTitchmarsh_fails_at_y_lt_q :
    primeCountInterval 4 3 2 2 = 1 ∧
      2 * (2 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ))) < 0 ∧
      2 * (2 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ))) <
        (primeCountInterval 4 3 2 2 : ℝ) := by
  have hcnt : primeCountInterval 4 3 2 2 = 1 := by
    rw [pw_primeCountInterval_two_two_eq]
    decide
  have hrhs_neg :
      2 * (2 : ℝ) / ((Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ))) < 0 := by
    have hphi4 : (Nat.totient 4 : ℝ) = 2 := by
      exact_mod_cast (by decide : Nat.totient 4 = 2)
    have hlog_neg : Real.log ((2 : ℝ) / (4 : ℝ)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hdenom_neg : (Nat.totient 4 : ℝ) * Real.log ((2 : ℝ) / (4 : ℝ)) < 0 := by
      rw [hphi4]
      exact mul_neg_of_pos_of_neg (by norm_num) hlog_neg
    exact div_neg_of_pos_of_neg (by norm_num) hdenom_neg
  refine ⟨hcnt, hrhs_neg, ?_⟩
  rw [hcnt, Nat.cast_one]
  linarith

/-- Explicit coprime counterexample at the singularity `y = q` (`q = 2`, `a = 1`, `x = 2`,
`y = 2`): the interval `(2, 4]` contains the prime `3 ≡ 1 [MOD 2]`, so
`primeCountInterval 2 1 2 2 = 1`, while `Real.log (2 / 2) = 0` causes the formal right-hand side
`2 * y / (φ(q) * log(y / q))` to vanish (`0 < 1`). -/
theorem brunTitchmarsh_singular_at_y_eq_q :
    primeCountInterval 2 1 2 2 = 1 ∧
      Real.log ((2 : ℝ) / (2 : ℝ)) = 0 ∧
      2 * (2 : ℝ) / ((Nat.totient 2 : ℝ) * Real.log ((2 : ℝ) / (2 : ℝ))) = 0 ∧
      2 * (2 : ℝ) / ((Nat.totient 2 : ℝ) * Real.log ((2 : ℝ) / (2 : ℝ))) <
        (primeCountInterval 2 1 2 2 : ℝ) := by
  have hcnt : primeCountInterval 2 1 2 2 = 1 := by
    rw [pw_primeCountInterval_two_two_eq]
    decide
  have hlog0 : Real.log ((2 : ℝ) / (2 : ℝ)) = 0 := by norm_num
  have hrhs0 :
      2 * (2 : ℝ) / ((Nat.totient 2 : ℝ) * Real.log ((2 : ℝ) / (2 : ℝ))) = 0 := by
    rw [hlog0, mul_zero, div_zero]
  refine ⟨hcnt, hlog0, hrhs0, ?_⟩
  rw [hrhs0, hcnt, Nat.cast_one]
  norm_num

/-- Sharpness summary for the threshold `y > q`: in both boundary regimes `0 < y < q` and `y = q`,
there exist coprime progressions `1 ≤ q`, `Nat.Coprime a q`, `0 ≤ x` for which the strict
Brun–Titchmarsh inequality fails. -/
theorem brunTitchmarsh_fails_at_y_le_q :
    (∃ (q a : ℕ) (x y : ℝ),
      1 ≤ q ∧ Nat.Coprime a q ∧ 0 ≤ x ∧ 0 < y ∧ y < (q : ℝ) ∧
        ¬ ((primeCountInterval q a x y : ℝ) <
          2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))) ∧
    (∃ (q a : ℕ) (x y : ℝ),
      1 ≤ q ∧ Nat.Coprime a q ∧ 0 ≤ x ∧ y = (q : ℝ) ∧
        ¬ ((primeCountInterval q a x y : ℝ) <
          2 * y / ((Nat.totient q : ℝ) * Real.log (y / (q : ℝ))))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨4, 3, 2, 2, by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_⟩
    have hlt := brunTitchmarsh_fails_at_y_lt_q.2.2
    linarith
  · refine ⟨2, 1, 2, 2, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
    have heq := brunTitchmarsh_singular_at_y_eq_q.2.2.2
    linarith

end PaperLib.NumberTheory.Sieve.ProgressionSieve
