module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
public import PaperLib.NumberTheory.Sieve.SharpBrunTitchmarsh

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Motohashi's Theorem on Small Primes in Arithmetic Progressions with Prime Moduli

This module proves Motohashi's theorem (Y. Motohashi, "A note on the least prime in an arithmetic
progression with a prime difference", *Acta Arith.* 17 (1970), 283–285): there exists an absolute
constant $\theta < 1.64$ (specifically $\theta = 1639 / 1000$) such that for infinitely many
primes $p$, there exists a prime $q \equiv 1 \pmod p$ satisfying $q < p^\theta$.

The proof decomposes $\sum_{q \le x} \log(q - 1) = (1 + o(1)) x$ (from the classical Prime Number
Theorem) by prime powers $p^a \parallel q - 1$:
- higher prime powers $a \ge 2$ contribute $o(x)$;
- small prime moduli $p \le \sqrt{x} / (\log x)^B$ contribute at most $(1/2 + o(1)) x$ via the
  unconditional prime-modulus Bombieri–Vinogradov theorem;
- middle prime moduli $\sqrt{x} / (\log x)^B < p \le x^{1/\theta}$ contribute at most
  $\bigl(2 \log\bigl(\frac{\theta}{2(\theta - 1)}\bigr) + o(1)\bigr) x < 0.498 x$ via the
  asymptotically sharp $(2 + \varepsilon)$ Brun–Titchmarsh inequality and discrete Abel summation.

## Main declarations

- `Nat.sum_primesLE_log_sub_one_eq_sum_primeCountingMod`: exact prime-power progression
  decomposition of $\sum_{q \le x} \log(q - 1)$.
- `Nat.exists_sum_primesLE_log_sub_one_ge`: Prime Number Theorem lower bound
  $(1 - \varepsilon) x \le \sum_{q \le x} \log(q - 1)$.
- `Nat.exists_sum_primesLE_higher_pow_primeCountingMod_mul_log_le`: $o(x)$ bound for higher prime
  powers $p^a \mid q - 1$ ($a \ge 2$).
- `Nat.exists_primeCounting_floor_le_one_add_mul_div_log`: Prime Number Theorem upper bound
  $\pi(\lfloor x \rfloor_+) \le (1 + \varepsilon) x / \log x$.
- `Nat.exists_sum_primesLE_primeCountingMod_mul_log_le`: Bombieri–Vinogradov $(1/2 + \varepsilon) x$
  upper bound over small prime moduli $p \le \sqrt{x} / (\log x)^B$.
- `Nat.exists_sum_primesLE_Ioc_primeCountingMod_mul_log_le`: $(2 + \varepsilon)$ Brun–Titchmarsh
  upper bound over middle prime moduli $\sqrt{x} / (\log x)^B < p \le x^\beta$.
- `Nat.frequently_prime_exists_prime_modEq_one_lt_rpow`: Motohashi's theorem for every exponent
  $\theta \ge 1639 / 1000$.
- `Nat.exists_rpow_lt_one_point_six_four_frequently_prime_modEq_one`: existence of $\theta < 1.64$
  with infinitely many primes $p$ admitting a prime $q \equiv 1 \pmod p$ below $p^\theta$.
- `Nat.exists_prime_modEq_one_lt_rpow_witness`: concrete witness at $p = 3$, $q = 7$, $\theta = 2$.
-/

@[expose] public section

open Filter Finset

namespace Nat

/-! ### Elementary Growth, Brun–Titchmarsh, and Telescoping Helpers -/

private lemma two_le_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h2 : (4 : ℝ) * Real.log 2 ≤ Real.log x := by
    have hl := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 4 ≤ x by norm_num at *; linarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  linarith [Real.log_two_gt_d9]

private lemma exists_inv_log_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → 1 / Real.log x ≤ δ := by
  let U : ℝ := max 2 (1 / δ)
  refine ⟨Real.exp U,
    by linarith [Real.add_one_le_exp U, le_max_left (2 : ℝ) (1 / δ)], fun x hx ↦ ?_⟩
  have hlog : U ≤ Real.log x := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U) hx
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hlog)
  rw [div_le_iff₀ hlog_pos, mul_comm, ← div_le_iff₀ hδ]
  exact (le_max_right _ _).trans hlog

private lemma exists_log_pow_div_rpow_le {k : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log x) ^ k / x ^ α ≤ ε := by
  let m : ℕ := ⌈(k : ℝ) + α⌉₊ + 1
  have hmα : (k : ℝ) + α ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil ((k : ℝ) + α)]
  let C : ℝ := (m.factorial : ℝ) / α ^ m
  have hC_pos : 0 < C := _root_.div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hα m)
  let U₀ : ℝ := max 2 ((C / ε) ^ (1 / α) + 1)
  refine ⟨Real.exp U₀,
    by linarith [Real.add_one_le_exp U₀, le_max_left (2 : ℝ) ((C / ε) ^ (1 / α) + 1)],
    fun x hx ↦ ?_⟩
  let u : ℝ := Real.log x
  have hu_ge : U₀ ≤ u := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) hx
  have hu_ge1 : 1 ≤ u := by linarith [le_max_left (2 : ℝ) ((C / ε) ^ (1 / α) + 1)]
  have hu_pos : 0 < u := by linarith
  have hx_pos : 0 < x := by linarith [Real.exp_pos U₀]
  have hpow_le : x ^ (-α) ≤ C * u ^ (-(m : ℝ)) := by
    have hinv := inv_anti₀ (by positivity : 0 < (α * u) ^ m / (m.factorial : ℝ))
      (Real.pow_div_factorial_le_exp (α * u) (by positivity) m)
    have hx_eq : x ^ (-α) = (Real.exp (α * u))⁻¹ := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (-α), neg_mul, Real.exp_neg]
    have hC_eq : C * u ^ (-(m : ℝ)) = ((α * u) ^ m / (m.factorial : ℝ))⁻¹ := by
      rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, mul_pow, inv_div]; dsimp [C]; ring
    rwa [← hx_eq, ← hC_eq] at hinv
  have hu_comb : (Real.log x) ^ k * u ^ (-(m : ℝ)) ≤ u ^ (-α) := by
    rw [show (Real.log x) ^ k = u ^ (k : ℝ) from (Real.rpow_natCast u k).symm,
      ← Real.rpow_add hu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
  have hC_uα : C * u ^ (-α) ≤ ε := by
    have h1 : (C / ε) ^ (1 / α) ≤ u := by linarith [le_max_right (2 : ℝ) ((C / ε) ^ (1 / α) + 1)]
    have h2 : C / ε ≤ u ^ α := (by rw [← Real.rpow_mul (by positivity),
      one_div_mul_cancel hα.ne', Real.rpow_one] : C / ε = ((C / ε) ^ (1 / α)) ^ α).trans_le
      (Real.rpow_le_rpow (by positivity) h1 hα.le)
    rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hε).mp h2]
  rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
  calc (Real.log x) ^ k * x ^ (-α)
      ≤ C * ((Real.log x) ^ k * u ^ (-(m : ℝ))) :=
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring)
    _ ≤ C * u ^ (-α) := mul_le_mul_of_nonneg_left hu_comb hC_pos.le
    _ ≤ ε := hC_uα

private lemma exists_log_log_pow_div_log_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log (Real.log x)) ^ k / Real.log x ≤ ε := by
  obtain ⟨Y₀, _, hbd⟩ := exists_log_pow_div_rpow_le (k := k) (α := 1) zero_lt_one hε
  refine ⟨Real.exp Y₀, by linarith [Real.add_one_le_exp Y₀], fun x hx ↦ ?_⟩
  simpa [Real.rpow_one] using
    hbd (Real.log x) (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos Y₀) hx)

private lemma exists_rpow_div_log_rpow_ge {B α M : ℝ} (_hB : 0 < B) (hα : 0 < α) (hM : 0 < M) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → M ≤ x ^ α / (Real.log x) ^ B := by
  let k : ℕ := ⌈B⌉₊ + 1
  obtain ⟨X₀, _, hdec⟩ := exists_log_pow_div_rpow_le (k := k) (α := α) hα (inv_pos.mpr hM)
  refine ⟨max 16 X₀, le_trans (by norm_num) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hlog2 := two_le_log_of_sixteen_le ((le_max_left _ _).trans hx)
  have hlogB : (Real.log x) ^ B ≤ (Real.log x) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by dsimp [k]; push_cast; linarith [Nat.le_ceil B])).trans_eq (Real.rpow_natCast _ _)
  have hx_pos : 0 < x := by linarith [(le_max_left (16 : ℝ) X₀).trans hx]
  have h2 := (div_le_iff₀ (by positivity)).mp
    ((div_le_div_of_nonneg_right hlogB (by positivity)).trans
      (hdec x ((le_max_right _ _).trans hx)))
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left h2 hM.le).trans_eq (by field_simp [hM.ne']))

private lemma exists_theta_sub_self_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → |Chebyshev.theta x - x| ≤ δ * x := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  let ε : ℝ := δ / C
  have hε : 0 < ε := _root_.div_pos hδ hC
  let M : ℝ := max 0 (Real.log (1 / ε)) / c
  have hM_nn : 0 ≤ M := div_nonneg (le_max_left _ _) hc.le
  refine ⟨max 3 (Real.exp (M ^ 2)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  have hM_le_sqrt : M ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq hM_nn]; exact Real.sqrt_le_sqrt hlog_ge
  have hcM : Real.log (1 / ε) ≤ c * Real.sqrt (Real.log x) := by
    calc Real.log (1 / ε) ≤ max 0 (Real.log (1 / ε)) := le_max_right _ _
      _ = c * M := by dsimp [M]; field_simp [hc.ne']
      _ ≤ c * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hM_le_sqrt hc.le
  have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε := by
    have h1 := Real.exp_le_exp.mpr (by linarith : -c * Real.sqrt (Real.log x) ≤ -Real.log (1 / ε))
    rwa [Real.exp_neg, Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub, Real.exp_neg,
      Real.exp_log hε, inv_inv] at h1
  have h0 := hpnt x (by linarith [(le_max_left (3 : ℝ) _).trans hx])
  have hx_nn : 0 ≤ x := by linarith [(le_max_left (3 : ℝ) _).trans hx]
  calc |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := h0
    _ ≤ C * x * ε := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = δ * x := by dsimp [ε]; field_simp [hC.ne']

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 ≤ t) : Real.log t ≤ 2 * Real.sqrt t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)]
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    calc Real.log t = Real.log ((Real.sqrt t) ^ 2) := by rw [Real.sq_sqrt ht]
      _ = 2 * Real.log (Real.sqrt t) := by simp [Real.log_pow]
  linarith

private lemma sum_Ioc_sub_tele (g : ℕ → ℝ) {M K : ℕ} (hM : M ≤ K) :
    (∑ k ∈ Finset.Ioc M K, (g (k - 1) - g k)) = g M - g K := by
  induction K, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]; ring

private lemma pow_dvd_sub_one_iff_modEq {m q : ℕ} (hq : 1 ≤ q) :
    m ∣ q - 1 ↔ (q : ℤ) ≡ (1 : ℤ) [ZMOD (m : ℤ)] := by
  have h1 : ((q : ℤ) ≡ (1 : ℤ) [ZMOD (m : ℤ)]) ↔ q ≡ 1 [MOD m] := by
    simpa using (Int.natCast_modEq_iff (a := q) (b := 1) (n := m))
  rw [h1]
  exact ⟨fun h ↦ ((Nat.modEq_iff_dvd' hq).mpr h).symm,
    fun h ↦ (Nat.modEq_iff_dvd' hq).mp h.symm⟩

private lemma sum_Ioc_inv_mul_sqrt_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Ioc M N, 1 / ((n : ℝ) * Real.sqrt n)) ≤ 2 / Real.sqrt M := by
  by_cases hMN : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hMN
  have hstep : ∀ n : ℕ, 2 ≤ n →
      1 / ((n : ℝ) * Real.sqrt n) ≤ 2 * (1 / Real.sqrt (n - 1 : ℕ) - 1 / Real.sqrt n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hs_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hs_n1 : 0 < Real.sqrt (n - 1 : ℕ) := Real.sqrt_pos.mpr hn1_pos
    have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsq_n1 : Real.sqrt (n - 1 : ℕ) * Real.sqrt (n - 1 : ℕ) = ((n - 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt hn1_pos.le
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
    have hdiff_sq : (Real.sqrt n - Real.sqrt (n - 1 : ℕ)) *
        (Real.sqrt n + Real.sqrt (n - 1 : ℕ)) = 1 := by nlinarith
    have hs_le : Real.sqrt (n - 1 : ℕ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
    have hrew : 1 / Real.sqrt (n - 1 : ℕ) - 1 / Real.sqrt n =
        (Real.sqrt n - Real.sqrt (n - 1 : ℕ)) / (Real.sqrt (n - 1 : ℕ) * Real.sqrt n) := by
      field_simp [hs_n1.ne', hs_n.ne']
    have hlin : (Real.sqrt n + Real.sqrt (n - 1 : ℕ)) * Real.sqrt (n - 1 : ℕ) ≤ 2 * (n : ℝ) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hlin (mul_nonneg (sub_nonneg.mpr hs_le) hs_n.le)
    rw [hrew, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (∑ n ∈ Finset.Ioc M N, 1 / ((n : ℝ) * Real.sqrt n))
      ≤ ∑ n ∈ Finset.Ioc M N, 2 * (1 / Real.sqrt (n - 1 : ℕ) - 1 / Real.sqrt n) :=
        Finset.sum_le_sum fun n hn ↦ hstep n (by have := (Finset.mem_Ioc.mp hn).1; omega)
    _ = 2 * (1 / Real.sqrt M - 1 / Real.sqrt N) := by
        rw [← Finset.mul_sum, sum_Ioc_sub_tele (fun n ↦ 1 / Real.sqrt n) hMN.le]
    _ ≤ 2 / Real.sqrt M := by
        have : 0 ≤ 1 / Real.sqrt N := by positivity
        linarith [show 2 * (1 / Real.sqrt M) = 2 / Real.sqrt M by ring]

private lemma sum_Icc_two_inv_pow_le {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (∑ a ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ a) ≤ 2 / (p : ℝ) ^ 2 := by
  by_cases hN : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hN
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hstrong : ∀ K : ℕ, 2 ≤ K →
      (∑ a ∈ Finset.Icc 2 K, 1 / (p : ℝ) ^ a) ≤ 2 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ K := by
    refine Nat.le_induction ?_ fun k hk ih ↦ ?_
    · simp only [Finset.Icc_self, Finset.sum_singleton]
      linarith [show 2 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 by ring]
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 1 / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ k - 1 / (p : ℝ) ^ (k + 1) := by
      rw [pow_succ]; have hpk : 0 < (p : ℝ) ^ k := pow_pos hp_pos k
      rw [show 1 / (p : ℝ) ^ k - 1 / ((p : ℝ) ^ k * (p : ℝ)) =
        ((p : ℝ) - 1) / ((p : ℝ) ^ k * (p : ℝ)) by field_simp [hpk.ne', hp_pos.ne'],
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact (hstrong N hN).trans (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ N by positivity])

private lemma half_prime_pow_le_totient {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ((p ^ a : ℕ) : ℝ) / 2 ≤ ((p ^ a).totient : ℝ) := by
  have htot : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp ha
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : p ^ a ≤ 2 * (p ^ (a - 1) * (p - 1)) := by
    calc p ^ a = p ^ (a - 1) * p := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      _ ≤ p ^ (a - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (p ^ (a - 1) * (p - 1)) := by ring
  rw [htot]
  have hcast : ((p ^ a : ℕ) : ℝ) ≤ 2 * (((p ^ (a - 1) * (p - 1) : ℕ) : ℝ)) := by exact_mod_cast hmul
  linarith

private lemma primeCountingMod_le_thirty_six_div_of_le_sqrt {x : ℝ} (hx : 16 ≤ x) {q : ℕ}
    (hq : 1 ≤ q) (hq_sqrt : (q : ℝ) ≤ Real.sqrt x) (hqt : (q : ℝ) / 2 ≤ q.totient) (a : ℤ) :
    (Nat.primeCountingMod x q a : ℝ) ≤ 36 * (x / Real.log x) * (1 / (q : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_lt_x : (q : ℝ) < x := by nlinarith [Real.mul_self_sqrt hx_pos.le]
  have hdiv_ge : Real.sqrt x ≤ x / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    exact (mul_le_mul_of_nonneg_left hq_sqrt (Real.sqrt_nonneg x)).trans_eq
      (Real.mul_self_sqrt hx_pos.le)
  have hlog_div : Real.log x / 2 ≤ Real.log (x / (q : ℝ)) := by
    rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by positivity) hdiv_ge
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx)
  calc (Nat.primeCountingMod x q a : ℝ)
      ≤ 9 * (x / ((q.totient : ℝ) * Real.log (x / (q : ℝ)))) :=
        Nat.primeCountingMod_le_nine_mul_div hq a hq_lt_x
    _ ≤ 9 * (x / (((q : ℝ) / 2) * (Real.log x / 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le (by positivity)
          (mul_le_mul hqt hlog_div (by positivity) (Nat.cast_nonneg _))) (by norm_num)
    _ = 36 * (x / Real.log x) * (1 / (q : ℝ)) := by ring

private lemma abel_sum_Ioc (a f : ℕ → ℝ) {M₁ M₂ : ℕ} (hM : M₁ < M₂) :
    (∑ k ∈ Finset.Ioc M₁ M₂, (a k - a (k - 1)) * f k) =
      a M₂ * f M₂ - a M₁ * f (M₁ + 1) +
        ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), a k * (f k - f (k + 1)) := by
  induction M₂, hM using Nat.le_induction with
  | base => simp; ring
  | succ k hk ih =>
    have hsum_k : (∑ i ∈ Finset.Ioc M₁ k, a i * (f i - f (i + 1))) =
        (∑ i ∈ Finset.Ioc M₁ (k - 1), a i * (f i - f (i + 1))) + a k * (f k - f (k + 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_Ioc_succ_top (by omega),
        show (k - 1) + 1 = k by omega]
    rw [Finset.sum_Ioc_succ_top (by omega : M₁ ≤ k), ih, Nat.add_sub_cancel, hsum_k]; ring

/-! ### Shifted Prime-Logarithm Decomposition and PNT Bounds -/

/-- Exact prime-power progression decomposition of $\sum_{q \le x} \log(q - 1)$ for $x \ge 2$:
splitting $p^a \parallel q - 1$ separates first powers $a = 1$ from $a \ge 2$. -/
theorem sum_primesLE_log_sub_one_eq_sum_primeCountingMod {x : ℝ} (hx : 2 ≤ x) :
    (∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log ((q - 1 : ℕ) : ℝ)) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ a ∈ Finset.Icc 2 ⌊x⌋₊,
          (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p := by
  let N : ℕ := ⌊x⌋₊
  have hlog_q : ∀ q ∈ Nat.primesLE N, Real.log ((q - 1 : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N,
        if p ^ a ∣ q - 1 then Real.log p else 0 := fun q hq ↦ by
    have hq_pr : q.Prime := (Nat.mem_primesLE.mp hq).2
    have hq_le : q ≤ N := (Nat.mem_primesLE.mp hq).1
    have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_pr.one_lt
    have hq1_ne : q - 1 ≠ 0 := hq1_pos.ne'
    have hfac : ∏ p ∈ (q - 1).primeFactors, p ^ (q - 1).factorization p = q - 1 :=
      Nat.prod_factorization_pow_eq_self hq1_ne
    have hlog_prod : Real.log ((q - 1 : ℕ) : ℝ) =
        ∑ p ∈ (q - 1).primeFactors, ((q - 1).factorization p : ℝ) * Real.log p := by
      conv_lhs => rw [← hfac]
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
        exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    rw [hlog_prod]
    have hpf_sub : (q - 1).primeFactors ⊆ Nat.primesLE N := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq1_pos (Nat.dvd_of_mem_primeFactors hp)).trans
        (by omega), Nat.prime_of_mem_primeFactors hp⟩
    rw [Finset.sum_subset hpf_sub fun p _ hnot ↦ by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
      rw [hnot, Nat.cast_zero, zero_mul]]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    let e : ℕ := (q - 1).factorization p
    have he_le_N : e ≤ N := by
      have he_lt : e < p ^ e := Nat.lt_pow_self hp_pr.one_lt
      have hpe_le : p ^ e ≤ q - 1 := Nat.ordProj_le p hq1_ne
      omega
    have hfilter : (Finset.Icc 1 N).filter (fun a ↦ p ^ a ∣ q - 1) = Finset.Icc 1 e := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [hp_pr.pow_dvd_iff_le_factorization hq1_ne]
      exact ⟨fun ⟨⟨ha1, _⟩, hae⟩ ↦ ⟨ha1, hae⟩, fun ⟨ha1, hae⟩ ↦ ⟨⟨ha1, hae.trans he_le_N⟩, hae⟩⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  have hswap : (∑ q ∈ Nat.primesLE N, Real.log ((q - 1 : ℕ) : ℝ)) =
      ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N,
        (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p := by
    calc (∑ q ∈ Nat.primesLE N, Real.log ((q - 1 : ℕ) : ℝ))
        = ∑ q ∈ Nat.primesLE N, ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N,
            if p ^ a ∣ q - 1 then Real.log p else 0 := Finset.sum_congr rfl hlog_q
      _ = ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N,
            ∑ q ∈ Nat.primesLE N, if p ^ a ∣ q - 1 then Real.log p else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N,
            (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.primeCountingMod_def]
          congr 2; apply congrArg Finset.card; ext q
          simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
          refine ⟨fun ⟨⟨hqN, hq_pr⟩, hdvd⟩ ↦ ⟨⟨hq_pr.one_le, hqN⟩, hq_pr,
            (pow_dvd_sub_one_iff_modEq hq_pr.one_le).mp hdvd⟩,
            fun ⟨⟨_, hqN⟩, hq_pr, hmod⟩ ↦ ⟨⟨hqN, hq_pr⟩,
              (pow_dvd_sub_one_iff_modEq hq_pr.one_le).mpr hmod⟩⟩
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), pow_one]

/-- Prime Number Theorem lower bound $(1 - \varepsilon) x \le \sum_{q \le x} \log(q - 1)$
for all sufficiently large $x$. -/
theorem exists_sum_primesLE_log_sub_one_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (1 - ε) * x ≤ ∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log ((q - 1 : ℕ) : ℝ) := by
  obtain ⟨X₁, _, hpnt⟩ := exists_theta_sub_self_le (half_pos hε)
  obtain ⟨X₂, _, hinv⟩ :=
    exists_inv_log_le (_root_.div_pos (half_pos hε) (by norm_num : (0 : ℝ) < 8))
  refine ⟨max 4 (max X₁ X₂), by linarith [le_max_left (4 : ℝ) (max X₁ X₂)], fun x hx ↦ ?_⟩
  have hx' := hx; simp only [max_le_iff] at hx'; obtain ⟨hx4, hx1, hx2⟩ := hx'
  have hpt_log : ∀ q ∈ Nat.primesLE ⌊x⌋₊,
      Real.log q - 1 ≤ Real.log ((q - 1 : ℕ) : ℝ) := fun q hq ↦ by
    have hq2 : 2 ≤ q := (Nat.mem_primesLE.mp hq).2.two_le
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hqm1_pos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hqm1_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ q) : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - (1 : ℕ))
    have hlog_div : Real.log ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (_root_.div_pos hq_pos hqm1_pos)).trans
        ((by rw [hqm1_eq]; field_simp [show (q : ℝ) - 1 ≠ 0 by linarith]; ring :
          (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 = 1 / ((q - 1 : ℕ) : ℝ)).trans_le
          (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q - 1)) hqm1_pos.le))
    rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at hlog_div; linarith
  have hsum_ge : Chebyshev.theta x - (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      ∑ q ∈ Nat.primesLE ⌊x⌋₊, Real.log ((q - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, ← Nat.primesLE_eq_filter_Icc_zero,
      ← Nat.primesLE_card_eq_primeCounting]
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum hpt_log
  have htheta_ge : (1 - ε / 2) * x ≤ Chebyshev.theta x := by linarith [(abs_le.mp (hpnt x hx1)).1]
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (ε / 2) * x :=
    (Nat.primeCounting_floor_le_mul_div_log hx4).trans
      ((by ring : 8 * x / Real.log x = (8 * x) * (1 / Real.log x)).trans_le
        ((mul_le_mul_of_nonneg_left (hinv x hx2) (by positivity)).trans_eq (by ring)))
  linarith

/-- Higher-prime-power negligible contribution bound
$\sum_{p \le x} \sum_{a \ge 2} \pi(x; p^a, 1) \log p \le \varepsilon x$ for all sufficiently large
$x$. -/
theorem exists_sum_primesLE_higher_pow_primeCountingMod_mul_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ a ∈ Finset.Icc 2 ⌊x⌋₊,
        (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤ ε * x := by
  let ε₃ : ℝ := ε / 3
  have hε₃ : 0 < ε₃ := _root_.div_pos hε (by norm_num)
  obtain ⟨X₁, _, hdec1⟩ :=
    exists_inv_log_le (_root_.div_pos (sq_pos_of_pos hε₃) (by norm_num : (0 : ℝ) < 128))
  obtain ⟨X₂, _, hdec2⟩ := exists_inv_log_le (_root_.div_pos hε₃ (by norm_num : (0 : ℝ) < 288))
  obtain ⟨X₃, _, hdec3⟩ := exists_log_pow_div_rpow_le (k := 3) (α := 1 / 2)
    (by norm_num) (_root_.div_pos hε₃ (by norm_num : (0 : ℝ) < 2))
  refine ⟨max 16 (max X₁ (max X₂ X₃)),
    by linarith [le_max_left (16 : ℝ) (max X₁ (max X₂ X₃))], fun x hx ↦ ?_⟩
  have hx' := hx; simp only [max_le_iff] at hx'; obtain ⟨hx16, hx1, hx2, hx3⟩ := hx'
  have hx_pos : 0 < x := by linarith
  have hlog_ge2 := two_le_log_of_sixteen_le hx16
  have hlog_pos : 0 < Real.log x := by linarith
  let N : ℕ := ⌊x⌋₊
  let Y₀ : ℕ := ⌊Real.log x⌋₊
  have hY₀_ge2 : 2 ≤ Y₀ := Nat.le_floor hlog_ge2
  have htriv_pi : ∀ {p a : ℕ}, 2 ≤ p → 1 ≤ a →
      (Nat.primeCountingMod x (p ^ a) 1 : ℝ) ≤ x / (p : ℝ) ^ a := by
    intro p a hp ha
    have hsub : (Finset.Icc 1 N).filter
        (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD ((p ^ a : ℕ) : ℤ)]) ⊆
        ((Finset.Icc 1 N).filter (fun m : ℕ ↦ p ^ a ∣ m)).image (· + 1) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr, hq_mod⟩
      have hqN : q ≤ N := (Finset.mem_Icc.mp hqI).2
      have hq2 := hq_pr.two_le
      exact Finset.mem_image.mpr ⟨q - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, by omega⟩, (pow_dvd_sub_one_iff_modEq hq_pr.one_le).mpr hq_mod⟩,
        Nat.sub_add_cancel hq_pr.one_le⟩
    have hcard : Nat.primeCountingMod x (p ^ a) 1 ≤
        ((Finset.Icc 1 N).filter (fun m : ℕ ↦ p ^ a ∣ m)).card := by
      rw [Nat.primeCountingMod_def]; exact (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa [Nat.cast_pow] using (Nat.cast_le.mpr hcard).trans
      (Nat.card_filter_dvd_Icc_le (Nat.one_le_pow a p (by omega)) hx_pos.le)
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p : ℕ ↦ Y₀ < p)]
  have hpart_large : (∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ Y₀ < p),
      ∑ a ∈ Finset.Icc 2 N, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤ ε₃ * x := by
    have hper_p : ∀ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ Y₀ < p),
        (∑ a ∈ Finset.Icc 2 N, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤
          4 * x * (1 / ((p : ℝ) * Real.sqrt p)) := fun p hp ↦ by
      have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
      have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      calc (∑ a ∈ Finset.Icc 2 N, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
          ≤ (x * Real.log p) * ∑ a ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ a :=
            (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right
              (htriv_pi hp_pr.two_le (by have := (Finset.mem_Icc.mp ha).1; omega))
              (Real.log_natCast_nonneg p)).trans_eq
              (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ ≤ (x * (2 * Real.sqrt p)) * (2 / (p : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hp_pos.le) hx_pos.le)
              (sum_Icc_two_inv_pow_le hp_pr.two_le N) (by positivity) (by positivity)
        _ = 4 * x * (1 / ((p : ℝ) * Real.sqrt p)) := by
            have hsq := Real.mul_self_sqrt hp_pos.le; field_simp [hp_pos.ne', hs_pos.ne']; nlinarith
    have hsub : (Nat.primesLE N).filter (fun p : ℕ ↦ Y₀ < p) ⊆ Finset.Ioc Y₀ N := fun p hp ↦
      Finset.mem_Ioc.mpr
        ⟨(Finset.mem_filter.mp hp).2, (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1⟩
    have hY₀_half : Real.log x / 2 ≤ Y₀ := by
      have := Nat.lt_floor_add_one (Real.log x); have : (2 : ℝ) ≤ Y₀ := by exact_mod_cast hY₀_ge2
      linarith
    calc (∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ Y₀ < p),
            ∑ a ∈ Finset.Icc 2 N, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
        ≤ 4 * x * (2 / Real.sqrt Y₀) :=
          ((Finset.sum_le_sum hper_p).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)).trans
            (by rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left
                  (sum_Ioc_inv_mul_sqrt_le (by omega)) (by positivity))
      _ ≤ ε₃ * x := by
          have hs_pos : 0 < Real.sqrt (Real.log x / 2) := Real.sqrt_pos.mpr (by positivity)
          have hsq_bd : (8 / Real.sqrt Y₀) ^ 2 ≤ ε₃ ^ 2 :=
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hs_pos
              (Real.sqrt_le_sqrt hY₀_half)) 2).trans
              ((by rw [div_pow, Real.sq_sqrt (by positivity)]; ring :
                (8 / Real.sqrt (Real.log x / 2)) ^ 2 = 128 * (1 / Real.log x)).trans_le
                ((mul_le_mul_of_nonneg_left (hdec1 x hx1) (by norm_num)).trans_eq (by ring)))
          have h8_le : 8 / Real.sqrt Y₀ ≤ ε₃ := by
            nlinarith [show (0 : ℝ) ≤ 8 / Real.sqrt Y₀ by positivity]
          rw [show 4 * x * (2 / Real.sqrt Y₀) = (8 / Real.sqrt Y₀) * x by ring]
          exact mul_le_mul_of_nonneg_right h8_le hx_pos.le
  let S_sm := (Nat.primesLE N).filter (fun p : ℕ ↦ ¬ Y₀ < p)
  have hS_sub : S_sm ⊆ Finset.Ioc 1 Y₀ := fun p hp ↦ Finset.mem_Ioc.mpr
    ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  let M_sq : ℕ := ⌊Real.sqrt x⌋₊
  have hlow_a : (∑ p ∈ S_sm, ∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ p ^ a ≤ M_sq),
      (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤ ε₃ * x := by
    have hper_p : ∀ p ∈ S_sm,
        (∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ p ^ a ≤ M_sq),
          (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤
        (144 * x / Real.log x) * (1 / ((p : ℝ) * Real.sqrt p)) := fun p hp ↦ by
      have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
      have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      calc (∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ p ^ a ≤ M_sq),
              (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
          ≤ ∑ a ∈ Finset.Icc 2 N, (36 * x / Real.log x * Real.log p) * (1 / (p : ℝ) ^ a) :=
            (Finset.sum_le_sum fun a ha ↦ by
              have ha2 : 2 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
              have hbt := primeCountingMod_le_thirty_six_div_of_le_sqrt hx16
                (Nat.one_le_pow a p hp_pr.pos) ((Nat.cast_le.mpr (Finset.mem_filter.mp ha).2).trans
                  (Nat.floor_le (Real.sqrt_nonneg x)))
                (half_prime_pow_le_totient (a := a) hp_pr (by omega)) 1
              rw [Nat.cast_pow] at hbt
              exact (mul_le_mul_of_nonneg_right hbt (Real.log_natCast_nonneg p)).trans_eq (by ring))
              |>.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity)
        _ ≤ (36 * x / Real.log x * (2 * Real.sqrt p)) * (2 / (p : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hp_pos.le) (by positivity))
              (sum_Icc_two_inv_pow_le hp_pr.two_le N) (by positivity) (by positivity)
        _ = (144 * x / Real.log x) * (1 / ((p : ℝ) * Real.sqrt p)) := by
            have hsq := Real.mul_self_sqrt hp_pos.le; field_simp [hp_pos.ne', hs_pos.ne']; nlinarith
    have hsum_ioc : (∑ p ∈ Finset.Ioc 1 Y₀, 1 / ((p : ℝ) * Real.sqrt p)) ≤ 2 := by
      simpa using sum_Ioc_inv_mul_sqrt_le (M := 1) (N := Y₀) le_rfl
    calc (∑ p ∈ S_sm, ∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ p ^ a ≤ M_sq),
            (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
        ≤ (144 * x / Real.log x) * 2 :=
          ((Finset.sum_le_sum hper_p).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity)).trans
            (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_ioc (by positivity))
      _ ≤ ε₃ * x := by
          rw [show (144 * x / Real.log x) * 2 = 288 * x * (1 / Real.log x) by ring]
          exact (mul_le_mul_of_nonneg_left (hdec2 x hx2) (by positivity)).trans_eq (by ring)
  have hhigh_a : (∑ p ∈ S_sm, ∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N),
      (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤ ε₃ * x := by
    have hS_card : (S_sm.card : ℝ) ≤ Real.log x :=
      (Nat.cast_le.mpr ((Finset.card_le_card hS_sub).trans
        (by simp only [Nat.card_Ioc]; omega))).trans (Nat.floor_le hlog_pos.le)
    have hper_p : ∀ p ∈ S_sm,
        (∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N),
          (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤
        (2 * Real.log x) * (Real.sqrt x * Real.log x) := fun p hp ↦ by
      have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_le_x : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1).trans
          (Nat.floor_le hx_pos.le)
      let F_a := (Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N)
      have hF_sub : F_a ⊆ Finset.Icc 1 ⌊2 * Real.log x⌋₊ := fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haI, _, hpaN⟩
        have h2a_le : (2 : ℝ) ^ a ≤ x := by
          simpa using (Nat.cast_le.mpr ((Nat.pow_le_pow_left hp_pr.two_le a).trans hpaN)).trans
            (Nat.floor_le hx_pos.le)
        have ha_log : (a : ℝ) * Real.log 2 ≤ Real.log x := by
          have hl := Real.log_le_log (by positivity) h2a_le; rwa [Real.log_pow] at hl
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp haI).1; omega,
          Nat.le_floor (by nlinarith [Real.half_le_log_two, show (0 : ℝ) ≤ a by positivity])⟩
      have hF_card : (F_a.card : ℝ) ≤ 2 * Real.log x :=
        (Nat.cast_le.mpr ((Finset.card_le_card hF_sub).trans (by simp [Nat.card_Icc]))).trans
          (Nat.floor_le (by positivity))
      calc (∑ a ∈ F_a, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
          ≤ ∑ _a ∈ F_a, (Real.sqrt x * Real.log x) := Finset.sum_le_sum fun a ha ↦ by
            rcases Finset.mem_filter.mp ha with ⟨haI, hgt_M, _⟩
            have hpa_gt : Real.sqrt x < (p : ℝ) ^ a := by
              have hlt := Nat.lt_floor_add_one (Real.sqrt x)
              have hcast : ((M_sq + 1 : ℕ) : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := Nat.cast_le.mpr hgt_M
              push_cast at hcast; linarith
            have hpi_le : (Nat.primeCountingMod x (p ^ a) 1 : ℝ) ≤ Real.sqrt x :=
              (htriv_pi hp_pr.two_le (by have := (Finset.mem_Icc.mp haI).1; omega)).trans
                ((div_le_iff₀ (pow_pos (by exact_mod_cast hp_pr.pos) a)).mpr
                  ((Real.mul_self_sqrt hx_pos.le).symm.trans_le
                    (mul_le_mul_of_nonneg_left hpa_gt.le (Real.sqrt_nonneg x))))
            exact mul_le_mul hpi_le (Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le_x)
              (Real.log_natCast_nonneg p) (Real.sqrt_nonneg x)
        _ ≤ (2 * Real.log x) * (Real.sqrt x * Real.log x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hF_card (by positivity)
    calc (∑ p ∈ S_sm, ∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N),
            (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p)
        ≤ Real.log x * ((2 * Real.log x) * (Real.sqrt x * Real.log x)) :=
          (Finset.sum_le_sum hper_p).trans
            (by rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hS_card (by positivity))
      _ = 2 * x * ((Real.log x) ^ 3 / x ^ (1 / 2 : ℝ)) := by
          rw [← Real.sqrt_eq_rpow]
          have hsq := Real.mul_self_sqrt hx_pos.le
          have hs_pos := Real.sqrt_pos.mpr hx_pos
          field_simp [hs_pos.ne']; nlinarith
      _ ≤ ε₃ * x := (mul_le_mul_of_nonneg_left (hdec3 x hx3) (by positivity)).trans_eq (by ring)
  have hpart_small : (∑ p ∈ S_sm, ∑ a ∈ Finset.Icc 2 N,
      (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) ≤ 2 * ε₃ * x := by
    have hsplit_p : ∀ p ∈ S_sm,
        (∑ a ∈ Finset.Icc 2 N, (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) =
        (∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ p ^ a ≤ M_sq),
          (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p) +
        ∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N),
          (Nat.primeCountingMod x (p ^ a) 1 : ℝ) * Real.log p := fun p _ ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun a ↦ p ^ a ≤ M_sq)]
      congr 1
      have hM_le_N : M_sq ≤ N :=
        Nat.floor_mono (Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩)
      have hrest : (Finset.Icc 2 N).filter (fun a ↦ ¬ p ^ a ≤ M_sq) =
          ((Finset.Icc 2 N).filter (fun a ↦ M_sq < p ^ a ∧ p ^ a ≤ N)) ∪
            ((Finset.Icc 2 N).filter (fun a ↦ N < p ^ a)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, not_le]; omega
      rw [hrest, Finset.sum_union (Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega),
        add_eq_left]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hgtN : N < p ^ a := (Finset.mem_filter.mp ha).2
      have hzero : Nat.primeCountingMod x (p ^ a) 1 = 0 := by
        rw [Nat.primeCountingMod_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q hqI ⟨hq_pr, hq_mod⟩
        have hqN : q ≤ N := (Finset.mem_Icc.mp hqI).2
        have hdvd := (pow_dvd_sub_one_iff_modEq hq_pr.one_le).mpr hq_mod
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq_pr.one_lt) hdvd; omega
      simp [hzero]
    rw [Finset.sum_congr rfl hsplit_p, Finset.sum_add_distrib]; linarith
  dsimp only [N] at hpart_large hpart_small
  linarith [show ε₃ * x + 2 * ε₃ * x = ε * x by dsimp [ε₃]; ring]

/-! ### Prime Number Theorem Upper Bound and Small-Modulus Bombieri–Vinogradov Sum -/

/-- Prime Number Theorem upper bound $\pi(\lfloor x \rfloor_+) \le (1 + \varepsilon) x / \log x$
for all sufficiently large $x$. -/
theorem exists_primeCounting_floor_le_one_add_mul_div_log {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
  let δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨X₁, _, hpnt⟩ := exists_theta_sub_self_le hδ_pos
  obtain ⟨X₂, _, hdec2⟩ := exists_log_log_pow_div_log_le (k := 1)
    (_root_.div_pos hδ_pos _root_.two_pos)
  obtain ⟨X₃, _, hinv⟩ := exists_inv_log_le hδ_pos
  refine ⟨max 16 (max X₁ (max X₂ X₃)),
    by linarith [le_max_left (16 : ℝ) (max X₁ (max X₂ X₃))], fun x hx ↦ ?_⟩
  have hx' := hx; simp only [max_le_iff] at hx'; obtain ⟨hx16, hx1, hx2, hx3⟩ := hx'
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx16)
  let y : ℝ := x / (Real.log x) ^ 2
  have hy_pos : 0 < y := by positivity
  rw [← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_filter_add_card_filter_not (s := Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ (p : ℝ) ≤ y),
    Nat.cast_add]
  have hsmall : (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).card : ℝ) ≤
      δ * (x / Real.log x) := by
    have hsub : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y) ⊆ Finset.Ioc 0 ⌊y⌋₊ :=
      fun p hp ↦ Finset.mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.pos,
        Nat.le_floor (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).card : ℝ) ≤ y :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc]))).trans
        (Nat.floor_le hy_pos.le)
    calc _ ≤ (1 / Real.log x) * (x / Real.log x) := hcard_le.trans_eq (by dsimp [y]; ring)
      _ ≤ δ * (x / Real.log x) := mul_le_mul_of_nonneg_right (hinv x hx3) (by positivity)
  have hlarge : (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)).card : ℝ) ≤
      ((1 + δ) / (1 - δ)) * (x / Real.log x) := by
    let L_set := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)
    have hlogy : (1 - δ) * Real.log x ≤ Real.log y := by
      have h1 := (div_le_iff₀ hlog_pos).mp
        (by simpa using hdec2 x hx2 : Real.log (Real.log x) / Real.log x ≤ δ / 2)
      have hlogy_eq : Real.log y = Real.log x - 2 * Real.log (Real.log x) := by
        dsimp [y]; rw [Real.log_div hx_pos.ne' (pow_ne_zero 2 hlog_pos.ne'), Real.log_pow]; ring
      linarith
    have htheta_hi : Chebyshev.theta x ≤ (1 + δ) * x := by linarith [(abs_le.mp (hpnt x hx1)).2]
    have hsum_lo : (L_set.card : ℝ) * ((1 - δ) * Real.log x) ≤ Chebyshev.theta x :=
      (by simp : (L_set.card : ℝ) * ((1 - δ) * Real.log x) = ∑ _p ∈ L_set, ((1 - δ) * Real.log x))
        |>.trans_le ((Finset.sum_le_sum fun p hp ↦
          hlogy.trans (Real.log_le_log hy_pos (not_le.mp (Finset.mem_filter.mp hp).2).le)).trans
          (by rw [Chebyshev.theta_eq_sum_Icc, ← Nat.primesLE_eq_filter_Icc_zero]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Real.log_natCast_nonneg _))
    have h1sub_pos : 0 < 1 - δ := by linarith [min_le_left (1 / 4 : ℝ) (ε / 8)]
    calc (L_set.card : ℝ) ≤ Chebyshev.theta x / ((1 - δ) * Real.log x) :=
          (le_div_iff₀ (mul_pos h1sub_pos hlog_pos)).mpr hsum_lo
      _ ≤ ((1 + δ) * x) / ((1 - δ) * Real.log x) :=
          div_le_div_of_nonneg_right htheta_hi (by positivity)
      _ = ((1 + δ) / (1 - δ)) * (x / Real.log x) := by field_simp [h1sub_pos.ne', hlog_pos.ne']
  have hcomb : δ + (1 + δ) / (1 - δ) ≤ 1 + ε := by
    have h1sub_ge : (3 / 4 : ℝ) ≤ 1 - δ := by linarith [min_le_left (1 / 4 : ℝ) (ε / 8)]
    have hfrac : (1 + δ) / (1 - δ) ≤ 1 + 4 * δ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]; nlinarith
    linarith [min_le_right (1 / 4 : ℝ) (ε / 8)]
  exact (by linarith : _ ≤ (δ + (1 + δ) / (1 - δ)) * (x / Real.log x)).trans
    (mul_le_mul_of_nonneg_right hcomb (by positivity))

/-- Bombieri–Vinogradov upper bound for the $\log p$-weighted progression prime count over
small prime moduli $p \le \sqrt{x} / (\log x)^B$. -/
theorem exists_sum_primesLE_primeCountingMod_mul_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (∑ p ∈ Nat.primesLE ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) ≤ (1 / 2 + ε) * x := by
  obtain ⟨B, hB, C, hC, hbv⟩ :=
    Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le 2 _root_.zero_lt_two
  obtain ⟨X₁, _, hpnt_pi⟩ := exists_primeCounting_floor_le_one_add_mul_div_log (half_pos hε)
  obtain ⟨X₂, _, hdec_ll⟩ := exists_log_log_pow_div_log_le (k := 2)
    (_root_.div_pos (_root_.div_pos hε (by norm_num : (0 : ℝ) < 4))
      (by positivity : 0 < 36 * (B ^ 2 + 23 * B)))
  obtain ⟨X₃, _, hinv⟩ := exists_inv_log_le
    (_root_.div_pos (_root_.div_pos hε (by norm_num : (0 : ℝ) < 4))
      (lt_of_lt_of_le hC (le_max_left C ((1 + ε / 2) * 15))))
  obtain ⟨X₄, _, hq_ge⟩ := exists_rpow_div_log_rpow_ge hB (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2)
  let U_min : ℝ := max 16 (max (Real.exp (Real.exp 1) + 1) (Real.exp ((2 : ℝ) ^ (1 / B))))
  refine ⟨B, hB, max U_min (max X₁ (max X₂ (max X₃ X₄))),
    by linarith [le_max_left U_min (max X₁ (max X₂ (max X₃ X₄))),
      le_max_left (16 : ℝ) (max (Real.exp (Real.exp 1) + 1) (Real.exp ((2 : ℝ) ^ (1 / B))))],
    fun x hx ↦ ?_⟩
  have hx' := hx; dsimp only [U_min] at hx'; simp only [max_le_iff] at hx'
  obtain ⟨⟨hx16, hxee, hxexpB⟩, hx1, hx2, hx3, hx4⟩ := hx'
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx16)
  have hll_gt1 : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt (by linarith)
  let P₀ : ℝ := (Real.log x) ^ B
  let Q : ℝ := Real.sqrt x / (Real.log x) ^ B
  have hP₀_ge2 : 2 ≤ P₀ := by
    have h1 : (2 : ℝ) ^ (1 / B) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxexpB
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / B)) ^ B := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hB.ne', Real.rpow_one]
      _ ≤ P₀ := Real.rpow_le_rpow (by positivity) h1 hB.le
  have hQ_ge2 : 2 ≤ Q := by simpa [Q, Real.sqrt_eq_rpow] using hq_ge x hx4
  have hQ_le_sqrt : Q ≤ Real.sqrt x :=
    _root_.div_le_self (Real.sqrt_nonneg x)
      (Real.one_le_rpow (by linarith [two_le_log_of_sixteen_le hx16]) hB.le)
  have hQ_le_x : Q ≤ x := hQ_le_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩)
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊Q⌋₊) (fun p : ℕ ↦ P₀ < (p : ℝ))]
  have hsmall_p : (∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ ¬ P₀ < (p : ℝ)),
      (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) ≤ (ε / 4) * x := by
    have hsub : (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ ¬ P₀ < (p : ℝ)) ⊆ Nat.primesLE ⌊P₀⌋₊ :=
      fun p hp ↦ Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_lt.mp (Finset.mem_filter.mp hp).2),
        (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2⟩
    have hlogP₀ : Real.log P₀ = B * Real.log (Real.log x) := Real.log_rpow hlog_pos B
    have hmert := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hP₀_ge2)).2
    rw [hlogP₀] at hmert
    have hlog_B : Real.log (B * Real.log (Real.log x)) ≤ B * Real.log (Real.log x) := by
      linarith [Real.log_le_sub_one_of_pos (mul_pos hB (zero_lt_one.trans hll_gt1))]
    have hprod_ll : (B * Real.log (Real.log x)) * (Real.log (B * Real.log (Real.log x)) + 23) ≤
        (B ^ 2 + 23 * B) * (Real.log (Real.log x)) ^ 2 := by
      nlinarith [mul_pos hB (zero_lt_one.trans hll_gt1)]
    calc (∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ ¬ P₀ < (p : ℝ)),
            (Nat.primeCountingMod x p 1 : ℝ) * Real.log p)
        ≤ ∑ p ∈ Nat.primesLE ⌊P₀⌋₊, (36 * x / Real.log x * Real.log P₀) * (1 / (p : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (Finset.sum_le_sum fun p hp ↦ by
              have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
              have hp_le_P₀ : (p : ℝ) ≤ P₀ :=
                (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (by positivity))
              have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x := by
                have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)).mp hQ_ge2
                exact hp_le_P₀.trans (by linarith)
              have hbt := primeCountingMod_le_thirty_six_div_of_le_sqrt hx16 hp_pr.one_lt.le
                hp_le_sqrt (by simpa using half_prime_pow_le_totient (a := 1) hp_pr le_rfl) 1
              exact (mul_le_mul hbt (Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le_P₀)
                (Real.log_natCast_nonneg p) (by positivity)).trans_eq (by ring))
      _ ≤ (36 * (B ^ 2 + 23 * B) * x) * ((Real.log (Real.log x)) ^ 2 / Real.log x) := by
          rw [← Finset.mul_sum, hlogP₀]
          calc (36 * x / Real.log x * (B * Real.log (Real.log x))) *
                  ∑ p ∈ Nat.primesLE ⌊P₀⌋₊, 1 / (p : ℝ)
              ≤ (36 * x / Real.log x * (B * Real.log (Real.log x))) *
                  (Real.log (B * Real.log (Real.log x)) + 23) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (36 * x / Real.log x) *
                  (B * Real.log (Real.log x) * (Real.log (B * Real.log (Real.log x)) + 23)) := by
                ring
            _ ≤ (36 * x / Real.log x) * ((B ^ 2 + 23 * B) * (Real.log (Real.log x)) ^ 2) :=
                mul_le_mul_of_nonneg_left hprod_ll (by positivity)
            _ = (36 * (B ^ 2 + 23 * B) * x) * ((Real.log (Real.log x)) ^ 2 / Real.log x) := by
                ring
      _ ≤ (ε / 4) * x := by
          have hne : 36 * (B ^ 2 + 23 * B) ≠ 0 := by positivity
          exact (mul_le_mul_of_nonneg_left (hdec_ll x hx2) (by positivity)).trans_eq
            (by field_simp [hne])
  let W := (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P₀ < (p : ℝ))
  have hmid_p : (∑ p ∈ W, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) ≤
      (1 / 2 + 3 * ε / 4) * x := by
    have hmert1 : (∑ p ∈ W, Real.log p / (p : ℝ)) ≤ Real.log x / 2 + 7 := by
      have hm := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hQ_ge2)).2
      have hlogQ : Real.log Q ≤ Real.log x / 2 :=
        (Real.log_le_log (by positivity) hQ_le_sqrt).trans_eq (Real.log_sqrt hx_pos.le)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans (by linarith)
    have hmert2 : (∑ p ∈ W, Real.log p / ((p : ℝ) * (p - 1 : ℕ))) ≤ 8 := by
      have hsub : W ⊆ Finset.Ioc 1 ⌊Q⌋₊ := fun p hp ↦ Finset.mem_Ioc.mpr
        ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt,
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1⟩
      calc (∑ p ∈ W, Real.log p / ((p : ℝ) * (p - 1 : ℕ)))
          ≤ ∑ p ∈ Finset.Ioc 1 ⌊Q⌋₊, 4 * (1 / ((p : ℝ) * Real.sqrt p)) :=
            (Finset.sum_le_sum fun p hp ↦ by
              have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
              have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
              have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
              have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                simpa using (Nat.cast_sub hp_pr.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
              rw [hp1_eq]
              calc Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
                  ≤ (2 * Real.sqrt p) / ((p : ℝ) * ((p : ℝ) / 2)) :=
                    div_le_div₀ (by positivity) (log_le_two_mul_sqrt hp_pos.le) (by positivity)
                      (mul_le_mul_of_nonneg_left (by linarith) hp_pos.le)
                _ = 4 * (1 / ((p : ℝ) * Real.sqrt p)) := by
                    have hsq := Real.mul_self_sqrt hp_pos.le
                    field_simp [hp_pos.ne', hs_pos.ne']; nlinarith)
              |>.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        _ ≤ 8 := by
            rw [← Finset.mul_sum]
            linarith [show (∑ n ∈ Finset.Ioc 1 ⌊Q⌋₊, 1 / ((n : ℝ) * Real.sqrt n)) ≤ 2 by
              simpa using sum_Ioc_inv_mul_sqrt_le (M := 1) (N := ⌊Q⌋₊) le_rfl]
    have hbv_err : (∑ p ∈ W, Nat.maxPrimeCountingModError x p * Real.log x) ≤ (ε / 4) * x := by
      have hsub := Nat.primesLE_filter_subset_Ioc_filter_rpow_window
        (by linarith [hx16] : 3 ≤ x) hB le_rfl le_rfl
      have hbv' : (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (Real.log x) ^ B < (p : ℝ) ∧
            (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B),
          Nat.maxPrimeCountingModError x p) ≤ C * x / (Real.log x) ^ 2 := by
        simpa [Real.rpow_two] using hbv x (by linarith [hx16] : 3 ≤ x)
      calc (∑ p ∈ W, Nat.maxPrimeCountingModError x p * Real.log x)
          ≤ (C * x / (Real.log x) ^ 2) * Real.log x := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ Nat.maxPrimeCountingModError_nonneg x _).trans hbv') hlog_pos.le
        _ = (C * x) * (1 / Real.log x) := by field_simp [hlog_pos.ne']
        _ ≤ (C * x) * (ε / 4 / C) :=
            mul_le_mul_of_nonneg_left ((hinv x hx3).trans (div_le_div_of_nonneg_left (by positivity)
              hC (le_max_left C ((1 + ε / 2) * 15)))) (by positivity)
        _ = (ε / 4) * x := by field_simp [hC.ne']
    have hmain_pi : (Nat.primeCounting ⌊x⌋₊ : ℝ) *
        ((∑ p ∈ W, Real.log p / (p : ℝ)) + ∑ p ∈ W, Real.log p / ((p : ℝ) * (p - 1 : ℕ))) ≤
        (1 / 2 + ε / 2) * x := by
      have h1d : 1 / Real.log x ≤ ε / 4 / ((1 + ε / 2) * 15) := (hinv x hx3).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right C _))
      have hne : (1 + ε / 2) * 15 ≠ 0 := by positivity
      calc (Nat.primeCounting ⌊x⌋₊ : ℝ) *
            ((∑ p ∈ W, Real.log p / (p : ℝ)) + ∑ p ∈ W, Real.log p / ((p : ℝ) * (p - 1 : ℕ)))
          ≤ ((1 + ε / 2) * (x / Real.log x)) * (Real.log x / 2 + 15) :=
            mul_le_mul (hpnt_pi x hx1) (by linarith) (by positivity) (by positivity)
        _ = (1 / 2 + ε / 4) * x + ((1 + ε / 2) * 15 * x) * (1 / Real.log x) := by
            field_simp [hlog_pos.ne']; ring
        _ ≤ (1 / 2 + ε / 2) * x :=
            (_root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left h1d (by positivity))).trans_eq
              (by field_simp [hne]; ring)
    calc (∑ p ∈ W, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p)
        ≤ ∑ p ∈ W, ((Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / (p : ℝ)) +
            (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / ((p : ℝ) * (p - 1 : ℕ))) +
            Nat.maxPrimeCountingModError x p * Real.log x) := Finset.sum_le_sum fun p hp ↦ by
          have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          have hp_le_x : (p : ℝ) ≤ x := ((Nat.cast_le.mpr (Nat.mem_primesLE.mp
            (Finset.mem_filter.mp hp).1).1).trans (Nat.floor_le (by positivity))).trans hQ_le_x
          have herr := (abs_le.mp (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x
            hp_pr.one_lt.le isCoprime_one_left)).2
          rw [Nat.totient_prime hp_pr] at herr
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
          have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            simpa using (Nat.cast_sub hp_pr.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
          have hp1_sub_ne : (p : ℝ) - 1 ≠ 0 := by
            rw [← hp1_eq]; exact_mod_cast (by have := hp_pr.two_le; omega : 0 < p - 1).ne'
          have hdiv_split : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) =
              1 / (p : ℝ) + 1 / ((p : ℝ) * (p - 1 : ℕ)) := by
            rw [hp1_eq]; field_simp [hp_pos.ne', hp1_sub_ne]; ring
          calc (Nat.primeCountingMod x p 1 : ℝ) * Real.log p
              ≤ ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (p - 1 : ℕ) + Nat.maxPrimeCountingModError x p) *
                  Real.log p :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg p)
            _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / (p : ℝ)) +
                  (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / ((p : ℝ) * (p - 1 : ℕ))) +
                  Nat.maxPrimeCountingModError x p * Real.log p := by
                rw [div_eq_mul_inv, ← one_div, hdiv_split]; ring
            _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / (p : ℝ)) +
                  (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log p / ((p : ℝ) * (p - 1 : ℕ))) +
                  Nat.maxPrimeCountingModError x p * Real.log x :=
                add_le_add_right (mul_le_mul_of_nonneg_left
                  (Real.log_le_log hp_pos hp_le_x) (Nat.maxPrimeCountingModError_nonneg x p)) _
      _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) *
            ((∑ p ∈ W, Real.log p / (p : ℝ)) + ∑ p ∈ W, Real.log p / ((p : ℝ) * (p - 1 : ℕ))) +
          ∑ p ∈ W, Nat.maxPrimeCountingModError x p * Real.log x := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ (1 / 2 + 3 * ε / 4) * x := by linarith
  linarith

/-! ### Middle-Modulus $(2 + \varepsilon)$ Brun–Titchmarsh Sum via Abel Summation -/

private lemma log_div_ge_1sub_mul_log {β x : ℝ} (hx_pos : 0 < x) {k : ℕ}
    (hk : 1 ≤ k) (hk_le : (k : ℝ) ≤ x ^ β) :
    (1 - β) * Real.log x ≤ Real.log (x / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hxk : x ^ (1 - β) ≤ x / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact (mul_le_mul_of_nonneg_left hk_le (by positivity)).trans_eq
      (by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one])
  exact (Real.log_rpow hx_pos _).symm.trans_le (Real.log_le_log (by positivity) hxk)

private lemma middle_moduli_err_sum_le {β ε₀ ε x Q₁ : ℝ} (hβ_hi : β < 1) (hx16 : 16 ≤ x)
    (h1sub_log : 2 ≤ (1 - β) * Real.log x) (hε₀ : ε₀ ≤ 1)
    (hinv : 1 / Real.log x ≤ ε * (1 - β) / 96) :
    (∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)),
      (2 + ε₀) * x * (Real.log p / ((p : ℝ) * (p - 1 : ℕ) * Real.log (x / (p : ℝ))))) ≤
      (ε / 4) * x := by
  have hx_pos : 0 < x := by linarith
  have h1sub_pos : 0 < 1 - β := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx16)
  have hM₂_le : ((⌊x ^ β⌋₊ : ℕ) : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
  have hsub : (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)) ⊆ Finset.Ioc 1 ⌊x ^ β⌋₊ :=
    fun p hp ↦ Finset.mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt,
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1⟩
  calc _ ≤ ∑ p ∈ Finset.Ioc 1 ⌊x ^ β⌋₊,
          (12 * x / ((1 - β) * Real.log x)) * (1 / ((p : ℝ) * Real.sqrt p)) :=
        (Finset.sum_le_sum fun p hp ↦ by
          have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
          have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            simpa using (Nat.cast_sub hp_pr.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
          have hlog_xp := log_div_ge_1sub_mul_log hx_pos hp_pr.one_lt.le
            ((Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1).trans hM₂_le)
          have hlog_xp_pos : 0 < Real.log (x / (p : ℝ)) := by linarith
          have hp1_sub_pos : 0 < (p : ℝ) - 1 := by linarith
          rw [hp1_eq]
          have h1 : Real.log p / ((p : ℝ) * ((p : ℝ) - 1) * Real.log (x / (p : ℝ))) ≤
              (4 / ((1 - β) * Real.log x)) * (1 / ((p : ℝ) * Real.sqrt p)) := by
            have h2 := div_le_div₀ (by positivity : 0 ≤ 2 * Real.sqrt p)
              (log_le_two_mul_sqrt hp_pos.le)
              (by positivity : 0 < (p : ℝ) * ((p : ℝ) / 2) * ((1 - β) * Real.log x))
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (by linarith : (p : ℝ) / 2 ≤ (p : ℝ) - 1) hp_pos.le)
                hlog_xp (by positivity : 0 ≤ (1 - β) * Real.log x)
                (by positivity : 0 ≤ (p : ℝ) * ((p : ℝ) - 1)))
            have hsq := Real.mul_self_sqrt hp_pos.le
            refine h2.trans_eq ?_
            field_simp [hp_pos.ne', hs_pos.ne', h1sub_pos.ne', hlog_pos.ne']; nlinarith
          exact (mul_le_mul (by nlinarith : (2 + ε₀) * x ≤ 3 * x) h1 (by positivity)
            (by positivity)).trans_eq (by ring))
          |>.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    _ ≤ (12 * x / ((1 - β) * Real.log x)) * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (by simpa using sum_Ioc_inv_mul_sqrt_le (M := 1) (N := ⌊x ^ β⌋₊) le_rfl) (by positivity)
    _ = (24 / (1 - β) * x) * (1 / Real.log x) := by field_simp [h1sub_pos.ne', hlog_pos.ne']; ring
    _ ≤ (ε / 4) * x := (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq
          (by field_simp [h1sub_pos.ne']; ring)

private lemma middle_moduli_abel_ub {β δ x Q₁ : ℝ} (hx_pos : 0 < x)
    (h1sub_log : 2 ≤ (1 - β) * Real.log x) (hQ₁_nn : 0 ≤ Q₁) (hM₁_ge1 : 1 ≤ ⌊Q₁⌋₊)
    (hM₁_lt_M₂ : ⌊Q₁⌋₊ < ⌊x ^ β⌋₊)
    (htheta_ub : ∀ k : ℕ, ⌊Q₁⌋₊ ≤ k → Chebyshev.theta (k : ℝ) ≤ (1 + δ) * (k : ℝ)) :
    (∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)),
      Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ)))) ≤
      (1 + δ) * ((⌊Q₁⌋₊ : ℝ) * (((⌊Q₁⌋₊ + 1 : ℕ) : ℝ) *
        Real.log (x / ((⌊Q₁⌋₊ + 1 : ℕ) : ℝ)))⁻¹ +
        ∑ k ∈ Finset.Ioc ⌊Q₁⌋₊ ⌊x ^ β⌋₊, ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹) := by
  let M₁ : ℕ := ⌊Q₁⌋₊
  let M₂ : ℕ := ⌊x ^ β⌋₊
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹
  have hM₂_le : (M₂ : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
  have hlog_ge2 : ∀ k : ℕ, 1 ≤ k → k ≤ M₂ → 2 ≤ Real.log (x / (k : ℝ)) := fun k hk hkM ↦
    h1sub_log.trans (log_div_ge_1sub_mul_log hx_pos hk ((Nat.cast_le.mpr hkM).trans hM₂_le))
  have hf_nn : ∀ k : ℕ, 1 ≤ k → k ≤ M₂ → 0 ≤ f k := fun k hk hkM ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hl : 0 < Real.log (x / (k : ℝ)) := lt_of_lt_of_le _root_.two_pos (hlog_ge2 k hk hkM)
    dsimp [f]; positivity
  have hf_anti : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ M₂ → f (k + 1) ≤ f k := fun k hk hk1M ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hl1 := hlog_ge2 (k + 1) (by omega) hk1M
    dsimp [f]
    refine inv_anti₀ (mul_pos hk_pos (lt_of_lt_of_le _root_.two_pos (hlog_ge2 k hk (by omega)))) ?_
    have hlog_step : Real.log (x / (k : ℝ)) - Real.log (x / ((k + 1 : ℕ) : ℝ)) =
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [Real.log_div hx_pos.ne' hk_pos.ne', Real.log_div hx_pos.ne' hk1_pos.ne',
        Real.log_div hk1_pos.ne' hk_pos.ne']; ring
    have hlog_inc : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (_root_.div_pos hk1_pos hk_pos)).trans_eq
        (by push_cast; field_simp [hk_pos.ne']; ring)
    have hmul_k : (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlog_inc hk_pos.le).trans_eq (mul_one_div_cancel hk_pos.ne')
    have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hrew_log : Real.log (x / (k : ℝ)) =
        Real.log (x / ((k + 1 : ℕ) : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by linarith
    have hl1' : 2 ≤ Real.log (x / ((k : ℝ) + 1)) := hk1_eq ▸ hl1
    rw [hk1_eq] at hmul_k
    rw [hrew_log, hk1_eq, mul_add, add_mul, one_mul]; linarith
  have hW_eq : (∑ p ∈ (Nat.primesLE M₂).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)),
      Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ)))) =
      ∑ k ∈ Finset.Ioc M₁ M₂,
        (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * f k := by
    have hdom : (Nat.primesLE M₂).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)) =
        (Finset.Ioc M₁ M₂).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc, M₁, M₂]
      exact ⟨fun ⟨⟨hpM, hp_pr⟩, hpQ⟩ ↦ ⟨⟨(Nat.floor_lt hQ₁_nn).mpr hpQ, hpM⟩, hp_pr⟩,
        fun ⟨⟨hpQ, hpM⟩, hp_pr⟩ ↦ ⟨⟨hpM, hp_pr⟩, (Nat.floor_lt hQ₁_nn).mp hpQ⟩⟩
    rw [hdom, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hsp : Finset.Icc 0 k = Finset.Icc 0 (k - 1) ∪ {k} := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsp, Finset.filter_union, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := Finset.mem_singleton.mp (Finset.mem_filter.mp h2).1; omega)]
    by_cases hpr : k.Prime <;> simp [Finset.filter_singleton, hpr, f, div_eq_mul_inv]
  rw [hW_eq, abel_sum_Ioc (fun k ↦ Chebyshev.theta (k : ℝ)) f hM₁_lt_M₂]
  have hterm1 := mul_le_mul_of_nonneg_right (htheta_ub M₂ hM₁_lt_M₂.le) (hf_nn M₂ (by omega) le_rfl)
  have hterm2 : 0 ≤ Chebyshev.theta (M₁ : ℝ) * f (M₁ + 1) :=
    mul_nonneg (Chebyshev.theta_nonneg _) (hf_nn (M₁ + 1) (by omega) hM₁_lt_M₂)
  have hterm3 : (∑ k ∈ Finset.Ioc M₁ (M₂ - 1), Chebyshev.theta (k : ℝ) * (f k - f (k + 1))) ≤
      ∑ k ∈ Finset.Ioc M₁ (M₂ - 1), ((1 + δ) * (k : ℝ)) * (f k - f (k + 1)) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (htheta_ub k (Finset.mem_Ioc.mp hk).1.le)
      (sub_nonneg.mpr (hf_anti k
        (by have := (Finset.mem_Ioc.mp hk).1; omega)
        (by have := (Finset.mem_Ioc.mp hk).1; have := (Finset.mem_Ioc.mp hk).2; omega)))
  have hback := abel_sum_Ioc (fun k : ℕ ↦ (1 + δ) * (k : ℝ)) f hM₁_lt_M₂
  have hback_lhs : (∑ k ∈ Finset.Ioc M₁ M₂,
      ((1 + δ) * (k : ℝ) - (1 + δ) * ((k - 1 : ℕ) : ℝ)) * f k) =
      (1 + δ) * ∑ k ∈ Finset.Ioc M₁ M₂, f k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
    rw [hcast]; ring
  rw [hback_lhs] at hback; linarith

private lemma middle_moduli_tele_le {β x : ℝ} (hx_pos : 0 < x)
    (h1sub_log : 2 ≤ (1 - β) * Real.log x) {M₁ M₂ : ℕ}
    (hM₁ : 2 ≤ M₁) (hM₁_lt_M₂ : M₁ < M₂) (hM₂_le : (M₂ : ℝ) ≤ x ^ β) :
    (∑ k ∈ Finset.Ioc M₁ M₂, ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹) ≤
      Real.log (Real.log (x / (M₁ : ℝ)) / Real.log (x / (M₂ : ℝ))) + 1 / (M₁ : ℝ) := by
  have hlog_ge2 : ∀ k : ℕ, 1 ≤ k → k ≤ M₂ → 2 ≤ Real.log (x / (k : ℝ)) := fun k hk hkM ↦
    h1sub_log.trans (log_div_ge_1sub_mul_log hx_pos hk ((Nat.cast_le.mpr hkM).trans hM₂_le))
  have hstep_f : ∀ k ∈ Finset.Ioc M₁ M₂,
      ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹ ≤
        (Real.log (Real.log (x / ((k - 1 : ℕ) : ℝ))) - Real.log (Real.log (x / (k : ℝ)))) +
          (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := fun k hk ↦ by
    rcases Finset.mem_Ioc.mp hk with ⟨hkM₁, hkM₂⟩
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
    let A : ℝ := Real.log (x / (k : ℝ))
    let B : ℝ := Real.log (x / ((k - 1 : ℕ) : ℝ))
    have hA2 : 2 ≤ A := hlog_ge2 k (by omega) hkM₂
    have hA_pos : 0 < A := by linarith
    have hBA_diff : 1 / (k : ℝ) ≤ B - A := by
      have hrew : B - A = -Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
        dsimp [A, B]
        rw [Real.log_div hx_pos.ne' hk1_pos.ne', Real.log_div hx_pos.ne' hk_pos.ne',
          Real.log_div hk1_pos.ne' hk_pos.ne']; ring
      have h1 : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k : ℝ) - 1) / (k : ℝ) - 1 := by
        simpa [hk1_eq] using Real.log_le_sub_one_of_pos (_root_.div_pos hk1_pos hk_pos)
      have h2 : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by field_simp [hk_pos.ne']; ring
      linarith
    have hB_pos : 0 < B := by linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    have hk_BA : 1 ≤ (k : ℝ) * (B - A) :=
      (mul_one_div_cancel hk_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hBA_diff hk_pos.le)
    have hBA_div : ((k : ℝ) * A + 1) / ((k : ℝ) * A) ≤ B / A := by
      rw [div_le_div_iff₀ (by positivity) hA_pos]; nlinarith
    have hlog_BA : 1 / ((k : ℝ) * A + 1) ≤ Real.log B - Real.log A := by
      rw [← Real.log_div hB_pos.ne' hA_pos.ne']
      have h1 := Real.log_le_log (by positivity) hBA_div
      have h2 : Real.log (((k : ℝ) * A) / ((k : ℝ) * A + 1)) ≤
          ((k : ℝ) * A) / ((k : ℝ) * A + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h3 : -Real.log (((k : ℝ) * A) / ((k : ℝ) * A + 1)) =
          Real.log (((k : ℝ) * A + 1) / ((k : ℝ) * A)) := by rw [← Real.log_inv, inv_div]
      have h4 : ((k : ℝ) * A) / ((k : ℝ) * A + 1) - 1 = -(1 / ((k : ℝ) * A + 1)) := by
        have hne : (k : ℝ) * A + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith
    have hdiff_ka : 1 / ((k : ℝ) * A) - 1 / ((k : ℝ) * A + 1) ≤
        1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      have hne1 : (k : ℝ) * A + 1 ≠ 0 := by positivity
      have hlhs : 1 / ((k : ℝ) * A) - 1 / ((k : ℝ) * A + 1) =
          1 / ((k : ℝ) * A * ((k : ℝ) * A + 1)) := by
        field_simp [hk_pos.ne', hA_pos.ne', hne1]; ring
      have hrhs : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
          1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        rw [hk1_eq]; field_simp [hk_pos.ne', show (k : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hk1_eq]
      nlinarith [show (k : ℝ) - 1 ≤ (k : ℝ) * A by nlinarith,
        show (k : ℝ) ≤ (k : ℝ) * A + 1 by nlinarith]
    have hf_eq : ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹ = 1 / ((k : ℝ) * A) := by
      dsimp [A]; rw [one_div]
    linarith
  have hlog_M₁_pos : 0 < Real.log (x / (M₁ : ℝ)) :=
    lt_of_lt_of_le _root_.two_pos (hlog_ge2 M₁ (by omega) hM₁_lt_M₂.le)
  have hlog_M₂_pos : 0 < Real.log (x / (M₂ : ℝ)) :=
    lt_of_lt_of_le _root_.two_pos (hlog_ge2 M₂ (by omega) le_rfl)
  calc (∑ k ∈ Finset.Ioc M₁ M₂, ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹)
      ≤ (Real.log (Real.log (x / (M₁ : ℝ))) - Real.log (Real.log (x / (M₂ : ℝ)))) +
          (1 / (M₁ : ℝ) - 1 / (M₂ : ℝ)) :=
        (Finset.sum_le_sum hstep_f).trans_eq (by
          rw [Finset.sum_add_distrib,
            sum_Ioc_sub_tele (fun k ↦ Real.log (Real.log (x / (k : ℝ)))) hM₁_lt_M₂.le,
            sum_Ioc_sub_tele (fun k ↦ 1 / (k : ℝ)) hM₁_lt_M₂.le])
    _ ≤ Real.log (Real.log (x / (M₁ : ℝ)) / Real.log (x / (M₂ : ℝ))) + 1 / (M₁ : ℝ) := by
        rw [Real.log_div hlog_M₁_pos.ne' hlog_M₂_pos.ne']
        linarith [show (0 : ℝ) ≤ 1 / (M₂ : ℝ) by positivity]

private lemma middle_moduli_log_ratio_le {β B δ x Q₁ : ℝ} (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1)
    (hB : 0 < B) (hx16 : 16 ≤ x) (hlog3 : 3 ≤ Real.log x)
    (hdec_ll : Real.log (Real.log x) / Real.log x ≤ δ * (1 - β) / (2 * max 2 B))
    {M₁ M₂ : ℕ} (hM₁_pos : 0 < M₁) (hM₁_le_M₂ : M₁ ≤ M₂) (hM₁_gt_half : Q₁ / 2 ≤ (M₁ : ℝ))
    (hQ₁_def : Q₁ = Real.sqrt x / (Real.log x) ^ B) (hM₂_pos : 1 ≤ M₂)
    (hM₂_le : (M₂ : ℝ) ≤ x ^ β) :
    Real.log (Real.log (x / (M₁ : ℝ)) / Real.log (x / (M₂ : ℝ))) ≤
      Real.log (1 / (2 * (1 - β))) + δ := by
  have hx_pos : 0 < x := by linarith
  have h1sub_pos : 0 < 1 - β := by linarith
  have hratio_gt1 : 1 < 1 / (2 * (1 - β)) := by rw [one_lt_div (by positivity)]; linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx16)
  have hll_gt1 : 1 < Real.log (Real.log x) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hM₁_pos_r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁_pos
  have hx_M₁ : x / (M₁ : ℝ) ≤ 2 * Real.sqrt x * (Real.log x) ^ B := by
    rw [div_le_iff₀ hM₁_pos_r]
    have hcancel : (Real.log x) ^ B * (Q₁ / 2) = Real.sqrt x / 2 := by
      rw [hQ₁_def]; field_simp [(Real.rpow_pos_of_pos hlog_pos B).ne']
    calc x = 2 * Real.sqrt x * ((Real.log x) ^ B * (Q₁ / 2)) := by
          rw [hcancel]; nlinarith [Real.mul_self_sqrt hx_pos.le]
      _ ≤ (2 * Real.sqrt x * (Real.log x) ^ B) * (M₁ : ℝ) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hM₁_gt_half (by positivity)
  have hlog_num : Real.log (x / (M₁ : ℝ)) ≤
      (1 / 2) * Real.log x + (Real.log 2 + B * Real.log (Real.log x)) := by
    have h1 := Real.log_le_log (_root_.div_pos hx_pos hM₁_pos_r) hx_M₁
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx_pos).ne',
      Real.log_sqrt hx_pos.le, Real.log_rpow hlog_pos] at h1
    linarith
  have hlog_den := log_div_ge_1sub_mul_log hx_pos hM₂_pos hM₂_le
  have hden_pos : 0 < Real.log (x / (M₂ : ℝ)) := lt_of_lt_of_le (by positivity) hlog_den
  have hnum_pos : 0 < Real.log (x / (M₁ : ℝ)) :=
    lt_of_lt_of_le (by positivity)
      (log_div_ge_1sub_mul_log hx_pos hM₁_pos ((Nat.cast_le.mpr hM₁_le_M₂).trans hM₂_le))
  have hratio_le : Real.log (x / (M₁ : ℝ)) / Real.log (x / (M₂ : ℝ)) ≤
      1 / (2 * (1 - β)) + (Real.log 2 + B * Real.log (Real.log x)) / ((1 - β) * Real.log x) := by
    have hnum_nn : 0 ≤ (1 / 2) * Real.log x + (Real.log 2 + B * Real.log (Real.log x)) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 < Real.log (Real.log x) := by linarith
      positivity
    exact (div_le_div₀ hnum_nn hlog_num (by positivity) hlog_den).trans_eq
      (by field_simp [h1sub_pos.ne', hlog_pos.ne'])
  let R₀ : ℝ := 1 / (2 * (1 - β))
  let H : ℝ := (Real.log 2 + B * Real.log (Real.log x)) / ((1 - β) * Real.log x)
  have hH_nn : 0 ≤ H := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.log (Real.log x) := by linarith
    dsimp [H]; positivity
  have hH_le_δ : H ≤ δ := by
    have hnum : Real.log 2 + B * Real.log (Real.log x) ≤ 2 * max 2 B * Real.log (Real.log x) := by
      have h1 : Real.log 2 ≤ 2 * Real.log (Real.log x) := by linarith [Real.log_two_le_one]
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) B)
        (by linarith : 0 ≤ Real.log (Real.log x))
      have h3 := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) B)
        (by linarith : 0 ≤ Real.log (Real.log x))
      linarith
    have h2B_pos : (0 : ℝ) < max 2 B := by positivity
    calc H ≤ (2 * max 2 B / (1 - β)) * (Real.log (Real.log x) / Real.log x) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
            (by field_simp [h1sub_pos.ne', hlog_pos.ne'])
      _ ≤ δ := (mul_le_mul_of_nonneg_left hdec_ll (by positivity)).trans_eq
            (by field_simp [h2B_pos.ne', h1sub_pos.ne'])
  have hlog_add : Real.log (R₀ + H) ≤ Real.log R₀ + H := by
    have hR₀_pos : 0 < R₀ := by positivity
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (R₀ + H) / R₀)
    rw [Real.log_div (by positivity) hR₀_pos.ne'] at h1
    have h2 : (R₀ + H) / R₀ - 1 = H / R₀ := by field_simp [hR₀_pos.ne']; ring
    have h3 : H / R₀ ≤ H := _root_.div_le_self hH_nn hratio_gt1.le
    linarith
  exact (Real.log_le_log (_root_.div_pos hnum_pos hden_pos) hratio_le).trans
    (by dsimp [R₀] at hlog_add; linarith)

private lemma bt_term_split {c x lp p l : ℝ} (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) (hl : l ≠ 0) :
    c * (x / ((p - 1) * l)) * lp =
      c * x * (lp / (p * l)) + c * x * (lp / (p * (p - 1) * l)) := by
  field_simp [hp, hp1, hl]; ring

private lemma middle_moduli_coef_le {L₀ ε ε₀ δ : ℝ} (hL₀ : 0 < L₀) (hε : 0 ≤ ε) (hε₀ : 0 ≤ ε₀)
    (hε₀_half : ε₀ ≤ 1 / 2) (hε₀_L : ε₀ * L₀ ≤ ε / 8) (hδ : 0 ≤ δ) (hδ_quarter : δ ≤ 1 / 4)
    (hδ_L : 4 * δ * (L₀ + 1) ≤ ε / 8) :
    (2 + ε₀) * ((1 + δ) * (L₀ + 2 * δ)) ≤ 2 * L₀ + 3 * ε / 4 := by
  have h1 : (1 + δ) * (L₀ + 2 * δ) ≤ L₀ + 4 * δ * (L₀ + 1) := by nlinarith
  have h2 : (1 + δ) * (L₀ + 2 * δ) ≤ L₀ + ε / 8 := by linarith
  have h3 : (2 + ε₀) * ((1 + δ) * (L₀ + 2 * δ)) ≤ (2 + ε₀) * (L₀ + ε / 8) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-- Upper bound for the $\log p$-weighted progression prime count over the middle range
$Q < p \le x^\beta$ for any fixed $\beta \in (1/2, 1)$, $B > 0$, and $Q = \sqrt{x} / (\log x)^B$. -/
theorem exists_sum_primesLE_Ioc_primeCountingMod_mul_log_le {β B : ℝ}
    (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter
          (fun p : ℕ ↦ Real.sqrt x / (Real.log x) ^ B < (p : ℝ)),
        (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) ≤
        (2 * Real.log (1 / (2 * (1 - β))) + ε) * x := by
  have h1sub_pos : 0 < 1 - β := by linarith
  have hratio_gt1 : 1 < 1 / (2 * (1 - β)) := by rw [one_lt_div (by positivity)]; linarith
  let L₀ : ℝ := Real.log (1 / (2 * (1 - β)))
  have hL₀_pos : 0 < L₀ := Real.log_pos hratio_gt1
  let ε₀ : ℝ := min (1 / 2) (ε / (8 * L₀ + 8))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le : ε₀ * L₀ ≤ ε / 8 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 8 * L₀ + 8)).mp
      (min_le_right (1 / 2) (ε / (8 * L₀ + 8)))]
  obtain ⟨Y_bt, hY_bt, hbt⟩ := Nat.primeCountingMod_le_two_add_eps_mul hε₀_pos
  let δ : ℝ := min (1 / 4) (ε / (32 * L₀ + 32))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_L₀ : 4 * δ * (L₀ + 1) ≤ ε / 8 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 32 * L₀ + 32)).mp
      (min_le_right (1 / 4) (ε / (32 * L₀ + 32)))]
  obtain ⟨X_pnt, _, hpnt⟩ := exists_theta_sub_self_le hδ_pos
  let K_thr : ℝ := max (max 4 (2 / δ + 1)) (X_pnt + 1)
  obtain ⟨X_q1, _, hq1⟩ :=
    exists_rpow_div_log_rpow_ge hB (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < K_thr)
  obtain ⟨X_q2, _, hq2⟩ :=
    exists_rpow_div_log_rpow_ge hB (by linarith : (0 : ℝ) < β - 1 / 2) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨X_err1, _, hinv⟩ := exists_inv_log_le
    (lt_min (by positivity : 0 < ε * (1 - β) / 96) (by positivity : 0 < δ * (1 - β) / 2))
  obtain ⟨X_err2, _, hdec_ll⟩ := exists_log_log_pow_div_log_le (k := 1)
    (_root_.div_pos (mul_pos hδ_pos h1sub_pos) (by positivity : 0 < 2 * max 2 B))
  let U_min : ℝ := max (Real.exp 3)
    (max (Real.exp (2 / (1 - β))) (max Y_bt (Y_bt ^ (1 / (1 - β)))))
  refine ⟨max (max 16 U_min) (max X_pnt (max X_q1 (max X_q2 (max X_err1 X_err2)))),
    by linarith [le_max_left (max 16 U_min) (max X_pnt (max X_q1 (max X_q2 (max X_err1 X_err2)))),
      le_max_left (16 : ℝ) U_min], fun x hx ↦ ?_⟩
  have hx' := hx; dsimp only [U_min] at hx'; simp only [max_le_iff] at hx'
  obtain ⟨⟨hx16, hU3, hUβ, hUY1, hUY2⟩, _, hx_q1, hx_q2, hx_e1, hx_e2⟩ := hx'
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le _root_.two_pos (two_le_log_of_sixteen_le hx16)
  have hlog3 : 3 ≤ Real.log x := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hU3
  have h1sub_log : 2 ≤ (1 - β) * Real.log x :=
    ((div_le_iff₀ h1sub_pos).mp
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hUβ)).trans_eq (mul_comm _ _)
  have hx_1sub_ge_Y : Y_bt ≤ x ^ (1 - β) :=
    (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1sub_pos.ne', Real.rpow_one] :
      Y_bt = (Y_bt ^ (1 / (1 - β))) ^ (1 - β)).trans_le
      (Real.rpow_le_rpow (by positivity) hUY2 h1sub_pos.le)
  let Q₁ : ℝ := Real.sqrt x / (Real.log x) ^ B
  have hQ₁_nn : 0 ≤ Q₁ := div_nonneg (Real.sqrt_nonneg x) (Real.rpow_nonneg hlog_pos.le B)
  have hQ₁_ge : K_thr ≤ Q₁ := by simpa [Q₁, Real.sqrt_eq_rpow] using hq1 x hx_q1
  have hK' := hQ₁_ge; dsimp only [K_thr] at hK'; simp only [max_le_iff] at hK'
  obtain ⟨⟨hQ₁_ge4, hQ₁_ge_2δ⟩, hQ₁_ge_Xpnt⟩ := hK'
  have hQ₁_lt_xβ : 2 * Q₁ ≤ x ^ β := by
    have h1 := (le_div_iff₀ (by positivity)).mp (hq2 x hx_q2)
    have hlogB1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow (by linarith) hB.le
    calc 2 * Q₁ ≤ 2 * Real.sqrt x :=
          (by dsimp [Q₁]; ring : 2 * Q₁ = (2 * Real.sqrt x) / (Real.log x) ^ B).trans_le
            (_root_.div_le_self (by positivity) hlogB1)
      _ ≤ Real.sqrt x * x ^ (β - 1 / 2) := by nlinarith [Real.sqrt_nonneg x]
      _ = x ^ β := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; ring
  let W := (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ Q₁ < (p : ℝ))
  let M₁ : ℕ := ⌊Q₁⌋₊
  let M₂ : ℕ := ⌊x ^ β⌋₊
  have hM₁_ge4 : 4 ≤ M₁ := Nat.le_floor hQ₁_ge4
  have hM₁_lt_M₂ : M₁ < M₂ := by
    have hfl : (M₁ : ℝ) + 1 ≤ 2 * Q₁ := by linarith [Nat.floor_le hQ₁_nn]
    have : M₁ + 1 ≤ M₂ := Nat.le_floor (by push_cast; exact hfl.trans hQ₁_lt_xβ)
    omega
  have hM₂_le_xβ : (M₂ : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
  have hfl_Q₁ : Q₁ < (M₁ : ℝ) + 1 := Nat.lt_floor_add_one Q₁
  have htheta_ub : ∀ k : ℕ, M₁ ≤ k → Chebyshev.theta (k : ℝ) ≤ (1 + δ) * (k : ℝ) := fun k hk ↦ by
    have : (M₁ : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(abs_le.mp (hpnt (k : ℝ) (by linarith))).2]
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have herr_sum := middle_moduli_err_sum_le hβ_hi hx16 h1sub_log hε₀_le1
    ((hinv x hx_e1).trans (min_le_left _ _)) (Q₁ := Q₁)
  have habel_ub := middle_moduli_abel_ub hx_pos h1sub_log hQ₁_nn (by omega : 1 ≤ ⌊Q₁⌋₊)
    hM₁_lt_M₂ htheta_ub
  have htele_f := middle_moduli_tele_le hx_pos h1sub_log (by omega) hM₁_lt_M₂ hM₂_le_xβ
  have hlog_ratio_bd := middle_moduli_log_ratio_le hβ_lo hβ_hi hB hx16 hlog3
    (by simpa using hdec_ll x hx_e2) (by omega) hM₁_lt_M₂.le (by linarith) rfl
    (by omega) hM₂_le_xβ
  have hsmall_rem : (M₁ : ℝ) * (((M₁ + 1 : ℕ) : ℝ) * Real.log (x / ((M₁ + 1 : ℕ) : ℝ)))⁻¹ +
      1 / (M₁ : ℝ) ≤ δ := by
    have hM₁_pos : (0 : ℝ) < M₁ := by exact_mod_cast (by omega : 0 < M₁)
    have hM₁_ge : 2 / δ ≤ (M₁ : ℝ) := by linarith
    have h1 : (M₁ : ℝ) * (((M₁ + 1 : ℕ) : ℝ) * Real.log (x / ((M₁ + 1 : ℕ) : ℝ)))⁻¹ ≤ δ / 2 := by
      have hl := log_div_ge_1sub_mul_log hx_pos (by omega : 1 ≤ M₁ + 1)
        ((Nat.cast_le.mpr hM₁_lt_M₂).trans hM₂_le_xβ)
      have h1d : 1 / Real.log x ≤ δ * (1 - β) / 2 := (hinv x hx_e1).trans (min_le_right _ _)
      have hinv_le : (((M₁ + 1 : ℕ) : ℝ) * Real.log (x / ((M₁ + 1 : ℕ) : ℝ)))⁻¹ ≤
          (((M₁ + 1 : ℕ) : ℝ) * ((1 - β) * Real.log x))⁻¹ :=
        inv_anti₀ (mul_pos (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hl (by positivity))
      calc (M₁ : ℝ) * (((M₁ + 1 : ℕ) : ℝ) * Real.log (x / ((M₁ + 1 : ℕ) : ℝ)))⁻¹
          ≤ ((M₁ + 1 : ℕ) : ℝ) * (((M₁ + 1 : ℕ) : ℝ) * ((1 - β) * Real.log x))⁻¹ :=
            mul_le_mul (by push_cast; linarith) hinv_le
              (inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith)))
              (by positivity)
        _ = (1 / (1 - β)) * (1 / Real.log x) := by
            have hne : ((M₁ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne, h1sub_pos.ne', hlog_pos.ne']
        _ ≤ δ / 2 := (mul_le_mul_of_nonneg_left h1d (by positivity)).trans_eq
              (by field_simp [h1sub_pos.ne'])
    have h2 : 1 / (M₁ : ℝ) ≤ δ / 2 := by
      have hmul : 1 ≤ (M₁ : ℝ) * (δ / 2) :=
        (div_le_iff₀ (half_pos hδ_pos)).mp (by linarith [show 1 / (δ / 2) = 2 / δ by ring])
      exact (div_le_iff₀ hM₁_pos).mpr (by linarith)
    linarith
  have hmain_W : (∑ p ∈ W, (2 + ε₀) * x * (Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ))))) ≤
      (2 * L₀ + 3 * ε / 4) * x := by
    rw [← Finset.mul_sum]
    have hcoef := middle_moduli_coef_le hL₀_pos hε.le hε₀_pos.le (min_le_left _ _) hε₀_le
      hδ_pos.le (min_le_left _ _) hδ_L₀
    have hsum_f_bd :
        (⌊Q₁⌋₊ : ℝ) * (((⌊Q₁⌋₊ + 1 : ℕ) : ℝ) * Real.log (x / ((⌊Q₁⌋₊ + 1 : ℕ) : ℝ)))⁻¹ +
          ∑ k ∈ Finset.Ioc ⌊Q₁⌋₊ ⌊x ^ β⌋₊, ((k : ℝ) * Real.log (x / (k : ℝ)))⁻¹ ≤ L₀ + 2 * δ := by
      dsimp only [M₁, M₂, L₀] at htele_f hlog_ratio_bd hsmall_rem ⊢; linarith
    calc ((2 + ε₀) * x) * ∑ p ∈ W, Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ)))
        ≤ ((2 + ε₀) * ((1 + δ) * (L₀ + 2 * δ))) * x :=
          (mul_le_mul_of_nonneg_left
            (habel_ub.trans (mul_le_mul_of_nonneg_left hsum_f_bd (by positivity : 0 ≤ 1 + δ)))
            (by positivity)).trans_eq (by ring)
      _ ≤ (2 * L₀ + 3 * ε / 4) * x := mul_le_mul_of_nonneg_right hcoef hx_pos.le
  calc (∑ p ∈ W, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p)
      ≤ ∑ p ∈ W, ((2 + ε₀) * x * (Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ)))) +
          (2 + ε₀) * x * (Real.log p / ((p : ℝ) * (p - 1 : ℕ) * Real.log (x / (p : ℝ))))) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp_pr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
          have hp_le_xβ : (p : ℝ) ≤ x ^ β :=
            (Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1).trans hM₂_le_xβ
          have hxp_ge : Y_bt ≤ x / (p : ℝ) := hx_1sub_ge_Y.trans ((le_div_iff₀ hp_pos).mpr
            ((mul_le_mul_of_nonneg_left hp_le_xβ (by positivity)).trans_eq
              (by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one])))
          have hlog_xp_pos : 0 < Real.log (x / (p : ℝ)) :=
            Real.log_pos (lt_of_lt_of_le hY_bt hxp_ge)
          have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            simpa using (Nat.cast_sub hp_pr.one_le : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - (1 : ℕ))
          have hp1_sub_ne : (p : ℝ) - 1 ≠ 0 := by
            have := hp_pr.two_le; linarith [show (2 : ℝ) ≤ p by exact_mod_cast this]
          have hbt_p := hbt p hp_pr.one_lt.le 1 x hxp_ge
          rw [Nat.totient_prime hp_pr] at hbt_p
          exact (mul_le_mul_of_nonneg_right hbt_p (Real.log_natCast_nonneg p)).trans_eq
            (by rw [hp1_eq]; exact bt_term_split hp_pos.ne' hp1_sub_ne hlog_xp_pos.ne')
    _ = (∑ p ∈ W, (2 + ε₀) * x * (Real.log p / ((p : ℝ) * Real.log (x / (p : ℝ))))) +
          ∑ p ∈ W, (2 + ε₀) * x * (Real.log p / ((p : ℝ) * (p - 1 : ℕ) * Real.log (x / (p : ℝ)))) :=
        Finset.sum_add_distrib
    _ ≤ (2 * L₀ + ε) * x := by linarith

/-! ### Motohashi's Theorem and Concrete Non-Vacuity Witness -/

private lemma two_mul_log_motohashi_lt_half :
    2 * Real.log (1 / (2 * (1 - (1000 / 1639 : ℝ)))) < 1 / 2 := by
  have h1 : (1 / (2 * (1 - (1000 / 1639 : ℝ)))) ^ 4 < Real.exp 1 := by
    have hnum : (1 / (2 * (1 - (1000 / 1639 : ℝ)))) ^ 4 < (271 / 100 : ℝ) := by norm_num
    linarith [Real.exp_one_gt_d9]
  have hlog : Real.log ((1 / (2 * (1 - (1000 / 1639 : ℝ)))) ^ 4) < 1 :=
    (Real.log_lt_log (by positivity) h1).trans_eq (Real.log_exp 1)
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- **Motohashi's theorem**: for every real exponent $\theta \ge 1639 / 1000$, there exist
infinitely many primes $p$ for which there exists a prime $q \equiv 1 \pmod p$ satisfying
$q < p^\theta$. -/
theorem frequently_prime_exists_prime_modEq_one_lt_rpow {θ : ℝ} (hθ : 1639 / 1000 ≤ θ) :
    ∃ᶠ p : ℕ in Filter.atTop,
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD p] ∧ (q : ℝ) < (p : ℝ) ^ θ := by
  suffices hbase : ∃ᶠ p : ℕ in Filter.atTop,
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD p] ∧ (q : ℝ) < (p : ℝ) ^ (1639 / 1000 : ℝ) from
    hbase.mono fun p ⟨hp, q, hq, hmod, hlt⟩ ↦ ⟨hp, q, hq, hmod,
      hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hθ)⟩
  let θ₀ : ℝ := 1639 / 1000
  let β : ℝ := 1000 / 1639
  have hθ₀_pos : 0 < θ₀ := by norm_num
  have hβ_pos : 0 < β := by norm_num
  have hβθ : β * θ₀ = 1 := by dsimp [β, θ₀]; norm_num
  let η : ℝ := 1 / 2 - 2 * Real.log (1 / (2 * (1 - β)))
  have hη : 0 < η := by dsimp [η, β]; linarith [two_mul_log_motohashi_lt_half]
  let ε : ℝ := η / 5
  have hε : 0 < ε := by positivity
  obtain ⟨X_lo, _, hlo⟩ := exists_sum_primesLE_log_sub_one_ge hε
  obtain ⟨X_hi, _, hhi⟩ := exists_sum_primesLE_higher_pow_primeCountingMod_mul_log_le hε
  obtain ⟨B, hB, X_sm, _, hsm⟩ := exists_sum_primesLE_primeCountingMod_mul_log_le hε
  obtain ⟨X_mid, _, hmid⟩ := exists_sum_primesLE_Ioc_primeCountingMod_mul_log_le
    (show 1 / 2 < β by dsimp [β]; norm_num) (show β < 1 by dsimp [β]; norm_num) hB hε
  rw [Filter.frequently_atTop]
  intro N₀
  by_contra! hno
  let U_N : ℝ := ((N₀ + 2 : ℕ) : ℝ) ^ θ₀
  let x : ℝ := max 16 (max U_N (max X_lo (max X_hi (max X_sm X_mid))))
  obtain ⟨hx16, hxU, hx_lo, hx_hi, hx_sm, hx_mid⟩ :
      16 ≤ x ∧ U_N ≤ x ∧ X_lo ≤ x ∧ X_hi ≤ x ∧ X_sm ≤ x ∧ X_mid ≤ x := by
    simpa only [x, max_le_iff] using (le_rfl : x ≤ x)
  have hx_pos : 0 < x := by linarith
  let Q₁ : ℝ := Real.sqrt x / (Real.log x) ^ B
  have hQ₁_le_xβ : Q₁ ≤ x ^ β :=
    (_root_.div_le_self (Real.sqrt_nonneg x)
      (Real.one_le_rpow (by linarith [two_le_log_of_sixteen_le hx16]) hB.le)).trans
      ((Real.sqrt_eq_rpow x).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; norm_num)))
  have hxβ_le_x : x ^ β ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [β]; norm_num : β ≤ 1)).trans_eq
      (Real.rpow_one x)
  have hsplit_all : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) =
      (∑ p ∈ Nat.primesLE ⌊Q₁⌋₊, (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) +
      (∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ Q₁ < (p : ℝ)),
        (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) +
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ x ^ β < (p : ℝ)),
        (Nat.primeCountingMod x p 1 : ℝ) * Real.log p := by
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun p : ℕ ↦ x ^ β < (p : ℝ)),
      add_comm]
    congr 1
    have hle_xβ : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ ¬ x ^ β < (p : ℝ)) =
        Nat.primesLE ⌊x ^ β⌋₊ := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
      refine ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨Nat.le_floor hle, hpr⟩, fun ⟨hpβ, hpr⟩ ↦ ?_⟩
      have hp_le := (Nat.cast_le.mpr hpβ).trans (Nat.floor_le (by positivity))
      exact ⟨⟨Nat.le_floor (hp_le.trans hxβ_le_x), hpr⟩, hp_le⟩
    rw [hle_xβ, ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x ^ β⌋₊)
      (fun p : ℕ ↦ Q₁ < (p : ℝ)), add_comm]
    congr 1
    have hQ₁_nn : 0 ≤ Q₁ := div_nonneg (Real.sqrt_nonneg x)
      (Real.rpow_nonneg (by linarith [two_le_log_of_sixteen_le hx16]) B)
    have hle_Q₁ : (Nat.primesLE ⌊x ^ β⌋₊).filter (fun p : ℕ ↦ ¬ Q₁ < (p : ℝ)) =
        Nat.primesLE ⌊Q₁⌋₊ := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
      refine ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨Nat.le_floor hle, hpr⟩, fun ⟨hpQ, hpr⟩ ↦ ?_⟩
      have hp_le := (Nat.cast_le.mpr hpQ).trans (Nat.floor_le hQ₁_nn)
      exact ⟨⟨Nat.le_floor (hp_le.trans hQ₁_le_xβ), hpr⟩, hp_le⟩
    rw [hle_Q₁]
  have hlarge_zero : (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ x ^ β < (p : ℝ)),
      (Nat.primeCountingMod x p 1 : ℝ) * Real.log p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_gt⟩
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
    have hN₀_lt_p : N₀ ≤ p := by
      have h1 : ((N₀ + 2 : ℕ) : ℝ) ≤ x ^ β := by
        calc ((N₀ + 2 : ℕ) : ℝ) = (U_N) ^ β := by
              dsimp [U_N]; rw [← Real.rpow_mul (by positivity), mul_comm, hβθ, Real.rpow_one]
          _ ≤ x ^ β := Real.rpow_le_rpow (by positivity) hxU hβ_pos.le
      have h2 : N₀ + 2 < p := by exact_mod_cast h1.trans_lt hp_gt
      omega
    have hx_lt_pθ : x < (p : ℝ) ^ θ₀ := by
      calc x = (x ^ β) ^ θ₀ := by rw [← Real.rpow_mul hx_pos.le, hβθ, Real.rpow_one]
        _ < (p : ℝ) ^ θ₀ := Real.rpow_lt_rpow (by positivity) hp_gt hθ₀_pos
    have hpi_zero : Nat.primeCountingMod x p 1 = 0 := by
      rw [Nat.primeCountingMod_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hqI ⟨hq_pr, hq_mod⟩
      have hq_le_x : (q : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hx_pos.le)
      have hbad := hno p hN₀_lt_p hp_pr q hq_pr (Int.natCast_modEq_iff.mp hq_mod)
      linarith [hq_le_x.trans_lt hx_lt_pθ]
    simp [hpi_zero]
  have hdecomp := sum_primesLE_log_sub_one_eq_sum_primeCountingMod (by linarith : (2 : ℝ) ≤ x)
  have h1 := hlo x hx_lo
  have h2 := hhi x hx_hi
  have h3 := hsm x hx_sm
  have h4 := hmid x hx_mid
  have hfinal : (1 - ε) * x ≤ (1 - η + 3 * ε) * x := by
    have hη : (1 - η + 3 * ε : ℝ) = 1 / 2 + 2 * Real.log (1 / (2 * (1 - β))) + 3 * ε := by
      dsimp [η]; ring
    dsimp only [Q₁] at hsplit_all
    rw [hη]
    linarith [hdecomp, h1, h2, h3, h4, hsplit_all, hlarge_zero]
  have hcoeff : 1 - η + 3 * ε < 1 - ε := by dsimp [ε]; linarith
  nlinarith

/-- Existence of an exponent $\theta < 1.64$ such that infinitely many primes $p$ admit a prime
$q \equiv 1 \pmod p$ with $q < p^\theta$. -/
theorem exists_rpow_lt_one_point_six_four_frequently_prime_modEq_one :
    ∃ θ : ℝ, θ < 1.64 ∧ ∃ᶠ p : ℕ in Filter.atTop,
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD p] ∧ (q : ℝ) < (p : ℝ) ^ θ :=
  ⟨1639 / 1000, by norm_num, frequently_prime_exists_prime_modEq_one_lt_rpow le_rfl⟩

/-- Concrete non-vacuity witness for prime progressions modulo a prime: $p = 3$ and $q = 7$ are
primes with $7 \equiv 1 \pmod 3$ and $7 < 3^2$. -/
theorem exists_prime_modEq_one_lt_rpow_witness :
    ∃ p q : ℕ, ∃ θ : ℝ, p.Prime ∧ q.Prime ∧ q ≡ 1 [MOD p] ∧ (q : ℝ) < (p : ℝ) ^ θ :=
  ⟨3, 7, 2, Nat.prime_three, by decide, by decide, by norm_num⟩

end Nat
