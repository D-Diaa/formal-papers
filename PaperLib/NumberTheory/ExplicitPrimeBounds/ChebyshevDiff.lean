module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Sharp Explicit Bounds for $\psi(x) - \vartheta(x)$ and Prime-Counting Bridges

This module establishes sharp explicit two-sided bounds for the difference
$\psi(x) - \vartheta(x)$ of Chebyshev's prime-counting functions, together with elementary
monotone bridges transferring strict inequalities of $\vartheta$ to strict increases of the
prime-counting function $\pi$ and existence of primes in half-open real intervals:

1. **Exact vanishing and positivity threshold for $\psi(x) - \vartheta(x)$**:
   $\psi(x) - \vartheta(x) = 0$ if and only if $x < 4$ (with concrete sharpness witnesses at
   $x = 1, 2, 3$), and $0 < \psi(x) - \vartheta(x)$ if and only if $x \ge 4$.
2. **Sharp explicit upper bound for $\psi(x) - \vartheta(x)$**:
   $\psi(x) - \vartheta(x) < \frac{\sqrt{x} (\log x)^2}{2 \log 2}$ for all $x \ge 4$ (and indeed
   for all $x > 1$, with non-strict equality at $x = 1$), proved purely symbolically without
   numerical approximations by splitting at $x = 9$ and $x = 16$.
3. **Chebyshev $\vartheta$ to prime-counting bridges**:
   whenever $\vartheta(x) < \vartheta(y)$, we have
   $\pi(\lfloor x \rfloor_+) < \pi(\lfloor y \rfloor_+)$ (and $\pi(m) < \pi(n)$ for natural
   numbers $m, n$) and there exists a prime $p$ with $x < p \le y$.

## Main declarations

- `Chebyshev.psi_sub_theta_mono`
- `Chebyshev.psi_sub_theta_eq_zero_of_lt_four`, `Chebyshev.psi_sub_theta_one`,
  `Chebyshev.psi_sub_theta_two`, `Chebyshev.psi_sub_theta_three`
- `Chebyshev.psi_sub_theta_pos_of_four_le`, `Chebyshev.psi_sub_theta_eq_zero_iff`,
  `Chebyshev.psi_sub_theta_pos_iff`
- `Chebyshev.psi_sub_theta_lt_sqrt_mul_log_sq_div`,
  `Chebyshev.psi_sub_theta_lt_sqrt_mul_log_sq_div_of_one_lt`,
  `Chebyshev.psi_sub_theta_mem_Ioo`,
  `Chebyshev.psi_sub_theta_le_sqrt_mul_log_sq_div`
- `Chebyshev.primeCounting_floor_lt_of_theta_lt`, `Chebyshev.primeCounting_lt_of_theta_lt`,
  `Chebyshev.exists_prime_Ioc_floor_of_theta_lt`
-/

@[expose] public section

namespace Chebyshev

/-! ### 1. Exact Threshold and Sharp Explicit Bounds for $\psi(x) - \vartheta(x)$ -/

/-- The Chebyshev difference $x \mapsto \psi(x) - \vartheta(x)$ is monotone increasing on
$\mathbb{R}$. -/
theorem psi_sub_theta_mono : Monotone fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x := by
  intro x y hxy
  dsimp only
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hxy)))
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- For every real $x < 4$, there are no proper prime powers $p^k \le x$ with $k \ge 2$, so
$\psi(x) - \vartheta(x) = 0$. -/
theorem psi_sub_theta_eq_zero_of_lt_four {x : ℝ} (hx : x < 4) :
    Chebyshev.psi x - Chebyshev.theta x = 0 := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff' hn.1.1.ne').mp hn.1.2
  have hn4 : n < 4 := by exact_mod_cast hnx.trans_lt hx
  have hn1 : n = 1 := by
    have h2 : n ≠ 2 := fun h ↦ hn.2 (h ▸ Nat.prime_two)
    have h3 : n ≠ 3 := fun h ↦ hn.2 (h ▸ Nat.prime_three)
    omega
  rw [hn1, ArithmeticFunction.vonMangoldt_apply_one]

/-- Concrete sharpness witness at $x = 1$: $\psi(1) - \vartheta(1) = 0$. -/
theorem psi_sub_theta_one : Chebyshev.psi 1 - Chebyshev.theta 1 = 0 :=
  psi_sub_theta_eq_zero_of_lt_four (by norm_num)

/-- Concrete sharpness witness at $x = 2$: $\psi(2) - \vartheta(2) = 0$. -/
theorem psi_sub_theta_two : Chebyshev.psi 2 - Chebyshev.theta 2 = 0 :=
  psi_sub_theta_eq_zero_of_lt_four (by norm_num)

/-- Concrete sharpness witness at $x = 3$: $\psi(3) - \vartheta(3) = 0$. -/
theorem psi_sub_theta_three : Chebyshev.psi 3 - Chebyshev.theta 3 = 0 :=
  psi_sub_theta_eq_zero_of_lt_four (by norm_num)

/-- For every real $x \ge 4$, the proper prime power $4 = 2^2 \le x$ contributes
$\Lambda(4) = \log 2 > 0$, so $0 < \psi(x) - \vartheta(x)$. -/
theorem psi_sub_theta_pos_of_four_le {x : ℝ} (hx : 4 ≤ x) :
    0 < Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hmem : 4 ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime) := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by decide, Nat.le_floor hx⟩, by decide⟩
  have hle : ArithmeticFunction.vonMangoldt 4 ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
    Finset.single_le_sum (fun n _ ↦ ArithmeticFunction.vonMangoldt_nonneg (n := n)) hmem
  have h4 : IsPrimePow 4 := by
    rw [isPrimePow_nat_iff]
    exact ⟨2, 2, Nat.prime_two, by decide, by norm_num⟩
  exact (ArithmeticFunction.vonMangoldt_pos_iff.mpr h4).trans_le hle

/-- Exact vanishing characterization: $\psi(x) - \vartheta(x) = 0$ if and only if $x < 4$. -/
theorem psi_sub_theta_eq_zero_iff {x : ℝ} :
    Chebyshev.psi x - Chebyshev.theta x = 0 ↔ x < 4 := by
  refine ⟨fun h ↦ ?_, psi_sub_theta_eq_zero_of_lt_four⟩
  by_contra! hx
  exact (psi_sub_theta_pos_of_four_le hx).ne' h

/-- Exact positivity characterization: $0 < \psi(x) - \vartheta(x)$ if and only if $4 \le x$. -/
theorem psi_sub_theta_pos_iff {x : ℝ} :
    0 < Chebyshev.psi x - Chebyshev.theta x ↔ 4 ≤ x := by
  refine ⟨fun h ↦ ?_, psi_sub_theta_pos_of_four_le⟩
  by_contra! hx
  exact h.ne' (psi_sub_theta_eq_zero_of_lt_four hx)

private lemma vonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]

private lemma vonMangoldt_eq_zero_of_two_prime_dvd {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
  rintro ⟨r, k, hr, _, rfl⟩
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)
  exact hpq (hpr.trans hqr.symm)

private lemma filter_not_prime_Ioc_eight :
    (Finset.Ioc 0 8).filter (fun n ↦ ¬ n.Prime) = {1, 4, 6, 8} := by decide

private lemma filter_not_prime_Ioc_sixteen :
    (Finset.Ioc 0 16).filter (fun n ↦ ¬ n.Prime) = {1, 4, 6, 8, 9, 10, 12, 14, 15, 16} := by
  decide

private lemma psi_sub_theta_eight :
    Chebyshev.psi 8 - Chebyshev.theta 8 = 2 * Real.log 2 := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    show ⌊(8 : ℝ)⌋₊ = 8 by norm_num, filter_not_prime_Ioc_eight]
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    simpa using vonMangoldt_prime_pow Nat.prime_two (k := 2) (by decide)
  have h6 : ArithmeticFunction.vonMangoldt 6 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_two Nat.prime_three (by decide)
      (by decide) (by decide)
  have h8 : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
    simpa using vonMangoldt_prime_pow Nat.prime_two (k := 3) (by decide)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    ArithmeticFunction.vonMangoldt_apply_one, h4, h6, h8, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true]
  ring

private lemma psi_sub_theta_sixteen :
    Chebyshev.psi 16 - Chebyshev.theta 16 = 3 * Real.log 2 + Real.log 3 := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    show ⌊(16 : ℝ)⌋₊ = 16 by norm_num, filter_not_prime_Ioc_sixteen]
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    simpa using vonMangoldt_prime_pow Nat.prime_two (k := 2) (by decide)
  have h6 : ArithmeticFunction.vonMangoldt 6 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_two Nat.prime_three (by decide)
      (by decide) (by decide)
  have h8 : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
    simpa using vonMangoldt_prime_pow Nat.prime_two (k := 3) (by decide)
  have h9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
    simpa using vonMangoldt_prime_pow Nat.prime_three (k := 2) (by decide)
  have h10 : ArithmeticFunction.vonMangoldt 10 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_two Nat.prime_five (by decide)
      (by decide) (by decide)
  have h12 : ArithmeticFunction.vonMangoldt 12 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_two Nat.prime_three (by decide)
      (by decide) (by decide)
  have h14 : ArithmeticFunction.vonMangoldt 14 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_two (by decide : Nat.Prime 7) (by decide)
      (by decide) (by decide)
  have h15 : ArithmeticFunction.vonMangoldt 15 = 0 :=
    vonMangoldt_eq_zero_of_two_prime_dvd Nat.prime_three Nat.prime_five (by decide)
      (by decide) (by decide)
  have h16 : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
    simpa using vonMangoldt_prime_pow Nat.prime_two (k := 4) (by decide)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    ArithmeticFunction.vonMangoldt_apply_one, h4, h6, h8, h9, h10, h12, h14, h15, h16,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

/-- Sharp explicit upper bound for $\psi(x) - \vartheta(x)$ on $[4, \infty)$:
for every real $x \ge 4$,
$\psi(x) - \vartheta(x) < \frac{\sqrt{x} (\log x)^2}{2 \log 2}$. -/
theorem psi_sub_theta_lt_sqrt_mul_log_sq_div {x : ℝ} (hx : 4 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x < Real.sqrt x * Real.log x ^ 2 / (2 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdenom_pos : 0 < 2 * Real.log 2 := by positivity
  by_cases h16 : 16 < x
  · have hle := Chebyshev.psi_sub_theta_le (by linarith : (1 : ℝ) ≤ x)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlog16 : 4 * Real.log 2 < Real.log x := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) h16
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow] at h
      simpa using h
    have hlogx_pos : 0 < Real.log x := by linarith
    refine hle.trans_lt ?_
    rw [lt_div_iff₀ hdenom_pos]
    have hmul := mul_lt_mul_of_pos_left hlog16 (mul_pos hsqrt_pos hlogx_pos)
    linarith [show Real.sqrt x * Real.log x * (4 * Real.log 2) =
        2 * Real.sqrt x * Real.log x * (2 * Real.log 2) by ring,
      show Real.sqrt x * Real.log x * Real.log x = Real.sqrt x * Real.log x ^ 2 by ring]
  · push Not at h16
    by_cases h9 : x < 9
    · have hfl : ⌊x⌋₊ ≤ 8 := Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_cast))
      have hlhs : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.log 2 := by
        rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.theta_eq_theta_coe_floor]
        exact (psi_sub_theta_mono (by exact_mod_cast hfl : (⌊x⌋₊ : ℝ) ≤ 8)).trans_eq
          psi_sub_theta_eight
      have hsqrt : (2 : ℝ) ≤ Real.sqrt x := by
        simpa [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num] using Real.sqrt_le_sqrt hx
      have hlog4 : 2 * Real.log 2 ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
        simpa using h
      have hsq : (2 * Real.log 2) ^ 2 ≤ Real.log x ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog4 2
      have hrhs : 4 * Real.log 2 ≤ Real.sqrt x * Real.log x ^ 2 / (2 * Real.log 2) := by
        rw [le_div_iff₀ hdenom_pos]
        have hprod := mul_le_mul hsqrt hsq (by positivity) (by positivity)
        linarith [show 4 * Real.log 2 * (2 * Real.log 2) = 2 * (2 * Real.log 2) ^ 2 by ring]
      linarith
    · push Not at h9
      have hlhs : Chebyshev.psi x - Chebyshev.theta x ≤ 3 * Real.log 2 + Real.log 3 :=
        (psi_sub_theta_mono h16).trans_eq psi_sub_theta_sixteen
      have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log two_pos (by norm_num)
      have hsqrt : (3 : ℝ) ≤ Real.sqrt x := by
        simpa [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num] using Real.sqrt_le_sqrt h9
      have hlog9 : 2 * Real.log 3 ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9) h9
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow] at h
        simpa using h
      have hsq : (2 * Real.log 3) ^ 2 ≤ Real.log x ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog9 2
      have hprod : 3 * (2 * Real.log 3) ^ 2 ≤ Real.sqrt x * Real.log x ^ 2 :=
        mul_le_mul hsqrt hsq (by positivity) (by positivity)
      have hstrict : (3 * Real.log 2 + Real.log 3) * (2 * Real.log 2) <
          3 * (2 * Real.log 3) ^ 2 := by nlinarith
      exact hlhs.trans_lt ((lt_div_iff₀ hdenom_pos).mpr (hstrict.trans_le hprod))

/-- Strict explicit upper bound for $\psi(x) - \vartheta(x)$ on $(1, \infty)$:
for every real $x > 1$,
$\psi(x) - \vartheta(x) < \frac{\sqrt{x} (\log x)^2}{2 \log 2}$. -/
theorem psi_sub_theta_lt_sqrt_mul_log_sq_div_of_one_lt {x : ℝ} (hx : 1 < x) :
    Chebyshev.psi x - Chebyshev.theta x < Real.sqrt x * Real.log x ^ 2 / (2 * Real.log 2) := by
  by_cases h4 : x < 4
  · rw [psi_sub_theta_eq_zero_of_lt_four h4]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    positivity
  · push Not at h4
    exact psi_sub_theta_lt_sqrt_mul_log_sq_div h4

/-- Sharp two-sided explicit bound for $\psi(x) - \vartheta(x)$ on $[4, \infty)$:
for every real $x \ge 4$,
$0 < \psi(x) - \vartheta(x) < \frac{\sqrt{x} (\log x)^2}{2 \log 2}$. -/
theorem psi_sub_theta_mem_Ioo {x : ℝ} (hx : 4 ≤ x) :
    0 < Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x < Real.sqrt x * Real.log x ^ 2 / (2 * Real.log 2) :=
  ⟨psi_sub_theta_pos_of_four_le hx, psi_sub_theta_lt_sqrt_mul_log_sq_div hx⟩

/-- Non-strict explicit upper bound for $\psi(x) - \vartheta(x)$ on $[1, \infty)$ (with equality
at $x = 1$): for every real $x \ge 1$,
$\psi(x) - \vartheta(x) \le \frac{\sqrt{x} (\log x)^2}{2 \log 2}$. -/
theorem psi_sub_theta_le_sqrt_mul_log_sq_div {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ Real.sqrt x * Real.log x ^ 2 / (2 * Real.log 2) := by
  rcases eq_or_lt_of_le hx with rfl | h1
  · simp
  · exact (psi_sub_theta_lt_sqrt_mul_log_sq_div_of_one_lt h1).le

/-! ### 2. Chebyshev $\vartheta$ to Prime-Counting Bridges -/

private lemma primesLE_ssubset_of_theta_lt {x y : ℝ} (h : Chebyshev.theta x < Chebyshev.theta y) :
    Nat.primesLE ⌊x⌋₊ ⊂ Nat.primesLE ⌊y⌋₊ := by
  have hxy : x < y := by
    by_contra! hyx
    exact h.not_ge (Chebyshev.theta_mono hyx)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primesLE_mono (Nat.floor_le_floor hxy.le), ?_⟩
  intro heq
  apply h.ne
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, heq]

/-- If $\vartheta(x) < \vartheta(y)$ for real numbers $x, y$, then
$\pi(\lfloor x \rfloor_+) < \pi(\lfloor y \rfloor_+)$. -/
theorem primeCounting_floor_lt_of_theta_lt {x y : ℝ} (h : Chebyshev.theta x < Chebyshev.theta y) :
    Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊y⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_lt_card (primesLE_ssubset_of_theta_lt h)

/-- If $\vartheta(m) < \vartheta(n)$ for natural numbers $m, n$, then $\pi(m) < \pi(n)$. -/
theorem primeCounting_lt_of_theta_lt {m n : ℕ} (h : Chebyshev.theta m < Chebyshev.theta n) :
    m.primeCounting < n.primeCounting := by
  simpa only [Nat.floor_natCast] using primeCounting_floor_lt_of_theta_lt h

/-- If $\vartheta(x) < \vartheta(y)$ for real numbers $x, y$, then there exists a prime $p$ with
$x < p \le y$. -/
theorem exists_prime_Ioc_floor_of_theta_lt {x y : ℝ} (h : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  have hy2 : 2 ≤ y := by
    by_contra! hy
    have h0 : Chebyshev.theta y = 0 := Chebyshev.theta_eq_zero_of_lt_two hy
    linarith [Chebyshev.theta_nonneg x]
  obtain ⟨p, hpy, hpx⟩ := Finset.exists_of_ssubset (primesLE_ssubset_of_theta_lt h)
  rw [Nat.mem_primesLE] at hpy hpx
  have hp_gt : ⌊x⌋₊ < p := by
    by_contra! hle
    exact hpx ⟨hle, hpy.2⟩
  exact ⟨p, hpy.2, Nat.lt_of_floor_lt hp_gt, (Nat.le_floor_iff (by linarith)).mp hpy.1⟩

end Chebyshev
