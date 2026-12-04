module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Generalized Complex-Order and Real-Order Euler Totients

This module develops generalized complex-order and real-order Euler totient functions
`ArithmeticFunction.eulerTotientC` and `ArithmeticFunction.eulerTotientR`, defined by
$$\varphi_s(q) = q^s \prod_{p \mid q} \left(1 - p^{-s}\right)$$
for $s \in \mathbb{C}$ (respectively $s \in \mathbb{R}$) and $q \in \mathbb{N}$, under standard
Lean axioms. It establishes agreement with Euler's classical totient at $s = 1$, strict positivity
for $s > 0$ and $q \ge 1$, coprime multiplicativity, the divisor-sum identity
$\sum_{\delta \mid q} \varphi_s(\delta) = q^s$ for $q \ge 1$, and Selberg's greatest-common-divisor
diagonalization formula $\frac{d^s e^s}{\mathrm{lcm}(d, e)^s} = \sum_{\delta \mid \gcd(d, e)}
\varphi_s(\delta)$.

## Main declarations

- `ArithmeticFunction.eulerTotientC`, `ArithmeticFunction.eulerTotientR`: complex-order and
  real-order generalized Euler totients.
- `ArithmeticFunction.eulerTotientC_def`, `ArithmeticFunction.eulerTotientC_apply`,
  `ArithmeticFunction.eulerTotientR_def`, `ArithmeticFunction.eulerTotientR_apply`: definitional
  and evaluation rewrites.
- `ArithmeticFunction.eulerTotientR_one_eq`: agreement with `Nat.totient` at $s = 1$.
- `ArithmeticFunction.eulerTotientR_pos`, `ArithmeticFunction.eulerTotientR_nonneg`: positivity and
  non-negativity on positive integers.
- `ArithmeticFunction.eulerTotientC_mul_of_coprime`,
  `ArithmeticFunction.eulerTotientR_mul_of_coprime`: coprime multiplicativity.
- `ArithmeticFunction.sum_divisors_eulerTotientC`,
  `ArithmeticFunction.sum_divisors_eulerTotientR`: divisor-sum identity
  $\sum_{\delta \mid q} \varphi_s(\delta) = q^s$ for $q \ge 1$.
- `ArithmeticFunction.rpow_mul_div_lcm_eq_sum_divisors_eulerTotientR`: Selberg's
  least-common-multiple identity for $d, e \ge 1$.
-/

public section

open scoped BigOperators

namespace ArithmeticFunction

/-- Generalized complex-order Euler totient $\varphi_s(q) = q^s \prod_{p \mid q} (1 - p^{-s})$. -/
noncomputable def eulerTotientC (s : ℂ) (q : ℕ) : ℂ :=
  (q : ℂ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

/-- Definitional unfolding of `ArithmeticFunction.eulerTotientC`. -/
theorem eulerTotientC_def (s : ℂ) (q : ℕ) :
    eulerTotientC s q = (q : ℂ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.eulerTotientC`. -/
@[grind =]
theorem eulerTotientC_apply (s : ℂ) (q : ℕ) :
    eulerTotientC s q = (q : ℂ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  rfl

/-- At $q = 1$, `eulerTotientC s 1 = 1` for every $s \in \mathbb{C}$. -/
@[simp]
theorem eulerTotientC_one (s : ℂ) : eulerTotientC s 1 = 1 := by
  simp [eulerTotientC_apply]

/-- At $s = 0$, `eulerTotientC 0 q` equals $1$ when $q \le 1$ (since $0^0 = 1$ with empty prime
factors) and $0$ when $q \ge 2$. -/
@[simp]
theorem eulerTotientC_zero (q : ℕ) :
    eulerTotientC 0 q = if q ≤ 1 then 1 else 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eulerTotientC_apply]
  · rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · have hgt1 : ¬ q ≤ 1 := by omega
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hq1
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hq0⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt1), eulerTotientC_apply]
      have hzero : ∏ r ∈ q.primeFactors, (1 - (r : ℂ) ^ (-(0 : ℂ))) = 0 :=
        Finset.prod_eq_zero hmem (by simp)
      rw [hzero, mul_zero]

/-- Generalized real-order Euler totient $\varphi_s(q) = q^s \prod_{p \mid q} (1 - p^{-s})$. -/
noncomputable def eulerTotientR (s : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-s))

/-- Definitional unfolding of `ArithmeticFunction.eulerTotientR`. -/
theorem eulerTotientR_def (s : ℝ) (q : ℕ) :
    eulerTotientR s q = (q : ℝ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-s)) := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.eulerTotientR`. -/
@[grind =]
theorem eulerTotientR_apply (s : ℝ) (q : ℕ) :
    eulerTotientR s q = (q : ℝ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-s)) := by
  rfl

/-- At $q = 1$, `eulerTotientR s 1 = 1` for every $s \in \mathbb{R}$. -/
@[simp]
theorem eulerTotientR_one (s : ℝ) : eulerTotientR s 1 = 1 := by
  simp [eulerTotientR_apply]

/-- At $q = 0$ and $s \ne 0$, `eulerTotientR s 0 = 0`. -/
theorem eulerTotientR_zero_left {s : ℝ} (hs : s ≠ 0) : eulerTotientR s 0 = 0 := by
  simp [eulerTotientR_apply, Real.zero_rpow hs]

/-- Coercion compatibility between `eulerTotientR s q` and `eulerTotientC (s : ℂ) q`. -/
@[simp]
theorem coe_eulerTotientR (s : ℝ) (q : ℕ) :
    (eulerTotientR s q : ℂ) = eulerTotientC (s : ℂ) q := by
  simp only [eulerTotientR_apply, eulerTotientC_apply, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  · simpa using Complex.ofReal_cpow (Nat.cast_nonneg q) s
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 1
    simpa using Complex.ofReal_cpow (Nat.cast_nonneg p) (-s)

/-- For all $q \in \mathbb{N}$, `eulerTotientR 1 q` coincides with `(q.totient : ℝ)`. -/
theorem eulerTotientR_one_eq (q : ℕ) :
    eulerTotientR 1 q = (q.totient : ℝ) := by
  rw [eulerTotientR_apply, Real.rpow_one]
  have hrat : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hreal := congrArg (Rat.cast (K := ℝ)) hrat
  push_cast at hreal
  rw [hreal]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Real.rpow_neg_one]

/-- For real $s > 0$ and $q \ge 1$, `0 < eulerTotientR s q`. -/
theorem eulerTotientR_pos {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 1 ≤ q) :
    0 < eulerTotientR s q := by
  rw [eulerTotientR_apply]
  refine mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hq) s) ?_
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow (by linarith) hs
  have hp_neg : (p : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hp_gt1
  linarith

/-- For $s \ge 0$ and $q \ge 1$, `0 ≤ eulerTotientR s q`. -/
theorem eulerTotientR_nonneg {s : ℝ} (hs : 0 ≤ s) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ eulerTotientR s q := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · have hgt1 : ¬ q ≤ 1 := by omega
      have hC : eulerTotientC (0 : ℂ) q = 0 := by
        rw [eulerTotientC_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt1)]
      have hre := congrArg Complex.re (coe_eulerTotientR 0 q)
      rw [Complex.ofReal_re, Complex.ofReal_zero, hC, Complex.zero_re] at hre
      rw [hre]
  · exact (eulerTotientR_pos hs_pos hq).le

/-- Evaluation of `eulerTotientC` on a prime power $p^k$ ($p$ prime, $k \ge 1$). -/
theorem eulerTotientC_prime_pow (s : ℂ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    eulerTotientC s (p ^ k) = (p : ℂ) ^ ((k : ℂ) * s) * (1 - (p : ℂ) ^ (-s)) := by
  have hk0 : k ≠ 0 := by omega
  rw [eulerTotientC_apply, Nat.primeFactors_prime_pow hk0 hp, Finset.prod_singleton]
  congr 1
  rw [Nat.cast_pow, Complex.natCast_cpow_natCast_mul]

/-- Evaluation of `eulerTotientC` at a prime $p$. -/
theorem eulerTotientC_prime (s : ℂ) {p : ℕ} (hp : p.Prime) :
    eulerTotientC s p = (p : ℂ) ^ s * (1 - (p : ℂ) ^ (-s)) := by
  simpa using eulerTotientC_prime_pow s hp le_rfl

/-- Evaluation of `eulerTotientR` at a prime $p$. -/
theorem eulerTotientR_prime (s : ℝ) {p : ℕ} (hp : p.Prime) :
    eulerTotientR s p = (p : ℝ) ^ s * (1 - (p : ℝ) ^ (-s)) := by
  rw [eulerTotientR_apply, hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `eulerTotientC` on positive integers. -/
theorem eulerTotientC_mul_of_coprime (s : ℂ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) :
    eulerTotientC s (a * b) = eulerTotientC s a * eulerTotientC s b := by
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  rw [eulerTotientC_apply, eulerTotientC_apply, eulerTotientC_apply, hpf,
    Finset.prod_union hdisj, Nat.cast_mul]
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hcpow : ((a : ℂ) * (b : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
    rw [show (a : ℂ) = ((a : ℝ) : ℂ) from rfl, show (b : ℂ) = ((b : ℝ) : ℂ) from rfl]
    exact Complex.mul_cpow_ofReal_nonneg ha_nn hb_nn s
  rw [hcpow]
  ring

/-- Coprime multiplicativity of `eulerTotientR` on positive integers. -/
theorem eulerTotientR_mul_of_coprime (s : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) :
    eulerTotientR s (a * b) = eulerTotientR s a * eulerTotientR s b := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, coe_eulerTotientR]
  exact eulerTotientC_mul_of_coprime (s : ℂ) ha hb hcop

/-- Prime-power telescoping identity:
`∑ δ ∈ (p ^ k).divisors, eulerTotientC s δ = (p : ℂ) ^ ((k : ℂ) * s)`. -/
theorem sum_divisors_eulerTotientC_prime_pow (s : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ δ ∈ (p ^ k).divisors, eulerTotientC s δ = (p : ℂ) ^ ((k : ℂ) * s) := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, eulerTotientC_prime_pow s hp (by omega)]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hstep : (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) * (1 - (p : ℂ) ^ (-s)) =
        (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) - (p : ℂ) ^ ((k : ℂ) * s) := by
      rw [mul_sub, mul_one, ← Complex.cpow_add _ _ hp_ne]
      congr 2
      push_cast
      ring
    rw [hstep]
    ring

/-- Divisor-sum identity for `eulerTotientC`: for every $q \ge 1$ and $s \in \mathbb{C}$,
$\sum_{\delta \mid q} \varphi_s(\delta) = q^s$. -/
theorem sum_divisors_eulerTotientC (s : ℂ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ δ ∈ q.divisors, eulerTotientC s δ = (q : ℂ) ^ s := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    rw [sum_divisors_eulerTotientC_prime_pow s hp k, Nat.cast_pow,
      Complex.natCast_cpow_natCast_mul]
  | zero => omega
  | one => simp
  | coprime a b ha hb hcop iha ihb =>
    have ha' : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb' : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hbij : ∑ δ ∈ (a * b).divisors, eulerTotientC s δ =
        ∑ x ∈ a.divisors ×ˢ b.divisors, eulerTotientC s (x.1 * x.2) := by
      symm
      refine Finset.sum_bij' (fun x _ ↦ x.1 * x.2)
        (fun δ _ ↦ (Nat.gcd δ a, Nat.gcd δ b)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        rw [Finset.mem_product] at hx
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx.1)
          (Nat.dvd_of_mem_divisors hx.2), by omega⟩
      · intro δ hδ
        exact Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩,
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
      · intro x hx
        rw [Finset.mem_product] at hx
        have hx1a : x.1 ∣ a := Nat.dvd_of_mem_divisors hx.1
        have hx2b : x.2 ∣ b := Nat.dvd_of_mem_divisors hx.2
        have h12 : x.1.Coprime b := hcop.coprime_dvd_left hx1a
        have h21 : x.2.Coprime a := hcop.symm.coprime_dvd_left hx2b
        ext <;> dsimp only
        · rw [Nat.gcd_comm, mul_comm x.1 x.2, Nat.gcd_comm a (x.2 * x.1),
            h21.gcd_mul_left_cancel, Nat.gcd_eq_left hx1a]
        · rw [Nat.gcd_comm, Nat.gcd_comm b (x.1 * x.2),
            h12.gcd_mul_left_cancel, Nat.gcd_eq_left hx2b]
      · intro δ hδ
        have hδdvd := Nat.dvd_of_mem_divisors hδ
        dsimp only
        rw [← Nat.Coprime.gcd_mul δ hcop, Nat.gcd_eq_left hδdvd]
    have hcongr : ∑ x ∈ a.divisors ×ˢ b.divisors, eulerTotientC s (x.1 * x.2) =
        ∑ x ∈ a.divisors ×ˢ b.divisors, eulerTotientC s x.1 * eulerTotientC s x.2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_product] at hx
      have hx1 : 1 ≤ x.1 := Nat.pos_of_mem_divisors hx.1
      have hx2 : 1 ≤ x.2 := Nat.pos_of_mem_divisors hx.2
      have hxc : x.1.Coprime x.2 :=
        hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx.1) |>.coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx.2)
      exact eulerTotientC_mul_of_coprime s hx1 hx2 hxc
    rw [hbij, hcongr, Finset.sum_product, ← Finset.sum_mul_sum, iha ha.le, ihb hb.le,
      Nat.cast_mul]
    exact (Complex.mul_cpow_ofReal_nonneg ha' hb' s).symm

/-- Divisor-sum identity for `eulerTotientR`: for every $q \ge 1$ and $s \in \mathbb{R}$,
$\sum_{\delta \mid q} \varphi_s(\delta) = q^s$. -/
theorem sum_divisors_eulerTotientR (s : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ δ ∈ q.divisors, eulerTotientR s δ = (q : ℝ) ^ s := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, coe_eulerTotientR]
  rw [sum_divisors_eulerTotientC (s : ℂ) hq]
  simpa using (Complex.ofReal_cpow (Nat.cast_nonneg q) s).symm

/-- Selberg's greatest-common-divisor identity for positive integers $d, e$:
$\frac{d^s e^s}{\mathrm{lcm}(d, e)^s} = \gcd(d, e)^s = \sum_{\delta \mid \gcd(d, e)}
\varphi_s(\delta)$ for all $d, e \ge 1$. -/
theorem rpow_mul_div_lcm_eq_sum_divisors_eulerTotientR (s : ℝ) {d e : ℕ} (hd : 1 ≤ d)
    (he : 1 ≤ e) :
    (d : ℝ) ^ s * (e : ℝ) ^ s / (Nat.lcm d e : ℝ) ^ s =
      ∑ δ ∈ (Nat.gcd d e).divisors, eulerTotientR s δ := by
  have hgcd_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hlcm_pos : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hmul : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hpow : (Nat.gcd d e : ℝ) ^ s * (Nat.lcm d e : ℝ) ^ s = (d : ℝ) ^ s * (e : ℝ) ^ s := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hmul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hlcm_ne : (Nat.lcm d e : ℝ) ^ s ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hlcm_pos) s).ne'
  rw [← hpow, mul_div_cancel_right₀ _ hlcm_ne, sum_divisors_eulerTotientR s hgcd_pos]

end ArithmeticFunction
