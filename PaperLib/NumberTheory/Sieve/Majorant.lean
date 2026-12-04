module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The $W$-Tricked von Mangoldt Function, Sieve Majorants, and Short-Interval Prime Variance

This module constructs the prime-restricted von Mangoldt function `Nat.primeVonMangoldt` and the
normalized $W$-tricked von Mangoldt function `ZMod.wTrickedVonMangoldt` on $\mathbb{Z}/N\mathbb{Z}$,
proves pointwise enveloping bounds by the Goldston–Yıldırım / Tao–Ziegler sieve majorant
`ZMod.sieveMajorant`, and establishes the second-moment expansion, enveloping sieve-majorant upper
bound, and Cauchy–Schwarz correlation reduction for short-interval prime variance:
* `Nat.primeVonMangoldt` ($\Lambda'(n) = \log n$ on primes, $0$ otherwise) and
  `ZMod.wTrickedVonMangoldt` ($\Lambda'_{b,W,N,R}(x)$ on `ZMod N` for `[NeZero N]`), together with
  pointwise comparisons against `ArithmeticFunction.vonMangoldt` and `Real.log`;
* the truncated Möbius divisor sum `Nat.sieveDivisorSum` ($S_{R,\chi}(n)$) and the
  Goldston–Yıldırım / Tao–Ziegler sieve majorant `ZMod.sieveMajorant` ($\nu_{b,W,R,\chi}(x)$),
  exact prime evaluation above $R$, unconditional and power-cutoff ($R \ge N^\kappa$) pointwise
  enveloping bounds, and an active-locus joint witness on a nontrivial cyclic group;
* `Nat.shortIntervalPrimeAvg`, `Nat.shortIntervalPrimeVar`, and `Nat.shortIntervalPrimeCorr`,
  with the second-moment variance identity, enveloping majorant bound on short-interval prime
  variance, and Cauchy–Schwarz correlation bounds.

## Main declarations

- `Nat.primeVonMangoldt`, `ZMod.wTrickedVonMangoldt`: prime-restricted von Mangoldt weight
  $\Lambda'(n)$ and normalized $W$-tricked von Mangoldt function $\Lambda'_{b,W,N,R}(x)$
- `Nat.sieveDivisorSum`, `ZMod.sieveMajorant`: truncated Möbius divisor sum $S_{R,\chi}(n)$ and
  Goldston–Yıldırım / Tao–Ziegler sieve majorant $\nu_{b,W,R,\chi}(x)$
- `ZMod.wTrickedVonMangoldt_le_sieveMajorant`,
  `ZMod.wTrickedVonMangoldt_le_sieveMajorant_of_rpow_le`,
  `ZMod.wTrickedVonMangoldt_le_two_div_mul_sieveMajorant`,
  `ZMod.exists_pos_wTrickedVonMangoldt_and_rpow_le`: pointwise enveloping bounds and active-locus
  nontrivial witness
- `Nat.shortIntervalPrimeAvg`, `Nat.shortIntervalPrimeVar`, `Nat.shortIntervalPrimeCorr`:
  normalized short-interval prime average, variance, and weighted correlation
- `Nat.shortIntervalPrimeVar_eq_second_moment`, `Nat.shortIntervalPrimeVar_le_sieveMajorant`,
  `Nat.sq_shortIntervalPrimeCorr_le`, `Nat.abs_shortIntervalPrimeCorr_le`: second-moment variance
  expansion, enveloping majorant bound, and Cauchy–Schwarz correlation reduction
-/

@[expose] public section

/-! ### Prime-Restricted von Mangoldt Weight and Sieve Divisor Sum -/

namespace Nat

/-- The prime-restricted von Mangoldt function $\Lambda' : \mathbb{N} \to \mathbb{R}$, equal to
$\log n$ if $n$ is prime and $0$ otherwise. -/
noncomputable def primeVonMangoldt (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- Explicit definition of `Nat.primeVonMangoldt`. -/
theorem primeVonMangoldt_def (n : ℕ) : primeVonMangoldt n = if n.Prime then Real.log n else 0 := rfl

/-- On primes, `Nat.primeVonMangoldt` equals `Real.log`. -/
@[simp, grind =]
theorem primeVonMangoldt_of_prime {n : ℕ} (hn : n.Prime) :
    primeVonMangoldt n = Real.log n := by simp [primeVonMangoldt_def, hn]

/-- On non-primes, `Nat.primeVonMangoldt` vanishes. -/
@[grind =]
theorem primeVonMangoldt_of_not_prime {n : ℕ} (hn : ¬ n.Prime) :
    primeVonMangoldt n = 0 := by simp [primeVonMangoldt_def, hn]

/-- At $0$, `Nat.primeVonMangoldt` vanishes. -/
@[simp, grind =] theorem primeVonMangoldt_zero : primeVonMangoldt 0 = 0 :=
  primeVonMangoldt_of_not_prime Nat.not_prime_zero

/-- At $1$, `Nat.primeVonMangoldt` vanishes. -/
@[simp, grind =] theorem primeVonMangoldt_one : primeVonMangoldt 1 = 0 :=
  primeVonMangoldt_of_not_prime Nat.not_prime_one

/-- For every $n \in \mathbb{N}$, $0 \le \Lambda'(n)$. -/
theorem primeVonMangoldt_nonneg (n : ℕ) : 0 ≤ primeVonMangoldt n := by
  by_cases hp : n.Prime
  · rw [primeVonMangoldt_of_prime hp]; exact (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).le
  · rw [primeVonMangoldt_of_not_prime hp]

/-- $\Lambda'(n) > 0$ if and only if $n$ is prime. -/
theorem primeVonMangoldt_pos_iff {n : ℕ} : 0 < primeVonMangoldt n ↔ n.Prime := by
  by_cases hp : n.Prime
  · simp only [hp, primeVonMangoldt_of_prime, iff_true]
    exact Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  · simp only [hp, not_false_eq_true, primeVonMangoldt_of_not_prime, lt_irrefl]

/-- For every $n \in \mathbb{N}$, $\Lambda'(n) \le \Lambda(n)$. -/
theorem primeVonMangoldt_le_vonMangoldt (n : ℕ) :
    primeVonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hp : n.Prime
  · rw [primeVonMangoldt_of_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [primeVonMangoldt_of_not_prime hp]; exact ArithmeticFunction.vonMangoldt_nonneg

/-- For every $n \in \mathbb{N}$ with $1 \le n$, $\Lambda'(n) \le \log n$. -/
theorem primeVonMangoldt_le_log {n : ℕ} (hn : 1 ≤ n) : primeVonMangoldt n ≤ Real.log n := by
  by_cases hp : n.Prime
  · rw [primeVonMangoldt_of_prime hp]
  · rw [primeVonMangoldt_of_not_prime hp]; exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

/-- For natural numbers $n \le M$ with $1 \le M$, $\Lambda'(n) \le \log M$. -/
theorem primeVonMangoldt_le_log_of_le {n M : ℕ} (hM : 1 ≤ M) (h : n ≤ M) :
    primeVonMangoldt n ≤ Real.log M := by
  by_cases hp : n.Prime
  · rw [primeVonMangoldt_of_prime hp]
    exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr h)
  · rw [primeVonMangoldt_of_not_prime hp]; exact Real.log_nonneg (Nat.one_le_cast.mpr hM)

/-- Truncated Möbius sieve divisor sum
$S_{R,\chi}(n) = \sum_{m \mid n} \mu(m)\,\chi(\log m / \log R)$ (equal to $0$ at $n = 0$ since
`0.divisors = ∅`). -/
noncomputable def sieveDivisorSum (R : ℕ) (χ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℝ) * χ (Real.log m / Real.log R)

/-- Explicit definition of `Nat.sieveDivisorSum`. -/
theorem sieveDivisorSum_def (R : ℕ) (χ : ℝ → ℝ) (n : ℕ) :
    sieveDivisorSum R χ n =
      ∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℝ) * χ (Real.log m / Real.log R) := rfl

/-- At $0$, `Nat.sieveDivisorSum` vanishes. -/
@[simp, grind =] theorem sieveDivisorSum_zero (R : ℕ) (χ : ℝ → ℝ) : sieveDivisorSum R χ 0 = 0 := by
  simp [sieveDivisorSum_def]

/-- At $1$, `Nat.sieveDivisorSum` evaluates to $\chi(0)$. -/
@[simp, grind =] theorem sieveDivisorSum_one (R : ℕ) (χ : ℝ → ℝ) : sieveDivisorSum R χ 1 = χ 0 := by
  simp [sieveDivisorSum_def]

/-- If $n$ is prime with $2 \le R < n$ and $\chi(t) = 0$ for all $t > 1$, then
$S_{R,\chi}(n) = \chi(0)$. -/
theorem sieveDivisorSum_eq_apply_zero_of_prime {R n : ℕ} {χ : ℝ → ℝ}
    (hn : n.Prime) (hR : 2 ≤ R) (hRn : R < n) (hχ : ∀ t : ℝ, 1 < t → χ t = 0) :
    sieveDivisorSum R χ n = χ 0 := by
  have hR1 : 1 < R := by omega
  rw [sieveDivisorSum_def, hn.divisors, Finset.sum_pair hn.one_lt.ne]
  have hlogR_pos : 0 < Real.log R := Real.log_pos (Nat.one_lt_cast.mpr hR1)
  have hgt : 1 < Real.log n / Real.log R := by
    rw [one_lt_div hlogR_pos]
    exact Real.log_lt_log (Nat.cast_pos.mpr (zero_lt_one.trans hR1)) (Nat.cast_lt.mpr hRn)
  rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, Real.log_one,
    zero_div, hχ _ hgt, mul_zero, add_zero]

end Nat

/-! ### $W$-Tricked von Mangoldt Function and Goldston–Yıldırım Sieve Majorant -/

namespace ZMod

/-- Normalized $W$-tricked von Mangoldt function $\Lambda'_{b,W,N,R}(x)$ on `ZMod N` (`[NeZero N]`),
equal to $\frac{\varphi(W)}{W}\,\Lambda'(W\,\mathrm{val}(x) + b)$ if $R \le \mathrm{val}(x)$ and
$0$ otherwise. -/
noncomputable def wTrickedVonMangoldt (W N R b : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  let v : Fin N := ⟨x.val, ZMod.val_lt x⟩
  if R ≤ v.val then ((W.totient : ℝ) / (W : ℝ)) * Nat.primeVonMangoldt (W * v.val + b) else 0

/-- Explicit definition of `ZMod.wTrickedVonMangoldt`. -/
theorem wTrickedVonMangoldt_def (W N R b : ℕ) [NeZero N] (x : ZMod N) :
    wTrickedVonMangoldt W N R b x =
      if R ≤ x.val then ((W.totient : ℝ) / (W : ℝ)) * Nat.primeVonMangoldt (W * x.val + b)
      else 0 := rfl

/-- Evaluation of `ZMod.wTrickedVonMangoldt` when $R \le x.\mathrm{val}$. -/
@[simp, grind =]
theorem wTrickedVonMangoldt_of_le {W N R b : ℕ} [NeZero N] {x : ZMod N} (hx : R ≤ x.val) :
    wTrickedVonMangoldt W N R b x =
      ((W.totient : ℝ) / (W : ℝ)) * Nat.primeVonMangoldt (W * x.val + b) := by
  simp [wTrickedVonMangoldt_def, hx]

/-- Vanishing of `ZMod.wTrickedVonMangoldt` when $x.\mathrm{val} < R$. -/
@[simp, grind =]
theorem wTrickedVonMangoldt_of_lt {W N R b : ℕ} [NeZero N] {x : ZMod N} (hx : x.val < R) :
    wTrickedVonMangoldt W N R b x = 0 := by
  simp [wTrickedVonMangoldt_def, not_le.mpr hx]

/-- For $1 \le W$ and `[NeZero N]`, $0 \le \Lambda'_{b,W,N,R}(x)$ for every
$x \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem wTrickedVonMangoldt_nonneg {W N : ℕ} [NeZero N] (hW : 1 ≤ W) (R b : ℕ) (x : ZMod N) :
    0 ≤ wTrickedVonMangoldt W N R b x := by
  rw [wTrickedVonMangoldt_def]; split_ifs
  · have htot_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
    exact mul_nonneg htot_pos.le (Nat.primeVonMangoldt_nonneg _)
  · exact le_rfl

/-- For $1 \le W$ and `[NeZero N]`, $\Lambda'_{b,W,N,R}(x) > 0$ if and only if
$R \le \mathrm{val}(x)$ and $W\,\mathrm{val}(x) + b$ is prime. -/
theorem wTrickedVonMangoldt_pos_iff {W N R b : ℕ} [NeZero N] (hW : 1 ≤ W) (x : ZMod N) :
    0 < wTrickedVonMangoldt W N R b x ↔ R ≤ x.val ∧ (W * x.val + b).Prime := by
  rw [wTrickedVonMangoldt_def]
  have hfac_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  split_ifs with hx
  · simp only [hx, true_and, mul_pos_iff_of_pos_left hfac_pos, Nat.primeVonMangoldt_pos_iff]
  · simp only [hx, false_and, lt_irrefl]

/-- Goldston–Yıldırım / Tao–Ziegler sieve majorant on `ZMod N` (`[NeZero N]`):
$\nu_{b,W,R,\chi}(x) = \frac{\varphi(W)}{W}(\log R)\,S_{R,\chi}(W\,\mathrm{val}(x) + b)^2$. -/
noncomputable def sieveMajorant (W N R b : ℕ) [NeZero N] (χ : ℝ → ℝ) (x : ZMod N) : ℝ :=
  let v : Fin N := ⟨x.val, ZMod.val_lt x⟩
  ((W.totient : ℝ) / (W : ℝ)) * Real.log R * (Nat.sieveDivisorSum R χ (W * v.val + b)) ^ 2

/-- Pointwise evaluation of `ZMod.sieveMajorant`. -/
@[simp, grind =]
theorem sieveMajorant_apply (W N R b : ℕ) [NeZero N] (χ : ℝ → ℝ) (x : ZMod N) :
    sieveMajorant W N R b χ x =
      ((W.totient : ℝ) / (W : ℝ)) * Real.log R *
        (Nat.sieveDivisorSum R χ (W * x.val + b)) ^ 2 := rfl

/-- For $1 \le W$, $2 \le R$, and `[NeZero N]`, $0 \le \nu_{b,W,R,\chi}(x)$. -/
theorem sieveMajorant_nonneg {W N R : ℕ} [NeZero N] (hW : 1 ≤ W) (hR : 2 ≤ R) (b : ℕ)
    (χ : ℝ → ℝ) (x : ZMod N) : 0 ≤ sieveMajorant W N R b χ x := by
  rw [sieveMajorant_apply]
  have htot_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  have hlog_pos : 0 < Real.log R := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  exact mul_nonneg (mul_pos htot_pos hlog_pos).le (sq_nonneg _)

/-- When $W\,\mathrm{val}(x) + b$ is prime with $2 \le R < W\,\mathrm{val}(x) + b$ and $\chi(t) = 0$
for all $t > 1$, $\nu_{b,W,R,\chi}(x) = \frac{\varphi(W)}{W}(\log R)\,\chi(0)^2$. -/
theorem sieveMajorant_eq_of_prime {W N R b : ℕ} [NeZero N] {χ : ℝ → ℝ} {x : ZMod N}
    (hp : (W * x.val + b).Prime) (hR : 2 ≤ R) (hRx : R < W * x.val + b)
    (hχ : ∀ t : ℝ, 1 < t → χ t = 0) :
    sieveMajorant W N R b χ x = ((W.totient : ℝ) / (W : ℝ)) * Real.log R * (χ 0) ^ 2 := by
  rw [sieveMajorant_apply, Nat.sieveDivisorSum_eq_apply_zero_of_prime hp hR hRx hχ]

/-- Unconditional pointwise enveloping bound: for `[NeZero N]`, $1 \le W$, $1 \le b$, $2 \le R$,
$\chi(0) \ne 0$, and $\chi(t) = 0$ for all $t > 1$,
$\Lambda'_{b,W,N,R}(x) \le \frac{\log(W N + b)}{\chi(0)^2 \log R}\,\nu_{b,W,R,\chi}(x)$. -/
theorem wTrickedVonMangoldt_le_sieveMajorant {W N R b : ℕ} [NeZero N] {χ : ℝ → ℝ}
    (hW : 1 ≤ W) (hb : 1 ≤ b) (hR : 2 ≤ R) (hχ0 : χ 0 ≠ 0) (hχ : ∀ t : ℝ, 1 < t → χ t = 0)
    (x : ZMod N) :
    wTrickedVonMangoldt W N R b x ≤
      (Real.log ((W * N + b : ℕ) : ℝ) / ((χ 0) ^ 2 * Real.log R)) *
        sieveMajorant W N R b χ x := by
  have hlogR_pos : 0 < Real.log R := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hχ0_sq_pos : 0 < (χ 0) ^ 2 := sq_pos_of_ne_zero hχ0
  have hlogWNb_nonneg : 0 ≤ Real.log ((W * N + b : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hcoeff_nonneg : 0 ≤ Real.log ((W * N + b : ℕ) : ℝ) / ((χ 0) ^ 2 * Real.log R) :=
    div_nonneg hlogWNb_nonneg (mul_pos hχ0_sq_pos hlogR_pos).le
  rw [wTrickedVonMangoldt_def]; split_ifs with hx
  · by_cases hp : (W * x.val + b).Prime
    · have hRx : R < W * x.val + b := by nlinarith [hx]
      have hxN : W * x.val + b ≤ W * N + b := by nlinarith [ZMod.val_lt x]
      rw [Nat.primeVonMangoldt_of_prime hp, sieveMajorant_eq_of_prime hp hR hRx hχ]
      have hlog_le : Real.log ((W * x.val + b : ℕ) : ℝ) ≤ Real.log ((W * N + b : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hxN)
      have htot_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
      have hcancel :
          (Real.log ((W * N + b : ℕ) : ℝ) / ((χ 0) ^ 2 * Real.log R)) *
              (((W.totient : ℝ) / (W : ℝ)) * Real.log R * (χ 0) ^ 2) =
            ((W.totient : ℝ) / (W : ℝ)) * Real.log ((W * N + b : ℕ) : ℝ) := by
        have h1 : Real.log R ≠ 0 := hlogR_pos.ne'
        have h2 : (χ 0) ^ 2 ≠ 0 := hχ0_sq_pos.ne'
        field_simp
      rw [hcancel]; exact mul_le_mul_of_nonneg_left hlog_le htot_pos.le
    · rw [Nat.primeVonMangoldt_of_not_prime hp, mul_zero]
      exact mul_nonneg hcoeff_nonneg (sieveMajorant_nonneg hW hR b χ x)
  · exact mul_nonneg hcoeff_nonneg (sieveMajorant_nonneg hW hR b χ x)

/-- Power-cutoff pointwise enveloping bound: when $1 < N$, $0 < \kappa$, and $N^\kappa \le R$ (which
automatically forces $R \ge 2$),
$\Lambda'_{b,W,N,R}(x) \le \frac{\log(W N + b)}{\kappa\,\chi(0)^2 \log N}\,\nu_{b,W,R,\chi}(x)$. -/
theorem wTrickedVonMangoldt_le_sieveMajorant_of_rpow_le {W N R b : ℕ} [NeZero N] {κ : ℝ}
    {χ : ℝ → ℝ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hN : 1 < N) (hκ : 0 < κ)
    (hRN : (N : ℝ) ^ κ ≤ (R : ℝ)) (hχ0 : χ 0 ≠ 0) (hχ : ∀ t : ℝ, 1 < t → χ t = 0)
    (x : ZMod N) :
    wTrickedVonMangoldt W N R b x ≤
      (Real.log ((W * N + b : ℕ) : ℝ) / (κ * (χ 0) ^ 2 * Real.log N)) *
        sieveMajorant W N R b χ x := by
  have hN_real : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hR : 2 ≤ R := by
    have : 1 < R := Nat.one_lt_cast.mp ((Real.one_lt_rpow hN_real hκ).trans_le hRN)
    omega
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_real
  have hχ0_sq_pos : 0 < (χ 0) ^ 2 := sq_pos_of_ne_zero hχ0
  have hlogR_ge : κ * Real.log N ≤ Real.log R := by
    have hposN : 0 < (N : ℝ) := zero_lt_one.trans hN_real
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hposN κ) hRN
    rwa [Real.log_rpow hposN] at h1
  have hlogWNb_nonneg : 0 ≤ Real.log ((W * N + b : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hdiv_le :
      Real.log ((W * N + b : ℕ) : ℝ) / ((χ 0) ^ 2 * Real.log R) ≤
        Real.log ((W * N + b : ℕ) : ℝ) / (κ * (χ 0) ^ 2 * Real.log N) :=
    div_le_div_of_nonneg_left hlogWNb_nonneg (by positivity) (by nlinarith)
  exact (wTrickedVonMangoldt_le_sieveMajorant hW hb hR hχ0 hχ x).trans
    (mul_le_mul_of_nonneg_right hdiv_le (sieveMajorant_nonneg hW hR b χ x))

/-- Scale-uniform pointwise enveloping bound: when $1 < N$, $0 < \kappa$, $N^\kappa \le R$, and
$W N + b \le N^2$,
$\Lambda'_{b,W,N,R}(x) \le \frac{2}{\kappa\,\chi(0)^2}\,\nu_{b,W,R,\chi}(x)$. -/
theorem wTrickedVonMangoldt_le_two_div_mul_sieveMajorant {W N R b : ℕ} [NeZero N] {κ : ℝ}
    {χ : ℝ → ℝ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hN : 1 < N) (hκ : 0 < κ)
    (hRN : (N : ℝ) ^ κ ≤ (R : ℝ)) (hWNb : W * N + b ≤ N ^ 2)
    (hχ0 : χ 0 ≠ 0) (hχ : ∀ t : ℝ, 1 < t → χ t = 0) (x : ZMod N) :
    wTrickedVonMangoldt W N R b x ≤
      (2 / (κ * (χ 0) ^ 2)) * sieveMajorant W N R b χ x := by
  have hN_real : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hR : 2 ≤ R := by
    have : 1 < R := Nat.one_lt_cast.mp ((Real.one_lt_rpow hN_real hκ).trans_le hRN)
    omega
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_real
  have hχ0_sq_pos : 0 < (χ 0) ^ 2 := sq_pos_of_ne_zero hχ0
  have hκχ : 0 < κ * (χ 0) ^ 2 := mul_pos hκ hχ0_sq_pos
  have hlog_le : Real.log ((W * N + b : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have h1 : Real.log ((W * N + b : ℕ) : ℝ) ≤ Real.log ((N ^ 2 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hWNb)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_two] at h1
  have hdiv_le :
      Real.log ((W * N + b : ℕ) : ℝ) / (κ * (χ 0) ^ 2 * Real.log N) ≤
        2 / (κ * (χ 0) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (wTrickedVonMangoldt_le_sieveMajorant_of_rpow_le hW hb hN hκ hRN hχ0 hχ x).trans
    (mul_le_mul_of_nonneg_right hdiv_le (sieveMajorant_nonneg hW hR b χ x))

/-- Active-locus joint satisfiability witness on a nontrivial cyclic group `ZMod N` with
$0 < \kappa < 1$, $N^\kappa \le R < N$, $W N + b \le N^2$, and $0 < \Lambda'_{b,W,N,R}(x)$. -/
theorem exists_pos_wTrickedVonMangoldt_and_rpow_le :
    ∃ (W N R b : ℕ) (_ : NeZero N) (_ : Nontrivial (ZMod N)) (κ : ℝ) (χ : ℝ → ℝ) (x : ZMod N),
      1 ≤ W ∧ 1 ≤ b ∧ 1 < N ∧ 2 ≤ R ∧ 0 < κ ∧ κ < 1 ∧ (N : ℝ) ^ κ ≤ (R : ℝ) ∧
        W * N + b ≤ N ^ 2 ∧ χ 0 ≠ 0 ∧ (∀ t : ℝ, 1 < t → χ t = 0) ∧
        0 < wTrickedVonMangoldt W N R b x := by
  refine ⟨2, 8, 2, 1, inferInstance, ZMod.nontrivial_iff.mpr (by decide), 1 / 3,
    fun t ↦ if t ≤ 1 then 1 else 0, ((3 : ℕ) : ZMod 8),
    by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_,
    by decide, by norm_num, ?_, ?_⟩
  · have h8 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_mul (by norm_num)]; norm_num
  · intro t ht; dsimp only; split_ifs with hle
    · linarith
    · rfl
  · rw [wTrickedVonMangoldt_pos_iff (by decide), ZMod.val_natCast_of_lt (by decide)]
    exact ⟨by decide, by decide⟩

/-- Negative witness on the nontrivial group `ZMod 8`: at $x = 0 < R = 2$,
$\Lambda'_{1,2,8,2}(0) = 0$ is not strictly positive. -/
theorem not_pos_wTrickedVonMangoldt_zero :
    ¬ 0 < wTrickedVonMangoldt 2 8 2 1 (0 : ZMod 8) := by
  rw [wTrickedVonMangoldt_of_lt (by decide)]; exact lt_irrefl 0

end ZMod

/-! ### Short-Interval Prime Variance and Cauchy–Schwarz Correlation Reduction -/

namespace Nat

/-- Normalized short-interval prime average
$A_{W,b,M_0}(n) = \frac{1}{M_0} \sum_{h=1}^{M_0} \frac{\varphi(W)}{W}\,\Lambda'(W(n + h) + b)$. -/
noncomputable def shortIntervalPrimeAvg (W b M₀ n : ℕ) : ℝ :=
  (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
    ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)

/-- Pointwise evaluation of `Nat.shortIntervalPrimeAvg`. -/
@[simp, grind =]
theorem shortIntervalPrimeAvg_apply (W b M₀ n : ℕ) :
    shortIntervalPrimeAvg W b M₀ n =
      (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
        ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b) := rfl

/-- Short-interval prime variance over $n \in [1, N] \cap \mathbb{N}$:
$V_{N,M_0,W,b} = \frac{1}{N} \sum_{n=1}^N (A_{W,b,M_0}(n) - 1)^2$. -/
noncomputable def shortIntervalPrimeVar (N M₀ W b : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2

/-- Pointwise evaluation of `Nat.shortIntervalPrimeVar`. -/
@[simp, grind =]
theorem shortIntervalPrimeVar_apply (N M₀ W b : ℕ) :
    shortIntervalPrimeVar N M₀ W b =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2 := rfl

/-- Weighted short-interval correlation with $g : \mathbb{N} \to \mathbb{R}$:
$C_{N,M_0,W,b}(g) = \frac{1}{N} \sum_{n=1}^N (A_{W,b,M_0}(n) - 1)\,g(n)$. -/
noncomputable def shortIntervalPrimeCorr (N M₀ W b : ℕ) (g : ℕ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) * g n

/-- Pointwise evaluation of `Nat.shortIntervalPrimeCorr`. -/
@[simp, grind =]
theorem shortIntervalPrimeCorr_apply (N M₀ W b : ℕ) (g : ℕ → ℝ) :
    shortIntervalPrimeCorr N M₀ W b g =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) * g n := rfl

/-- For $1 \le W$ and $1 \le M_0$, $0 \le A_{W,b,M_0}(n)$. -/
theorem shortIntervalPrimeAvg_nonneg {W M₀ : ℕ} (hW : 1 ≤ W) (hM₀ : 1 ≤ M₀) (b n : ℕ) :
    0 ≤ shortIntervalPrimeAvg W b M₀ n := by
  rw [shortIntervalPrimeAvg_apply]
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) / (W : ℝ) :=
    _root_.div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  exact mul_nonneg (inv_pos.mpr hM₀_pos).le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg htot_pos.le (primeVonMangoldt_nonneg _))

/-- For $1 \le N$, $0 \le V_{N,M_0,W,b}$. -/
theorem shortIntervalPrimeVar_nonneg {N : ℕ} (hN : 1 ≤ N) (M₀ W b : ℕ) :
    0 ≤ shortIntervalPrimeVar N M₀ W b := by
  rw [shortIntervalPrimeVar_apply]
  exact mul_nonneg (inv_pos.mpr (Nat.cast_pos.mpr hN)).le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Second-moment expansion of short-interval prime variance: for $1 \le N$,
$V_{N,M_0,W,b} = \frac{1}{N} \sum_{n=1}^N A_{W,b,M_0}(n)^2
  - \frac{2}{N} \sum_{n=1}^N A_{W,b,M_0}(n) + 1$. -/
theorem shortIntervalPrimeVar_eq_second_moment {N : ℕ} (hN : 1 ≤ N) (M₀ W b : ℕ) :
    shortIntervalPrimeVar N M₀ W b =
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n) ^ 2) -
        2 * (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, shortIntervalPrimeAvg W b M₀ n) + 1 := by
  rw [shortIntervalPrimeVar_apply]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2 =
        (shortIntervalPrimeAvg W b M₀ n) ^ 2 - 2 * shortIntervalPrimeAvg W b M₀ n + 1 :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp

/-- For $1 \le N$, $1 \le M_0$, and $1 \le W$,
$V_{N,M_0,W,b} \le \frac{1}{N} \sum_{n=1}^N A_{W,b,M_0}(n)^2 + 1$. -/
theorem shortIntervalPrimeVar_le_second_moment_add_one {N M₀ W : ℕ}
    (hN : 1 ≤ N) (hM₀ : 1 ≤ M₀) (hW : 1 ≤ W) (b : ℕ) :
    shortIntervalPrimeVar N M₀ W b ≤
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n) ^ 2) + 1 := by
  rw [shortIntervalPrimeVar_eq_second_moment hN M₀ W b]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmean_nonneg :
      0 ≤ 2 * (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, shortIntervalPrimeAvg W b M₀ n) :=
    mul_nonneg (mul_pos zero_lt_two (inv_pos.mpr hN_pos)).le
      (Finset.sum_nonneg fun n _ ↦ shortIntervalPrimeAvg_nonneg hW hM₀ b n)
  linarith

/-- Short-interval Cauchy–Schwarz inequality: for $1 \le M_0$,
$A_{W,b,M_0}(n)^2 \le
  \frac{1}{M_0} \sum_{h=1}^{M_0} (\frac{\varphi(W)}{W}\,\Lambda'(W(n + h) + b))^2$. -/
theorem sq_shortIntervalPrimeAvg_le {W b M₀ : ℕ} (hM₀ : 1 ≤ M₀) (n : ℕ) :
    (shortIntervalPrimeAvg W b M₀ n) ^ 2 ≤
      (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
        (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2 := by
  rw [shortIntervalPrimeAvg_apply]
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M₀)
    (fun h ↦ ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b))
    (fun _ ↦ (1 : ℝ))
  have hcs' :
      (∑ h ∈ Finset.Icc 1 M₀,
          ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2 ≤
        (∑ h ∈ Finset.Icc 1 M₀,
          (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2) * (M₀ : ℝ) := by
    simpa only [one_pow, mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul] using hcs
  calc
    ((M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
        ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2
      = ((M₀ : ℝ)⁻¹) ^ 2 *
          (∑ h ∈ Finset.Icc 1 M₀,
            ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2 :=
        mul_pow _ _ 2
    _ ≤ ((M₀ : ℝ)⁻¹) ^ 2 *
          ((∑ h ∈ Finset.Icc 1 M₀,
            (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2) *
            (M₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
    _ = (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
          (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2 := by
        field_simp

private lemma sq_totient_div_mul_primeVonMangoldt_le_sieveMajorant {W K R b m : ℕ} [NeZero K]
    {χ : ℝ → ℝ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hR : 2 ≤ R) (hmK : m < K) (hχ0 : χ 0 ≠ 0)
    (hχ : ∀ t : ℝ, 1 < t → χ t = 0) :
    (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b)) ^ 2 ≤
      (if m < R then (Real.log ((W * K + b : ℕ) : ℝ)) ^ 2 else 0) +
        ((Real.log ((W * K + b : ℕ) : ℝ)) ^ 2 / ((χ 0) ^ 2 * Real.log R)) *
          ZMod.sieveMajorant W K R b χ ((m : ℕ) : ZMod K) := by
  set L : ℝ := Real.log ((W * K + b : ℕ) : ℝ)
  have hWKb : 1 ≤ W * K + b := by omega
  have hL_nonneg : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr hWKb)
  have hlogR_pos : 0 < Real.log R := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hχ0_sq_pos : 0 < (χ 0) ^ 2 := sq_pos_of_ne_zero hχ0
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) / (W : ℝ) :=
    _root_.div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) hW_pos
  have htot_le_one : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le W)) hW_pos.le
  have hterm_nonneg : 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b) :=
    mul_nonneg htot_pos.le (primeVonMangoldt_nonneg _)
  have hm_le : W * m + b ≤ W * K + b := by nlinarith
  have hterm_le_L : ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b) ≤ L := by
    simpa only [one_mul] using mul_le_mul htot_le_one
      (primeVonMangoldt_le_log_of_le hWKb hm_le) (primeVonMangoldt_nonneg _) zero_le_one
  split_ifs with hmR
  · have hsq_le : (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ hterm_nonneg hterm_le_L 2
    have hmaj_nonneg :
        0 ≤ (L ^ 2 / ((χ 0) ^ 2 * Real.log R)) * ZMod.sieveMajorant W K R b χ ((m : ℕ) : ZMod K) :=
      mul_nonneg (div_nonneg (sq_nonneg L) (mul_pos hχ0_sq_pos hlogR_pos).le)
        (ZMod.sieveMajorant_nonneg hW hR b χ _)
    linarith
  · rw [zero_add]
    have hRm : R ≤ m := Nat.le_of_not_lt hmR
    have hval : ((m : ℕ) : ZMod K).val = m := ZMod.val_natCast_of_lt hmK
    have hRm' : R ≤ ((m : ℕ) : ZMod K).val := hval.symm ▸ hRm
    have hw_eq :
        ((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b) =
          ZMod.wTrickedVonMangoldt W K R b ((m : ℕ) : ZMod K) := by
      rw [ZMod.wTrickedVonMangoldt_of_le hRm', hval]
    have henv :=
      ZMod.wTrickedVonMangoldt_le_sieveMajorant (N := K) hW hb hR hχ0 hχ ((m : ℕ) : ZMod K)
    rw [← hw_eq] at henv
    calc
      (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b)) ^ 2
        = (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b)) *
            (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * m + b)) := sq _
      _ ≤ L * ((L / ((χ 0) ^ 2 * Real.log R)) * ZMod.sieveMajorant W K R b χ ((m : ℕ) : ZMod K)) :=
          mul_le_mul hterm_le_L henv hterm_nonneg hL_nonneg
      _ = (L ^ 2 / ((χ 0) ^ 2 * Real.log R)) * ZMod.sieveMajorant W K R b χ ((m : ℕ) : ZMod K) := by
          ring

/-- Enveloping sieve-majorant upper bound on short-interval prime variance: for $1 \le N$,
$1 \le M_0$, $1 \le W$, $1 \le b$, $2 \le R$, $N + M_0 < K$ (`[NeZero K]`), $\chi(0) \ne 0$, and
$\chi(t) = 0$ for all $t > 1$,
$V_{N,M_0,W,b} \le 1 + \frac{R(\log(W K + b))^2}{N}
  + \frac{(\log(W K + b))^2}{\chi(0)^2 \log R} \cdot \frac{1}{N M_0}
    \sum_{n=1}^N \sum_{h=1}^{M_0} \nu_{b,W,R,\chi}(n + h \bmod K).$ -/
theorem shortIntervalPrimeVar_le_sieveMajorant {N M₀ W b R K : ℕ} [NeZero K] {χ : ℝ → ℝ}
    (hN : 1 ≤ N) (hM₀ : 1 ≤ M₀) (hW : 1 ≤ W) (hb : 1 ≤ b) (hR : 2 ≤ R) (hK : N + M₀ < K)
    (hχ0 : χ 0 ≠ 0) (hχ : ∀ t : ℝ, 1 < t → χ t = 0) :
    shortIntervalPrimeVar N M₀ W b ≤
      1 + (R : ℝ) * (Real.log ((W * K + b : ℕ) : ℝ)) ^ 2 / (N : ℝ) +
        ((Real.log ((W * K + b : ℕ) : ℝ)) ^ 2 / ((χ 0) ^ 2 * Real.log R)) *
          ((N : ℝ)⁻¹ * (M₀ : ℝ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 M₀,
              ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by
  set L : ℝ := Real.log ((W * K + b : ℕ) : ℝ)
  set C : ℝ := L ^ 2 / ((χ 0) ^ 2 * Real.log R)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := hM₀_pos.ne'
  have havg_bound : ∀ n ∈ Finset.Icc 1 N,
      (shortIntervalPrimeAvg W b M₀ n) ^ 2 ≤
        (if n < R then L ^ 2 else 0) +
          C * ((M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
            ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    refine (sq_shortIntervalPrimeAvg_le hM₀ n).trans ?_
    have hinner :
        ∑ h ∈ Finset.Icc 1 M₀,
            (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2 ≤
          ∑ h ∈ Finset.Icc 1 M₀,
            ((if n < R then L ^ 2 else 0) +
              C * ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [Finset.mem_Icc] at hh
      have hpt :=
        sq_totient_div_mul_primeVonMangoldt_le_sieveMajorant hW hb hR (by omega : n + h < K) hχ0 hχ
      have hite_le : (if n + h < R then L ^ 2 else 0) ≤ (if n < R then L ^ 2 else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · exact sq_nonneg L
        · exact le_rfl
      linarith
    calc
      (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
          (((W.totient : ℝ) / (W : ℝ)) * primeVonMangoldt (W * (n + h) + b)) ^ 2
        ≤ (M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
            ((if n < R then L ^ 2 else 0) +
              C * ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) :=
          mul_le_mul_of_nonneg_left hinner (inv_pos.mpr hM₀_pos).le
      _ = (if n < R then L ^ 2 else 0) +
            C * ((M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
              ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum]; field_simp
  have hlow_sum :
      (∑ n ∈ Finset.Icc 1 N, if n < R then L ^ 2 else (0 : ℝ)) ≤ (R : ℝ) * L ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.Icc 1 N).filter (fun n ↦ n < R) ⊆ Finset.range R :=
      fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have hcard : (((Finset.Icc 1 N).filter (fun n ↦ n < R)).card : ℝ) ≤ (R : ℝ) := by
      simpa only [Finset.card_range] using
        (Nat.cast_le.mpr (Finset.card_le_card hsub) :
          (((Finset.Icc 1 N).filter (fun n ↦ n < R)).card : ℝ) ≤ ((Finset.range R).card : ℝ))
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg L)
  have hsum_bound :
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n) ^ 2) ≤
        (R : ℝ) * L ^ 2 / (N : ℝ) +
          C * ((N : ℝ)⁻¹ * (M₀ : ℝ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 M₀,
              ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by
    calc
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n) ^ 2)
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ((if n < R then L ^ 2 else 0) +
              C * ((M₀ : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 M₀,
                ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum havg_bound) (inv_pos.mpr hN_pos).le
      _ = (N : ℝ)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 N, if n < R then L ^ 2 else 0) +
              C * ((M₀ : ℝ)⁻¹ *
                ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 M₀,
                  ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (N : ℝ)⁻¹ *
            ((R : ℝ) * L ^ 2 +
              C * ((M₀ : ℝ)⁻¹ *
                ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 M₀,
                  ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K))) := by gcongr
      _ = (R : ℝ) * L ^ 2 / (N : ℝ) +
            C * ((N : ℝ)⁻¹ * (M₀ : ℝ)⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, ∑ h ∈ Finset.Icc 1 M₀,
                ZMod.sieveMajorant W K R b χ ((n + h : ℕ) : ZMod K)) := by ring
  linarith [shortIntervalPrimeVar_le_second_moment_add_one hN hM₀ hW b]

/-- Cauchy–Schwarz reduction to short-interval prime variance: for $1 \le N$, if $|g(n)| \le B$ on
$[1, N] \cap \mathbb{N}$, then $(C_{N,M_0,W,b}(g))^2 \le B^2\,V_{N,M_0,W,b}$. -/
theorem sq_shortIntervalPrimeCorr_le {N M₀ W b : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hN : 1 ≤ N) (hg : ∀ n ∈ Finset.Icc 1 N, |g n| ≤ B) :
    (shortIntervalPrimeCorr N M₀ W b g) ^ 2 ≤
      B ^ 2 * shortIntervalPrimeVar N M₀ W b := by
  rw [shortIntervalPrimeCorr_apply, shortIntervalPrimeVar_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun n ↦ shortIntervalPrimeAvg W b M₀ n - 1) g
  have hg_sq : (∑ n ∈ Finset.Icc 1 N, (g n) ^ 2) ≤ (N : ℝ) * B ^ 2 := by
    calc
      (∑ n ∈ Finset.Icc 1 N, (g n) ^ 2)
        ≤ ∑ _n ∈ Finset.Icc 1 N, B ^ 2 :=
          Finset.sum_le_sum fun n hn ↦ sq_abs (g n) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg n hn) 2
      _ = (N : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) * g n) ^ 2
      = ((N : ℝ)⁻¹) ^ 2 *
          (∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) * g n) ^ 2 :=
        mul_pow _ _ 2
    _ ≤ ((N : ℝ)⁻¹) ^ 2 *
          ((∑ n ∈ Finset.Icc 1 N, (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2) *
            ((N : ℝ) * B ^ 2)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hg_sq hsum_nonneg))
          (sq_nonneg _)
    _ = B ^ 2 * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (shortIntervalPrimeAvg W b M₀ n - 1) ^ 2) := by field_simp

/-- Square-root Cauchy–Schwarz correlation bound: for $1 \le N$ and $0 \le B$, if $|g(n)| \le B$ on
$[1, N] \cap \mathbb{N}$, then $|C_{N,M_0,W,b}(g)| \le B\,\sqrt{V_{N,M_0,W,b}}$. -/
theorem abs_shortIntervalPrimeCorr_le {N M₀ W b : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hg : ∀ n ∈ Finset.Icc 1 N, |g n| ≤ B) :
    |shortIntervalPrimeCorr N M₀ W b g| ≤
      B * Real.sqrt (shortIntervalPrimeVar N M₀ W b) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.sqrt_le_sqrt (sq_shortIntervalPrimeCorr_le hN hg)

end Nat
