module

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelMainTerm
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelSieve
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelMomentBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Two-Term Normal Order for Carmichael's Lambda Function

This module establishes the unconditional Erdős–Pomerance–Schmutz (1991) two-term normal asymptotic
for $\log(n / \lambda(n))$: for every $\varepsilon > 0$, the set of integers $n > e^e$ satisfying
$$\left|\log\frac{n}{\lambda(n)} - (\log\log n)\left(\log\log\log n - 1
  + \sum_{q\text{ prime}} \frac{\log q}{(q - 1)^2}\right)\right|
  \le (\log\log n)(\log\log\log n)^{-1 + \varepsilon}$$
has asymptotic natural density $1$.

## Proof Structure

For $N$ large, set $L_2 = \log\log N$, $L_3 = \log L_2$, $y_1 = L_2 / (4 \log L_3)$, and
$y_2 = L_2 L_3$. For every $1 \le n \le N$, the exact valuation decomposition
$$\log\frac{\varphi(n)}{\lambda(n)}
  = S(n) + R(n) + F_{>}(n) - \vartheta(y_2) + W_1(n) + W_0(n) - H(n)$$
combines:
1. Turán–Kubilius concentration for $S(n)$ around $\mu_S = L_2 \sum_{q \le y_2}
   \frac{q \log q}{(q - 1)^2} + O(L_3^2)$ (`CarmichaelMomentBounds`);
2. the sifted upper surrogate for $W_0(n)$ with mean $M_0 = \sum_{y_1 < q \le y_2}
   e^{-L_2 / (q - 1)} \log q + O(L_3^3)$ (`CarmichaelSieve`);
3. the deterministic main-term identity $M_S - \vartheta(y_2) + M_0 = L_2 (L_3 + A) + O(L_2 / L_3)$
   (`CarmichaelMainTerm`);
4. the five nonnegative $L^1$-negligible remainders ($R$, $F_{>}$, $W_1$, $H$, $\widetilde{W} -
   W_0$) bounded in `CarmichaelMomentBounds` and `CarmichaelSieve`.

## Main Results

- `PaperLib.ArithmeticFunction.hasAsymptoticDensity_abs_log_div_carmichael_sub_eps`.

## References

- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
-/

public section

open Filter Finset ProbabilityTheory
open scoped Asymptotics Topology

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

section PrivateHelpers

private lemma primeFactors_eq_primesLE_filter_dvd {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors = (Nat.primesLE N).filter (· ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpr, hdvd, _⟩
    exact ⟨⟨(Nat.le_of_dvd hn1 hdvd).trans hnN, hpr⟩, hdvd⟩
  · rintro ⟨⟨_, hpr⟩, hdvd⟩
    exact ⟨hpr, hdvd, by omega⟩

/-- Exact decomposition of $\log(\varphi(n)/\lambda(n))$ for $1 \le n \le N$ across cutoffs
$M_1 \le M_2 \le N$:
$$\log\frac{\varphi(n)}{\lambda(n)}
  = S(n) + R(n) + F_{>}(n) - \sum_{q \le M_2} \log q + W_1(n) + W_0(n) - H(n).$$ -/
private lemma decomp_log_totient_div_carmichael {N M₁ M₂ n : ℕ}
    (hM12 : M₁ ≤ M₂) (hM2N : M₂ ≤ N) (hn : n ∈ Icc 1 N) :
    let Q := Nat.primesLE M₂
    let Q₁ := Nat.primesLE M₁
    let Q₀ := Q.filter (fun q ↦ M₁ < q)
    let Q_gt := (Nat.primesLE N).filter (fun q ↦ M₂ < q)
    let c := fun p ↦ ∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)
    Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) =
      (∑ p ∈ Nat.primesLE N with p ∣ n, c p) +
      (∑ q ∈ Q, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ Q_gt,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) -
      (∑ q ∈ Q, Real.log (q : ℝ)) +
      (∑ q ∈ Q₁, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) +
      (∑ q ∈ Q₀, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
      (∑ q ∈ Q, (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
  dsimp only
  rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
  have hn0 : n ≠ 0 := by omega
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr hn1).ne'
  have hc0 : carmichael n ≠ 0 := (carmichael_pos hn0).ne'
  have hlog_eq : Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) =
      ∑ q ∈ Nat.primesLE N,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) := by
    rw [log_totient_div_carmichael_eq_sum_primeFactors hn0]
    have hsub : n.totient.primeFactors ⊆ Nat.primesLE N := fun q hq ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hle : q ≤ N :=
        (Nat.le_of_dvd (Nat.totient_pos.mpr hn1) (Nat.dvd_of_mem_primeFactors hq)).trans
          ((Nat.totient_le n).trans hnN)
      exact Nat.mem_primesLE.mpr ⟨hle, hpr⟩
    refine sum_subset hsub fun q _ hqnot ↦ ?_
    have h0 : n.totient.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization n.totient ▸ hqnot)
    simp [h0]
  have hsplit_N : Nat.primesLE N = Nat.primesLE M₂ ∪ (Nat.primesLE N).filter (fun q ↦ M₂ < q) := by
    ext q; simp only [mem_union, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hqN, hpr⟩
      by_cases h : q ≤ M₂
      · exact Or.inl ⟨h, hpr⟩
      · exact Or.inr ⟨⟨hqN, hpr⟩, by omega⟩
    · rintro (⟨h, hpr⟩ | ⟨⟨hqN, hpr⟩, _⟩)
      · exact ⟨h.trans hM2N, hpr⟩
      · exact ⟨hqN, hpr⟩
  have hdisj_N : Disjoint (Nat.primesLE M₂) ((Nat.primesLE N).filter (fun q ↦ M₂ < q)) := by
    rw [disjoint_left]; intro q hq1 hq2
    have := (Nat.mem_primesLE.mp hq1).1; have := (mem_filter.mp hq2).2; omega
  have hsplit_Q : Nat.primesLE M₂ =
      Nat.primesLE M₁ ∪ (Nat.primesLE M₂).filter (fun q ↦ M₁ < q) := by
    ext q; simp only [mem_union, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hqM, hpr⟩
      by_cases h : q ≤ M₁
      · exact Or.inl ⟨h, hpr⟩
      · exact Or.inr ⟨⟨hqM, hpr⟩, by omega⟩
    · rintro (⟨h, hpr⟩ | ⟨⟨hqM, hpr⟩, _⟩)
      · exact ⟨h.trans hM12, hpr⟩
      · exact ⟨hqM, hpr⟩
  have hdisj_Q : Disjoint (Nat.primesLE M₁) ((Nat.primesLE M₂).filter (fun q ↦ M₁ < q)) := by
    rw [disjoint_left]; intro q hq1 hq2
    have := (Nat.mem_primesLE.mp hq1).1; have := (mem_filter.mp hq2).2; omega
  have hS_eq : ∑ p ∈ Nat.primesLE N with p ∣ n,
        (∑ q ∈ Nat.primesLE M₂, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ Nat.primesLE M₂,
        (∑ p ∈ n.primeFactors, ((p - 1).factorization q : ℝ)) * Real.log (q : ℝ) := by
    rw [← primeFactors_eq_primesLE_filter_dvd hn1 hnN, sum_comm]
    exact sum_congr rfl fun q _ ↦ (sum_mul _ _ _).symm
  have hW_eq : (∑ q ∈ Nat.primesLE M₁, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) +
      (∑ q ∈ (Nat.primesLE M₂).filter (fun q ↦ M₁ < q),
        if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) =
      ∑ q ∈ Nat.primesLE M₂, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0 := by
    rw [← sum_union hdisj_Q, ← hsplit_Q]
  have hsmall_eq : ∑ q ∈ Nat.primesLE M₂,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) =
      (∑ q ∈ Nat.primesLE M₂,
        (∑ p ∈ n.primeFactors, ((p - 1).factorization q : ℝ)) * Real.log (q : ℝ)) +
      (∑ q ∈ Nat.primesLE M₂, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) -
      (∑ q ∈ Nat.primesLE M₂, Real.log (q : ℝ)) +
      (∑ q ∈ Nat.primesLE M₂, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
      (∑ q ∈ Nat.primesLE M₂,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    have hpr : q.Prime := (Nat.mem_primesLE.mp hq).2
    have hdvd_le : (carmichael n).factorization q ≤ n.totient.factorization q :=
      (Nat.factorization_le_iff_dvd hc0 hφ0).mpr (carmichael_dvd_totient n) q
    rw [Nat.cast_sub hdvd_le, Nat.factorization_totient hn0 q, Nat.cast_add, Nat.cast_sum]
    have hval_split : ((carmichael n).factorization q : ℝ) =
        1 - (if ¬ q ∣ carmichael n then (1 : ℝ) else 0) +
          (((carmichael n).factorization q - 1 : ℕ) : ℝ) := by
      have hiff : q ∣ carmichael n ↔ 1 ≤ (carmichael n).factorization q := by
        simpa [pow_one] using hpr.pow_dvd_iff_le_factorization hc0 (k := 1)
      by_cases hd : q ∣ carmichael n
      · have hge1 : 1 ≤ (carmichael n).factorization q := hiff.mp hd
        simp only [hd, not_true_eq_false, ↓reduceIte, sub_zero, Nat.cast_sub hge1, Nat.cast_one]
        ring
      · have h0 : (carmichael n).factorization q = 0 := by
          have : ¬ 1 ≤ (carmichael n).factorization q := fun h ↦ hd (hiff.mpr h)
          omega
        simp [hd, h0]
    rw [hval_split]
    by_cases hd : q ∣ carmichael n <;>
      simp only [hd, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  have hlhs : Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) =
      (∑ q ∈ Nat.primesLE M₂,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) +
      (∑ q ∈ (Nat.primesLE N).filter (fun q ↦ M₂ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) := by
    rw [hlog_eq]
    conv_lhs => rw [hsplit_N, sum_union hdisj_N]
  rw [hlhs, hS_eq, hsmall_eq]
  linarith [hW_eq]

private lemma abs_main_scale_shift_le {N n : ℕ} {A : ℝ}
    (hN_ee : Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ))
    (hsq_lt : (⌊Real.sqrt (N : ℝ)⌋₊ : ℕ) < n) (hnN : n ≤ N) :
    let L₂ := Real.log (Real.log (N : ℝ))
    let L₃ := Real.log L₂
    let l₂ := Real.log (Real.log (n : ℝ))
    let l₃ := Real.log l₂
    |L₂ * (L₃ + A) - l₂ * (l₃ + A)| ≤ L₃ + |A| + 2 := by
  dsimp only
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  set l₂ : ℝ := Real.log (Real.log (n : ℝ))
  set l₃ : ℝ := Real.log l₂
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := lt_trans (Real.exp_pos _) hN_ee
  have hsq_lt_n : Real.sqrt (N : ℝ) < (n : ℝ) :=
    (Nat.lt_floor_add_one (Real.sqrt (N : ℝ))).trans_le (by exact_mod_cast hsq_lt)
  have hn_gt_eee : Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) := lt_trans hN_ee hsq_lt_n
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_trans (Real.exp_pos _) (lt_of_lt_of_le hn_gt_eee hn_le_N)
  have hlogn_gt_ee : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_gt_eee
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos _) hlogn_gt_ee
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlogn_pos (Real.log_le_log (lt_trans (Real.exp_pos _) hn_gt_eee) hn_le_N)
  have hl2_gt_e : Real.exp 1 < l₂ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlogn_gt_ee
  have hl2_pos : 0 < l₂ := lt_trans (Real.exp_pos 1) hl2_gt_e
  have hl2_le_L2 : l₂ ≤ L₂ :=
    Real.log_le_log hlogn_pos (Real.log_le_log (lt_trans (Real.exp_pos _) hn_gt_eee) hn_le_N)
  have hL2_pos : 0 < L₂ := lt_of_lt_of_le hl2_pos hl2_le_L2
  have hl3_le_L3 : l₃ ≤ L₃ := Real.log_le_log hl2_pos hl2_le_L2
  have hL3_pos : 0 < L₃ := by
    have hl3_gt1 : 1 < l₃ := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl2_gt_e
    linarith
  have hlogn_gt : Real.log (N : ℝ) / 2 < Real.log (n : ℝ) := by
    have h1 := Real.log_lt_log hsq_pos hsq_lt_n
    rw [Real.log_sqrt hN_pos.le] at h1; exact h1
  have hL2_sub_l2 : L₂ - l₂ ≤ 1 := by
    have h1 : Real.log (Real.log (N : ℝ) / 2) < l₂ :=
      Real.log_lt_log (half_pos hlogN_pos) hlogn_gt
    rw [Real.log_div hlogN_pos.ne' two_ne_zero] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    linarith
  have hL3_sub_l3 : L₃ - l₃ ≤ (L₂ - l₂) / l₂ := by
    have h1 : L₃ - l₃ = Real.log (L₂ / l₂) := (Real.log_div hL2_pos.ne' hl2_pos.ne').symm
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (div_pos hL2_pos hl2_pos)).trans_eq
      (by field_simp [hl2_pos.ne'])
  have hterm2 : l₂ * (L₃ - l₃) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL3_sub_l3 hl2_pos.le
    rw [mul_div_cancel₀ _ hl2_pos.ne'] at this
    linarith
  have hid : L₂ * (L₃ + A) - l₂ * (l₃ + A) = (L₂ - l₂) * (L₃ + A) + l₂ * (L₃ - l₃) := by ring
  rw [hid]
  have h1 : |(L₂ - l₂) * (L₃ + A)| ≤ L₃ + |A| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (L₂ - l₂) * |L₃ + A|
        ≤ 1 * |L₃ + A| := mul_le_mul_of_nonneg_right hL2_sub_l2 (abs_nonneg _)
      _ = |L₃ + A| := one_mul _
      _ ≤ |L₃| + |A| := abs_add_le L₃ A
      _ = L₃ + |A| := by rw [abs_of_pos hL3_pos]
  have h2 : |l₂ * (L₃ - l₃)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hl2_pos.le (by linarith))]; exact hterm2
  calc |(L₂ - l₂) * (L₃ + A) + l₂ * (L₃ - l₃)|
      ≤ |(L₂ - l₂) * (L₃ + A)| + |l₂ * (L₃ - l₃)| := abs_add_le _ _
    _ ≤ (L₃ + |A|) + 1 := _root_.add_le_add h1 h2
    _ ≤ L₃ + |A| + 2 := by linarith

private lemma eps_pointwise_good_bound {N n : ℕ} {ε' C₁ C₃ C₄ A μs T L₂ L₃ y₁ y₂ : ℝ}
    {Wt : ℕ → ℝ}
    (hL2_def : L₂ = Real.log (Real.log (N : ℝ)))
    (hL3_def : L₃ = Real.log L₂)
    (hε'_half : ε' ≤ 1 / 2)
    (hN_sq : Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ))
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hNee : Real.exp (Real.exp 1) < (N : ℝ))
    (hL2_ge4 : 4 ≤ L₂)
    (hL3_pos : 0 < L₃)
    (hM12 : ⌊y₁⌋₊ ≤ ⌊y₂⌋₊)
    (hM2N : ⌊y₂⌋₊ ≤ N)
    (hT_def : T = (1 / 2 : ℝ) * L₂ * L₃ ^ (-1 + ε'))
    (hnIcc : n ∈ Icc 1 N)
    (hgt_sq : ⌊Real.sqrt (N : ℝ)⌋₊ < n)
    (hW0_le_Wt :
      (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
        if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤ Wt n)
    (hmean_bd :
      |(∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
        L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
          (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)| ≤ C₄ * L₃ ^ 2)
    (hmain_bd :
      |L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
        Chebyshev.theta y₂ +
        (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
        L₂ * (L₃ + A)| ≤ C₁ * (L₂ / L₃))
    (hμs_sub_M0 :
      |μs - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
        Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)| ≤ C₃ * L₃ ^ 3)
    (hdet_le : (L₃ + 11) + (L₃ + |A| + 2) + C₄ * L₃ ^ 2 +
      C₁ * (L₂ / L₃) + C₃ * L₃ ^ 3 ≤ T / 4)
    (hS_le :
      |(∑ p ∈ Nat.primesLE N with p ∣ n,
          ∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) -
        (∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ))| ≤ T / 8)
    (hW_le : |Wt n - μs| ≤ T / 8)
    (hG_le :
      (Wt n - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
        if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) +
      (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) +
      (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) +
      (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) ≤ T / 4) :
    Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) ∧
    |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤
      Real.log (Real.log (n : ℝ)) *
        (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') := by
  classical
  have hn_gt_eee : Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) :=
    lt_trans hN_sq ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_sq))
  refine ⟨hn_gt_eee, ?_⟩
  have hnN : n ≤ N := (mem_Icc.mp hnIcc).2
  have hn1 : 1 ≤ n := (mem_Icc.mp hnIcc).1
  have hn8 : 8 ≤ n := by
    have h8 : (8 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
        linarith only [h1, Real.add_one_le_exp (Real.exp 1)]
      have h3 : Real.exp 3 ≤ Real.exp (Real.exp (Real.exp 1)) := Real.exp_le_exp.mpr h2
      have h4 : (8 : ℝ) < Real.exp 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (one_ne_zero' ℝ)]
        have := pow_lt_pow_left₀ this (by norm_num) (by norm_num : 3 ≠ 0)
        linarith only [this, show (2 : ℝ) ^ 3 = 8 by norm_num]
      linarith only [h3, h4]
    have : (8 : ℝ) < (n : ℝ) := lt_trans h8 hn_gt_eee
    exact_mod_cast this.le
  have hφ_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn1)
  have hc_pos : (0 : ℝ) < (carmichael n : ℝ) := Nat.cast_pos.mpr (carmichael_pos (by omega))
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_split : Real.log ((n : ℝ) / (carmichael n : ℝ)) =
      Real.log ((n : ℝ) / (n.totient : ℝ)) +
        Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) := by
    rw [← Real.log_mul (div_pos hn_pos_r hφ_pos).ne' (div_pos hφ_pos hc_pos).ne']
    congr 1; field_simp [hφ_pos.ne', hc_pos.ne']
  have htheta_eq : ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) = Chebyshev.theta y₂ := by
    rw [Chebyshev.theta_eq_sum_Icc]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun ⟨hq, hp⟩ ↦ ⟨⟨Nat.zero_le q, hq⟩, hp⟩, fun ⟨⟨_, hq⟩, hp⟩ ↦ ⟨hq, hp⟩⟩
  have hdecomp := decomp_log_totient_div_carmichael hM12 hM2N hnIcc
  have hshift : |L₂ * (L₃ + A) -
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤
      L₃ + |A| + 2 := by
    rw [hL3_def, hL2_def]
    exact abs_main_scale_shift_le (A := A) hN_sq hgt_sq hnN
  have hφ_bd : |Real.log ((n : ℝ) / (n.totient : ℝ))| ≤ L₃ + 11 := by
    rw [abs_of_nonneg (Nat.log_div_totient_nonneg n)]
    have h1 := Nat.log_div_totient_le_log_log_log hn8
    have h2 : Real.log (Real.log (Real.log (n : ℝ))) ≤ L₃ := by
      rw [hL3_def, hL2_def]
      have hln_pos : 0 < Real.log (n : ℝ) :=
        lt_trans (Real.exp_pos _) (by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_gt_eee)
      have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) :=
        lt_trans (Real.exp_pos 1) (by
          have h' : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
            simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_gt_eee
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h')
      exact Real.log_le_log hlln_pos
        (Real.log_le_log hln_pos (Real.log_le_log hn_pos_r (by exact_mod_cast hnN)))
    linarith only [h1, h2]
  have hG_abs :
      |(∑ q ∈ Nat.primesLE ⌊y₂⌋₊, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q),
          ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
            Real.log (q : ℝ)) +
        (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
        (Wt n - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
        (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
          (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ))| ≤ T / 4 := by
    have h1 : 0 ≤ Wt n - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
        if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0 := sub_nonneg.mpr hW0_le_Wt
    have h2 : 0 ≤ ∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
        ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
      sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    have h3 : 0 ≤ ∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) :=
      sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    have h4 : 0 ≤ ∑ q ∈ Nat.primesLE ⌊y₁⌋₊,
        if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0 :=
      sum_nonneg fun q _ ↦ by
        by_cases h : q ∣ carmichael n <;> simp [h, Real.log_natCast_nonneg]
    have h5 : 0 ≤ ∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
        (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
      sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, h5, hG_le]
  have habs_le_T : |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
      Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤ T := by
    have hid : Real.log ((n : ℝ) / (carmichael n : ℝ)) -
        Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A) =
        Real.log ((n : ℝ) / (n.totient : ℝ)) +
        (L₂ * (L₃ + A) -
          Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)) +
        ((∑ p ∈ Nat.primesLE N,
            (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
              ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
          L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)) +
        (L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
          Chebyshev.theta y₂ +
          (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
            Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
          L₂ * (L₃ + A)) +
        (μs - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) +
        ((∑ p ∈ Nat.primesLE N with p ∣ n,
            ∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
              ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) -
          (∑ p ∈ Nat.primesLE N,
            (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
              ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ))) +
        (Wt n - μs) +
        ((∑ q ∈ Nat.primesLE ⌊y₂⌋₊, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)) +
          (∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q),
            ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
              Real.log (q : ℝ)) +
          (∑ q ∈ Nat.primesLE ⌊y₁⌋₊, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
          (Wt n - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
            if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) -
          (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ))) := by
      rw [hlog_split, hdecomp, ← htheta_eq]; ring
    rw [hid]
    have htri8 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℝ,
        |x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈| ≤
        |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈
      calc _ ≤ |x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇| + |x₈| := abs_add_le _ _
        _ ≤ |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇]
        _ ≤ |x₁ + x₂ + x₃ + x₄ + x₅| + |x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆]
        _ ≤ |x₁ + x₂ + x₃ + x₄| + |x₅| + |x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le (x₁ + x₂ + x₃ + x₄) x₅]
        _ ≤ |x₁ + x₂ + x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le (x₁ + x₂ + x₃) x₄]
        _ ≤ |x₁ + x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le (x₁ + x₂) x₃]
        _ ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| + |x₈| := by
            linarith only [abs_add_le x₁ x₂]
    have hT_nn : 0 ≤ T := by rw [hT_def]; positivity
    exact (htri8 _ _ _ _ _ _ _ _).trans (by
      linarith only [hφ_bd, hshift, hmean_bd, hmain_bd, hμs_sub_M0, hS_le, hW_le, hG_abs,
        hdet_le, hT_nn])
  have hT_le_n : T ≤ Real.log (Real.log (n : ℝ)) *
      (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') := by
    have hsq_lt_n : Real.sqrt (N : ℝ) < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_sq)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      lt_trans (Real.exp_pos _) (by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee)
    have hlogn_gt : Real.log (N : ℝ) / 2 < Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (Real.sqrt_pos.mpr hN_pos) hsq_lt_n
      rwa [Real.log_sqrt hN_pos.le] at h1
    have hl2_ge : L₂ / 2 ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.log (Real.log (N : ℝ) / 2) < Real.log (Real.log (n : ℝ)) :=
        Real.log_lt_log (half_pos hlogN_pos) hlogn_gt
      rw [Real.log_div hlogN_pos.ne' two_ne_zero] at h1
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      linarith only [h1, hlog2, hL2_ge4, hL2_def]
    have hln_pos : 0 < Real.log (n : ℝ) := lt_trans (half_pos hlogN_pos) hlogn_gt
    have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hl2_ge, hL2_ge4]
    have hl3_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by
      have h1 : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_gt_eee
      have h2 : Real.exp 1 < Real.log (Real.log (n : ℝ)) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
      have h3 : 1 < Real.log (Real.log (Real.log (n : ℝ))) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
      linarith only [h3]
    have hl3_le_L3 : Real.log (Real.log (Real.log (n : ℝ))) ≤ L₃ := by
      rw [hL3_def, hL2_def]
      exact Real.log_le_log hlln_pos
        (Real.log_le_log hln_pos (Real.log_le_log hn_pos_r (by exact_mod_cast hnN)))
    have hrpow_ge : L₃ ^ (-1 + ε') ≤ (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') :=
      Real.rpow_le_rpow_of_nonpos hl3_pos hl3_le_L3 (by linarith only [hε'_half])
    rw [hT_def]
    calc (1 / 2 : ℝ) * L₂ * L₃ ^ (-1 + ε')
        = (L₂ / 2) * L₃ ^ (-1 + ε') := by ring
      _ ≤ Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') :=
        mul_le_mul hl2_ge hrpow_ge (Real.rpow_nonneg hL3_pos.le _) hlln_pos.le
  exact habs_le_T.trans hT_le_n

private lemma eps_finite_N_bad_density_le {N : ℕ} {ε' C₁ C₂ C₃ C₄ A L₂ L₃ y₁ y₂ : ℝ}
    {P : ℕ → Prop} [DecidablePred P]
    (hL2_def : L₂ = Real.log (Real.log (N : ℝ)))
    (hL3_def : L₃ = Real.log L₂)
    (hy1_def : y₁ = L₂ / (4 * Real.log L₃))
    (hy2_def : y₂ = L₂ * L₃)
    (hP : ∀ n : ℕ, P n ↔
      ¬ (Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) ∧
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
          Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε')))
    (hε'_pos : 0 < ε') (hε'_half : ε' ≤ 1 / 2)
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hA_def : A = -1 + ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0)
    (hN16 : 16 ≤ N)
    (hN_sq : Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ))
    (hL3_100 : 100 ≤ L₃)
    (hpow7 : L₃ ^ 7 ≤ L₂)
    (hlogN_b : 2 * L₂ ^ 2 * L₃ ≤ Real.log (N : ℝ))
    (hL3_eps : 8 * (C₁ + C₃ + C₄ + |A| + 20) ≤ L₃ ^ ε')
    (hmain_bd :
      |L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) -
        Chebyshev.theta y₂ +
        (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) -
        L₂ * (L₃ - 1 +
          ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0)| ≤
        C₁ * (L₂ / L₃))
    (hsmall_bd :
      ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE ⌊y₁⌋₊,
        (if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤
        C₂ * (N : ℝ) * (L₂ / L₃ ^ 4))
    (hSieve_N : ∃ (Wt : ℕ → ℝ) (μs : ℝ),
      (∀ n ∈ Icc 1 N,
        (∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤ Wt n) ∧
      (∑ n ∈ Icc 1 N, (Wt n -
        ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤
        C₃ * (N : ℝ) * L₃ ^ 3) ∧
      (|μs - ∑ q ∈ (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q),
          Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)| ≤ C₃ * L₃ ^ 3) ∧
      (∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2 ≤ C₃ * (N : ℝ) * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38)))
    (hmean_bd :
      |(∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
        L₂ * (∑ q ∈ Nat.primesLE ⌊y₂⌋₊,
          (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)| ≤ C₄ * L₃ ^ 2) :
    (((Icc 1 N).filter P).card : ℝ) / (N : ℝ) ≤
      (1 : ℝ) / Real.sqrt (N : ℝ) +
      (64 * (51 * 122080 * 4) + 512 * C₃) * (1 / L₃) +
      (8 * (C₂ + C₃ + 388410)) * (1 / L₃ ^ ε') := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt_eee : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith only [h1, Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    exact lt_of_lt_of_le hN_sq hsq_le
  have hNee : Real.exp (Real.exp 1) < (N : ℝ) := by
    have he1 : Real.exp 1 < Real.exp (Real.exp 1) :=
      Real.exp_lt_exp.mpr (by linarith only [Real.add_one_lt_exp (one_ne_zero' ℝ)])
    exact lt_trans (Real.exp_lt_exp.mpr he1) hN_gt_eee
  have hL3_pos : 0 < L₃ := by linarith only [hL3_100]
  have hL3_p3_le : L₃ ^ 3 ≤ L₂ := by
    have h1 : L₃ ^ 3 ≤ L₃ ^ 7 := pow_le_pow_right₀ (by linarith only [hL3_100]) (by norm_num)
    linarith only [h1, hpow7]
  have hL3_p4_le : L₃ ^ 4 ≤ L₂ := by
    have h1 : L₃ ^ 4 ≤ L₃ ^ 7 := pow_le_pow_right₀ (by linarith only [hL3_100]) (by norm_num)
    linarith only [h1, hpow7]
  have hL2_ge4 : 4 ≤ L₂ := by
    have h1 : (100 : ℝ) ^ 3 ≤ L₃ ^ 3 := pow_le_pow_left₀ (by norm_num) hL3_100 3
    linarith only [h1, hL3_p3_le]
  have hL2_pos : 0 < L₂ := by linarith only [hL2_ge4]
  have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hy2_e : Real.exp 1 < y₂ := by
    have h1 : 400 ≤ y₂ := by rw [hy2_def]; nlinarith only [hL2_ge4, hL3_100]
    linarith only [he1_lt3, h1]
  have hy2_gt2 : 2 < y₂ := lt_trans (by linarith only [Real.add_one_lt_exp (one_ne_zero' ℝ)]) hy2_e
  have hlogL3_gt1 : 1 < Real.log L₃ := by
    have he : Real.exp 1 < L₃ := lt_of_lt_of_le he1_lt3 (by linarith only [hL3_100])
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hy1_le_y2 : y₁ ≤ y₂ := by
    rw [hy1_def, hy2_def]
    have h1 : L₂ / (4 * Real.log L₃) ≤ L₂ := div_le_self hL2_pos.le (by linarith only [hlogL3_gt1])
    nlinarith only [h1, hL2_pos, hL3_100]
  have hM12 : ⌊y₁⌋₊ ≤ ⌊y₂⌋₊ := Nat.floor_mono hy1_le_y2
  have hM2N : ⌊y₂⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    have h1 : y₂ ≤ Real.log (N : ℝ) := by
      rw [hy2_def]
      have h2 : L₂ ≤ 2 * L₂ ^ 2 := by nlinarith only [hL2_ge4]
      have h3 : L₂ * L₃ ≤ (2 * L₂ ^ 2) * L₃ := mul_le_mul_of_nonneg_right h2 hL3_pos.le
      linarith only [h3, hlogN_b]
    exact h1.trans ((Real.log_le_sub_one_of_pos hN_pos).trans (by linarith only []))
  obtain ⟨Wt, μs, hW0_le_Wt, hWt_sub_W0, hμs_sub_M0, hWt_var⟩ := hSieve_N
  let Q := Nat.primesLE ⌊y₂⌋₊
  let Q₁ := Nat.primesLE ⌊y₁⌋₊
  let Q₀ := Q.filter (fun q ↦ ⌊y₁⌋₊ < q)
  let Q_gt := (Nat.primesLE N).filter (fun q ↦ ⌊y₂⌋₊ < q)
  let c : ℕ → ℝ := fun p ↦ ∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)
  let S : ℕ → ℝ := fun n ↦ ∑ p ∈ Nat.primesLE N with p ∣ n, c p
  let μ_S : ℝ := ∑ p ∈ Nat.primesLE N, c p / (p : ℝ)
  let R : ℕ → ℝ := fun n ↦ ∑ q ∈ Q, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)
  let F_gt : ℕ → ℝ := fun n ↦ ∑ q ∈ Q_gt,
    ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)
  let W₁ : ℕ → ℝ := fun n ↦ ∑ q ∈ Q₁, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0
  let W₀ : ℕ → ℝ := fun n ↦ ∑ q ∈ Q₀, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0
  let H : ℕ → ℝ := fun n ↦
    ∑ q ∈ Q, (((carmichael n).factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)
  let G : ℕ → ℝ := fun n ↦ (Wt n - W₀ n) + R n + F_gt n + W₁ n + H n
  have hS_var : ∑ n ∈ Icc 1 N, (S n - μ_S) ^ 2 ≤
      (51 * 122080 * 4) * (N : ℝ) * L₂ * L₃ ^ 2 := by
    have htk := sum_sq_primeSum_sub_le N (Nat.primesLE N)
      (fun p hp ↦ ⟨(Nat.mem_primesLE.mp hp).2, (Nat.mem_primesLE.mp hp).1⟩) c
    have hvar_c : ∑ p ∈ Nat.primesLE N, (c p) ^ 2 / (p : ℝ) ≤
        122080 * L₂ * (Real.log y₂) ^ 2 := by
      rw [hL2_def]; exact sum_primesLE_carmichael_weight_var_y2_le hNee hy2_e
    have hlog_y2 : Real.log y₂ ≤ 2 * L₃ := by
      rw [hy2_def, Real.log_mul hL2_pos.ne' hL3_pos.ne', ← hL3_def]
      have h1 : Real.log L₃ ≤ L₃ := (Real.log_le_sub_one_of_pos hL3_pos).trans (by linarith only [])
      linarith only [h1]
    have hlog_sq : (Real.log y₂) ^ 2 ≤ 4 * L₃ ^ 2 := by
      have hnn : 0 ≤ Real.log y₂ := Real.log_nonneg (by linarith only [hy2_gt2])
      nlinarith only [pow_le_pow_left₀ hnn hlog_y2 2]
    calc ∑ n ∈ Icc 1 N, (S n - μ_S) ^ 2
        ≤ 51 * (N : ℝ) * ∑ p ∈ Nat.primesLE N, (c p) ^ 2 / (p : ℝ) := htk
      _ ≤ 51 * (N : ℝ) * (122080 * L₂ * (Real.log y₂) ^ 2) :=
          mul_le_mul_of_nonneg_left hvar_c (by positivity)
      _ ≤ 51 * (N : ℝ) * (122080 * L₂ * (4 * L₃ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
            (by positivity)
      _ = (51 * 122080 * 4) * (N : ℝ) * L₂ * L₃ ^ 2 := by ring
  have hG_nn : ∀ n ∈ Icc 1 N, 0 ≤ G n := fun n hn ↦ by
    have h1 : 0 ≤ Wt n - W₀ n := sub_nonneg.mpr (hW0_le_Wt n hn)
    have h2 : 0 ≤ R n := sum_nonneg fun q _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    have h3 : 0 ≤ F_gt n := sum_nonneg fun q _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    have h4 : 0 ≤ W₁ n := sum_nonneg fun q _ ↦ by
      by_cases h : q ∣ carmichael n <;> simp [h, Real.log_natCast_nonneg]
    have h5 : 0 ≤ H n := sum_nonneg fun q _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    dsimp only [G]; linarith only [h1, h2, h3, h4, h5]
  have hG_sum : ∑ n ∈ Icc 1 N, G n ≤ (C₂ + C₃ + 388410) * (N : ℝ) * (L₂ / L₃) := by
    have hR_sum : ∑ n ∈ Icc 1 N, R n ≤ 8 * (N : ℝ) * (L₂ / L₃) := by
      have h1 := sum_Icc_factorization_sub_one_weighted_le N ⌊y₂⌋₊
      have hL3_le_L2 : L₃ ≤ L₂ := by
        have hp : L₃ ^ 1 ≤ L₃ ^ 3 := pow_le_pow_right₀ (by linarith only [hL3_100]) (by norm_num)
        rw [pow_one] at hp; linarith only [hp, hL3_p3_le]
      have hratio : 1 ≤ L₂ / L₃ := (one_le_div hL3_pos).mpr hL3_le_L2
      exact h1.trans (by nlinarith only [hN_pos, hratio])
    have hF_sum : ∑ n ∈ Icc 1 N, F_gt n ≤ 384000 * (N : ℝ) * (L₂ / L₃) := by
      have h1 : ∑ n ∈ Icc 1 N, F_gt n ≤ 384000 * (N : ℝ) * L₂ ^ 2 / y₂ := by
        rw [hL2_def]; exact sum_Icc_large_primes_totient_div_carmichael_y2_le hNee hy2_gt2
      exact h1.trans_eq (by rw [hy2_def]; field_simp [hL2_pos.ne', hL3_pos.ne'])
    have hW1_sum : ∑ n ∈ Icc 1 N, W₁ n ≤ C₂ * (N : ℝ) * (L₂ / L₃) := by
      have hdiv : L₂ / L₃ ^ 4 ≤ L₂ / L₃ :=
        div_le_div_of_nonneg_left hL2_pos.le hL3_pos
          (by have : L₃ ^ 1 ≤ L₃ ^ 4 :=
                pow_le_pow_right₀ (by linarith only [hL3_100]) (by norm_num)
              simpa using this)
      exact hsmall_bd.trans (mul_le_mul_of_nonneg_left hdiv (mul_nonneg hC₂.le hN_pos.le))
    have hH_sum : ∑ n ∈ Icc 1 N, H n ≤ 4401 * (N : ℝ) * (L₂ / L₃) := by
      have h1 : ∑ n ∈ Icc 1 N, H n ≤ (L₃ + 4400) * Real.sqrt L₂ * (N : ℝ) := by
        rw [hL3_def, hL2_def]
        exact sum_Icc_higher_pow_carmichael_le (M := ⌊y₂⌋₊) hNee (by rwa [← hL2_def])
      have hsq_le : Real.sqrt L₂ ≤ L₂ / L₃ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hL3_pos 2)]
        have hsq2 : (L₃ ^ 2 * Real.sqrt L₂) ^ 2 = L₃ ^ 4 * L₂ := by
          rw [mul_pow, Real.sq_sqrt hL2_pos.le]; ring
        have hle2 : (L₃ ^ 2 * Real.sqrt L₂) ^ 2 ≤ L₂ ^ 2 := by
          rw [hsq2]; nlinarith only [hL3_p4_le, hL2_pos]
        nlinarith only [hle2, mul_nonneg (pow_nonneg hL3_pos.le 2) (Real.sqrt_nonneg L₂), hL2_pos]
      have hprod : (L₃ + 4400) * Real.sqrt L₂ ≤ 4401 * (L₂ / L₃) := by
        calc (L₃ + 4400) * Real.sqrt L₂
            ≤ (4401 * L₃) * (L₂ / L₃ ^ 2) :=
              mul_le_mul (by linarith only [hL3_100]) hsq_le (Real.sqrt_nonneg L₂) (by positivity)
          _ = 4401 * (L₂ / L₃) := by field_simp [hL3_pos.ne']
      calc ∑ n ∈ Icc 1 N, H n
          ≤ (L₃ + 4400) * Real.sqrt L₂ * (N : ℝ) := h1
        _ ≤ (4401 * (L₂ / L₃)) * (N : ℝ) := mul_le_mul_of_nonneg_right hprod hN_pos.le
        _ = 4401 * (N : ℝ) * (L₂ / L₃) := by ring
    have hWt_sum : ∑ n ∈ Icc 1 N, (Wt n - W₀ n) ≤ C₃ * (N : ℝ) * (L₂ / L₃) := by
      have hle : L₃ ^ 3 ≤ L₂ / L₃ := (le_div_iff₀ hL3_pos).mpr (by linarith only [hL3_p4_le])
      calc ∑ n ∈ Icc 1 N, (Wt n - W₀ n)
          ≤ C₃ * (N : ℝ) * L₃ ^ 3 := hWt_sub_W0
        _ ≤ C₃ * (N : ℝ) * (L₂ / L₃) := mul_le_mul_of_nonneg_left hle (by positivity)
    have hsum_split : ∑ n ∈ Icc 1 N, G n =
        (∑ n ∈ Icc 1 N, (Wt n - W₀ n)) + (∑ n ∈ Icc 1 N, R n) +
        (∑ n ∈ Icc 1 N, F_gt n) + (∑ n ∈ Icc 1 N, W₁ n) + (∑ n ∈ Icc 1 N, H n) := by
      dsimp only [G]; simp_rw [sum_add_distrib]
    rw [hsum_split]
    have hpos1 : (0 : ℝ) ≤ 1 * (N : ℝ) * (L₂ / L₃) := by positivity
    have halg : (C₂ + C₃ + 388410) * (N : ℝ) * (L₂ / L₃) =
        C₃ * (N : ℝ) * (L₂ / L₃) + 8 * (N : ℝ) * (L₂ / L₃) +
        384000 * (N : ℝ) * (L₂ / L₃) + C₂ * (N : ℝ) * (L₂ / L₃) +
        4401 * (N : ℝ) * (L₂ / L₃) + 1 * (N : ℝ) * (L₂ / L₃) := by ring
    linarith only [hWt_sum, hR_sum, hF_sum, hW1_sum, hH_sum, hpos1, halg]
  let T : ℝ := (1 / 2 : ℝ) * L₂ * L₃ ^ (-1 + ε')
  have hT_pos : 0 < T :=
    mul_pos (mul_pos (by norm_num) hL2_pos) (Real.rpow_pos_of_pos hL3_pos _)
  have hT_eq : T = (1 / 2 : ℝ) * (L₂ / L₃) * L₃ ^ ε' := by
    dsimp only [T]; rw [Real.rpow_add hL3_pos, Real.rpow_neg_one]; ring
  have hdet_le : (L₃ + 11) + (L₃ + |A| + 2) + C₄ * L₃ ^ 2 +
      C₁ * (L₂ / L₃) + C₃ * L₃ ^ 3 ≤ T / 4 := by
    have hL3_p2_le : L₃ ^ 2 ≤ L₃ ^ 4 :=
      pow_le_pow_right₀ (by linarith only [hL3_100]) (by norm_num)
    have hL3_le : L₃ ≤ L₂ / L₃ :=
      (le_div_iff₀ hL3_pos).mpr (by nlinarith only [hL3_p2_le, hL3_p4_le])
    have hL3_2_le : L₃ ^ 2 ≤ L₂ / L₃ :=
      (le_div_iff₀ hL3_pos).mpr (by linarith only [hL3_p3_le, show L₃ ^ 2 * L₃ = L₃ ^ 3 by ring])
    have hL3_3_le : L₃ ^ 3 ≤ L₂ / L₃ :=
      (le_div_iff₀ hL3_pos).mpr (by linarith only [hL3_p4_le, show L₃ ^ 3 * L₃ = L₃ ^ 4 by ring])
    have h1_le : (1 : ℝ) ≤ L₂ / L₃ := by linarith only [hL3_100, hL3_le]
    have hsum_le : (L₃ + 11) + (L₃ + |A| + 2) + C₄ * L₃ ^ 2 +
        C₁ * (L₂ / L₃) + C₃ * L₃ ^ 3 ≤ (C₁ + C₃ + C₄ + |A| + 20) * (L₂ / L₃) := by
      have h1 : L₃ + 11 + (L₃ + |A| + 2) ≤ (|A| + 20) * (L₂ / L₃) := by
        have hA_nn : 0 ≤ |A| := abs_nonneg A
        nlinarith only [hL3_le, h1_le, hA_nn]
      have h2 : C₄ * L₃ ^ 2 ≤ C₄ * (L₂ / L₃) := mul_le_mul_of_nonneg_left hL3_2_le hC₄.le
      have h3 : C₃ * L₃ ^ 3 ≤ C₃ * (L₂ / L₃) := mul_le_mul_of_nonneg_left hL3_3_le hC₃.le
      linarith only [h1, h2, h3]
    calc _ ≤ (C₁ + C₃ + C₄ + |A| + 20) * (L₂ / L₃) := hsum_le
      _ ≤ (L₃ ^ ε' / 8) * (L₂ / L₃) :=
          mul_le_mul_of_nonneg_right (by linarith only [hL3_eps]) (div_nonneg hL2_pos.le hL3_pos.le)
      _ = T / 4 := by rw [hT_eq]; ring
  have hmain_A :
      |L₂ * (∑ q ∈ Q, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) - Chebyshev.theta y₂ +
        (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)) - L₂ * (L₃ + A)| ≤
      C₁ * (L₂ / L₃) := by
    have : L₂ * (L₃ + A) = L₂ * (L₃ - 1 +
      ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0) := by
      rw [hA_def]; ring
    rw [this]; exact hmain_bd
  let E_sq := (Icc 1 N).filter (fun n ↦ n ≤ ⌊Real.sqrt (N : ℝ)⌋₊)
  let E_S := (Icc 1 N).filter (fun n ↦ T / 8 < |S n - μ_S|)
  let E_W := (Icc 1 N).filter (fun n ↦ T / 8 < |Wt n - μs|)
  let E_G := (Icc 1 N).filter (fun n ↦ T / 4 < G n)
  have hbad_sub : (Icc 1 N).filter P ⊆ E_sq ∪ (E_S ∪ (E_W ∪ E_G)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnIcc, hPn⟩
    have hnot := (hP n).mp hPn
    by_cases hle_sq : n ≤ ⌊Real.sqrt (N : ℝ)⌋₊
    · exact mem_union_left _ (mem_filter.mpr ⟨hnIcc, hle_sq⟩)
    · refine mem_union_right _ ?_
      by_cases hS_bad : T / 8 < |S n - μ_S|
      · exact mem_union_left _ (mem_filter.mpr ⟨hnIcc, hS_bad⟩)
      · refine mem_union_right _ ?_
        by_cases hW_bad : T / 8 < |Wt n - μs|
        · exact mem_union_left _ (mem_filter.mpr ⟨hnIcc, hW_bad⟩)
        · refine mem_union_right _ ?_
          by_contra hG_good
          exact hnot (eps_pointwise_good_bound hL2_def hL3_def hε'_half hN_sq
            hN_pos hNee hL2_ge4 hL3_pos hM12 hM2N rfl hnIcc (lt_of_not_ge hle_sq)
            (hW0_le_Wt n hnIcc) hmean_bd hmain_A hμs_sub_M0 hdet_le (le_of_not_gt hS_bad)
            (le_of_not_gt hW_bad) (le_of_not_gt fun h ↦ hG_good (mem_filter.mpr ⟨hnIcc, h⟩)))
  have hc_sq : (E_sq.card : ℝ) / (N : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by
    have hsub : E_sq ⊆ Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊ := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hI, hle⟩
      exact mem_Icc.mpr ⟨(mem_Icc.mp hI).1, hle⟩
    have hc : (E_sq.card : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (by exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]) :
        (E_sq.card : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
    rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
    nlinarith only [Real.sq_sqrt hN_pos.le, hc, Real.sqrt_nonneg (N : ℝ)]
  have hT_sq_ge : (1 / 4 : ℝ) * (L₂ / L₃) ^ 2 ≤ T ^ 2 := by
    rw [hT_eq, mul_pow, mul_pow]
    have h1 : 1 ≤ L₃ ^ ε' := Real.one_le_rpow (by linarith only [hL3_100]) hε'_pos.le
    have hsq : 1 ≤ (L₃ ^ ε') ^ 2 := by nlinarith only [h1]
    nlinarith only [hsq, sq_nonneg (L₂ / L₃)]
  have hc_S : (E_S.card : ℝ) / (N : ℝ) ≤ (64 * (51 * 122080 * 4)) * (1 / L₃) := by
    have hch := Finset.card_filter_lt_abs_le_of_sum_sq_le
      (div_pos hT_pos (by norm_num : (0 : ℝ) < 8)) hS_var
    have hden : (T / 8) ^ 2 ≥ (L₂ / L₃) ^ 2 / 256 := by rw [div_pow]; linarith only [hT_sq_ge]
    have h1 : (E_S.card : ℝ) / (N : ℝ) ≤ (51 * 122080 * 4) * L₂ * L₃ ^ 2 / (T / 8) ^ 2 := by
      rw [div_le_iff₀ hN_pos]; exact hch.trans_eq (by ring)
    calc (E_S.card : ℝ) / (N : ℝ)
        ≤ (51 * 122080 * 4) * L₂ * L₃ ^ 2 / ((L₂ / L₃) ^ 2 / 256) :=
          h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = (256 * (51 * 122080 * 4)) * (L₃ ^ 4 / L₂) := by
          field_simp [hL2_pos.ne', hL3_pos.ne']
      _ ≤ (64 * (51 * 122080 * 4)) * (1 / L₃) := by
          have hle : L₃ ^ 4 / L₂ ≤ 1 / (4 * L₃) := by
            rw [div_le_div_iff₀ hL2_pos (by positivity)]
            have h2 : 4 ≤ L₃ ^ 2 := by nlinarith only [hL3_100]
            have h5 : L₃ ^ 5 * 4 ≤ L₃ ^ 5 * L₃ ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hL3_pos.le 5)
            have halg1 : L₃ ^ 4 * (4 * L₃) = L₃ ^ 5 * 4 := by ring
            have halg2 : L₃ ^ 5 * L₃ ^ 2 = L₃ ^ 7 := by ring
            linarith only [h5, hpow7, halg1, halg2]
          have halg3 : 256 * (51 * 122080 * 4) * (1 / (4 * L₃)) =
              64 * (51 * 122080 * 4) * (1 / L₃) := by ring
          linarith only [mul_le_mul_of_nonneg_left hle
            (by norm_num : (0 : ℝ) ≤ 256 * (51 * 122080 * 4)), halg3]
  have hc_W : (E_W.card : ℝ) / (N : ℝ) ≤ (512 * C₃) * (1 / L₃) := by
    have hch := Finset.card_filter_lt_abs_le_of_sum_sq_le
      (div_pos hT_pos (by norm_num : (0 : ℝ) < 8)) hWt_var
    have hden : (T / 8) ^ 2 ≥ (L₂ / L₃) ^ 2 / 256 := by rw [div_pow]; linarith only [hT_sq_ge]
    have h1 : (E_W.card : ℝ) / (N : ℝ) ≤
        C₃ * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) / (T / 8) ^ 2 := by
      rw [div_le_iff₀ hN_pos]; exact hch.trans_eq (by ring)
    calc (E_W.card : ℝ) / (N : ℝ)
        ≤ C₃ * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) / ((L₂ / L₃) ^ 2 / 256) :=
          h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = 256 * C₃ * (L₃ ^ 6 / L₂ + 1 / L₃ ^ 36) := by
          field_simp [hL2_pos.ne', hL3_pos.ne']
      _ ≤ (512 * C₃) * (1 / L₃) := by
          have hle1 : L₃ ^ 6 / L₂ ≤ 1 / L₃ := by
            rw [div_le_div_iff₀ hL2_pos hL3_pos]
            linarith only [hpow7, show L₃ ^ 6 * L₃ = L₃ ^ 7 by ring]
          have hle2 : 1 / L₃ ^ 36 ≤ 1 / L₃ := by
            refine div_le_div_of_nonneg_left zero_le_one hL3_pos ?_
            simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hL3_100] : (1 : ℝ) ≤ L₃)
              (by norm_num : 1 ≤ 36)
          nlinarith only [hC₃, hle1, hle2]
  have hc_G : (E_G.card : ℝ) / (N : ℝ) ≤ (8 * (C₂ + C₃ + 388410)) * (1 / L₃ ^ ε') := by
    have hmk := Finset.card_filter_lt_le_of_sum_le hG_nn
      (div_pos hT_pos (by norm_num : (0 : ℝ) < 4)) hG_sum
    calc (E_G.card : ℝ) / (N : ℝ)
        ≤ ((C₂ + C₃ + 388410) * (N : ℝ) * (L₂ / L₃) / (T / 4)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hmk hN_pos.le
      _ = (8 * (C₂ + C₃ + 388410)) * (1 / L₃ ^ ε') := by
          rw [hT_eq]
          field_simp [hN_pos.ne', hL2_pos.ne', hL3_pos.ne',
            (Real.rpow_pos_of_pos hL3_pos ε').ne']
          ring
  have hcard_tot : (((Icc 1 N).filter P).card : ℝ) ≤
      (E_sq.card : ℝ) + (E_S.card : ℝ) + (E_W.card : ℝ) + (E_G.card : ℝ) := by
    have h1 := (card_le_card hbad_sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    have h1r : (((Icc 1 N).filter P).card : ℝ) ≤
        (E_sq.card : ℝ) + ((E_S.card : ℝ) + ((E_W.card : ℝ) + (E_G.card : ℝ))) := by
      exact_mod_cast h1
    linarith only [h1r]
  calc _ ≤ ((E_sq.card : ℝ) + (E_S.card : ℝ) + (E_W.card : ℝ) + (E_G.card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcard_tot hN_pos.le
    _ = (E_sq.card : ℝ) / (N : ℝ) + (E_S.card : ℝ) / (N : ℝ) +
        (E_W.card : ℝ) / (N : ℝ) + (E_G.card : ℝ) / (N : ℝ) := by ring
    _ ≤ 1 / Real.sqrt (N : ℝ) + (64 * (51 * 122080 * 4) + 512 * C₃) * (1 / L₃) +
        (8 * (C₂ + C₃ + 388410)) * (1 / L₃ ^ ε') := by linarith only [hc_sq, hc_S, hc_W, hc_G]

end PrivateHelpers

/-! ### Main Theorem: Unconditional Erdős–Pomerance–Schmutz Two-Term Asymptotic -/

/-- **Unconditional Erdős–Pomerance–Schmutz two-term normal asymptotic** for Carmichael's
$\lambda$-function: for every $\varepsilon > 0$, the set of integers $n > e^e$ satisfying
$$\left|\log\frac{n}{\lambda(n)} - (\log\log n)\left(\log\log\log n - 1
  + \sum_{q\text{ prime}} \frac{\log q}{(q - 1)^2}\right)\right|
  \le (\log\log n)(\log\log\log n)^{-1 + \varepsilon}$$
has asymptotic natural density $1$.

Reference: Paul Erdős, Carl Pomerance, and Eric Schmutz (1991), *Carmichael's lambda function*,
*Acta Arith.* **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`). -/
theorem hasAsymptoticDensity_abs_log_div_carmichael_sub_eps {ε : ℝ} (hε : 0 < ε) :
    HasAsymptoticDensity
      {n : ℕ | Real.exp (Real.exp 1) < (n : ℝ) ∧
        |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ))) +
              (-1 + ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0))| ≤
          Real.log (Real.log (n : ℝ)) *
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε)} 1 := by
  classical
  let A : ℝ := -1 + ∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2 else 0
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hmain_ev : ∀ᶠ n : ℕ in Nat.densityOneFilter,
      Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) ∧
      |Real.log ((n : ℝ) / (carmichael n : ℝ)) -
        Real.log (Real.log (n : ℝ)) * (Real.log (Real.log (Real.log (n : ℝ))) + A)| ≤
        Real.log (Real.log (n : ℝ)) *
          (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') := by
    obtain ⟨C₁, _, N₁, hMain⟩ := exists_abs_eps_main_sum_sub_le
    obtain ⟨C₂, hC₂, N₂, hSmall⟩ := exists_sum_Icc_not_dvd_carmichael_small_le
    obtain ⟨C₃, hC₃, N₃, hSieve⟩ := exists_carmichael_sieve_window_bounds
    obtain ⟨C₄, hC₄, hMean⟩ := exists_abs_mean_S_sub_le
    refine Nat.eventually_densityOneFilter_of_tendsto_card_filter_Icc_div_zero ?_
    have hL2_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    have hL3_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
      Real.tendsto_log_atTop.comp hL2_top
    have hsq_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        |>.congr fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm
    have hinv_sq : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq_top
    have hinv_L3 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (Real.log (Real.log (N : ℝ))))
        atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hL3_top
    have hinv_L3_eps : Tendsto
        (fun N : ℕ ↦ (1 : ℝ) / (Real.log (Real.log (Real.log (N : ℝ)))) ^ ε') atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (Real.log (Real.log (Real.log (N : ℝ)))) ^ ε')
          atTop atTop := (tendsto_rpow_atTop hε'_pos).comp hL3_top
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow
    have hdom0 : Tendsto (fun N : ℕ ↦
        (1 : ℝ) / Real.sqrt (N : ℝ) +
        (64 * (51 * 122080 * 4) + 512 * C₃) * (1 / Real.log (Real.log (Real.log (N : ℝ)))) +
        (8 * (C₂ + C₃ + 388410)) * (1 / (Real.log (Real.log (Real.log (N : ℝ)))) ^ ε'))
        atTop (𝓝 0) := by
      simpa using (hinv_sq.add (hinv_L3.const_mul (64 * (51 * 122080 * 4) + 512 * C₃))).add
        (hinv_L3_eps.const_mul (8 * (C₂ + C₃ + 388410)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom0
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    have hL2_pow7 : ∀ᶠ N : ℕ in atTop,
        (Real.log (Real.log (Real.log (N : ℝ)))) ^ 7 ≤ Real.log (Real.log (N : ℝ)) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp_tendsto hL2_top
      filter_upwards [hL2_top.eventually_gt_atTop 1,
        ho.tendsto_div_nhds_zero.eventually_lt_const one_pos] with N h1 hlt
      dsimp only [Function.comp_def] at hlt
      have hL2_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith only [h1]
      have hlt' : Real.log (Real.log (Real.log (N : ℝ))) <
          (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 7) :=
        (div_lt_one (Real.rpow_pos_of_pos hL2_pos _)).mp hlt
      calc (Real.log (Real.log (Real.log (N : ℝ)))) ^ 7
          ≤ ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 7)) ^ 7 :=
            pow_le_pow_left₀ (Real.log_nonneg h1.le) hlt'.le 7
        _ = Real.log (Real.log (N : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]; norm_num
    have hlogN_big : ∀ᶠ N : ℕ in atTop,
        2 * (Real.log (Real.log (N : ℝ))) ^ 2 * Real.log (Real.log (Real.log (N : ℝ))) ≤
          Real.log (N : ℝ) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards
        [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2,
         hL2_top.eventually_gt_atTop 16,
         ho.tendsto_div_nhds_zero.eventually_lt_const one_pos] with N hlog2 hL2_16 hlt
      dsimp only [Function.comp_def] at hlog2 hlt
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog2]
      have hlt' : Real.log (Real.log (N : ℝ)) < (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) :=
        (div_lt_one (Real.rpow_pos_of_pos hlog_pos _)).mp hlt
      have hL2_pow4 : (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) := by
        calc (Real.log (Real.log (N : ℝ))) ^ 4
            ≤ ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 :=
              pow_le_pow_left₀ (by linarith only [hL2_16]) hlt'.le 4
          _ = Real.log (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
      have hL3_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by linarith only [hL2_16])).trans (by linarith only [])
      have hL2_sq : 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := sq_nonneg _
      have h1 : 2 * (Real.log (Real.log (N : ℝ))) ^ 2 *
          Real.log (Real.log (Real.log (N : ℝ))) ≤
          2 * (Real.log (Real.log (N : ℝ))) ^ 3 := by nlinarith only [hL3_le, hL2_sq]
      have h2 : 2 * (Real.log (Real.log (N : ℝ))) ^ 3 ≤ (Real.log (Real.log (N : ℝ))) ^ 4 := by
        nlinarith only [hL2_16, pow_nonneg (by linarith only [hL2_16] :
          0 ≤ Real.log (Real.log (N : ℝ))) 3]
      linarith only [h1, h2, hL2_pow4]
    have hL3_eps_big : ∀ᶠ N : ℕ in atTop,
        8 * (C₁ + C₃ + C₄ + |A| + 20) ≤ (Real.log (Real.log (Real.log (N : ℝ)))) ^ ε' :=
      ((tendsto_rpow_atTop hε'_pos).comp hL3_top).eventually_ge_atTop
        (8 * (C₁ + C₃ + C₄ + |A| + 20))
    have hsq_big : ∀ᶠ N : ℕ in atTop, Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ) :=
      hsq_top.eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))
    filter_upwards [eventually_ge_atTop (max (max N₁ N₂) (max N₃ 16)),
      hsq_big, hL3_top.eventually_ge_atTop 100, hL2_pow7, hlogN_big, hL3_eps_big]
      with N hN_ge hN_sq hL3_100 hpow7 hlogN_b hL3_eps
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
    have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
    have hN_gt_eee : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith only [h1, Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
      exact lt_of_lt_of_le hN_sq hsq_le
    have hM := hMain N hN1
    have hSm := hSmall N hN2
    have hSi := hSieve N hN3
    have hMn := hMean N hN_gt_eee hlogN_b
    dsimp only at hM hSm hSi hMn
    exact eps_finite_N_bad_density_le rfl rfl rfl rfl (fun _ ↦ Iff.rfl) hε'_pos hε'_half
      hC₂ hC₃ hC₄ rfl hN16 hN_sq hL3_100 hpow7 hlogN_b hL3_eps hM hSm hSi hMn
  rw [← Nat.eventually_densityOneFilter_iff_density_one]
  filter_upwards [hmain_ev] with n ⟨hn_eee, hbd⟩
  have he1 : Real.exp 1 < Real.exp (Real.exp 1) :=
    Real.exp_lt_exp.mpr (by linarith only [Real.add_one_lt_exp (one_ne_zero' ℝ)])
  refine ⟨lt_trans (Real.exp_lt_exp.mpr he1) hn_eee, ?_⟩
  have hln : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_eee
  have hlln : Real.exp 1 < Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hln
  have hllln : 1 < Real.log (Real.log (Real.log (n : ℝ))) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlln
  have hrpow : (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε') ≤
      (Real.log (Real.log (Real.log (n : ℝ)))) ^ (-1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hllln.le (by linarith only [hε'_le])
  exact hbd.trans (mul_le_mul_of_nonneg_left hrpow (lt_trans (Real.exp_pos 1) hlln).le)

end PaperLib.ArithmeticFunction
