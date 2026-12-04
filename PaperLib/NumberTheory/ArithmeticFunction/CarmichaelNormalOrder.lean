module

public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder

import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Normal Order of Carmichael's Function and Totient-of-Carmichael

This module proves unconditionally the classical normal-order theorems for Carmichael's
$\lambda$-function and $\varphi(\lambda(n))$, together with reusable iterated-log normal-order
transfer principles, Banks–Luca–Saidak–Stănică (BLSS) logarithmic inequalities, and
valuation-excess and prime-reciprocal moment bounds:

1. **Logarithmic ratio normal-order helpers and BLSS inequalities**: transfer and cancellation for
   $\log(u(n) / v(n))$ along `Nat.densityOneFilter`, and the pointwise sandwich
   $0 \le \log(\lambda(\varphi(n)) / \lambda(\lambda(n))) \le \log(\varphi(n) / \lambda(n))$.
2. **Slowly varying iterated-logarithm scale transfers**: reduction of `Nat.HasNormalOrder` at
   $(\log \log n)(\log \log \log n)$ and $(\log \log n)^2 (\log \log \log n)$ to fixed-scale
   exceptional counts on $[1, N]$, plus the asymptotic comparison
   $(\log \log n)(\log \log \log n) = o\bigl((\log \log n)^2 (\log \log \log n)\bigr)$.
3. **Combinatorial valuation excess and small-prime valuation averages**: prime-factor expansion of
   $\log(\varphi(m) / \lambda(m))$, pointwise upper bound on
   $\nu_q(\varphi(m)) - \nu_q(\lambda(m))$, prime-sum and prime-power reciprocal bounds, small-prime
   valuation $L^1$ bounds via Chebyshev's $\psi$ and $\vartheta$, and the Brun–Titchmarsh count for
   $q^\alpha \mid \lambda(n)$.
4. **Erdős (1955) and Banks–Luca–Saidak–Stănică (2005) normal orders**: $\log(\varphi(n) /
   \lambda(n))$, $\log(n / \lambda(n))$, and $\log(n / \varphi(\lambda(n)))$ each have
   Hardy–Ramanujan normal order $(\log \log n)(\log \log \log n)$.

## Main declarations

- `Nat.hasNormalOrder_log_div_of_isLittleO`, `Nat.isLittleOAlmostAll_log_div_of_hasNormalOrder`.
- `ArithmeticFunction.log_carmichael_totient_div_carmichael_carmichael_nonneg` and
  the BLSS upper bound on $\log(\lambda(\varphi(n)) / \lambda(\lambda(n)))$.
- `Nat.isLittleO_log_log_mul_log_log_log_atTop`,
  `Nat.hasNormalOrder_log_log_mul_log_log_log_of_tendsto`,
  `Nat.hasNormalOrder_log_log_sq_mul_log_log_log_of_tendsto`.
- `Finset.card_filter_lt_le_of_sum_le`, `Finset.card_filter_lt_abs_le_of_sum_sq_le`,
  `Nat.card_sub_one_le_sum_ordered_pairs`.
- `Nat.sum_primesLE_log_div_sub_one_sq_sub_log_div_le`, `Nat.sum_primesLE_log_le_two_mul`,
  `Nat.sum_Icc_factorization_sub_one_le`, `Nat.sum_Icc_inv_prime_pow_gt_le`,
  `Nat.sum_Icc_inv_totient_prime_pow_le_four_div`, `Nat.sum_Icc_valuation_small_primes_le`.
- `ArithmeticFunction.log_totient_div_carmichael_eq_sum_primeFactors`,
  `ArithmeticFunction.factorization_totient_sub_carmichael_le`,
  `ArithmeticFunction.card_filter_pow_dvd_carmichael_le`.
- `ArithmeticFunction.hasNormalOrder_log_totient_div_carmichael`,
  `ArithmeticFunction.hasNormalOrder_log_div_carmichael`,
  `ArithmeticFunction.hasNormalOrder_log_div_totient_carmichael`.
-/

public section

open Filter Finset
open scoped Asymptotics Topology

/-! ### Part 1: Logarithmic ratio normal-order helpers and BLSS inequalities -/

namespace Nat

/-- Logarithmic ratio normal-order transfer: if $u(n), v(n) \ne 0$ along `Nat.densityOneFilter`,
$\log(n / u(n))$ has normal order $g_1(n)$, $\log(n / v(n))$ has normal order $g_2(n)$, and
$g_1 = o(g_2)$ along `Nat.densityOneFilter`, then $\log(u(n) / v(n))$ has normal order $g_2(n)$. -/
theorem hasNormalOrder_log_div_of_isLittleO {u v g₁ g₂ : ℕ → ℝ}
    (hu : ∀ᶠ n in densityOneFilter, u n ≠ 0) (hv : ∀ᶠ n in densityOneFilter, v n ≠ 0)
    (h₁ : HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / u n)) g₁)
    (h₂ : HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / v n)) g₂)
    (ho : g₁ =o[densityOneFilter] g₂) :
    HasNormalOrder (fun n ↦ Real.log (u n / v n)) g₂ := by
  have hn_nz : ∀ᶠ n : ℕ in densityOneFilter, (n : ℝ) ≠ 0 :=
    ((eventually_gt_atTop 0).filter_mono densityOneFilter_le_atTop).mono fun _ hn ↦
      Nat.cast_ne_zero.mpr hn.ne'
  refine (show HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / v n) - Real.log ((n : ℝ) / u n)) g₂ by
    simpa only [sub_eq_add_neg] using h₂.add_isLittleO (isLittleOAlmostAll_iff_isLittleO.mpr
      (h₁.isBigO.trans_isLittleO ho).neg_left)).congr_eventually ?_
  filter_upwards [hn_nz, hu, hv] with n hn hun hvn
  rw [Real.log_div hn hvn, Real.log_div hn hun, Real.log_div hun hvn]; ring

/-- Logarithmic ratio cancellation: if $u(n), v(n) \ne 0$ along `Nat.densityOneFilter`, and both
$\log(n / u(n))$ and $\log(n / v(n))$ have normal order $g(n)$, then $\log(u(n) / v(n)) = o(g(n))$
for almost all $n$. -/
theorem isLittleOAlmostAll_log_div_of_hasNormalOrder {u v g : ℕ → ℝ}
    (hu : ∀ᶠ n in densityOneFilter, u n ≠ 0) (hv : ∀ᶠ n in densityOneFilter, v n ≠ 0)
    (h₁ : HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / u n)) g)
    (h₂ : HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / v n)) g) :
    IsLittleOAlmostAll (fun n ↦ Real.log (u n / v n)) g := by
  have hn_nz : ∀ᶠ n : ℕ in densityOneFilter, (n : ℝ) ≠ 0 :=
    ((eventually_gt_atTop 0).filter_mono densityOneFilter_le_atTop).mono fun _ hn ↦
      Nat.cast_ne_zero.mpr hn.ne'
  refine isLittleOAlmostAll_iff_isLittleO.mpr
    ((isLittleOAlmostAll_iff_isLittleO.mp (h₂.sub_isLittleOAlmostAll h₁)).congr' ?_
      EventuallyEq.rfl)
  filter_upwards [hn_nz, hu, hv] with n hn hun hvn
  rw [Real.log_div hn hvn, Real.log_div hn hun, Real.log_div hun hvn]; ring

end Nat

namespace ArithmeticFunction

/-- Pointwise nonnegativity of $\log(\lambda(\varphi(n)) / \lambda(\lambda(n)))$ for all
$n \in \mathbb{N}$ (including $n = 0$ via $\log 0 = 0$). -/
theorem log_carmichael_totient_div_carmichael_carmichael_nonneg (n : ℕ) :
    0 ≤ Real.log ((carmichael n.totient : ℝ) / (carmichael (carmichael n) : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr
      (carmichael_pos (carmichael_ne_zero hn)))).mpr
      (by exact_mod_cast carmichael_carmichael_le_carmichael_totient n))

/-- Logarithmic BLSS sandwich inequality: for every $n \in \mathbb{N}$,
$\log(\lambda(\varphi(n)) / \lambda(\lambda(n))) \le \log(\varphi(n) / \lambda(n))$. -/
theorem log_carmichael_totient_div_carmichael_carmichael_le_log_totient_div_carmichael (n : ℕ) :
    Real.log ((carmichael n.totient : ℝ) / (carmichael (carmichael n) : ℝ)) ≤
      Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hcc_pos : (0 : ℝ) < carmichael (carmichael n) :=
      Nat.cast_pos.mpr (carmichael_pos (carmichael_ne_zero hn))
    have hc_pos : (0 : ℝ) < carmichael n := Nat.cast_pos.mpr (carmichael_pos hn)
    have hct_pos : (0 : ℝ) < carmichael n.totient :=
      Nat.cast_pos.mpr (carmichael_pos (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne')
    refine Real.log_le_log (div_pos hct_pos hcc_pos) ?_
    rw [div_le_div_iff₀ hcc_pos hc_pos, mul_comm (n.totient : ℝ)]
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (carmichael_pos (carmichael_ne_zero hn))
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))) (carmichael_totient_mul_carmichael_dvd n)

end ArithmeticFunction

/-! ### Part 2: Slowly varying iterated-logarithm scales and exceptional-set transfers -/

namespace Nat

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat_atTop

/-- Asymptotic scale separation:
$(\log \log n)(\log \log \log n) = o\bigl((\log \log n)^2 (\log \log \log n)\bigr)$ as
$n \to \infty$. -/
theorem isLittleO_log_log_mul_log_log_log_atTop :
    (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) =o[atTop]
      (fun n : ℕ ↦
        (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1,
      tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with n hl3 hl2 h0
    exact absurd h0 (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)).ne'
  · refine (show Tendsto (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_log_log_nat_atTop).congr' ?_
    filter_upwards [tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1,
      tendsto_log_log_nat_atTop.eventually_gt_atTop 1] with n hl3 hl2
    field_simp [(by linarith : Real.log (Real.log (n : ℝ)) ≠ 0),
      (by linarith : Real.log (Real.log (Real.log (n : ℝ))) ≠ 0)]

private lemma hasNormalOrder_of_slowly_varying {f g : ℕ → ℝ} (M B₀ : ℝ) (hM : 1 ≤ M)
    (hgt_zero : ∀ᶠ N : ℕ in atTop, 0 < g N)
    (hratio : ∀ N n : ℕ, B₀ < (N : ℝ) → Real.sqrt (N : ℝ) < (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      0 < g n ∧ 0 ≤ g N - g n ∧ g N ≤ M * g n)
    (hshift : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, Real.sqrt (N : ℝ) < (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
        g N - g n ≤ (ε / (2 * M)) * g N)
    (hexc : ∀ ε > 0, Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (fun n ↦ ε * g N < |f n - g N|)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    HasNormalOrder f g := by
  classical
  refine HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦ ?_
  have hsqrt0 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hsqrt0.add (hexc (ε / (2 * M)) (by positivity)))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ⌈B₀⌉₊, hgt_zero, hshift ε hε] with
    N hN1 hNB hgN_pos hsh
  have hNR_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNB_r : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
  have hsub : (Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|) ⊆ Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊ ∪
      (Icc 1 N).filter (fun n ↦ (ε / (2 * M)) * g N < |f n - g N|) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnIcc, hbad⟩
    by_cases hle : (n : ℝ) ≤ Real.sqrt (N : ℝ)
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hnIcc).1,
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hle⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hnIcc, ?_⟩); by_contra hgood; push Not at hgood
      have hgt := not_le.mp hle; have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hnIcc).2
      rcases hratio N n hNB_r hgt hnN with ⟨hgn_pos, hdiff_nn, hM_le⟩
      have hsh_n := hsh n hgt hnN; rw [abs_of_pos hgn_pos] at hbad
      have htri : |f n - g n| ≤ |f n - g N| + (g N - g n) := by
        rw [show f n - g n = (f n - g N) + (g N - g n) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hdiff_nn])
      have hgn_le : (ε / M) * g N ≤ ε * g n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hM_le hε.le]
      linarith [show (ε / (2 * M)) * g N + (ε / (2 * M)) * g N = (ε / M) * g N by ring]
  have hcard : (((Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)).card : ℝ) ≤
      Real.sqrt (N : ℝ) +
        (((Icc 1 N).filter (fun n ↦ (ε / (2 * M)) * g N < |f n - g N|)).card : ℝ) := by
    have hc1 : (((Icc 1 N).filter (fun n ↦ ε * |g n| < |f n - g n|)).card : ℝ) ≤
        ((Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊).card : ℝ) +
          (((Icc 1 N).filter (fun n ↦ (ε / (2 * M)) * g N < |f n - g N|)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith [show ((Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊).card : ℝ) ≤ Real.sqrt (N : ℝ) by
      simpa using Nat.floor_le (Real.sqrt_nonneg (N : ℝ))]
  have hsqrt_div : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    rw [div_eq_div_iff hNR_pos.ne' (Real.sqrt_pos.mpr hNR_pos).ne', one_mul,
      Real.mul_self_sqrt hNR_pos.le]
  exact (div_le_div_of_nonneg_right hcard hNR_pos.le).trans_eq (by rw [add_div, hsqrt_div])

private lemma scale_bounds_of_sqrt_lt {N n : ℕ}
    (hNB : (Real.exp (Real.exp (Real.exp 1)) + 1) ^ 2 < (N : ℝ))
    (hsqrt : Real.sqrt (N : ℝ) < (n : ℝ)) (hnN : (n : ℝ) ≤ (N : ℝ)) :
    1 < Real.log (Real.log (n : ℝ)) ∧ 1 < Real.log (Real.log (Real.log (n : ℝ))) ∧
      Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ 1 ∧
      Real.log (Real.log (Real.log (N : ℝ))) - Real.log (Real.log (Real.log (n : ℝ))) ≤ 1 ∧
      Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) := by
  have hsqrt_gt : Real.exp (Real.exp (Real.exp 1)) < Real.sqrt (N : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hNB; rw [Real.sqrt_sq (by positivity)] at hlt
    linarith
  have hn_eee : Real.exp (Real.exp (Real.exp 1)) < (n : ℝ) := lt_trans hsqrt_gt hsqrt
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hn_ee : Real.exp (Real.exp 1) < (n : ℝ) :=
    lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr he1)) hn_eee
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hn_ee
  have hl1 : Real.exp (Real.exp 1) < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_eee
  have hl2 : Real.exp 1 < Real.log (Real.log (n : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hl1
  have hl3 : 1 < Real.log (Real.log (Real.log (n : ℝ))) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl2
  have hm2 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (Real.log_pos hn1) (Real.log_le_log (by linarith) hnN)
  have hd2 : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (n : ℝ)) ≤ 1 := by
    have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by linarith) hnN
    have hsq : (N : ℝ) < (n : ℝ) ^ 2 := by
      have hm := mul_lt_mul hsqrt hsqrt.le (Real.sqrt_pos.mpr hN_pos) (by linarith)
      rwa [Real.mul_self_sqrt hN_pos.le, ← sq] at hm
    have h := Real.log_lt_log
      (lt_of_lt_of_le (Real.log_pos hn1) (Real.log_le_log (by linarith) hnN))
      (by simpa [Real.log_pow] using Real.log_lt_log hN_pos hsq : Real.log N < 2 * Real.log n)
    rw [Real.log_mul two_ne_zero (Real.log_pos hn1).ne'] at h; linarith [Real.log_two_le_one]
  have hd3 : Real.log (Real.log (Real.log (N : ℝ))) -
      Real.log (Real.log (Real.log (n : ℝ))) ≤ 1 := by
    have h := Real.log_lt_log (by linarith)
      (by linarith : Real.log (Real.log (N : ℝ)) < 2 * Real.log (Real.log (n : ℝ)))
    rw [Real.log_mul two_ne_zero (by linarith)] at h; linarith [Real.log_two_le_one]
  exact ⟨lt_trans he1 hl2, hl3, hm2, Real.log_le_log (by linarith) hm2, hd2, hd3,
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩

/-- Reduction of `Nat.HasNormalOrder` at scale $(\log \log n)(\log \log \log n)$ to vanishing
fixed-scale exceptional counts on $[1, N]$. -/
theorem hasNormalOrder_log_log_mul_log_log_log_of_tendsto {f : ℕ → ℝ}
    (h : ∀ ε > 0, Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (fun n ↦
        ε * (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))) <
          |f n - Real.log (Real.log (N : ℝ)) *
            Real.log (Real.log (Real.log (N : ℝ)))|)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    HasNormalOrder f
      (fun n ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  let B₀ : ℝ := (Real.exp (Real.exp (Real.exp 1)) + 1) ^ 2
  refine hasNormalOrder_of_slowly_varying 4 B₀ (by norm_num) ?_ ?_ ?_ h
  · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
      tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with N h1 h2
    exact mul_pos (by linarith) (by linarith)
  · intro N n hNB hsqrt hnN
    rcases scale_bounds_of_sqrt_lt hNB hsqrt hnN with ⟨hl2, hl3, hm2, hm3, hd2, hd3, _⟩
    exact ⟨mul_pos (by linarith) (by linarith),
      sub_nonneg.mpr (mul_le_mul hm2 hm3 (by linarith) (by linarith)), by nlinarith⟩
  · intro ε hε
    filter_upwards [eventually_gt_atTop ⌈B₀⌉₊,
      tendsto_log_log_log_nat_atTop.eventually_gt_atTop (16 / ε)] with N hNB hNl3 n hsqrt hnN
    have hNB_r : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
    rcases scale_bounds_of_sqrt_lt hNB_r hsqrt hnN with ⟨hl2, hl3, hm2, hm3, hd2, hd3, hl32⟩
    have hmul : 16 < Real.log (Real.log (Real.log (N : ℝ))) * ε := (div_lt_iff₀ hε).mp hNl3
    nlinarith

/-- Reduction of `Nat.HasNormalOrder` at scale $(\log \log n)^2 (\log \log \log n)$ to vanishing
fixed-scale exceptional counts on $[1, N]$. -/
theorem hasNormalOrder_log_log_sq_mul_log_log_log_of_tendsto {f : ℕ → ℝ}
    (h : ∀ ε > 0, Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (fun n ↦
        ε * ((Real.log (Real.log (N : ℝ))) ^ 2 * Real.log (Real.log (Real.log (N : ℝ)))) <
          |f n - (Real.log (Real.log (N : ℝ))) ^ 2 *
            Real.log (Real.log (Real.log (N : ℝ)))|)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    HasNormalOrder f
      (fun n ↦ (Real.log (Real.log (n : ℝ))) ^ 2 * Real.log (Real.log (Real.log (n : ℝ)))) := by
  let B₀ : ℝ := (Real.exp (Real.exp (Real.exp 1)) + 1) ^ 2
  refine hasNormalOrder_of_slowly_varying 8 B₀ (by norm_num) ?_ ?_ ?_ h
  · filter_upwards [tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
      tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with N h1 h2
    exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  · intro N n hNB hsqrt hnN
    rcases scale_bounds_of_sqrt_lt hNB hsqrt hnN with ⟨hl2, hl3, hm2, hm3, hd2, hd3, _⟩
    have hm := mul_le_mul
      (by nlinarith : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ 4 * (Real.log (Real.log (n : ℝ))) ^ 2)
      (by linarith : Real.log (Real.log (Real.log (N : ℝ))) ≤
        2 * Real.log (Real.log (Real.log (n : ℝ)))) (by linarith) (by positivity)
    exact ⟨mul_pos (sq_pos_of_pos (by linarith)) (by linarith),
      sub_nonneg.mpr (mul_le_mul (pow_le_pow_left₀ (by linarith) hm2 2) hm3
        (by linarith) (sq_nonneg _)), by linarith⟩
  · intro ε hε
    filter_upwards [eventually_gt_atTop ⌈B₀⌉₊,
      tendsto_log_log_log_nat_atTop.eventually_gt_atTop (48 / ε)] with N hNB hNl3 n hsqrt hnN
    have hNB_r : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
    rcases scale_bounds_of_sqrt_lt hNB_r hsqrt hnN with ⟨hl2, hl3, hm2, hm3, hd2, hd3, hl32⟩
    set a := Real.log (Real.log (N : ℝ)); set b := Real.log (Real.log (n : ℝ))
    set c := Real.log (Real.log (Real.log (N : ℝ)))
    set d := Real.log (Real.log (Real.log (n : ℝ)))
    have hdiff : a ^ 2 * c - b ^ 2 * d ≤ 3 * a ^ 2 := by
      have hid : a ^ 2 * c - b ^ 2 * d = (a - b) * (a + b) * c + b ^ 2 * (c - d) := by ring
      have ht1 : (a - b) * (a + b) * c ≤ 2 * a ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (a - b) * (a + b) ≤ 2 * a)
          (by linarith : 0 ≤ c)]
      nlinarith [mul_le_mul_of_nonneg_left hd3 (sq_nonneg b)]
    have hmul : 48 < c * ε := (div_lt_iff₀ hε).mp hNl3
    nlinarith [sq_nonneg a]

end Nat

/-! ### Part 3: Combinatorial valuation excess, prime-reciprocal bounds, and Markov–Chebyshev -/

/-- Finite Markov inequality: if $f \ge 0$ on $s$, $t > 0$, and $\sum_{a \in s} f(a) \le B$, then
$\#\{a \in s : t < f(a)\} \le B / t$. -/
theorem Finset.card_filter_lt_le_of_sum_le {α : Type*} {s : Finset α} {f : α → ℝ} {t B : ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (ht : 0 < t) (hsum : ∑ a ∈ s, f a ≤ B) :
    ((s.filter (fun a ↦ t < f a)).card : ℝ) ≤ B / t := by
  rw [le_div_iff₀ ht]
  calc ((s.filter (fun a ↦ t < f a)).card : ℝ) * t
      = ∑ _ ∈ s.filter (fun a ↦ t < f a), t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ s.filter (fun a ↦ t < f a), f a := sum_le_sum fun a ha ↦ (mem_filter.mp ha).2.le
    _ ≤ ∑ a ∈ s, f a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ ↦ hf a ha
    _ ≤ B := hsum

/-- Finite Chebyshev inequality: if $t > 0$ and $\sum_{a \in s} f(a)^2 \le B$, then
$\#\{a \in s : t < |f(a)|\} \le B / t^2$. -/
theorem Finset.card_filter_lt_abs_le_of_sum_sq_le {α : Type*} {s : Finset α} {f : α → ℝ}
    {t B : ℝ} (ht : 0 < t) (hsum : ∑ a ∈ s, (f a) ^ 2 ≤ B) :
    ((s.filter (fun a ↦ t < |f a|)).card : ℝ) ≤ B / t ^ 2 := by
  have h1 : s.filter (fun a ↦ t < |f a|) = s.filter (fun a ↦ t ^ 2 < (f a) ^ 2) := by
    ext a; simp only [mem_filter]; refine and_congr_right fun _ ↦ ?_; rw [← sq_abs (f a)]
    exact ⟨fun h ↦ pow_lt_pow_left₀ h ht.le two_ne_zero,
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h⟩
  rw [h1]; exact card_filter_lt_le_of_sum_le (fun _ _ ↦ sq_nonneg _) (pow_pos ht 2) hsum

private lemma add_sum_sub_max_sup_le {ι : Type*} (s : Finset ι) (a : ℕ) (b : ι → ℕ) :
    (a + ∑ i ∈ s, b i) - max a (s.sup b) ≤
      a + (∑ i ∈ s, (b i - 1)) + ((s.filter (fun i ↦ 1 ≤ b i)).card - 1) := by
  classical
  have hdecomp : ∑ i ∈ s, b i = (s.filter (fun i ↦ 1 ≤ b i)).card + ∑ i ∈ s, (b i - 1) := by
    have h1 : ∀ i ∈ s, b i = (if 1 ≤ b i then 1 else 0) + (b i - 1) := fun i _ ↦ by
      split_ifs <;> omega
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  by_cases hcard : (s.filter (fun i ↦ 1 ≤ b i)).card = 0
  · have hb0 : ∀ i ∈ s, b i = 0 := fun i hi ↦ by
      have hnot : i ∉ s.filter (fun i ↦ 1 ≤ b i) := by rw [card_eq_zero.mp hcard]; simp
      rw [mem_filter, not_and] at hnot; have := hnot hi; omega
    rw [sum_eq_zero hb0, add_zero]; have : a ≤ max a (s.sup b) := le_max_left _ _; omega
  · obtain ⟨i₀, hi₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hcard)
    rcases mem_filter.mp hi₀ with ⟨his, hb1⟩
    have hmax1 : 1 ≤ max a (s.sup b) :=
      le_trans (le_trans hb1 (le_sup (f := b) his)) (le_max_right _ _)
    omega

/-- Ordered-pair upper bound for truncated cardinality: for any finite $s \subseteq \mathbb{N}$,
$\max(\# s - 1, 0) \le \#\{(p_1, p_2) \in s \times s : p_1 < p_2\}$. -/
theorem Nat.card_sub_one_le_sum_ordered_pairs (s : Finset ℕ) :
    ((s.card - 1 : ℕ) : ℝ) ≤ ∑ p₁ ∈ s, ∑ _ ∈ s.filter (p₁ < ·), (1 : ℝ) := by
  have hle_nat : ∀ u : Finset ℕ, u.card - 1 ≤ ∑ p₁ ∈ u, (u.filter (p₁ < ·)).card := fun u ↦ by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [sum_cons, card_cons]
      have hrest : ∑ p₁ ∈ t, ((cons a t hat).filter (p₁ < ·)).card =
          (t.filter (· < a)).card + ∑ p₁ ∈ t, (t.filter (p₁ < ·)).card := by
        rw [show (t.filter (· < a)).card = ∑ p₁ ∈ t, if p₁ < a then 1 else 0 by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one], ← sum_add_distrib]
        refine sum_congr rfl fun p₁ _ ↦ ?_; rw [filter_cons]
        split_ifs with hpa
        · rw [card_cons, add_comm]
        · simp
      have ha_part : (t.filter (a < ·)).card + (t.filter (· < a)).card = t.card := by
        have heq : t.filter (¬ a < ·) = t.filter (· < a) :=
          filter_congr fun b hb ↦ by have : b ≠ a := fun h ↦ hat (h ▸ hb); omega
        rw [← heq, card_filter_add_card_filter_not]
      have hcons_a : ((cons a t hat).filter (a < ·)).card = (t.filter (a < ·)).card := by
        rw [filter_cons, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl a h).elim]
      rw [hrest, hcons_a]; omega
  rw [show (∑ p₁ ∈ s, ∑ _ ∈ s.filter (p₁ < ·), (1 : ℝ)) =
    ((∑ p₁ ∈ s, (s.filter (p₁ < ·)).card : ℕ) : ℝ) by simp [sum_const]]
  exact_mod_cast hle_nat s

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_le_one]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h; linarith

private lemma sum_primesLE_inv_mul_sqrt_le (M : ℕ) :
    ∑ q ∈ Nat.primesLE M, (1 / ((q : ℝ) * Real.sqrt q)) ≤ 2 :=
  (sum_le_sum_of_subset_of_nonneg (fun q hq ↦
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.two_le, (Nat.mem_primesLE.mp hq).1⟩)
    fun _ _ _ ↦ by positivity).trans (Real.sum_Icc_two_inv_mul_sqrt_le M)

private lemma primeFactors_eq_primesLE_filter_dvd {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors = (Nat.primesLE N).filter (· ∣ n) := by
  ext p; simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd hn1 hd).trans hnN, hp⟩, hd⟩,
    fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd, by omega⟩⟩

private lemma sum_range_one_div_pow_le_two {q : ℕ} (hq : q.Prime) (m : ℕ) :
    ∑ j ∈ range m, (1 / (q : ℝ)) ^ j ≤ 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h12 : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq2
  rw [geom_sum_eq (by rw [one_div, inv_ne_one]; linarith),
    show ((1 / (q : ℝ)) ^ m - 1) / (1 / (q : ℝ) - 1) =
      (1 - (1 / (q : ℝ)) ^ m) / (1 - 1 / (q : ℝ)) by
        rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]]
  exact (div_le_div₀ zero_le_one (sub_le_self 1 (by positivity))
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by norm_num)

private lemma sum_Icc_one_div_pow_le {q : ℕ} (hq : q.Prime) (a K : ℕ) :
    ∑ α ∈ Icc a K, (1 / (q : ℝ)) ^ α ≤ 2 / (q : ℝ) ^ a := by
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]; simp_rw [pow_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_range_one_div_pow_le_two hq _) (by positivity)).trans_eq
    (by rw [one_div_pow]; ring)

private lemma half_prime_pow_le_totient {q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α) :
    ((q ^ α : ℕ) : ℝ) / 2 ≤ ((q ^ α).totient : ℝ) := by
  rw [Nat.totient_prime_pow hq hα]; have hq2 := hq.two_le
  have hnat : q ^ α ≤ 2 * (q ^ (α - 1) * (q - 1)) := by
    calc q ^ α = q ^ (α - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hα]
      _ ≤ q ^ (α - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (q ^ (α - 1) * (q - 1)) := by ring
  have hc : ((q ^ α : ℕ) : ℝ) ≤ ((2 * (q ^ (α - 1) * (q - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc; linarith

private lemma sum_inv_primesCongrOne_prime_pow_le {N q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (1 / (p : ℝ)) ≤
      218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
  have hy : 1 < Real.log (Real.log (N : ℝ)) := Real.one_lt_log_log_of_exp_exp_lt hN
  have hpow : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos α)
  calc _ ≤ 109 * (Real.log (Real.log (N : ℝ)) / (((q ^ α : ℕ) : ℝ) / 2)) :=
        (Nat.sum_inv_primesCongrOne_le (Nat.one_le_pow α q hq.pos) hN).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (half_pos hpow)
            (half_prime_pow_le_totient hq hα)) (by norm_num))
    _ = 218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
        field_simp [hpow.ne']; ring

private lemma sum_primesCongrOne_card_dvd_le {N q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤
      218 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
  have hNR : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hN
  calc _ ≤ (N : ℝ) * ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ), (1 / (p : ℝ)) := by
        rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_; rw [← div_eq_mul_one_div]
        simpa [Nat.floor_natCast] using
          Nat.card_filter_dvd_Icc_le (Nat.mem_primesCongrOne_iff.mp hp).1.one_le hNR.le
    _ ≤ (N : ℝ) * (218 * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_primesCongrOne_prime_pow_le hq hα hN) hNR.le
    _ = 218 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by ring

private lemma factorization_eq_sum_Icc_dvd {m q K : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hK : m.factorization q ≤ K) :
    (m.factorization q : ℝ) = ∑ α ∈ Icc 1 K, if q ^ α ∣ m then (1 : ℝ) else 0 := by
  rw [← sum_filter, show (Icc 1 K).filter (fun α ↦ q ^ α ∣ m) = Icc 1 (m.factorization q) by
    ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm]; omega,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

private lemma factorization_sub_one_eq_sum_Icc_dvd {m q K : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hK : m.factorization q ≤ K) :
    ((m.factorization q - 1 : ℕ) : ℝ) = ∑ α ∈ Icc 2 K, if q ^ α ∣ m then (1 : ℝ) else 0 := by
  rw [← sum_filter, show (Icc 2 K).filter (fun α ↦ q ^ α ∣ m) = Icc 2 (m.factorization q) by
    ext α; simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization hm]; omega,
    sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1

private lemma factorization_le_log_two_succ {m q N : ℕ} (hm : m ≠ 0) (hmN : m ≤ N) (hq : q.Prime) :
    m.factorization q ≤ Nat.log 2 N + 1 := by
  by_cases h0 : m.factorization q = 0
  · omega
  · exact (Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le _).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m q)).trans hmN))).trans
      (Nat.le_succ _)

private lemma primesLE_filter_dvd_sub_one_eq (N d : ℕ) :
    (Nat.primesLE N).filter (fun p ↦ d ∣ p - 1) = Nat.primesCongrOne d (N : ℝ) := by
  ext p; rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor, Nat.floor_natCast]
  exact ⟨fun ⟨⟨hle, hpr⟩, hd⟩ ↦ ⟨hpr, hle,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩,
    fun ⟨hpr, hle, hm⟩ ↦ ⟨⟨hle, hpr⟩, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
      (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hm⟩)).2⟩⟩

namespace ArithmeticFunction

/-- Exact prime-factor expansion of $\log(\varphi(m) / \lambda(m))$ for any $m \ne 0$:
$\log(\varphi(m) / \lambda(m)) = \sum_{q \mid \varphi(m)} (\nu_q(\varphi(m)) - \nu_q(\lambda(m)))
\log q$. -/
theorem log_totient_div_carmichael_eq_sum_primeFactors {m : ℕ} (hm : m ≠ 0) :
    Real.log ((m.totient : ℝ) / (carmichael m : ℝ)) =
      ∑ q ∈ m.totient.primeFactors,
        ((m.totient.factorization q - (carmichael m).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) := by
  have hdvd := carmichael_dvd_totient m; have hc_pos : 0 < carmichael m := carmichael_pos hm
  have hφ_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  let d : ℕ := m.totient / carmichael m
  have hd_ne : d ≠ 0 := (Nat.div_pos (carmichael_le_totient m) hc_pos).ne'
  have hratio : (m.totient : ℝ) / (carmichael m : ℝ) = (d : ℝ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr hc_pos.ne')).mpr
      (by exact_mod_cast (Nat.div_mul_cancel hdvd).symm)
  rw [hratio, congr_arg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hd_ne),
    Nat.cast_prod, Real.log_prod]
  · simp_rw [Nat.cast_pow, Real.log_pow]
    have hsub : d.primeFactors ⊆ m.totient.primeFactors := fun q hq ↦ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd), hφ_pos.ne'⟩
    rw [sum_subset hsub fun q _ hqd ↦ by
      rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization d ▸ hqd),
        Nat.cast_zero, zero_mul]]
    exact sum_congr rfl fun q _ ↦ by dsimp only [d]; rw [factorization_totient_div_carmichael m q]
  · exact fun q hq ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)

/-- Pointwise upper bound on the $q$-adic valuation excess $\nu_q(\varphi(m)) - \nu_q(\lambda(m))$
for $m \ne 0$ and prime $q$ (with truncated natural subtraction $\max(a - 1, 0)$): bounded by
$\mathbf{1}_{q = 2} + (\nu_q(m) - 1) + \sum_{p \mid m} (\nu_q(p - 1) - 1) +
(\#\{p \mid m : q \mid p - 1\} - 1)$. -/
theorem factorization_totient_sub_carmichael_le {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) :
    m.totient.factorization q - (carmichael m).factorization q ≤
      (if q = 2 then 1 else 0) + (m.factorization q - 1) +
        (∑ p ∈ m.primeFactors, ((p - 1).factorization q - 1)) +
        ((m.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1) := by
  have hfilt : m.primeFactors.filter (fun p ↦ 1 ≤ (p - 1).factorization q) =
      m.primeFactors.filter (fun p ↦ q ∣ p - 1) := filter_congr fun p hp ↦ by
    simpa using (hq.pow_dvd_iff_le_factorization
      (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt) (k := 1)).symm
  rw [Nat.factorization_totient hm q, ← hfilt]
  by_cases hq2 : q = 2
  · subst hq2; rw [factorization_carmichael_two hm]
    have hcomb := add_sum_sub_max_sup_le m.primeFactors (m.factorization 2 - 1)
      (fun p ↦ (p - 1).factorization 2)
    have hmax_le : m.factorization 2 - 1 ≤
        1 + (if m.factorization 2 ≤ 2 then m.factorization 2 - 1 else m.factorization 2 - 2) := by
      split_ifs <;> omega
    have hsup_le : max (m.factorization 2 - 1)
        (m.primeFactors.sup fun p ↦ (p - 1).factorization 2) ≤
        1 + max (if m.factorization 2 ≤ 2 then m.factorization 2 - 1 else m.factorization 2 - 2)
          (m.primeFactors.sup fun p ↦ (p - 1).factorization 2) := max_le
      (hmax_le.trans (Nat.add_le_add_left (le_max_left _ _) 1))
      ((Nat.le_add_left _ 1).trans (Nat.add_le_add_left (le_max_right _ _) 1))
    simp only [↓reduceIte]; omega
  · rw [factorization_carmichael_eq_max_of_ne_two hm hq hq2]
    simpa [hq2] using add_sum_sub_max_sup_le m.primeFactors (m.factorization q - 1)
      (fun p ↦ (p - 1).factorization q)

/-- Brun–Titchmarsh upper bound on $\#\{n \in [1, N] : q^\alpha \mid \lambda(n)\}$ for prime $q$,
$\alpha \ge 1$, and $N > e^e$: at most $220 (\log \log N) N / q^\alpha$. -/
theorem card_filter_pow_dvd_carmichael_le {N q α : ℕ} (hq : q.Prime) (hα : 1 ≤ α)
    (hN : Real.exp (Real.exp 1) < (N : ℝ)) :
    (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
      220 * Real.log (Real.log (N : ℝ)) * (N : ℝ) * (1 / ((q ^ α : ℕ) : ℝ)) := by
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hN
  have hy_gt1 : 1 < Real.log (Real.log (N : ℝ)) := Real.one_lt_log_log_of_exp_exp_lt hN
  have hpow_pos : (0 : ℝ) < ((q ^ α : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos α)
  have hsub : (Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n) ⊆
      (Icc 1 N).filter (fun n ↦ q ^ (α + 1) ∣ n) ∪
        (Nat.primesCongrOne (q ^ α) (N : ℝ)).biUnion (fun p ↦ (Icc 1 N).filter (p ∣ ·)) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnIcc, hdvd⟩; rcases mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
    rcases prime_pow_dvd_carmichael_imp (by omega) hq hα hdvd with h1 | ⟨p, hpm, hqp1⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hnIcc, h1⟩)
    · have hpp := Nat.prime_of_mem_primeFactors hpm; have hpd := Nat.dvd_of_mem_primeFactors hpm
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, Nat.mem_primesCongrOne_iff.mpr
        ⟨hpp, by exact_mod_cast (Nat.le_of_dvd hn1 hpd).trans hnN,
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpp, hqp1⟩).modEq⟩,
        mem_filter.mpr ⟨hnIcc, hpd⟩⟩)
  have hc1 : (((Icc 1 N).filter (fun n ↦ q ^ (α + 1) ∣ n)).card : ℝ) ≤
      2 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) := by
    have hfl : (((Icc 1 N).filter (fun n ↦ q ^ (α + 1) ∣ n)).card : ℝ) ≤
        (N : ℝ) / ((q ^ (α + 1) : ℕ) : ℝ) := by
      simpa [Nat.floor_natCast] using
        Nat.card_filter_dvd_Icc_le (Nat.one_le_pow (α + 1) q hq.pos) hNR_pos.le
    exact (hfl.trans (div_le_div_of_nonneg_left hNR_pos.le hpow_pos
      (by exact_mod_cast Nat.pow_le_pow_right hq.pos (Nat.le_succ α)))).trans
      (div_le_div_of_nonneg_right (by nlinarith) hpow_pos.le)
  have hc2 : (((Nat.primesCongrOne (q ^ α) (N : ℝ)).biUnion
      (fun p ↦ (Icc 1 N).filter (p ∣ ·))).card : ℝ) ≤
      218 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / ((q ^ α : ℕ) : ℝ) :=
    (by exact_mod_cast card_biUnion_le :
      _ ≤ ∑ p ∈ _, (((Icc 1 N).filter (p ∣ ·)).card : ℝ)).trans
      (sum_primesCongrOne_card_dvd_le hq hα hN)
  have hcu : (((Icc 1 N).filter (fun n ↦ q ^ α ∣ carmichael n)).card : ℝ) ≤
      (((Icc 1 N).filter (fun n ↦ q ^ (α + 1) ∣ n)).card : ℝ) +
        (((Nat.primesCongrOne (q ^ α) (N : ℝ)).biUnion
          (fun p ↦ (Icc 1 N).filter (p ∣ ·))).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact (hcu.trans (_root_.add_le_add hc1 hc2)).trans_eq (by ring)

end ArithmeticFunction

namespace Nat

/-- Uniform convergent difference bound: for every $M \in \mathbb{N}$,
$\bigl|\sum_{q \le M} \bigl(\frac{q \log q}{(q - 1)^2} - \frac{\log q}{q}\bigr)\bigr| \le 24$. -/
theorem sum_primesLE_log_div_sub_one_sq_sub_log_div_le (M : ℕ) :
    |∑ q ∈ primesLE M,
        (((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) - Real.log (q : ℝ) / (q : ℝ))| ≤ 24 := by
  rw [abs_of_nonneg (sum_nonneg fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesLE.mp hq).2.two_le
    have := Real.log_natCast_nonneg q
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
    nlinarith [sq_nonneg ((q : ℝ) - 1)])]
  have hpt : ∀ q ∈ primesLE M,
      ((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) - Real.log (q : ℝ) / (q : ℝ) ≤
        12 * (1 / ((q : ℝ) * Real.sqrt q)) := fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (mem_primesLE.mp hq).2.two_le
    have hq_pos : (0 : ℝ) < q := by linarith
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hdiff : ((q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) - Real.log (q : ℝ) / (q : ℝ) =
        (Real.log (q : ℝ) / (q : ℝ)) * ((2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2) := by
      field_simp [hq_pos.ne', hq1_pos.ne']; ring
    have hrat : (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 ≤ 6 / (q : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hq1_pos) hq_pos]; nlinarith [sq_nonneg ((q : ℝ) - 2)]
    rw [hdiff]
    calc _ ≤ ((2 * Real.sqrt q) / (q : ℝ)) * (6 / (q : ℝ)) := mul_le_mul
          (div_le_div_of_nonneg_right (log_le_two_mul_sqrt hq_pos) hq_pos.le) hrat
          (div_nonneg (by linarith) (sq_nonneg _)) (by positivity)
      _ = 12 * (1 / ((q : ℝ) * Real.sqrt q)) := by
          field_simp [hq_pos.ne', hsq_pos.ne']; nlinarith [Real.mul_self_sqrt hq_pos.le]
  calc _ ≤ 12 * ∑ q ∈ primesLE M, 1 / ((q : ℝ) * Real.sqrt q) :=
        (sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm
    _ ≤ 12 * 2 := mul_le_mul_of_nonneg_left (sum_primesLE_inv_mul_sqrt_le M) (by norm_num)
    _ = 24 := by norm_num

/-- Elementary Chebyshev bound $\sum_{q \le \lfloor x \rfloor_+} \log q \le 2 x$ for all
$x \ge 0$. -/
theorem sum_primesLE_log_le_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ primesLE ⌊x⌋₊, Real.log (q : ℝ) ≤ 2 * x := by
  have heq : ∑ q ∈ primesLE ⌊x⌋₊, Real.log (q : ℝ) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun ⟨hq, hp⟩ ↦ ⟨⟨Nat.zero_le q, hq⟩, hp⟩, fun ⟨⟨_, hq⟩, hp⟩ ↦ ⟨hq, hp⟩⟩
  rw [heq]
  exact (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right log_four_le_two hx)

/-- Average over $n \in [1, N]$ of the higher-power valuation excess $\max(\nu_q(n) - 1, 0)$ for a
prime $q$: $\sum_{n = 1}^N (\nu_q(n) - 1) \le 2 N / q^2$. -/
theorem sum_Icc_factorization_sub_one_le (N q : ℕ) (hq : q.Prime) :
    ∑ n ∈ Icc 1 N, ((n.factorization q - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  let K : ℕ := Nat.log 2 N + 1
  rw [sum_congr rfl fun n hn ↦ factorization_sub_one_eq_sum_Icc_dvd
    (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1) hq
    (factorization_le_log_two_succ (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1) (mem_Icc.mp hn).2 hq),
    sum_comm]
  have hcard : ∀ α ∈ Icc 2 K,
      (∑ n ∈ Icc 1 N, if q ^ α ∣ n then (1 : ℝ) else 0) ≤ (N : ℝ) * (1 / (q : ℝ)) ^ α :=
    fun α _ ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_pow, ← div_eq_mul_one_div]
      simpa [Nat.floor_natCast, Nat.cast_pow] using
        card_filter_dvd_Icc_le (Nat.one_le_pow α q hq.pos) (Nat.cast_nonneg N)
  calc _ ≤ (N : ℝ) * ∑ α ∈ Icc 2 K, (1 / (q : ℝ)) ^ α :=
        (sum_le_sum hcard).trans_eq (mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (2 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hq 2 K) (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) / (q : ℝ) ^ 2 := by ring

/-- Geometric tail bound over prime-power exponents $\alpha \in [1, K]$ with $q^\alpha > z$
($q$ prime, $z \ge 1$): $\sum_{\alpha \in [1, K],\, q^\alpha > z} q^{-\alpha} \le 2 / z$. -/
theorem sum_Icc_inv_prime_pow_gt_le {q : ℕ} (hq : q.Prime) {z : ℝ} (hz : 1 ≤ z) (K : ℕ) :
    ∑ α ∈ (Icc 1 K).filter (fun α ↦ z < ((q ^ α : ℕ) : ℝ)), (1 / ((q ^ α : ℕ) : ℝ)) ≤
      2 / z := by
  let S := (Icc 1 K).filter (fun α ↦ z < ((q ^ α : ℕ) : ℝ))
  by_cases hS : S.Nonempty
  · let α₀ : ℕ := S.min' hS
    have hz_lt : z < (q : ℝ) ^ α₀ := by exact_mod_cast (mem_filter.mp (min'_mem S hS)).2
    have hsub : S ⊆ Icc α₀ (α₀ + K) := fun α hα ↦ mem_Icc.mpr
      ⟨min'_le S α hα, (mem_Icc.mp (mem_filter.mp hα).1).2.trans (Nat.le_add_left K α₀)⟩
    calc _ ≤ ∑ α ∈ Icc α₀ (α₀ + K), (1 / (q : ℝ)) ^ α :=
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
            (sum_congr rfl fun _ _ ↦ by rw [Nat.cast_pow, one_div_pow])
      _ ≤ 2 / (q : ℝ) ^ α₀ := sum_Icc_one_div_pow_le hq α₀ (α₀ + K)
      _ ≤ 2 / z := div_le_div_of_nonneg_left zero_le_two (by linarith) hz_lt.le
  · change ∑ α ∈ S, _ ≤ _; rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]; positivity

/-- Reciprocal-totient prime-power sum bound: for any prime $q$ and $K \in \mathbb{N}$,
$\sum_{\alpha = 1}^K 1 / \varphi(q^\alpha) \le 4 / q$. -/
theorem sum_Icc_inv_totient_prime_pow_le_four_div {q : ℕ} (hq : q.Prime) (K : ℕ) :
    ∑ α ∈ Icc 1 K, (1 / (((q ^ α).totient : ℕ) : ℝ)) ≤ 4 / (q : ℝ) := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hpt : ∀ α ∈ Icc 1 K, (1 / (((q ^ α).totient : ℕ) : ℝ)) ≤ 2 * (1 / (q : ℝ)) ^ α :=
    fun α hα ↦ by
      have hpow_pos : (0 : ℝ) < (q ^ α : ℕ) := Nat.cast_pos.mpr (pow_pos hq.pos α)
      calc _ ≤ 1 / (((q ^ α : ℕ) : ℝ) / 2) := one_div_le_one_div_of_le (half_pos hpow_pos)
            (half_prime_pow_le_totient hq (mem_Icc.mp hα).1)
        _ = 2 * (1 / (q : ℝ)) ^ α := by rw [one_div_pow, Nat.cast_pow]; field_simp [hqp.ne']
  calc _ ≤ 2 * ∑ α ∈ Icc 1 K, (1 / (q : ℝ)) ^ α := (sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm
    _ ≤ 2 * (2 / (q : ℝ) ^ 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hq 1 K) zero_le_two
    _ = 4 / (q : ℝ) := by ring

private lemma sum_Icc_mul_inv_totient_prime_pow_le {q : ℕ} (hq : q.Prime) (K : ℕ) :
    ∑ β ∈ Icc 1 K, (β : ℝ) / (((q ^ β).totient : ℕ) : ℝ) ≤ 16 / (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hlin : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => norm_num
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        rw [pow_succ]; push_cast at ih ⊢; nlinarith
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  have hpt : ∀ j ∈ range (Order.succ K - 1),
      ((1 + j : ℕ) : ℝ) / (((q ^ (1 + j)).totient : ℕ) : ℝ) ≤
        (4 / (q : ℝ)) * (3 / 4 : ℝ) ^ j := fun j _ ↦ by
    have hpow_pos : (0 : ℝ) < ((q ^ (1 + j) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos (1 + j))
    have hqpow : (q : ℝ) * (2 : ℝ) ^ j ≤ ((q ^ (1 + j) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, add_comm, pow_succ, mul_comm _ (q : ℝ)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hq2 j) hqp.le
    calc _ ≤ 2 * ((j + 1 : ℕ) : ℝ) / ((q ^ (1 + j) : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hpow_pos)
            (half_prime_pow_le_totient hq (by omega))).trans_eq
            (by rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), add_comm 1 j])
      _ ≤ (2 * (2 * (3 / 2 : ℝ) ^ j)) / ((q : ℝ) * (2 : ℝ) ^ j) := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hlin j) zero_le_two) (by positivity) hqpow
      _ = (4 / (q : ℝ)) * (3 / 4 : ℝ) ^ j := by
          rw [show (2 * (2 * (3 / 2 : ℝ) ^ j)) / ((q : ℝ) * (2 : ℝ) ^ j) =
            (4 / (q : ℝ)) * ((3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j) by ring, ← div_pow]; norm_num
  have hgeom : ∑ j ∈ range (Order.succ K - 1), (3 / 4 : ℝ) ^ j ≤ 4 := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (Order.succ K - 1) := by positivity
    rw [show ((3 / 4 : ℝ) ^ (Order.succ K - 1) - 1) / (3 / 4 - 1) =
      4 - 4 * (3 / 4 : ℝ) ^ (Order.succ K - 1) by ring]; linarith
  calc _ ≤ (4 / (q : ℝ)) * 4 := ((sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = 16 / (q : ℝ) := by ring

/-- General small-prime valuation $L^1$ bound on $[1, N]$: if $g(n) \in [1, N]$ on $[1, N]$ and
$\#\{n \in [1, N] : q^\alpha \mid g(n)\} \le C_{\mathrm{tail}} N / q^\alpha$ whenever
$q^\alpha > z \ge 1$, then
$\sum_{n = 1}^N \sum_{q \le \lfloor z \rfloor_+} \nu_q(g(n)) \log q \le
(6 + 4 C_{\mathrm{tail}} / z) N z$. -/
theorem sum_Icc_valuation_small_primes_le {N : ℕ} {z C_tail : ℝ}
    (hz : 1 ≤ z) (hC : 0 ≤ C_tail) (g : ℕ → ℕ)
    (hg_ne : ∀ n ∈ Icc 1 N, g n ≠ 0) (hg_le : ∀ n ∈ Icc 1 N, g n ≤ N)
    (htail : ∀ q, q.Prime → ∀ α : ℕ, 1 ≤ α → z < ((q ^ α : ℕ) : ℝ) →
      (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) ≤
        C_tail * (N : ℝ) * (1 / ((q ^ α : ℕ) : ℝ))) :
    ∑ n ∈ Icc 1 N, (∑ q ∈ primesLE ⌊z⌋₊, ((g n).factorization q : ℝ) * Real.log (q : ℝ)) ≤
      (6 + 4 * C_tail / z) * (N : ℝ) * z := by
  let K : ℕ := Nat.log 2 N + 1
  have hrew : ∑ n ∈ Icc 1 N, (∑ q ∈ primesLE ⌊z⌋₊,
      ((g n).factorization q : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ primesLE ⌊z⌋₊, Real.log (q : ℝ) *
        ∑ α ∈ Icc 1 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) := by
    calc _ = ∑ q ∈ primesLE ⌊z⌋₊, ∑ n ∈ Icc 1 N, Real.log (q : ℝ) *
            ∑ α ∈ Icc 1 K, if q ^ α ∣ g n then (1 : ℝ) else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun q hq ↦ sum_congr rfl fun n hn ↦ by
            rw [factorization_eq_sum_Icc_dvd (hg_ne n hn) (mem_primesLE.mp hq).2
              (factorization_le_log_two_succ (hg_ne n hn) (hg_le n hn) (mem_primesLE.mp hq).2),
              mul_comm]
      _ = _ := sum_congr rfl fun q _ ↦ by
          rw [← mul_sum, sum_comm]; congr 1; refine sum_congr rfl fun α _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hrew]
  have hinner : ∀ q ∈ primesLE ⌊z⌋₊,
      Real.log (q : ℝ) * ∑ α ∈ Icc 1 K, (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) ≤
        (N : ℝ) * (∑ α ∈ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z), Real.log (q : ℝ)) +
          (2 * C_tail * (N : ℝ) / z) * Real.log (q : ℝ) := fun q hq ↦ by
    have hqp : q.Prime := (mem_primesLE.mp hq).2
    rw [← sum_filter_add_sum_filter_not (Icc 1 K) (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z), mul_add]
    have hsmall : Real.log (q : ℝ) * ∑ α ∈ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z),
        (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) ≤
        (N : ℝ) * ∑ α ∈ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z), Real.log (q : ℝ) := by
      rw [mul_sum, mul_sum]; refine sum_le_sum fun α _ ↦ ?_
      have hc : (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (card_filter_le _ _).trans (by simp)
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg q))
    have hsum_α : ∑ α ∈ (Icc 1 K).filter (fun α ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ z),
        (((Icc 1 N).filter (fun n ↦ q ^ α ∣ g n)).card : ℝ) ≤ 2 * C_tail * (N : ℝ) / z := by
      rw [show (Icc 1 K).filter (fun α ↦ ¬ ((q ^ α : ℕ) : ℝ) ≤ z) =
        (Icc 1 K).filter (fun α ↦ z < ((q ^ α : ℕ) : ℝ)) by ext α; simp [not_le]]
      calc _ ≤ (C_tail * (N : ℝ)) * (2 / z) :=
            ((sum_le_sum fun α hα ↦ by
              simpa [mul_assoc] using htail q hqp α (mem_Icc.mp (mem_filter.mp hα).1).1
                (mem_filter.mp hα).2).trans_eq (mul_sum _ _ _).symm).trans
              (mul_le_mul_of_nonneg_left (sum_Icc_inv_prime_pow_gt_le hqp hz K) (by positivity))
        _ = 2 * C_tail * (N : ℝ) / z := by ring
    exact _root_.add_le_add hsmall
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hsum_α (Real.log_natCast_nonneg q)))
  have hpsi_le : (∑ q ∈ primesLE ⌊z⌋₊,
      ∑ α ∈ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z), Real.log (q : ℝ)) ≤ 6 * z := by
    let T := (primesLE ⌊z⌋₊).sigma fun q ↦ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z)
    let emb : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 ^ x.2
    have hmaps : ∀ x ∈ T, emb x ∈ Icc 1 ⌊z⌋₊ := fun x hx ↦ by
      rcases mem_sigma.mp hx with ⟨hq, hα⟩
      exact mem_Icc.mpr ⟨Nat.one_le_pow x.2 x.1 (mem_primesLE.mp hq).2.pos,
        (Nat.le_floor_iff (by linarith)).mpr (mem_filter.mp hα).2⟩
    have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, emb x₁ = emb x₂ → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      rcases mem_sigma.mp hx₁ with ⟨hq₁, hα₁⟩; rcases mem_sigma.mp hx₂ with ⟨hq₂, _⟩
      have hp₁ := (mem_primesLE.mp hq₁).2; have hp₂ := (mem_primesLE.mp hq₂).2
      have ha₁ : 1 ≤ x₁.2 := (mem_Icc.mp (mem_filter.mp hα₁).1).1
      dsimp only [emb] at heq
      have heq1 : x₁.1 = x₂.1 := ((hp₂.dvd_iff_eq hp₁.ne_one).mp
        (hp₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self x₁.1 (by omega)))).symm
      rcases x₁ with ⟨q₁, α₁⟩; rcases x₂ with ⟨q₂, α₂⟩
      dsimp only at heq1 heq; subst heq1
      exact Sigma.ext rfl (heq_of_eq (Nat.pow_right_injective hp₁.two_le heq))
    have hvon : ∀ x ∈ T, Real.log (x.1 : ℝ) = ArithmeticFunction.vonMangoldt (emb x) :=
      fun x hx ↦ by
        rcases mem_sigma.mp hx with ⟨hq, hα⟩
        have ha : x.2 ≠ 0 := Nat.pos_iff_ne_zero.mp (mem_Icc.mp (mem_filter.mp hα).1).1
        dsimp only [emb]
        rw [ArithmeticFunction.vonMangoldt_apply_pow ha,
          ArithmeticFunction.vonMangoldt_apply_prime (mem_primesLE.mp hq).2]
    calc _ = ∑ m ∈ T.image emb, ArithmeticFunction.vonMangoldt m :=
          ((sum_sigma (primesLE ⌊z⌋₊) (fun q ↦ (Icc 1 K).filter (fun α ↦ ((q ^ α : ℕ) : ℝ) ≤ z))
            (fun x ↦ Real.log (x.1 : ℝ))).symm.trans (sum_congr rfl hvon)).trans
            (sum_image hinj).symm
      _ ≤ Chebyshev.psi z := (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps)
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans (by
            rw [Chebyshev.psi_eq_sum_Icc]
            exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le 1))
              fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 6 * z := (Chebyshev.psi_le_const_mul_self (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith [log_four_le_two]) (by linarith))
  calc _ ≤ (N : ℝ) * (6 * z) + (2 * C_tail * (N : ℝ) / z) * (2 * z) :=
        ((sum_le_sum hinner).trans_eq (by rw [sum_add_distrib, ← mul_sum, ← mul_sum])).trans
          (_root_.add_le_add (mul_le_mul_of_nonneg_left hpsi_le (Nat.cast_nonneg N))
            (mul_le_mul_of_nonneg_left (sum_primesLE_log_le_two_mul (by linarith)) (by positivity)))
    _ = (6 + 4 * C_tail / z) * (N : ℝ) * z := by ring

end Nat

/-! ### Part 4: Erdős (1955) and BLSS $\varphi(\lambda(n))$ normal-order theorems -/

namespace ArithmeticFunction

private lemma exp_exp_bounds_of_eee_lt {N : ℕ}
    (hN : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ)) :
    Real.exp (Real.exp 1) < (N : ℝ) ∧ Real.exp 1 < Real.log (Real.log (N : ℝ)) ∧
      1 < Real.log (Real.log (Real.log (N : ℝ))) := by
  have hNee : Real.exp (Real.exp 1) < (N : ℝ) :=
    lt_trans (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr one_pos))) hN
  have hl1 : Real.exp (Real.exp 1) < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN
  have hl2 : Real.exp 1 < Real.log (Real.log (N : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hl1
  exact ⟨hNee, hl2, by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hl2⟩

private lemma exists_abs_carmichael_weight_mean_sub_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) →
      |(∑ p ∈ Nat.primesLE N,
          (∑ q ∈ Nat.primesLE ⌊Real.log (Real.log (N : ℝ))⌋₊,
            ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)) -
        Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))| ≤
        C * Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hSW⟩ := Nat.exists_abs_sum_primesLE_factorization_sub_one_div_sub_le 1 one_pos
  refine ⟨31 + 20 * C₁, by positivity, fun N hN ↦ ?_⟩
  rcases exp_exp_bounds_of_eee_lt hN with ⟨hNee, hye, _⟩
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hy1 : 1 < y := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hye
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_trans (Real.exp_pos 1) (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee)
  let Q := Nat.primesLE ⌊y⌋₊
  let μ : ℝ := ∑ p ∈ Nat.primesLE N,
    (∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) / (p : ℝ)
  let M₁ : ℝ := y * ∑ q ∈ Q, (q : ℝ) * Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2
  let M₂ : ℝ := y * ∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)
  have hlog_sq_y : (Real.log y) ^ 2 ≤ 4 * y := by
    nlinarith [pow_le_pow_left₀ (Real.log_nonneg hy1.le) (log_le_two_mul_sqrt (by linarith)) 2,
      Real.sq_sqrt (by linarith : 0 ≤ y)]
  have hexp_y : y ^ 2 ≤ 4 * Real.log (N : ℝ) := by
    have hexp_eq : Real.log (N : ℝ) = (Real.exp (y / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (y / 2) = y by ring, Real.exp_log hlogN_pos]
    rw [hexp_eq]; nlinarith [Real.add_one_le_exp (y / 2)]
  have hd1 : |μ - M₁| ≤ 20 * C₁ * y := by
    rw [show μ - M₁ = ∑ q ∈ Q, Real.log (q : ℝ) *
      ((∑ p ∈ Nat.primesLE N, ((p - 1).factorization q : ℝ) / (p : ℝ)) -
        ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * y) by
      dsimp only [μ, M₁]; simp_rw [sum_div]; rw [sum_comm, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [mul_sub, mul_sum]; congr 1
      · exact sum_congr rfl fun _ _ ↦ by ring
      · ring]
    have hpt : ∀ q ∈ Q, |Real.log (q : ℝ) *
        ((∑ p ∈ Nat.primesLE N, ((p - 1).factorization q : ℝ) / (p : ℝ)) -
          ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * y)| ≤
        C₁ * ((Real.log (q : ℝ)) ^ 2 / (q : ℝ)) +
          (C₁ * y / Real.log (N : ℝ)) * Real.log (q : ℝ) := fun q hq ↦ by
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
      have hsw := hSW q (Nat.mem_primesLE.mp hq).2 (N : ℝ) hNee.le
      rw [Nat.floor_natCast, Real.rpow_one] at hsw
      exact (mul_le_mul_of_nonneg_left hsw (Real.log_natCast_nonneg q)).trans_eq (by ring)
    have hs2 : (C₁ * y / Real.log (N : ℝ)) * ∑ q ∈ Q, Real.log (q : ℝ) ≤ 8 * C₁ * y := by
      have hdiv : y ^ 2 / Real.log (N : ℝ) ≤ 4 := (div_le_iff₀ hlogN_pos).mpr (by linarith)
      calc _ ≤ 2 * C₁ * (y ^ 2 / Real.log (N : ℝ)) :=
            (mul_le_mul_of_nonneg_left (Nat.sum_primesLE_log_le_two_mul (by linarith))
              (by positivity)).trans_eq (by ring)
        _ ≤ 8 * C₁ * y := by nlinarith
    calc _ ≤ C₁ * (12 * y) + 8 * C₁ * y :=
          (((abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)).trans_eq
            (by rw [sum_add_distrib, ← mul_sum, ← mul_sum])).trans
            (_root_.add_le_add (mul_le_mul_of_nonneg_left
              ((sum_primesLE_log_sq_div_le_three_mul_sq hye).trans (by linarith)) hC₁.le) hs2)
      _ = 20 * C₁ * y := by ring
  have hd2 : |M₁ - M₂| ≤ 24 * y := by
    dsimp only [M₁, M₂]; rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by linarith),
      mul_comm 24 y]
    exact mul_le_mul_of_nonneg_left
      (Nat.sum_primesLE_log_div_sub_one_sq_sub_log_div_le ⌊y⌋₊) (by linarith)
  have hd3 : |M₂ - y * Real.log y| ≤ 7 * y := by
    dsimp only [M₂]; rw [← mul_sub, abs_mul, abs_of_pos (by linarith), mul_comm 7 y]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_primesLE_log_div_sub_log_le_of_one_le hy1.le) (by linarith)
  have htri : |μ - y * Real.log y| ≤ |μ - M₁| + |M₁ - M₂| + |M₂ - y * Real.log y| := by
    rw [show μ - y * Real.log y = (μ - M₁) + (M₁ - M₂) + (M₂ - y * Real.log y) by ring]
    exact (abs_add_le _ _).trans (_root_.add_le_add (abs_add_le _ _) le_rfl)
  change |μ - y * Real.log y| ≤ (31 + 20 * C₁) * y; linarith

private lemma sum_primesLE_carmichael_weight_var_le {N : ℕ}
    (hN : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ)) :
    ∑ p ∈ Nat.primesLE N,
      (∑ q ∈ Nat.primesLE ⌊Real.log (Real.log (N : ℝ))⌋₊,
        ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 / (p : ℝ) ≤
      122080 * Real.log (Real.log (N : ℝ)) * (Real.log (Real.log (Real.log (N : ℝ)))) ^ 2 := by
  rcases exp_exp_bounds_of_eee_lt hN with ⟨hNee, hye, hly1⟩
  set y : ℝ := Real.log (Real.log (N : ℝ))
  let Q := Nat.primesLE ⌊y⌋₊; let K : ℕ := Nat.log 2 N + 1
  let I : ℕ → ℕ → ℝ := fun q₁ q₂ ↦ ∑ p ∈ Nat.primesLE N,
    ((p - 1).factorization q₁ : ℝ) * ((p - 1).factorization q₂ : ℝ) / (p : ℝ)
  have hexp : ∑ p ∈ Nat.primesLE N,
      (∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) ^ 2 / (p : ℝ) =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) * I q₁ q₂ := by
    simp_rw [sq, sum_mul_sum, sum_div]; rw [sum_comm]
    refine sum_congr rfl fun q₁ _ ↦ ?_; rw [sum_comm]
    exact sum_congr rfl fun q₂ _ ↦ by
      dsimp only [I]; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hI_bd : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) * I q₁ q₂ ≤
      1744 * y * (Real.log (q₁ : ℝ) / (q₁ : ℝ)) * (Real.log (q₂ : ℝ) / (q₂ : ℝ)) +
        if q₁ = q₂ then 3488 * y * ((Real.log (q₁ : ℝ)) ^ 2 / (q₁ : ℝ)) else 0 := by
    intro q₁ hq₁ q₂ hq₂
    have hp₁ := (Nat.mem_primesLE.mp hq₁).2; have hp₂ := (Nat.mem_primesLE.mp hq₂).2
    have hI_lcm : I q₁ q₂ ≤ 109 * y * ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
        (1 / (((Nat.lcm (q₁ ^ α) (q₂ ^ β)).totient : ℕ) : ℝ)) := by
      have hrew : I q₁ q₂ = ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          ∑ p ∈ Nat.primesCongrOne (Nat.lcm (q₁ ^ α) (q₂ ^ β)) (N : ℝ), (1 / (p : ℝ)) := by
        dsimp only [I]
        have hp_rw : ∀ p ∈ Nat.primesLE N,
            ((p - 1).factorization q₁ : ℝ) * ((p - 1).factorization q₂ : ℝ) / (p : ℝ) =
            ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
              if Nat.lcm (q₁ ^ α) (q₂ ^ β) ∣ p - 1 then (1 / (p : ℝ)) else 0 := fun p hp ↦ by
          rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpp⟩
          have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpp.one_lt
          have hleN : p - 1 ≤ N := (Nat.sub_le p 1).trans hpN
          rw [factorization_eq_sum_Icc_dvd hp1 hp₁ (factorization_le_log_two_succ hp1 hleN hp₁),
            factorization_eq_sum_Icc_dvd hp1 hp₂ (factorization_le_log_two_succ hp1 hleN hp₂),
            sum_mul_sum, sum_div]
          refine sum_congr rfl fun α _ ↦ ?_; rw [sum_div]
          refine sum_congr rfl fun β _ ↦ ?_
          by_cases h1 : q₁ ^ α ∣ p - 1 <;> by_cases h2 : q₂ ^ β ∣ p - 1 <;>
            simp [h1, h2, Nat.lcm_dvd_iff, one_div]
        rw [sum_congr rfl hp_rw, sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
        rw [sum_comm]; refine sum_congr rfl fun β _ ↦ ?_
        rw [← sum_filter, primesLE_filter_dvd_sub_one_eq]
      rw [hrew, mul_sum]; refine sum_le_sum fun α _ ↦ ?_; rw [mul_sum]
      refine sum_le_sum fun β _ ↦ (Nat.sum_inv_primesCongrOne_le (Nat.pos_of_ne_zero
        (Nat.lcm_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero))) hNee).trans_eq
        (by ring)
    by_cases heq : q₁ = q₂
    · subst heq; simp only [↓reduceIte]
      have hnn : 0 ≤ 1744 * y * (Real.log (q₁ : ℝ) / (q₁ : ℝ)) *
          (Real.log (q₁ : ℝ) / (q₁ : ℝ)) := by
        have := Real.log_natCast_nonneg q₁; have := lt_trans (Real.exp_pos 1) hye; positivity
      have hdiag : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          (1 / (((Nat.lcm (q₁ ^ α) (q₁ ^ β)).totient : ℕ) : ℝ)) ≤ 32 / (q₁ : ℝ) := by
        let g : ℕ → ℝ := fun m ↦ 1 / (((q₁ ^ m).totient : ℕ) : ℝ)
        have hhalf : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K, (if α ≤ β then g β else 0) ≤
            16 / (q₁ : ℝ) := by
          rw [sum_comm, sum_congr rfl fun β hβ ↦ show (∑ α ∈ Icc 1 K, if α ≤ β then g β else 0) =
            (β : ℝ) * g β by rw [← sum_filter, show (Icc 1 K).filter (· ≤ β) = Icc 1 β by
              ext α; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hβ).2; omega,
              sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]]
          simpa only [g, mul_one_div] using Nat.sum_Icc_mul_inv_totient_prime_pow_le hp₁ K
        have hsplit : ∀ α ∈ Icc 1 K, ∀ β ∈ Icc 1 K,
            (1 / (((Nat.lcm (q₁ ^ α) (q₁ ^ β)).totient : ℕ) : ℝ)) ≤
              (if α ≤ β then g β else 0) + (if β ≤ α then g α else 0) := fun α _ β _ ↦ by
          have hlcm : Nat.lcm (q₁ ^ α) (q₁ ^ β) = q₁ ^ max α β := Nat.dvd_antisymm
            (Nat.lcm_dvd (Nat.pow_dvd_pow q₁ (le_max_left α β))
              (Nat.pow_dvd_pow q₁ (le_max_right α β)))
            (by rcases max_cases α β with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
              [exact Nat.dvd_lcm_left _ _; exact Nat.dvd_lcm_right _ _])
          rw [hlcm]; dsimp only [g]
          rcases le_total α β with h | h <;> simp only [h, max_eq_right, max_eq_left, ↓reduceIte]
          · exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · exact le_add_of_nonneg_left (by split_ifs <;> positivity)
        calc _ ≤ 16 / (q₁ : ℝ) + 16 / (q₁ : ℝ) :=
              ((sum_le_sum fun α hα ↦ sum_le_sum fun β hβ ↦ hsplit α hα β hβ).trans_eq
                (by simp_rw [sum_add_distrib]; rw [sum_comm (s := Icc 1 K)])).trans
                (_root_.add_le_add hhalf hhalf)
          _ = 32 / (q₁ : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left
        (hI_lcm.trans (mul_le_mul_of_nonneg_left hdiag (by linarith [Real.exp_pos 1])))
        (mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₁))
      linarith [show Real.log (q₁ : ℝ) * Real.log (q₁ : ℝ) * (109 * y * (32 / (q₁ : ℝ))) =
        3488 * y * ((Real.log (q₁ : ℝ)) ^ 2 / (q₁ : ℝ)) by ring]
    · simp only [heq, ↓reduceIte, add_zero]
      have hoff : ∑ α ∈ Icc 1 K, ∑ β ∈ Icc 1 K,
          (1 / (((Nat.lcm (q₁ ^ α) (q₂ ^ β)).totient : ℕ) : ℝ)) ≤ 16 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        calc _ = (∑ α ∈ Icc 1 K, 1 / (((q₁ ^ α).totient : ℕ) : ℝ)) *
                (∑ β ∈ Icc 1 K, 1 / (((q₂ ^ β).totient : ℕ) : ℝ)) := by
              rw [sum_mul_sum]; refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
              have hcop := ((Nat.coprime_primes hp₁ hp₂).mpr heq).pow α β
              rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.cast_mul, one_div_mul_one_div]
          _ ≤ (4 / (q₁ : ℝ)) * (4 / (q₂ : ℝ)) := mul_le_mul
              (Nat.sum_Icc_inv_totient_prime_pow_le_four_div hp₁ K)
              (Nat.sum_Icc_inv_totient_prime_pow_le_four_div hp₂ K)
              (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 16 / ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
      exact (mul_le_mul_of_nonneg_left
        (hI_lcm.trans (mul_le_mul_of_nonneg_left hoff (by linarith [Real.exp_pos 1])))
        (mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₂))).trans_eq (by ring)
  have hsq_mert : (∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)) ^ 2 ≤ 64 * (Real.log y) ^ 2 := by
    have hmert : ∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ) ≤ 8 * Real.log y := by
      linarith [(abs_le.mp (abs_sum_primesLE_log_div_sub_log_le_of_one_le
        (lt_trans (Real.one_lt_exp_iff.mpr one_pos) hye).le)).2]
    nlinarith [pow_le_pow_left₀ (sum_nonneg fun q _ ↦ div_nonneg (Real.log_natCast_nonneg q)
      (Nat.cast_nonneg q)) hmert 2]
  rw [hexp]
  calc _ ≤ (1744 * y) * (∑ q ∈ Q, Real.log (q : ℝ) / (q : ℝ)) ^ 2 +
          (3488 * y) * ∑ q ∈ Q, (Real.log (q : ℝ)) ^ 2 / (q : ℝ) := by
        refine (sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hI_bd q₁ hq₁ q₂ hq₂).trans_eq ?_
        simp_rw [sum_add_distrib, sum_ite_eq, sq, sum_mul_sum, mul_sum]; congr 1
        · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        · exact sum_congr rfl fun q hq ↦ by simp [hq, mul_assoc]
    _ ≤ (1744 * y) * (64 * (Real.log y) ^ 2) + (3488 * y) * (3 * (Real.log y) ^ 2) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_left hsq_mert (by linarith [Real.exp_pos 1]))
          (mul_le_mul_of_nonneg_left (sum_primesLE_log_sq_div_le_three_mul_sq hye)
            (by linarith [Real.exp_pos 1]))
    _ = 122080 * y * (Real.log y) ^ 2 := by ring

private lemma sum_Icc_sub_one_factorization_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) ≤
      436 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / (q : ℝ) ^ 2 := by
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hy_gt1 : 1 < y := Real.one_lt_log_log_of_exp_exp_lt hNee
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  let K : ℕ := Nat.log 2 N + 1
  have hrew : (∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) =
      ∑ α ∈ Icc 2 K, ∑ p ∈ Nat.primesCongrOne (q ^ α) (N : ℝ),
        (((Icc 1 N).filter (p ∣ ·)).card : ℝ) := by
    have hn_rw : ∀ n ∈ Icc 1 N, (∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) =
        ∑ p ∈ Nat.primesLE N, ∑ α ∈ Icc 2 K,
          if q ^ α ∣ p - 1 ∧ p ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
      rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
      rw [primeFactors_eq_primesLE_filter_dvd hn1 hnN, sum_filter]
      refine sum_congr rfl fun p hp ↦ ?_
      by_cases hpd : p ∣ n
      · rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpr⟩
        have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpr.one_lt
        simp only [hpd, ↓reduceIte, and_true]
        exact factorization_sub_one_eq_sum_Icc_dvd hp1 hqp
          (factorization_le_log_two_succ hp1 ((Nat.sub_le p 1).trans hpN) hqp)
      · simp [hpd]
    rw [sum_congr rfl hn_rw, sum_comm]; simp_rw [sum_comm (s := Icc 1 N)]
    rw [sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
    have hp_card : ∀ p ∈ Nat.primesLE N,
        (∑ n ∈ Icc 1 N, if q ^ α ∣ p - 1 ∧ p ∣ n then (1 : ℝ) else 0) =
        if q ^ α ∣ p - 1 then (((Icc 1 N).filter (p ∣ ·)).card : ℝ) else 0 := fun p _ ↦ by
      by_cases hqa : q ^ α ∣ p - 1
      · simp only [hqa, true_and, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      · simp [hqa]
    rw [sum_congr rfl hp_card, ← sum_filter, primesLE_filter_dvd_sub_one_eq]
  rw [hrew]
  calc _ ≤ (218 * (N : ℝ) * y) * (2 / (q : ℝ) ^ 2) :=
        ((sum_le_sum fun α hα ↦ (sum_primesCongrOne_card_dvd_le hqp
            (by have := (mem_Icc.mp hα).1; omega) hNee).trans_eq
            (by rw [Nat.cast_pow, one_div_pow]; ring)).trans_eq (mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left (sum_Icc_one_div_pow_le hqp 2 K) (by positivity))
    _ = 436 * (N : ℝ) * y / (q : ℝ) ^ 2 := by ring

private lemma sum_Icc_card_primeFactors_congrOne_sub_one_le {N q : ℕ} (hqp : q.Prime)
    (hNee : Real.exp (Real.exp 1) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N, (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
      47524 * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / (q : ℝ) ^ 2 := by
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  let Pq := Nat.primesCongrOne q (N : ℝ)
  have hn_pair : ∀ n ∈ Icc 1 N,
      (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) ≤
        ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·), if p₁ * p₂ ∣ n then (1 : ℝ) else 0 := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩; set sn := n.primeFactors.filter (fun p ↦ q ∣ p - 1)
    have hsn_sub : sn ⊆ Pq := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpf, hd⟩; have hpr := Nat.prime_of_mem_primeFactors hpf
      exact Nat.mem_primesCongrOne_iff.mpr
        ⟨hpr, by exact_mod_cast (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hpf)).trans hnN,
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hd⟩).modEq⟩
    refine (Nat.card_sub_one_le_sum_ordered_pairs sn).trans ((sum_le_sum fun p₁ hp₁ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsn_sub
        fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    have hp₁_pf := (mem_filter.mp hp₁).1
    refine (sum_le_sum (f := fun _ ↦ (1 : ℝ))
      (g := fun p₂ ↦ if p₁ * p₂ ∣ n then (1 : ℝ) else 0) fun p₂ hp₂ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsn_sub)
        fun _ _ _ ↦ by split_ifs <;> positivity)
    rcases mem_filter.mp hp₂ with ⟨hp₂s, hlt⟩; have hp₂_pf := (mem_filter.mp hp₂s).1
    simp [((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁_pf)
      (Nat.prime_of_mem_primeFactors hp₂_pf)).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp₁_pf) (Nat.dvd_of_mem_primeFactors hp₂_pf)]
  have hbt_q : ∑ p ∈ Pq, (1 / (p : ℝ)) ≤ 218 * y / (q : ℝ) := by
    simpa [Pq] using sum_inv_primesCongrOne_prime_pow_le hqp le_rfl hNee
  calc _ ≤ ∑ p₁ ∈ Pq, ∑ p₂ ∈ Pq.filter (p₁ < ·),
          ∑ n ∈ Icc 1 N, (if p₁ * p₂ ∣ n then (1 : ℝ) else 0) :=
        (sum_le_sum hn_pair).trans_eq (by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm)
    _ ≤ (N : ℝ) * (∑ p ∈ Pq, 1 / (p : ℝ)) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_le_sum fun p₁ hp₁ ↦ ?_; rw [mul_sum]
        refine (sum_le_sum fun p₂ hp₂ ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hd1 := Nat.mul_pos (Nat.mem_primesCongrOne_iff.mp hp₁).1.pos
          (Nat.mem_primesCongrOne_iff.mp (mem_filter.mp hp₂).1).1.pos
        have hle : (((Icc 1 N).filter (p₁ * p₂ ∣ ·)).card : ℝ) ≤ (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ) := by
          simpa [Nat.floor_natCast] using Nat.card_filter_dvd_Icc_le hd1 hNR_pos.le
        exact hle.trans_eq (by push_cast; ring)
    _ ≤ (N : ℝ) * (218 * y / (q : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hbt_q 2) hNR_pos.le
    _ = 47524 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 := by ring

private lemma sum_Icc_large_primes_totient_div_carmichael_le {N : ℕ}
    (hN : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ)) :
    ∑ n ∈ Icc 1 N,
      ∑ q ∈ (Nat.primesLE N).filter (fun q ↦ ⌊Real.log (Real.log (N : ℝ))⌋₊ < q),
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) ≤
      384000 * (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
  rcases exp_exp_bounds_of_eee_lt hN with ⟨hNee, hye, _⟩
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hy2 : 2 < y := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)]) hye
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  let Q_gt := (Nat.primesLE N).filter (fun q ↦ ⌊y⌋₊ < q)
  have hq_avg : ∀ q ∈ Q_gt,
      ∑ n ∈ Icc 1 N, ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) ≤
        48000 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq_gt⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqP).2
    have hq_ne2 : q ≠ 2 := by have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy2.le; omega
    have hpt : ∀ n ∈ Icc 1 N,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) ≤
          ((n.factorization q - 1 : ℕ) : ℝ) +
            (∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ)) +
            (((n.primeFactors.filter (fun p ↦ q ∣ p - 1)).card - 1 : ℕ) : ℝ) := fun n hn ↦ by
      have hle := factorization_totient_sub_carmichael_le
        (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1) hqp
      simp only [hq_ne2, ↓reduceIte, zero_add] at hle; exact_mod_cast hle
    have ht1 : ∑ n ∈ Icc 1 N, ((n.factorization q - 1 : ℕ) : ℝ) ≤
        2 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 :=
      (Nat.sum_Icc_factorization_sub_one_le N q hqp).trans
        (div_le_div_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ y ^ 2 by nlinarith])
          (sq_nonneg _))
    have ht2 : ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, (((p - 1).factorization q - 1 : ℕ) : ℝ) ≤
        436 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 :=
      (sum_Icc_sub_one_factorization_sub_one_le hqp hNee).trans
        (div_le_div_of_nonneg_right
          (by change 436 * (N : ℝ) * y ≤ _; nlinarith [show y ≤ y ^ 2 by nlinarith]) (sq_nonneg _))
    calc _ ≤ 2 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 + 436 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 +
            47524 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 :=
          ((sum_le_sum hpt).trans_eq (by simp only [sum_add_distrib])).trans
            (_root_.add_le_add (_root_.add_le_add ht1 ht2)
              (sum_Icc_card_primeFactors_congrOne_sub_one_le hqp hNee))
      _ ≤ 48000 * (N : ℝ) * y ^ 2 / (q : ℝ) ^ 2 := by
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) (sq_nonneg _)
  have htail_q : ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 8 / y := by
    have heq : ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2 =
        ∑ q ∈ Q_gt, if q.Prime ∧ y < (q : ℝ) then Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0 :=
      sum_congr rfl fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hgt⟩
        have hyq : y < (q : ℝ) := (Nat.lt_floor_add_one y).trans_le
          (by exact_mod_cast Nat.succ_le_of_lt hgt)
        simp [(Nat.mem_primesLE.mp hqP).2, hyq]
    calc _ ≤ 4 * Real.log 4 / y := (heq ▸ (summable_prime_gt_log_div_sq y).sum_le_tsum Q_gt
            fun _ _ ↦ by split_ifs <;> positivity).trans (tsum_prime_gt_log_div_sq_le (by linarith))
      _ ≤ 8 / y := div_le_div_of_nonneg_right (by linarith [log_four_le_two]) (by linarith)
  calc _ = ∑ q ∈ Q_gt, Real.log (q : ℝ) * ∑ n ∈ Icc 1 N,
          ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) := by
        rw [sum_comm]; exact sum_congr rfl fun q _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ mul_comm _ _
    _ ≤ (48000 * (N : ℝ) * y ^ 2) * (8 / y) := ((by
        rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left (hq_avg q hq)
          (Real.log_natCast_nonneg q)).trans_eq (by ring) :
        _ ≤ (48000 * (N : ℝ) * y ^ 2) * ∑ q ∈ Q_gt, Real.log (q : ℝ) / (q : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_left htail_q (by positivity))
    _ = 384000 * (N : ℝ) * y := by field_simp [(by linarith : y ≠ 0)]; ring

private lemma sum_Icc_factorization_sub_one_weighted_le (N M : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE M, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      8 * (N : ℝ) := by
  have hq_sq : ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 4 := by
    have hpt : ∀ q ∈ Nat.primesLE M,
        Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ 2 * (1 / ((q : ℝ) * Real.sqrt q)) := fun q hq ↦ by
      have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hq).2.pos
      have hsp := Real.sqrt_pos.mpr hqp
      calc Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤ (2 * Real.sqrt q) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (log_le_two_mul_sqrt hqp) (sq_nonneg _)
        _ = 2 * (1 / ((q : ℝ) * Real.sqrt q)) := by
            field_simp [hqp.ne', hsp.ne']; nlinarith [Real.mul_self_sqrt hqp.le]
    exact (((sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_primesLE_inv_mul_sqrt_le M) zero_le_two)).trans_eq
      (by norm_num)
  calc _ = ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) *
          ∑ n ∈ Icc 1 N, ((n.factorization q - 1 : ℕ) : ℝ) := by
        rw [sum_comm]; exact sum_congr rfl fun q _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ mul_comm _ _
    _ ≤ 2 * (N : ℝ) * 4 := ((by
        rw [mul_sum]; exact sum_le_sum fun q hq ↦ (mul_le_mul_of_nonneg_left
          (Nat.sum_Icc_factorization_sub_one_le N q (Nat.mem_primesLE.mp hq).2)
          (Real.log_natCast_nonneg q)).trans_eq (by ring) :
        _ ≤ 2 * (N : ℝ) * ∑ q ∈ Nat.primesLE M, Real.log (q : ℝ) / (q : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_left hq_sq (by positivity))
    _ = 8 * (N : ℝ) := by ring

/-- **Erdős (1955)**: $\log(\varphi(n) / \lambda(n))$ has Hardy–Ramanujan normal order
$(\log \log n)(\log \log \log n)$. -/
theorem hasNormalOrder_log_totient_div_carmichael :
    Nat.HasNormalOrder (fun n ↦ Real.log ((n.totient : ℝ) / (carmichael n : ℝ)))
      (fun n ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  classical
  obtain ⟨C_μ, hC_μ, hμ_bd⟩ := exists_abs_carmichael_weight_mean_sub_le
  refine Nat.hasNormalOrder_log_log_mul_log_log_log_of_tendsto fun ε hε ↦ ?_
  let K₁ : ℝ := 9 * (51 * 122080) / ε ^ 2; let K₂ : ℝ := 3 * 384894 / ε
  have hy0 : Tendsto (fun N : ℕ ↦ 1 / Real.log (Real.log (N : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp Nat.tendsto_log_log_nat_atTop
  have hly0 : Tendsto (fun N : ℕ ↦ 1 / Real.log (Real.log (Real.log (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp Nat.tendsto_log_log_log_nat_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hy0.const_mul K₁).add (hly0.const_mul K₂))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  let B₀ : ℝ := Real.exp (Real.exp (Real.exp 1))
  filter_upwards [eventually_gt_atTop ⌈B₀⌉₊,
    Nat.tendsto_log_log_log_nat_atTop.eventually_gt_atTop (3 * C_μ / ε)] with N hNB hNl3
  have hN : B₀ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil B₀) (by exact_mod_cast hNB)
  rcases exp_exp_bounds_of_eee_lt hN with ⟨hNee, hye, hly1⟩
  set y : ℝ := Real.log (Real.log (N : ℝ))
  have hy1 : 1 < y := lt_trans (Real.one_lt_exp_iff.mpr one_pos) hye
  have hNR_pos : (0 : ℝ) < N := lt_trans (Real.exp_pos _) hNee
  have hy_le_N : ⌊y⌋₊ ≤ N := Nat.floor_le_of_le <|
    (Real.log_le_sub_one_of_pos (lt_trans (Real.exp_pos 1)
      (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hNee))).trans
      (by linarith [Real.log_le_sub_one_of_pos hNR_pos])
  let Q := Nat.primesLE ⌊y⌋₊; let Q_gt := (Nat.primesLE N).filter (fun q ↦ ⌊y⌋₊ < q)
  let c : ℕ → ℝ := fun p ↦ ∑ q ∈ Q, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)
  let S : ℕ → ℝ := fun n ↦ ∑ p ∈ Nat.primesLE N with p ∣ n, c p
  let μ : ℝ := ∑ p ∈ Nat.primesLE N, c p / (p : ℝ)
  let R : ℕ → ℝ := fun n ↦ ∑ q ∈ Q, ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ)
  let L : ℕ → ℝ := fun n ↦ ∑ q ∈ Q, ((carmichael n).factorization q : ℝ) * Real.log (q : ℝ)
  let F_gt : ℕ → ℝ := fun n ↦ ∑ q ∈ Q_gt,
    ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)
  let E : ℕ → ℝ := fun n ↦ R n + L n + F_gt n
  have hsum_nn : ∀ {s : Finset ℕ} (f : ℕ → ℕ), 0 ≤ ∑ q ∈ s, (f q : ℝ) * Real.log (q : ℝ) :=
    fun f ↦ sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hdecomp : ∀ n ∈ Icc 1 N,
      |Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) - y * Real.log y| ≤
        |S n - μ| + |μ - y * Real.log y| + E n := fun n hn ↦ by
    rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr hn1).ne'
    have htot_eq : Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) =
        (∑ q ∈ Q, ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) + F_gt n := by
      rw [log_totient_div_carmichael_eq_sum_primeFactors hn0]
      have hsub : n.totient.primeFactors ⊆ Nat.primesLE N := fun q hq ↦ Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hφ0) (Nat.dvd_of_mem_primeFactors hq)).trans
          ((Nat.totient_le n).trans hnN), Nat.prime_of_mem_primeFactors hq⟩
      rw [sum_subset hsub fun q _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization n.totient ▸ hnot),
          Nat.zero_sub, Nat.cast_zero, zero_mul],
        ← sum_filter_add_sum_filter_not (Nat.primesLE N) (· ≤ ⌊y⌋₊)]
      congr 1
      · congr 1; ext q; simp only [Q, mem_filter, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, hp⟩, hq⟩ ↦ ⟨hq, hp⟩, fun ⟨hq, hp⟩ ↦ ⟨⟨hq.trans hy_le_N, hp⟩, hq⟩⟩
      · congr 1; ext q; simp only [Q_gt, mem_filter, not_le]
    have hsmall_eq : (∑ q ∈ Q,
        ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ)) = R n + S n - L n := by
      have hq_rw : ∀ q ∈ Q, ((n.totient.factorization q - (carmichael n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) = ((n.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) +
          (∑ p ∈ n.primeFactors, ((p - 1).factorization q : ℝ) * Real.log (q : ℝ)) -
          ((carmichael n).factorization q : ℝ) * Real.log (q : ℝ) := fun q _ ↦ by
        have hle := (Nat.factorization_le_iff_dvd (carmichael_ne_zero hn0) hφ0).mpr
          (carmichael_dvd_totient n) q
        rw [Nat.cast_sub hle, Nat.factorization_totient hn0 q, Nat.cast_add, Nat.cast_sum,
          sub_mul, add_mul, sum_mul]
      rw [sum_congr rfl hq_rw, sum_sub_distrib, sum_add_distrib]; congr 2
      simp_rw [primeFactors_eq_primesLE_filter_dvd hn1 hnN]; exact sum_comm
    rw [htot_eq, hsmall_eq, show R n + S n - L n + F_gt n - y * Real.log y =
      (S n - μ) + (μ - y * Real.log y) + (R n + F_gt n) + (-L n) by ring]
    have h1 := abs_add_le ((S n - μ) + (μ - y * Real.log y) + (R n + F_gt n)) (-L n)
    have h2 := abs_add_le ((S n - μ) + (μ - y * Real.log y)) (R n + F_gt n)
    have h3 := abs_add_le (S n - μ) (μ - y * Real.log y)
    rw [abs_neg, abs_of_nonneg (hsum_nn _)] at h1
    rw [abs_of_nonneg (add_nonneg (hsum_nn _) (hsum_nn _))] at h2; dsimp only [E]; linarith
  have hE_sum : ∑ n ∈ Icc 1 N, E n ≤ 384894 * (N : ℝ) * y := by
    have hL : ∑ n ∈ Icc 1 N, L n ≤ 886 * (N : ℝ) * y :=
      (Nat.sum_Icc_valuation_small_primes_le (N := N) (z := y) (C_tail := 220 * y)
        hy1.le (by positivity) carmichael
        (fun n hn ↦ carmichael_ne_zero (Nat.pos_iff_ne_zero.mp (mem_Icc.mp hn).1))
        (fun n hn ↦ (carmichael_le_totient n).trans ((Nat.totient_le n).trans (mem_Icc.mp hn).2))
        (fun q hqp α hα _ ↦ card_filter_pow_dvd_carmichael_le hqp hα hNee)).trans_eq
        (by field_simp [(by linarith : y ≠ 0)]; ring)
    have hR : ∑ n ∈ Icc 1 N, R n ≤ 8 * (N : ℝ) * y :=
      (sum_Icc_factorization_sub_one_weighted_le N ⌊y⌋₊).trans (by nlinarith)
    dsimp only [E]; simp_rw [sum_add_distrib]
    linarith [sum_Icc_large_primes_totient_div_carmichael_le hN]
  have hS_sq : ∑ n ∈ Icc 1 N, (S n - μ) ^ 2 ≤ (51 * 122080) * (N : ℝ) * y * (Real.log y) ^ 2 :=
    (sum_sq_primeSum_sub_le N (Nat.primesLE N)
      (fun _ hp ↦ let h := Nat.mem_primesLE.mp hp; ⟨h.2, h.1⟩) c).trans
      ((mul_le_mul_of_nonneg_left (sum_primesLE_carmichael_weight_var_le hN)
        (by positivity)).trans_eq (by ring))
  let t : ℝ := (ε / 3) * (y * Real.log y)
  have ht_pos : 0 < t := by dsimp only [t]; exact mul_pos (by positivity) (by nlinarith)
  have hμ_small : |μ - y * Real.log y| ≤ t :=
    (hμ_bd N hN).trans (by dsimp only [t]; nlinarith [(div_lt_iff₀ hε).mp hNl3])
  have hbad_sub : (Icc 1 N).filter (fun n ↦ ε * (y * Real.log y) <
      |Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) - y * Real.log y|) ⊆
      (Icc 1 N).filter (fun n ↦ t < |S n - μ|) ∪ (Icc 1 N).filter (fun n ↦ t < E n) := by
    intro n hn; rcases mem_filter.mp hn with ⟨hnI, hgt⟩
    by_contra hnot; rw [mem_union, not_or, mem_filter, mem_filter] at hnot
    have h1 : |S n - μ| ≤ t := not_lt.mp fun h ↦ hnot.1 ⟨hnI, h⟩
    have h2 : E n ≤ t := not_lt.mp fun h ↦ hnot.2 ⟨hnI, h⟩
    have hd := hdecomp n hnI; dsimp only [t] at h1 h2 hμ_small; linarith
  have hcard : (((Icc 1 N).filter (fun n ↦ ε * (y * Real.log y) <
      |Real.log ((n.totient : ℝ) / (carmichael n : ℝ)) - y * Real.log y|)).card : ℝ) ≤
      (51 * 122080) * (N : ℝ) * y * (Real.log y) ^ 2 / t ^ 2 + 384894 * (N : ℝ) * y / t :=
    (by exact_mod_cast (card_le_card hbad_sub).trans (card_union_le _ _) :
      _ ≤ (((Icc 1 N).filter _).card : ℝ) + (((Icc 1 N).filter _).card : ℝ)).trans
      (_root_.add_le_add (Finset.card_filter_lt_abs_le_of_sum_sq_le ht_pos hS_sq)
        (Finset.card_filter_lt_le_of_sum_le
          (fun _ _ ↦ add_nonneg (add_nonneg (hsum_nn _) (hsum_nn _)) (hsum_nn _)) ht_pos hE_sum))
  exact (div_le_div_of_nonneg_right hcard hNR_pos.le).trans_eq (by
    dsimp only [t, K₁, K₂]
    field_simp [hNR_pos.ne', hε.ne', (by linarith : y ≠ 0), (by linarith : Real.log y ≠ 0)]; ring)

private lemma isLittleO_log_div_totient_of_le (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    (fun n ↦ Real.log ((m n : ℝ) / ((m n).totient : ℝ))) =o[atTop]
      (fun n ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  have hbd : ∀ᶠ n : ℕ in atTop,
      |Real.log ((m n : ℝ) / ((m n).totient : ℝ))| ≤
        12 * Real.log (Real.log (Real.log (n : ℝ))) := by
    filter_upwards [Nat.tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with n hl3
    rw [abs_of_nonneg (Nat.log_div_totient_nonneg (m n))]
    rcases lt_or_ge (m n) 8 with hlt | hge
    · rcases eq_or_ne (m n) 0 with h0 | h0
      · rw [h0]; simp; linarith
      · have hφ1 : (1 : ℝ) ≤ (m n).totient := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h0)
        have hdiv : (m n : ℝ) / ((m n).totient : ℝ) ≤ 7 :=
          (div_le_self (Nat.cast_nonneg _) hφ1).trans (by exact_mod_cast (by omega : m n ≤ 7))
        linarith [Real.log_le_sub_one_of_pos
          (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
            (by linarith : (0 : ℝ) < (m n).totient))]
    · have hlog8 : 1 < Real.log (m n : ℝ) := by
        have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
          rw [one_div, Real.log_inv] at this; linarith
        have h8 : 1 < Real.log (8 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
        exact h8.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hge))
      have hll_m : Real.log (Real.log (m n : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith) (Real.log_le_log (by exact_mod_cast (by omega : 0 < m n))
          (by exact_mod_cast hm n))
      linarith [Nat.log_div_totient_le_log_log_log hge,
        Real.log_le_log (Real.log_pos hlog8) hll_m]
  refine Asymptotics.isLittleO_of_tendsto' ?_ (squeeze_zero_norm' ?_
    (show Tendsto (fun n : ℕ ↦ 12 / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp Nat.tendsto_log_log_nat_atTop).const_mul 12))
  · filter_upwards [Nat.tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
      Nat.tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with n hl2 hl3 h0
    exact absurd h0 (mul_pos (by linarith) (by linarith)).ne'
  · filter_upwards [hbd, Nat.tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
      Nat.tendsto_log_log_log_nat_atTop.eventually_gt_atTop 1] with n hn hl2 hl3
    have hprod_pos : 0 < Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ))) :=
      mul_pos (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hprod_pos]
    exact (div_le_div_of_nonneg_right hn hprod_pos.le).trans_eq
      (by field_simp [(by linarith : Real.log (Real.log (n : ℝ)) ≠ 0),
        (by linarith : Real.log (Real.log (Real.log (n : ℝ))) ≠ 0)])

/-- **Erdős (1955)**: $\log(n / \lambda(n))$ has Hardy–Ramanujan normal order
$(\log \log n)(\log \log \log n)$. -/
theorem hasNormalOrder_log_div_carmichael :
    Nat.HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / (carmichael n : ℝ)))
      (fun n ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  have hadd := hasNormalOrder_log_totient_div_carmichael.add_isLittleO
    (Nat.IsLittleOAlmostAll.of_atTop (isLittleO_log_div_totient_of_le id fun _ ↦ le_rfl))
  refine hadd.congr_eventually ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hφ0 : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
  have hc0 : (carmichael n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (carmichael_ne_zero hn.ne')
  dsimp only [id]; rw [Real.log_div hφ0 hc0, Real.log_div hn0 hφ0, Real.log_div hn0 hc0]; ring

/-- **Banks–Luca–Saidak–Stănică (2005)**: $\log(n / \varphi(\lambda(n)))$ has Hardy–Ramanujan
normal order $(\log \log n)(\log \log \log n)$. -/
theorem hasNormalOrder_log_div_totient_carmichael :
    Nat.HasNormalOrder (fun n ↦ Real.log ((n : ℝ) / ((carmichael n).totient : ℝ)))
      (fun n ↦ Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (n : ℝ)))) := by
  have hadd := hasNormalOrder_log_div_carmichael.add_isLittleO
    (Nat.IsLittleOAlmostAll.of_atTop (isLittleO_log_div_totient_of_le carmichael
      fun n ↦ (carmichael_le_totient n).trans (Nat.totient_le n)))
  refine hadd.congr_eventually ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.densityOneFilter_le_atTop] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc_pos : 0 < carmichael n := carmichael_pos hn.ne'
  have hc0 : (carmichael n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hφc0 : ((carmichael n).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hc_pos).ne'
  rw [Real.log_div hn0 hc0, Real.log_div hc0 hφc0, Real.log_div hn0 hφc0]; ring

end ArithmeticFunction
