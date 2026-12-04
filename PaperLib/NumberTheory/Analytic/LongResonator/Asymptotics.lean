module

public import PaperLib.NumberTheory.Analytic.LongResonator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

/-!
# Bondarenko–Seip / Darbar–Maiti Long Resonators: Cardinality and Quotient Bounds

This module proves the cardinality and quotient bounds for Bondarenko–Seip long resonators
under standard Lean axioms, together with the prime-reciprocal and iterated-logarithm limit
lemmas used in the tail bounds:

- `AnalyticNumberTheory.resTruncPrimes_card_le`: $|\mathcal{R}| \le N$ for
  $0 < \delta < 1 < a < 1/\delta$ and all sufficiently large $N$.
- `AnalyticNumberTheory.resQuotient_pos`: strict positivity of $\mathcal{A}_N$ for $N > e^e$.
- `AnalyticNumberTheory.resQuotient_ge_exp`:
  $\mathcal{A}_N \ge \exp\bigl((\delta - \eta)\sqrt{\log N \log_3 N / \log_2 N}\bigr)$
  for $0 < \delta < 1$, $\eta > 0$, and all sufficiently large $N$.

## Main declarations

- `AnalyticNumberTheory.resTruncPrimes_card_le`, `AnalyticNumberTheory.resQuotient_pos`,
  `AnalyticNumberTheory.resQuotient_ge_exp`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory

/-! ### Asymptotic Helpers, Cardinality Bound, and Quotient Lower Bound -/

section MainAsymptotics

/-- Standard limit $\log u / u \to 0$ as $u \to +\infty$. -/
theorem tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop :
    Tendsto (fun u : ℝ ↦ (2 : ℝ) / Real.sqrt u) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Real.log_nonneg hu) (zero_le_one.trans hu)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog : Real.log u ≤ 2 * Real.sqrt u := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        rw [← Real.sq_sqrt hu_pos.le, Real.log_pow]
        norm_num
      linarith
    rw [div_le_div_iff₀ hu_pos hsq_pos]
    calc Real.log u * Real.sqrt u ≤ (2 * Real.sqrt u) * Real.sqrt u :=
          mul_le_mul_of_nonneg_right hlog hsq_pos.le
      _ = 2 * u := by rw [mul_assoc, Real.mul_self_sqrt hu_pos.le]

private lemma tendsto_pow_mul_exp_neg_half_atTop (m : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ m * Real.exp (-u / 2)) atTop (𝓝 0) := by
  let C : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun u : ℝ ↦ C / u) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg (pow_nonneg hu m) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hexp := Real.pow_div_factorial_le_exp (u / 2) (by positivity) (m + 1)
    have hpow : u ^ (m + 1) ≤ C * Real.exp (u / 2) := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
      simpa [C, mul_comm, mul_assoc, mul_left_comm] using hexp
    have hexp_eq : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp_eq, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (zero_lt_one.trans_le hu)]
    calc u ^ m * u = u ^ (m + 1) := (pow_succ u m).symm
      _ ≤ C * Real.exp (u / 2) := hpow

private lemma tendsto_pow_mul_exp_neg_atTop (m : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ m * Real.exp (-u)) atTop (𝓝 0) := by
  let C : ℝ := ((m + 1).factorial : ℝ)
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun u : ℝ ↦ C / u) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg (pow_nonneg hu m) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hexp := Real.pow_div_factorial_le_exp u (by positivity) (m + 1)
    rw [div_le_iff₀ (by positivity)] at hexp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (zero_lt_one.trans_le hu)]
    calc u ^ m * u = u ^ (m + 1) := (pow_succ u m).symm
      _ ≤ Real.exp u * C := hexp
      _ = C * Real.exp u := mul_comm _ _

/-- Limit $(\log_2 N)^m / \sqrt{\log N} \to 0$ as $N \to +\infty$. -/
theorem tendsto_log2_pow_div_sqrt_log (m : ℕ) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ m / Real.sqrt (Real.log N)) atTop (𝓝 0) := by
  refine ((tendsto_pow_mul_exp_neg_half_atTop m).comp tendsto_log₂_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with N hN
  have hlog : 0 < Real.log N := Real.log_pos (lt_trans (by simp) hN)
  have hsq : Real.sqrt (Real.log N) = Real.exp (log₂ N / 2) := by
    rw [log₂_def, Real.sqrt_eq_rpow, ← Real.exp_log hlog, ← Real.exp_mul, Real.exp_log hlog]
    congr 1; ring
  simp only [Function.comp_def, hsq, div_eq_mul_inv, ← Real.exp_neg]
  congr 2; ring

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AnalyticNumberTheory.tendsto_log2_pow_div_sqrt_log`. -/
theorem tendsto_log₂_pow_div_sqrt_log (m : ℕ) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ m / Real.sqrt (Real.log N)) atTop (𝓝 0) :=
  tendsto_log2_pow_div_sqrt_log m

/-- Limit $(\log_2 N)^m / \log N \to 0$ as $N \to +\infty$. -/
theorem tendsto_log2_pow_div_log (m : ℕ) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ m / Real.log N) atTop (𝓝 0) := by
  refine ((tendsto_pow_mul_exp_neg_atTop m).comp tendsto_log₂_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with N hN
  have hlog : 0 < Real.log N := Real.log_pos (lt_trans (by simp) hN)
  simp only [Function.comp_def, log₂_def, Real.exp_neg, Real.exp_log hlog, div_eq_mul_inv]

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AnalyticNumberTheory.tendsto_log2_pow_div_log`. -/
theorem tendsto_log₂_pow_div_log (m : ℕ) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ m / Real.log N) atTop (𝓝 0) :=
  tendsto_log2_pow_div_log m

private lemma tendsto_log_div_log₂_atTop :
    Tendsto (fun N : ℝ ↦ Real.log N / log₂ N) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_id.atTop_div_const two_pos).comp tendsto_log₂_atTop)
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with N hN
  have h1 : 1 < Real.log N := by rwa [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hN)]
  have h2 : 0 < log₂ N := by rw [log₂_def]; exact Real.log_pos h1
  have hexp := Real.pow_div_factorial_le_exp (log₂ N) h2.le 2
  have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hlog_eq : Real.exp (log₂ N) = Real.log N := by
    rw [log₂_def, Real.exp_log (zero_lt_one.trans h1)]
  rw [hfact, hlog_eq] at hexp
  dsimp only [Function.comp_def]
  rw [id_eq, le_div_iff₀ h2]
  nlinarith

/-- Divergence $\sqrt{\log N \log_3 N / \log_2 N} \to +\infty$ as $N \to +\infty$. -/
theorem tendsto_sqrt_log_mul_log₃_div_log₂ :
    Tendsto (fun N : ℝ ↦ Real.sqrt (Real.log N * log₃ N / log₂ N)) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' atTop ?_ tendsto_log_div_log₂_atTop)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))] with N hN
  have hN' := exp_exp_one_lt_of_le hN
  have hlog : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
  have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN')
  rw [mul_div_right_comm]
  exact le_mul_of_one_le_right (div_nonneg hlog.le hlog2.le) (one_le_log₃_of_le hN)

/-- Limit $(\log_2 N)^\delta / \log_2 N \to 0$ for $\delta < 1$ as $N \to +\infty$. -/
theorem tendsto_log2_rpow_div_log2 {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ δ / log₂ N) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ (u ^ (1 - δ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (sub_pos.mpr hδ))
  refine (h0.comp tendsto_log₂_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
  have hpos : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
  dsimp only [Function.comp_def]
  rw [← Real.rpow_neg hpos.le, neg_sub, Real.rpow_sub hpos, Real.rpow_one]

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `AnalyticNumberTheory.tendsto_log2_rpow_div_log2`. -/
theorem tendsto_log₂_rpow_div_log₂ {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun N : ℝ ↦ (log₂ N) ^ δ / log₂ N) atTop (𝓝 0) :=
  tendsto_log2_rpow_div_log2 hδ

private lemma sum_Ioc_prime_log_div_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ y : ℝ, X₀ ≤ y →
      1 - 3 * ε ≤ (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊Real.exp 1 * y⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊Real.exp 1 * y⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ)) ≤ 1 + 3 * ε := by
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp Chebyshev.tendsto_theta_div_self_atTop ε hε
  refine ⟨max 2 X₁, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hy_pos : 0 < y := by linarith
  have hyX : X₁ ≤ y := (le_max_right _ _).trans hy
  let b : ℝ := Real.exp 1 * y
  have hyb : y ≤ b := le_mul_of_one_le_left hy_pos.le (Real.one_le_exp zero_le_one)
  have htheta_b : ∀ t : ℝ, y ≤ t →
      (1 - ε) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + ε) * t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hy_pos ht
    have hdist := hX₁ t (hyX.trans ht)
    rw [Real.dist_eq, abs_lt] at hdist
    constructor <;> nlinarith [(div_lt_iff₀ ht0).mp (by linarith : Chebyshev.theta t / t < 1 + ε),
      (lt_div_iff₀ ht0).mp (by linarith : 1 - ε < Chebyshev.theta t / t)]
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ t⁻¹
  have hf_deriv : ∀ t ∈ Set.Icc y b, HasDerivAt f (-(t ^ 2)⁻¹) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hy_pos ht.1
    exact (hasDerivAt_inv ht0.ne').congr_deriv (by ring)
  have hf'_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc y b) :=
    (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦
      (pow_pos (lt_of_lt_of_le hy_pos (Set.mem_Icc.mp ht).1) 2).ne').neg
  have hf_int : IntegrableOn (deriv f) (Set.Icc y b) :=
    hf'_cont.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hy_pos.le hyb
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊b⌋₊, f n * c n =
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [f, c]
    split_ifs <;> simp [div_eq_inv_mul]
  have htheta_eq (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  simp_rw [htheta_eq] at habel
  have h_inv_int_on : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc y b) :=
    (ContinuousOn.inv₀ (continuousOn_id (s := Set.Icc y b)) fun t ht ↦
      (lt_of_lt_of_le hy_pos (Set.mem_Icc.mp ht).1).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have h_inv_int : ∫ t in Set.Ioc y b, t⁻¹ = 1 := by
    rw [← intervalIntegral.integral_of_le hyb]
    have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume y b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hyb).mpr
        ((ContinuousOn.inv₀ continuousOn_id fun t ht ↦
          (lt_of_lt_of_le hy_pos (Set.mem_Icc.mp ht).1).ne').integrableOn_Icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
      (fun t ht ↦ Real.hasDerivAt_log
        (lt_of_lt_of_le hy_pos ((Set.uIcc_of_le hyb ▸ ht).1)).ne') hint
    dsimp only [b] at hftc ⊢
    rw [hftc, Real.log_mul (Real.exp_pos 1).ne' hy_pos.ne', Real.log_exp]
    ring
  have h_int_theta : IntegrableOn (fun t : ℝ ↦ (-(deriv f t)) * Chebyshev.theta t)
      (Set.Ioc y b) := by
    have h := integrableOn_mul_sum_Icc (m := 0) c hy_pos.le hf_int.neg
    refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.neg_apply, htheta_eq]
  have h_int_bounds :
      (1 - ε) * 1 ≤ ∫ t in Set.Ioc y b, (-(deriv f t)) * Chebyshev.theta t ∧
      ∫ t in Set.Ioc y b, (-(deriv f t)) * Chebyshev.theta t ≤ (1 + ε) * 1 := by
    have hfun_eq (K : ℝ) :
        ∫ t in Set.Ioc y b, (-(deriv f t)) * (K * t) = K * ∫ t in Set.Ioc y b, t⁻¹ := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans hy_pos ht.1
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
      field_simp [ht0.ne']
    have hint_K (K : ℝ) :
        IntegrableOn (fun t : ℝ ↦ (-(deriv f t)) * (K * t)) (Set.Ioc y b) :=
      IntegrableOn.congr_fun (h_inv_int_on.const_mul K) (fun t ht ↦ by
        have ht0 := (lt_trans hy_pos ht.1).ne'
        rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]; field_simp) measurableSet_Ioc
    have hneg_df : ∀ t ∈ Set.Ioc y b, 0 ≤ -deriv f t := fun t ht ↦ by
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, neg_neg]
      exact inv_nonneg.mpr (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · calc (1 - ε) * 1 = ∫ t in Set.Ioc y b, (-(deriv f t)) * ((1 - ε) * t) := by
              rw [hfun_eq, h_inv_int]
        _ ≤ ∫ t in Set.Ioc y b, (-(deriv f t)) * Chebyshev.theta t :=
            MeasureTheory.setIntegral_mono_on (hint_K (1 - ε)) h_int_theta measurableSet_Ioc
              fun t ht ↦ mul_le_mul_of_nonneg_left (htheta_b t ht.1.le).1 (hneg_df t ht)
    · calc ∫ t in Set.Ioc y b, (-(deriv f t)) * Chebyshev.theta t
          ≤ ∫ t in Set.Ioc y b, (-(deriv f t)) * ((1 + ε) * t) :=
            MeasureTheory.setIntegral_mono_on h_int_theta (hint_K (1 + ε)) measurableSet_Ioc
              fun t ht ↦ mul_le_mul_of_nonneg_left (htheta_b t ht.1.le).2 (hneg_df t ht)
        _ = (1 + ε) * 1 := by rw [hfun_eq, h_inv_int]
  have hneg_int : -∫ t in Set.Ioc y b, deriv f t * Chebyshev.theta t =
      ∫ t in Set.Ioc y b, (-(deriv f t)) * Chebyshev.theta t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hfb : f b * Chebyshev.theta b = Chebyshev.theta b / b := inv_mul_eq_div _ _
  have hfy : f y * Chebyshev.theta y = Chebyshev.theta y / y := inv_mul_eq_div _ _
  have htb := htheta_b b hyb
  have hty := htheta_b y le_rfl
  have hqb_lo : 1 - ε ≤ Chebyshev.theta b / b := (le_div_iff₀ (by linarith)).mpr htb.1
  have hqb_hi : Chebyshev.theta b / b ≤ 1 + ε := (div_le_iff₀ (by linarith)).mpr htb.2
  have hqy_lo : 1 - ε ≤ Chebyshev.theta y / y := (le_div_iff₀ hy_pos).mpr hty.1
  have hqy_hi : Chebyshev.theta y / y ≤ 1 + ε := (div_le_iff₀ hy_pos).mpr hty.2
  rw [hsum_eq] at habel
  rw [hfb, hfy, sub_eq_add_neg _ (∫ t in Set.Ioc y b, deriv f t * Chebyshev.theta t), hneg_int]
    at habel
  constructor <;> linarith [h_int_bounds.1, h_int_bounds.2]

private lemma resPrimeBlock_eq_filter_Ioc {N : ℝ} (hN : Real.exp (Real.exp 1) < N) (k : ℕ) :
    resPrimeBlock N k =
      (Finset.Ioc ⌊Real.exp (k : ℝ) * Real.log N * log₂ N⌋₊
        ⌊Real.exp 1 * (Real.exp (k : ℝ) * Real.log N * log₂ N)⌋₊).filter Nat.Prime := by
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN)
  have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
  have hexp_eq : Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N =
      Real.exp 1 * (Real.exp (k : ℝ) * Real.log N * log₂ N) := by
    rw [Real.exp_add]; ring
  ext p
  simp only [mem_resPrimeBlock, Finset.mem_filter, Finset.mem_Ioc, hexp_eq]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hlo, Nat.le_floor hhi⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    exact ⟨hp, (Nat.floor_lt (by positivity)).mp hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩

private lemma sum_powerset_card_pow (P : Finset ℕ) (t : ℝ) :
    ∑ S ∈ P.powerset, t ^ S.card = (1 + t) ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))
    have hinj : Set.InjOn (insert p) (P.powerset : Set (Finset ℕ)) :=
        fun S₁ hS₁ S₂ hS₂ heq ↦ by
      ext q
      by_cases hqp : q = p
      · subst hqp
        exact iff_of_false (fun hm ↦ hp (Finset.mem_powerset.mp hS₁ hm))
          (fun hm ↦ hp (Finset.mem_powerset.mp hS₂ hm))
      · simpa [Finset.mem_insert, hqp] using congr_arg (q ∈ ·) heq
    have himg : ∑ x ∈ P.powerset, t ^ (insert p x).card = t * ∑ x ∈ P.powerset, t ^ x.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.card_insert_of_notMem (fun hm ↦ hp (Finset.mem_powerset.mp hS hm)), pow_succ']
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, himg, ih,
      Finset.card_insert_of_notMem hp, pow_succ']
    ring

/-- Harmonic upper bound $\sum_{k = 1}^K k^{-1} \le 1 + \log K$ for $K \ge 1$. -/
theorem sum_Icc_one_inv_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
    rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at hlog
    have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ = 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

private lemma log_add_one_le_sum_Icc_one_inv (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith

private lemma card_resPrimeBlock_le {N : ℝ} (hN : Real.exp (Real.exp 1) < N) {k : ℕ} (hk : 1 ≤ k) :
    ((resPrimeBlock N k).card : ℝ) ≤
      Real.exp 1 * Real.log 4 * Real.exp (k : ℝ) * Real.log N := by
  have hlogN : Real.exp 1 < Real.log N := log_gt_exp_one_of_lt hN
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) hlogN
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN
  have hlog2_pos : 0 < log₂ N := zero_lt_one.trans hlog2
  have hy_pos : 0 < Real.log N * log₂ N := mul_pos hlogN_pos hlog2_pos
  let U : ℝ := Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N
  have hU_pos : 0 ≤ U := by dsimp only [U]; rw [mul_assoc]; positivity
  have hsub : resPrimeBlock N k ⊆ Nat.primesLE ⌊U⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_resPrimeBlock.mp hp).2.2, (mem_resPrimeBlock.mp hp).1⟩
  have hsum_lo : ((resPrimeBlock N k).card : ℝ) * log₂ N ≤
      ∑ p ∈ resPrimeBlock N k, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hexp1 : 1 ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
    have h1 : Real.log N ≤ Real.exp (k : ℝ) * Real.log N * log₂ N := by
      rw [mul_comm (Real.exp (k : ℝ)) (Real.log N), mul_assoc]
      exact le_mul_of_one_le_right hlogN_pos.le (one_le_mul_of_one_le_of_one_le hexp1 hlog2.le)
    have _ := hk
    calc log₂ N = Real.log (Real.log N) := log₂_def N
      _ ≤ Real.log (p : ℝ) := Real.log_le_log hlogN_pos (h1.trans (mem_resPrimeBlock.mp hp).2.1.le)
  have hsum_hi : ∑ p ∈ resPrimeBlock N k, Real.log (p : ℝ) ≤ Chebyshev.theta U := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  have htot : ((resPrimeBlock N k).card : ℝ) * log₂ N ≤
      (Real.exp 1 * Real.log 4 * Real.exp (k : ℝ) * Real.log N) * log₂ N := by
    refine hsum_lo.trans (hsum_hi.trans ((Chebyshev.theta_le_log4_mul_x hU_pos).trans_eq ?_))
    dsimp only [U]
    rw [Real.exp_add]
    ring
  exact le_of_mul_le_mul_right htot hlog2_pos

/-- **Support cardinality bound**: for $0 < \delta < 1 < a < 1/\delta$, the truncated
resonator support satisfies $|\mathcal{R}| \le N$ for all sufficiently large $N$. -/
theorem resTruncPrimes_card_le {a δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 1 < a)
    (haδ : a < 1 / δ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ((resTruncPrimes a δ N).card : ℝ) ≤ N := by
  classical
  have ha0 : 0 < a := zero_lt_one.trans ha
  let C₀ : ℝ := Real.exp 1 * Real.log 4
  have hC₀_gt1 : 1 < C₀ := by
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog4 : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact one_lt_mul_of_lt_of_le (one_lt_two.trans he2) hlog4.le
  let S₂ : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(2 : ℝ))
  let S₃ : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(3 / 2 : ℝ))
  have hs₂ : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs₃ : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hgap : 0 < 1 - a * δ := by have := (lt_div_iff₀ hδ0).mp haδ; linarith
  have hlim_err : Tendsto (fun N : ℝ ↦
      (a / log₃ N) * (1 + S₂ * (1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) + 4 * S₃))
      atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_log₃_atTop).const_mul
      (a * (1 + S₂ * (1 + |Real.log (C₀ / a)|) + 4 * S₃))
    have h2 := (tendsto_log_div_self_atTop.comp tendsto_log₃_atTop).const_mul (a * S₂)
    have h12 : Tendsto (fun N : ℝ ↦
        a * (1 + S₂ * (1 + |Real.log (C₀ / a)|) + 4 * S₃) * (log₃ N)⁻¹ +
          a * S₂ * (Real.log (log₃ N) / log₃ N)) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact h12.congr fun N ↦ by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_err.eventually_le_const hgap)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_log₃_atTop.eventually_ge_atTop (max a 1))
  refine ⟨max (Real.exp (Real.exp (Real.exp 1))) (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := (le_max_left _ _).trans hN
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have hN_pos : 0 < N := lt_trans (Real.exp_pos _) hN'
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
  have hlog3_ge : max a 1 ≤ log₃ N := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hlog3_pos : 0 < log₃ N := lt_of_lt_of_le zero_lt_one ((le_max_right a 1).trans hlog3_ge)
  have herr_le := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  let K : ℕ := resMaxBlock δ N
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hlog2.le hδ0.le)
  let M : ℕ → ℝ := fun k ↦ a * Real.log N / ((k : ℝ) ^ 2 * log₃ N)
  let F : ℕ → Finset (Finset ℕ) := fun k ↦
    (resPrimeBlock N k).powerset.filter fun S ↦ (S.card : ℝ) < M k
  have hinj : Set.InjOn (fun (n k : ℕ) (_ : k ∈ Finset.Icc 1 K) ↦
      n.primeFactors ∩ resPrimeBlock N k) (resTruncPrimes a δ N : Set ℕ) :=
    fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have hsupp : ∀ n ∈ resFullSupport δ N,
        n.primeFactors = (Finset.Icc 1 K).biUnion (fun k ↦ n.primeFactors ∩ resPrimeBlock N k) :=
      fun n hn ↦ by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_inter]
        refine ⟨fun hp ↦ ?_, fun ⟨_, _, hp, _⟩ ↦ hp⟩
        obtain ⟨k, hk, hp_blk⟩ := mem_resPrimes.mp ((mem_resFullSupport_iff.mp hn).2 p hp)
        exact ⟨k, hk, hp, hp_blk⟩
    have hpf : n₁.primeFactors = n₂.primeFactors := by
      rw [hsupp n₁ (resTruncPrimes_subset_resFullSupport _ _ _ hn₁),
        hsupp n₂ (resTruncPrimes_subset_resFullSupport _ _ _ hn₂)]
      exact Finset.biUnion_congr rfl fun k hk ↦ congr_fun (congr_fun heq k) hk
    rw [← Nat.prod_primeFactors_of_squarefree
        (squarefree_of_mem_resFullSupport (resTruncPrimes_subset_resFullSupport _ _ _ hn₁)),
      ← Nat.prod_primeFactors_of_squarefree
        (squarefree_of_mem_resFullSupport (resTruncPrimes_subset_resFullSupport _ _ _ hn₂)), hpf]
  have hcard_le_pi :
      ((resTruncPrimes a δ N).card : ℝ) ≤ ∏ k ∈ Finset.Icc 1 K, ((F k).card : ℝ) := by
    have hle := Finset.card_le_card_of_injOn (s := ↑(resTruncPrimes a δ N))
      (t := ↑((Finset.Icc 1 K).pi F))
      (fun n k _ ↦ n.primeFactors ∩ resPrimeBlock N k)
      (fun n hn ↦ Finset.mem_pi.mpr fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, (mem_resTruncPrimes_iff.mp hn).2 k hk⟩)
      hinj
    rw [Finset.card_pi] at hle
    exact_mod_cast hle
  have hblk_bound : ∀ k ∈ Finset.Icc 1 K, ((F k).card : ℝ) ≤
      Real.exp (M k * (1 + Real.log (C₀ / a) + (k : ℝ) + 2 * Real.log (k : ℝ) +
        Real.log (log₃ N))) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let lam : ℝ := a / (C₀ * (k : ℝ) ^ 2 * Real.exp (k : ℝ) * log₃ N)
    have hlam_pos : 0 < lam := by positivity
    have hlam_le_one : lam ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have h123 : 1 ≤ C₀ * (k : ℝ) ^ 2 * Real.exp (k : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀_gt1.le
          (by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]))
          (Real.one_le_exp (by positivity))
      calc a ≤ 1 * log₃ N := by linarith [(le_max_left a 1).trans hlog3_ge]
        _ ≤ (C₀ * (k : ℝ) ^ 2 * Real.exp (k : ℝ)) * log₃ N :=
            mul_le_mul_of_nonneg_right h123 hlog3_pos.le
        _ = C₀ * (k : ℝ) ^ 2 * Real.exp (k : ℝ) * log₃ N := by ring
    have hlam_card : lam * ((resPrimeBlock N k).card : ℝ) ≤ M k := by
      calc lam * ((resPrimeBlock N k).card : ℝ)
          ≤ lam * (C₀ * Real.exp (k : ℝ) * Real.log N) :=
            mul_le_mul_of_nonneg_left (card_resPrimeBlock_le hN' hk1) hlam_pos.le
        _ = M k := by
            dsimp only [lam, M, C₀]
            have hC_ne : Real.exp 1 * Real.log 4 ≠ 0 := by positivity
            field_simp [hC_ne, hk_pos.ne', (Real.exp_pos (k : ℝ)).ne', hlog3_pos.ne']
    have hsum_F : ((F k).card : ℝ) ≤ lam ^ (-M k) * (1 + lam) ^ (resPrimeBlock N k).card := by
      have h1 : ((F k).card : ℝ) ≤ ∑ S ∈ F k, lam ^ (-M k) * lam ^ S.card := by
        rw [show ((F k).card : ℝ) = ∑ _S ∈ F k, (1 : ℝ) by simp]
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hpow_le := Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le_one
          (Finset.mem_filter.mp hS).2.le
        rw [Real.rpow_natCast] at hpow_le
        rw [Real.rpow_neg hlam_pos.le, ← div_eq_inv_mul,
          one_le_div (Real.rpow_pos_of_pos hlam_pos _)]
        exact hpow_le
      have h2 : ∑ S ∈ F k, lam ^ (-M k) * lam ^ S.card ≤
          lam ^ (-M k) * ∑ S ∈ (resPrimeBlock N k).powerset, lam ^ S.card := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ pow_nonneg hlam_pos.le _)
          (Real.rpow_nonneg hlam_pos.le _)
      exact h1.trans (h2.trans_eq (by rw [sum_powerset_card_pow]))
    have hpow_exp : (1 + lam) ^ (resPrimeBlock N k).card ≤ Real.exp (M k) := by
      calc (1 + lam) ^ (resPrimeBlock N k).card
          ≤ (Real.exp lam) ^ (resPrimeBlock N k).card :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp lam]) _
        _ = Real.exp (((resPrimeBlock N k).card : ℝ) * lam) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (M k) :=
            Real.exp_le_exp.mpr (by linarith [mul_comm lam ((resPrimeBlock N k).card : ℝ)])
    have hlog_lam : -Real.log lam =
        Real.log (C₀ / a) + (k : ℝ) + 2 * Real.log (k : ℝ) + Real.log (log₃ N) := by
      dsimp only [lam]
      rw [← Real.log_inv, inv_div]
      have hprod : C₀ * (k : ℝ) ^ 2 * Real.exp (k : ℝ) * log₃ N / a =
          (C₀ / a) * (Real.exp (k : ℝ) * ((k : ℝ) ^ 2 * log₃ N)) := by ring
      rw [hprod, Real.log_mul (div_pos (zero_lt_one.trans hC₀_gt1) ha0).ne' (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_mul (pow_pos hk_pos 2).ne' hlog3_pos.ne', Real.log_exp, Real.log_pow]
      push_cast; ring
    have hrpow_exp : lam ^ (-M k) = Real.exp (M k * (-Real.log lam)) := by
      rw [Real.rpow_def_of_pos hlam_pos]; ring_nf
    calc ((F k).card : ℝ) ≤ lam ^ (-M k) * (1 + lam) ^ (resPrimeBlock N k).card := hsum_F
      _ ≤ Real.exp (M k * (-Real.log lam)) * Real.exp (M k) := by
          rw [← hrpow_exp]
          exact mul_le_mul_of_nonneg_left hpow_exp (Real.rpow_nonneg hlam_pos.le _)
      _ = Real.exp (M k * (1 + Real.log (C₀ / a) + (k : ℝ) + 2 * Real.log (k : ℝ) +
          Real.log (log₃ N))) := by rw [← Real.exp_add, hlog_lam]; congr 1; ring
  have hsum_k : ∑ k ∈ Finset.Icc 1 K, M k * (k : ℝ) ≤
      a * δ * Real.log N + a * Real.log N / log₃ N := by
    have heq : ∑ k ∈ Finset.Icc 1 K, M k * (k : ℝ) =
        (a * Real.log N / log₃ N) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      dsimp only [M]; field_simp [hk_ne, hlog3_pos.ne']
    have hlogK : Real.log (K : ℝ) ≤ δ * log₃ N := by
      calc Real.log (K : ℝ) ≤ Real.log ((log₂ N) ^ δ) := Real.log_le_log (by exact_mod_cast hK1)
            (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hlog2.le) _))
        _ = δ * log₃ N := by rw [Real.log_rpow (zero_lt_one.trans hlog2), log₃_eq_log_log₂]
    calc ∑ k ∈ Finset.Icc 1 K, M k * (k : ℝ)
        ≤ (a * Real.log N / log₃ N) * (1 + δ * log₃ N) := by
          rw [heq]; exact mul_le_mul_of_nonneg_left ((sum_Icc_one_inv_le hK1).trans (by linarith))
            (by positivity)
      _ = a * δ * Real.log N + a * Real.log N / log₃ N := by field_simp [hlog3_pos.ne']; ring
  have hsum_inv2 : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ ≤ S₂ := by
    have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    calc ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹
        = ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(2 : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_two]
      _ ≤ ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ (-(2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ S₂ := hs₂.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum_log2 : ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 2 * S₃ := by
    have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    calc ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 K, 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
          have hsq : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
          have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos hsq
            have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
              rw [← Real.sq_sqrt hk_pos.le, Real.log_pow]; norm_num
            linarith
          have hrpow : Real.sqrt (k : ℝ) / (k : ℝ) ^ 2 = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hk_pos]; norm_num
          calc Real.log (k : ℝ) / (k : ℝ) ^ 2
              ≤ (2 * Real.sqrt (k : ℝ)) / (k : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hlog (sq_nonneg _)
            _ = 2 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← hrpow]; ring
      _ = 2 * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two
      _ ≤ 2 * S₃ := mul_le_mul_of_nonneg_left
          (hs₃.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_two
  have hsum_rest : ∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + 2 * Real.log (k : ℝ) +
      Real.log (log₃ N)) ≤ (a * Real.log N / log₃ N) *
      (S₂ * (1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) + 4 * S₃) := by
    have hlog3_nn : 0 ≤ Real.log (log₃ N) := Real.log_nonneg ((le_max_right a 1).trans hlog3_ge)
    have hcoef_nn : 0 ≤ 1 + |Real.log (C₀ / a)| + Real.log (log₃ N) := by positivity
    calc ∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + 2 * Real.log (k : ℝ) +
          Real.log (log₃ N))
        ≤ ∑ k ∈ Finset.Icc 1 K, (a * Real.log N / log₃ N) *
            ((1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) * ((k : ℝ) ^ 2)⁻¹ +
              2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : 1 + Real.log (C₀ / a) + Real.log (log₃ N) ≤
              1 + |Real.log (C₀ / a)| + Real.log (log₃ N) := by
            linarith [le_abs_self (Real.log (C₀ / a))]
          dsimp only [M]
          calc a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) *
                (1 + Real.log (C₀ / a) + 2 * Real.log (k : ℝ) + Real.log (log₃ N))
              ≤ a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) *
                  ((1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) + 2 * Real.log (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = _ := by ring
      _ = (a * Real.log N / log₃ N) * ((1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) *
            (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) +
              2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hsum_inv2 hcoef_nn]
  have hexp_le : ∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + (k : ℝ) +
      2 * Real.log (k : ℝ) + Real.log (log₃ N)) ≤ Real.log N := by
    have hsplit : ∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + (k : ℝ) +
        2 * Real.log (k : ℝ) + Real.log (log₃ N)) =
        (∑ k ∈ Finset.Icc 1 K, M k * (k : ℝ)) +
          ∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + 2 * Real.log (k : ℝ) +
            Real.log (log₃ N)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    calc _ ≤ (a * δ * Real.log N + a * Real.log N / log₃ N) + (a * Real.log N / log₃ N) *
            (S₂ * (1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) + 4 * S₃) :=
          add_le_add hsum_k hsum_rest
      _ = a * δ * Real.log N +
            ((a / log₃ N) * (1 + S₂ * (1 + |Real.log (C₀ / a)| + Real.log (log₃ N)) + 4 * S₃)) *
              Real.log N := by ring
      _ ≤ a * δ * Real.log N + (1 - a * δ) * Real.log N := by gcongr
      _ = Real.log N := by ring
  calc ((resTruncPrimes a δ N).card : ℝ)
      ≤ ∏ k ∈ Finset.Icc 1 K, ((F k).card : ℝ) := hcard_le_pi
    _ ≤ Real.exp (∑ k ∈ Finset.Icc 1 K, M k * (1 + Real.log (C₀ / a) + (k : ℝ) +
          2 * Real.log (k : ℝ) + Real.log (log₃ N))) :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hblk_bound).trans_eq
          (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hexp_le
    _ = N := Real.exp_log hN_pos

/-- Strict positivity of `AnalyticNumberTheory.resQuotient` for $N > e^e$. -/
theorem resQuotient_pos (a δ : ℝ) {N : ℝ} (hN : Real.exp (Real.exp 1) < N) :
    0 < resQuotient a δ N := by
  rw [resQuotient_eq_prod]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hw := resPrimeWeight_pos_of_mem hN hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
  positivity

/-- Prime-reciprocal upper bounds on `resPrimeBlock N k` and `resPrimes δ N` via
Chebyshev's $\vartheta$ asymptotic. -/
theorem sum_resPrimes_inv_le_of_theta {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ N₀ ∧ ∀ (δ N : ℝ), 0 < δ → N₀ ≤ N →
      (∀ k ∈ Finset.Icc 1 (resMaxBlock δ N),
        ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ ≤ (1 + 3 * ε) / log₂ N) ∧
      ∑ p ∈ resPrimes δ N, (p : ℝ)⁻¹ ≤
        ((resMaxBlock δ N : ℝ) + 1) * (1 + 3 * ε) / log₂ N := by
  obtain ⟨X₀, _, hX₀⟩ := sum_Ioc_prime_log_div_bounds hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop X₀)
  refine ⟨max (Real.exp (Real.exp (Real.exp 1))) N₁, le_max_left _ _, fun δ N _ hN ↦ ?_⟩
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := (le_max_left _ _).trans hN
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have hlogN : Real.exp 1 < Real.log N := log_gt_exp_one_of_lt hN'
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) hlogN
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
  have hlog2_pos : 0 < log₂ N := zero_lt_one.trans hlog2
  have hlogN_ge : X₀ ≤ Real.log N := hN₁ N ((le_max_right _ _).trans hN)
  have hblk : ∀ k ∈ Finset.Icc 1 (resMaxBlock δ N),
      ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ ≤ (1 + 3 * ε) / log₂ N := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let y : ℝ := Real.exp (k : ℝ) * Real.log N * log₂ N
    have hy_ge : X₀ ≤ y := by
      have hexp1 : 1 ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
      have h1 : Real.log N ≤ y := by
        dsimp only [y]; rw [mul_comm (Real.exp (k : ℝ)) (Real.log N), mul_assoc]
        exact le_mul_of_one_le_right hlogN_pos.le (one_le_mul_of_one_le_of_one_le hexp1 hlog2.le)
      linarith
    have hlog_ge : ∀ p ∈ resPrimeBlock N k, log₂ N ≤ Real.log (p : ℝ) := fun p hp ↦ by
      have hexp1 : 1 ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
      have h1 : Real.log N ≤ Real.exp (k : ℝ) * Real.log N * log₂ N := by
        rw [mul_comm (Real.exp (k : ℝ)) (Real.log N), mul_assoc]
        exact le_mul_of_one_le_right hlogN_pos.le (one_le_mul_of_one_le_of_one_le hexp1 hlog2.le)
      calc log₂ N = Real.log (Real.log N) := log₂_def N
        _ ≤ Real.log (p : ℝ) :=
            Real.log_le_log hlogN_pos (h1.trans (mem_resPrimeBlock.mp hp).2.1.le)
    have hsum_log : log₂ N * ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ ≤
        ∑ p ∈ resPrimeBlock N k, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hlog_ge p hp) (Nat.cast_nonneg p |> inv_nonneg.mpr)
    have htheta := (hX₀ y hy_ge).2
    rw [← resPrimeBlock_eq_filter_Ioc hN' k] at htheta
    exact (le_div_iff₀' hlog2_pos).mpr (hsum_log.trans htheta)
  refine ⟨hblk, ?_⟩
  calc ∑ p ∈ resPrimes δ N, (p : ℝ)⁻¹
      = ∑ k ∈ Finset.Icc 1 (resMaxBlock δ N), ∑ p ∈ resPrimeBlock N k, (p : ℝ)⁻¹ :=
        Finset.sum_biUnion fun i _ j _ hij ↦ disjoint_resPrimeBlock N hij
    _ ≤ ∑ _k ∈ Finset.Icc 1 (resMaxBlock δ N), (1 + 3 * ε) / log₂ N :=
        Finset.sum_le_sum hblk
    _ = ((Finset.Icc 1 (resMaxBlock δ N)).card : ℝ) * ((1 + 3 * ε) / log₂ N) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((resMaxBlock δ N : ℝ) + 1) * (1 + 3 * ε) / log₂ N := by
        have hc : (Finset.Icc 1 (resMaxBlock δ N)).card ≤ resMaxBlock δ N + 1 := by
          rw [Nat.card_Icc]; omega
        have hc' : ((Finset.Icc 1 (resMaxBlock δ N)).card : ℝ) ≤ (resMaxBlock δ N : ℝ) + 1 := by
          exact_mod_cast hc
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc' (by positivity)) hlog2_pos.le

/-- **Resonator quotient lower bound**: for $0 < \delta < 1$ and every $\eta > 0$,
$\mathcal{A}_N \ge \exp\bigl((\delta - \eta)\sqrt{\frac{\log N \log_3 N}{\log_2 N}}\bigr)$
for all sufficiently large $N$. -/
theorem resQuotient_ge_exp (a : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      Real.exp ((δ - η) * Real.sqrt (Real.log N * log₃ N / log₂ N)) ≤ resQuotient a δ N := by
  intro η hη
  let ε : ℝ := min (η / (8 * δ)) (1 / 12)
  have hε : 0 < ε := lt_min (div_pos hη (by positivity)) (by norm_num)
  have hε_bound : 3 * ε ≤ 1 / 4 := by linarith [min_le_right (η / (8 * δ)) (1 / 12)]
  have hε_eta : (1 - 3 * ε) * δ > δ - η / 2 := by
    have h1 : ε ≤ η / (8 * δ) := min_le_left _ _
    have h2 : 3 * ε * δ ≤ (3 / 8) * η := by
      calc 3 * ε * δ ≤ 3 * (η / (8 * δ)) * δ := by gcongr
        _ = (3 / 8) * η := by field_simp [hδ0.ne']
    linarith
  obtain ⟨X₀, _, hX₀⟩ := sum_Ioc_prime_log_div_bounds hε
  obtain ⟨N_inv, hN_inv_eee, hN_inv⟩ :=
    sum_resPrimes_inv_le_of_theta (by norm_num : (0 : ℝ) < 1 / 3)
  have hlim_main : Tendsto (fun N : ℝ ↦
      (1 + (log₃ N)⁻¹)⁻¹ * (1 - 3 * ε) *
        (log₂ N / ((resMaxBlock δ N : ℝ) + 1 + log₂ N + log₃ N)) *
        ((δ * log₃ N - 1) / log₃ N)) atTop (𝓝 ((1 - 3 * ε) * δ)) := by
    have hinv3 : Tendsto (fun N : ℝ ↦ (1 + (log₃ N)⁻¹)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_log₃_atTop)
      simpa using h.inv₀ (by norm_num)
    have hden : Tendsto (fun N : ℝ ↦
        ((resMaxBlock δ N : ℝ) + 1 + log₂ N + log₃ N) / log₂ N) atTop (𝓝 1) := by
      have hk : Tendsto (fun N : ℝ ↦ (resMaxBlock δ N : ℝ) / log₂ N) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_log2_rpow_div_log2 hδ1)
        · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
          exact div_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans (one_lt_log₂_of_lt hN)).le
        · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
          have h2 := zero_lt_one.trans (one_lt_log₂_of_lt hN)
          exact div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg h2.le δ)) h2.le
      have h1 : Tendsto (fun N : ℝ ↦ 1 / log₂ N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log₂_atTop
      have h3 : Tendsto (fun N : ℝ ↦ log₃ N / log₂ N) atTop (𝓝 0) :=
        (tendsto_log_div_self_atTop.comp tendsto_log₂_atTop).congr fun _ ↦ rfl
      have hsum : Tendsto (fun N : ℝ ↦
          (resMaxBlock δ N : ℝ) / log₂ N + 1 / log₂ N + 1 + log₃ N / log₂ N) atTop (𝓝 1) := by
        simpa using (((hk.add h1).add tendsto_const_nhds).add h3)
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
      have h2_ne : log₂ N ≠ 0 := (zero_lt_one.trans (one_lt_log₂_of_lt hN)).ne'
      field_simp
    have hfac2 := (hden.inv₀ one_ne_zero).congr fun N ↦ inv_div _ _
    have hfac3 : Tendsto (fun N : ℝ ↦ (δ * log₃ N - 1) / log₃ N) atTop (𝓝 δ) := by
      have h : Tendsto (fun N : ℝ ↦ δ - (log₃ N)⁻¹) atTop (𝓝 δ) := by
        simpa using (tendsto_const_nhds (x := δ)).sub
          (tendsto_inv_atTop_zero.comp tendsto_log₃_atTop :
            Tendsto (fun N : ℝ ↦ (log₃ N)⁻¹) atTop (𝓝 0))
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
      field_simp [(log₃_pos_of_lt hN).ne']
    have hmul : Tendsto (fun N : ℝ ↦
        (1 - 3 * ε) * ((1 + (log₃ N)⁻¹)⁻¹ *
          (log₂ N / ((resMaxBlock δ N : ℝ) + 1 + log₂ N + log₃ N)) *
          ((δ * log₃ N - 1) / log₃ N))) atTop (𝓝 ((1 - 3 * ε) * (1 * 1⁻¹ * δ))) :=
      ((hinv3.mul hfac2).mul hfac3).const_mul (1 - 3 * ε)
    simp only [inv_one, one_mul] at hmul
    exact hmul.congr fun N ↦ by ring
  have hlim_sq : Tendsto (fun N : ℝ ↦
      (((resMaxBlock δ N : ℝ) + 1) * 2 / log₂ N) /
        Real.sqrt (Real.log N * log₃ N / log₂ N)) atTop (𝓝 0) := by
    have hk : Tendsto (fun N : ℝ ↦ ((resMaxBlock δ N : ℝ) + 1) * 2 / log₂ N) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℝ ↦ 2 * ((log₂ N) ^ δ / log₂ N) + 2 / log₂ N) atTop (𝓝 0) := by
        simpa using ((tendsto_log2_rpow_div_log2 hδ1).const_mul 2).add
          (tendsto_const_nhds.div_atTop tendsto_log₂_atTop)
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
        have h2 := zero_lt_one.trans (one_lt_log₂_of_lt hN)
        positivity
      · filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with N hN
        have h2 := zero_lt_one.trans (one_lt_log₂_of_lt hN)
        have hfl : (resMaxBlock δ N : ℝ) ≤ (log₂ N) ^ δ := by
          rw [resMaxBlock_def]; exact Nat.floor_le (Real.rpow_nonneg h2.le δ)
        calc ((resMaxBlock δ N : ℝ) + 1) * 2 / log₂ N
            ≤ ((log₂ N) ^ δ + 1) * 2 / log₂ N := by gcongr
          _ = 2 * ((log₂ N) ^ δ / log₂ N) + 2 / log₂ N := by ring
    exact hk.div_atTop tendsto_sqrt_log_mul_log₃_div_log₂
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hlim_main.eventually (lt_mem_nhds hε_eta)).mono fun _ h ↦ h.le)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hlim_sq.eventually_le_const (by positivity : (0 : ℝ) < η / 2))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop X₀)
  refine ⟨max N_inv (max N₁ (max N₂ N₃)), fun N hN ↦ ?_⟩
  have hN_inv' : N_inv ≤ N := (le_max_left _ _).trans hN
  have hN_eee : Real.exp (Real.exp (Real.exp 1)) ≤ N := hN_inv_eee.trans hN_inv'
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN_eee
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN')
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN'
  have hlog2_pos : 0 < log₂ N := zero_lt_one.trans hlog2
  have hlog3 : 1 ≤ log₃ N := one_le_log₃_of_le hN_eee
  have hlog3_pos : 0 < log₃ N := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log N * log₃ N / log₂ N) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hlogN_pos hlog3_pos) hlog2_pos)
  have hlogN_X₀ : X₀ ≤ Real.log N := hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN)))
  rw [← Real.exp_log (resQuotient_pos a δ hN')]
  refine Real.exp_le_exp.mpr ?_
  let x : ℕ → ℝ := fun p ↦ resPrimeWeight N p / (Real.sqrt (p : ℝ) * (1 + (resPrimeWeight N p) ^ 2))
  have hlog_ge : ∑ p ∈ resPrimes δ N, (x p - (x p) ^ 2) ≤ Real.log (resQuotient a δ N) := by
    rw [resQuotient_eq_prod, Real.log_prod fun p hp ↦ ?_]
    · refine Finset.sum_le_sum fun p hp ↦ sub_sq_le_log_one_add ?_
      have hw := resPrimeWeight_pos_of_mem hN' hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      have hx0 : 0 ≤ x p := by dsimp only [x]; positivity
      linarith
    · have hw := resPrimeWeight_pos_of_mem hN' hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      positivity
  have hw_sq_le : ∀ p ∈ resPrimes δ N, (resPrimeWeight N p) ^ 2 ≤ (log₃ N)⁻¹ := fun p hp ↦ by
    obtain ⟨k, hk, hp_blk⟩ := mem_resPrimes.mp hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h12 : 1 ≤ (k : ℝ) * Real.exp ((k : ℝ) / 2) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk1) (Real.one_le_exp (by positivity))
    have hden : Real.sqrt (log₃ N) ≤ (k : ℝ) * Real.exp ((k : ℝ) / 2) * Real.sqrt (log₃ N) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) h12
    have hw_le : resPrimeWeight N p ≤ (Real.sqrt (log₃ N))⁻¹ :=
      (resPrimeWeight_le_of_mem_resPrimeBlock hN' hk1 hp_blk).trans
        (inv_anti₀ (Real.sqrt_pos.mpr hlog3_pos) hden)
    calc (resPrimeWeight N p) ^ 2 ≤ ((Real.sqrt (log₃ N))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (resPrimeWeight_pos_of_mem hN' hp).le hw_le 2
      _ = (log₃ N)⁻¹ := by rw [inv_pow, Real.sq_sqrt hlog3_pos.le]
  have hsum_x : (δ - η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N) ≤
      ∑ p ∈ resPrimes δ N, x p := by
    have h1 : (1 + (log₃ N)⁻¹)⁻¹ * ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) ≤
        ∑ p ∈ resPrimes δ N, x p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hw0 := (resPrimeWeight_pos_of_mem hN' hp).le
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      have hinv : (1 + (log₃ N)⁻¹)⁻¹ ≤ (1 + (resPrimeWeight N p) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [hw_sq_le p hp])
      calc (1 + (log₃ N)⁻¹)⁻¹ * (resPrimeWeight N p / Real.sqrt (p : ℝ))
          ≤ (1 + (resPrimeWeight N p) ^ 2)⁻¹ * (resPrimeWeight N p / Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = x p := by dsimp only [x]; field_simp
    have h2 : ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) =
        Real.sqrt (Real.log N * log₂ N / log₃ N) * ∑ p ∈ resPrimes δ N,
          ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      rw [resPrimeWeight_def, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
      have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      field_simp
      rw [Real.sq_sqrt hp_pos.le]
    let K : ℕ := resMaxBlock δ N
    have hblk_lb : ∀ k ∈ Finset.Icc 1 K,
        (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * ((k : ℝ) + 1)⁻¹ ≤
          ∑ p ∈ resPrimeBlock N k,
            ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      let y : ℝ := Real.exp (k : ℝ) * Real.log N * log₂ N
      have hy_ge : X₀ ≤ y := by
        have hexp1 : 1 ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
        have h1 : Real.log N ≤ y := by
          dsimp only [y]; rw [mul_comm (Real.exp (k : ℝ)) (Real.log N), mul_assoc]
          exact le_mul_of_one_le_right hlogN_pos.le (one_le_mul_of_one_le_of_one_le hexp1 hlog2.le)
        linarith
      have htheta := (hX₀ y hy_ge).1
      rw [← resPrimeBlock_eq_filter_Ioc hN' k] at htheta
      have hle_sum : ∑ p ∈ resPrimeBlock N k, Real.log (p : ℝ) / (p : ℝ) ≤
          ((K : ℝ) + 1 + log₂ N + log₃ N) * ((k : ℝ) + 1) *
            ∑ p ∈ resPrimeBlock N k,
              ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimeBlock hp).pos
        have hsub := log_sub_log_of_mem_resPrimeBlock hN' hk1 hp
        have hsub_pos : 0 < Real.log (p : ℝ) - Real.log (Real.log N * log₂ N) := by
          linarith [show (0 : ℝ) < (k : ℝ) from Nat.cast_pos.mpr hk1]
        have hlogp_le : Real.log (p : ℝ) ≤ (K : ℝ) + 1 + log₂ N + log₃ N := by
          have hlog_eq : Real.log (Real.log N * log₂ N) = log₂ N + log₃ N := by
            rw [Real.log_mul hlogN_pos.ne' hlog2_pos.ne', ← log₂_def, ← log₃_eq_log_log₂]
          have hle1 : Real.log (p : ℝ) ≤ (k : ℝ) + 1 + log₂ N + log₃ N := by linarith [hsub.2]
          have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
          linarith
        have h1 : Real.log (p : ℝ) / (p : ℝ) ≤
            ((K : ℝ) + 1 + log₂ N + log₃ N) * (p : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hlogp_le (inv_nonneg.mpr hp_pos.le)
        have h2 : (p : ℝ)⁻¹ ≤ ((k : ℝ) + 1) *
            ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ := by
          calc (p : ℝ)⁻¹ = 1 * (p : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ ((k : ℝ) + 1) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ *
                  (p : ℝ)⁻¹ := by
                gcongr
                exact (le_div_iff₀ hsub_pos).mpr (by linarith [hsub.2])
            _ = _ := by rw [mul_inv]; ring
        calc Real.log (p : ℝ) / (p : ℝ)
            ≤ ((K : ℝ) + 1 + log₂ N + log₃ N) * (p : ℝ)⁻¹ := h1
          _ ≤ ((K : ℝ) + 1 + log₂ N + log₃ N) * (((k : ℝ) + 1) *
                ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      have hden_pos : 0 < ((K : ℝ) + 1 + log₂ N + log₃ N) * ((k : ℝ) + 1) := by positivity
      calc (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * ((k : ℝ) + 1)⁻¹
          = (1 - 3 * ε) / (((K : ℝ) + 1 + log₂ N + log₃ N) * ((k : ℝ) + 1)) := by
            rw [mul_assoc, ← mul_inv, div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀' hden_pos).mpr (htheta.trans hle_sum)
    have hsum_all : (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * (δ * log₃ N - 1) ≤
        ∑ p ∈ resPrimes δ N,
          ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ := by
      have hbi : ∑ p ∈ resPrimes δ N,
            ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ =
          ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ resPrimeBlock N k,
            ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ :=
        Finset.sum_biUnion fun i _ j _ hij ↦ disjoint_resPrimeBlock N hij
      have hinv_k : δ * log₃ N - 1 ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1)⁻¹ := by
        have hshift : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1)⁻¹ =
            (∑ m ∈ Finset.Icc 1 (K + 1), (m : ℝ)⁻¹) - 1 := by
          have h2 : ∑ m ∈ Finset.Icc 1 (K + 1), (m : ℝ)⁻¹ =
              1 + ∑ m ∈ Finset.Icc 2 (K + 1), (m : ℝ)⁻¹ := by
            rw [show Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) from by
              ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
            rw [Finset.sum_insert (by simp)]
            norm_num
          have h3 : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1)⁻¹ =
              ∑ m ∈ Finset.Icc 2 (K + 1), (m : ℝ)⁻¹ := by
            refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_)
              (fun k₁ _ k₂ _ h ↦ by omega) (fun m hm ↦ ?_) (fun k _ ↦ by push_cast; rfl)
            · simp only [Finset.mem_Icc] at hk ⊢; omega
            · simp only [Finset.mem_Icc] at hm
              exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          linarith
        have hlogK : δ * log₃ N ≤ Real.log ((K : ℝ) + 2) := by
          have hlt : (log₂ N) ^ δ < (K : ℝ) + 1 := Nat.lt_floor_add_one _
          calc δ * log₃ N = Real.log ((log₂ N) ^ δ) := by
                rw [Real.log_rpow hlog2_pos, log₃_eq_log_log₂]
            _ ≤ Real.log ((K : ℝ) + 2) := Real.log_le_log (Real.rpow_pos_of_pos hlog2_pos δ)
                (by linarith)
        have hlog_sum := log_add_one_le_sum_Icc_one_inv (K + 1)
        rw [show ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 from by push_cast; ring] at hlog_sum
        linarith
      have hfac_nn : 0 ≤ (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ := by
        have h1 : 0 ≤ (K : ℝ) + 1 + log₂ N + log₃ N := by positivity
        exact mul_nonneg (by linarith) (inv_nonneg.mpr h1)
      calc (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * (δ * log₃ N - 1)
          ≤ (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ *
              ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_k hfac_nn
        _ = ∑ k ∈ Finset.Icc 1 K,
              (1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * ((k : ℝ) + 1)⁻¹ :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ resPrimeBlock N k,
              ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ :=
            Finset.sum_le_sum hblk_lb
        _ = _ := hbi.symm
    have h4 : Real.sqrt (Real.log N * log₂ N / log₃ N) * (log₃ N / log₂ N) =
        Real.sqrt (Real.log N * log₃ N / log₂ N) := by
      rw [← Real.sqrt_sq (div_pos hlog3_pos hlog2_pos).le, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    have h5 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    calc (δ - η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N)
        ≤ (1 + (log₃ N)⁻¹)⁻¹ * (1 - 3 * ε) *
            (log₂ N / ((K : ℝ) + 1 + log₂ N + log₃ N)) * ((δ * log₃ N - 1) / log₃ N) *
            Real.sqrt (Real.log N * log₃ N / log₂ N) :=
          mul_le_mul_of_nonneg_right h5 hsqrt_pos.le
      _ = (1 + (log₃ N)⁻¹)⁻¹ * Real.sqrt (Real.log N * log₂ N / log₃ N) *
            ((1 - 3 * ε) * ((K : ℝ) + 1 + log₂ N + log₃ N)⁻¹ * (δ * log₃ N - 1)) := by
          rw [← h4]; field_simp [hlog2_pos.ne', hlog3_pos.ne']
      _ ≤ (1 + (log₃ N)⁻¹)⁻¹ * Real.sqrt (Real.log N * log₂ N / log₃ N) *
            ∑ p ∈ resPrimes δ N,
              ((p : ℝ) * (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N)))⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = (1 + (log₃ N)⁻¹)⁻¹ * ∑ p ∈ resPrimes δ N, resPrimeWeight N p / Real.sqrt (p : ℝ) := by
          rw [h2, mul_assoc]
      _ ≤ ∑ p ∈ resPrimes δ N, x p := h1
  have hsum_x2 : ∑ p ∈ resPrimes δ N, (x p) ^ 2 ≤
      (η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N) := by
    have h1 : ∑ p ∈ resPrimes δ N, (x p) ^ 2 ≤ ∑ p ∈ resPrimes δ N, (p : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
      have hw := resPrimeWeight_pos_and_le_one hN_eee hp
      rw [resPsi_prime_of_mem hp] at hw
      have hx0 : 0 ≤ x p := by
        dsimp only [x]
        exact div_nonneg hw.1.le (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      have hx_le : x p ≤ (Real.sqrt (p : ℝ))⁻¹ := by
        dsimp only [x]
        rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hp_pos) (by positivity))]
        calc resPrimeWeight N p ≤ 1 := hw.2
          _ ≤ 1 + (resPrimeWeight N p) ^ 2 := by linarith [sq_nonneg (resPrimeWeight N p)]
          _ = (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ) * (1 + (resPrimeWeight N p) ^ 2)) := by
              field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
      calc (x p) ^ 2 ≤ ((Real.sqrt (p : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
        _ = (p : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hp_pos.le]
    have h2 := (hN_inv δ N hδ0 hN_inv').2
    have h3 : (((resMaxBlock δ N : ℝ) + 1) * 2 / log₂ N) ≤
        (η / 2) * Real.sqrt (Real.log N * log₃ N / log₂ N) :=
      (div_le_iff₀ hsqrt_pos).mp (hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN))))
    have hconst : (1 : ℝ) + 3 * (1 / 3 : ℝ) = 2 := by norm_num
    rw [hconst] at h2
    exact h1.trans (h2.trans h3)
  rw [Finset.sum_sub_distrib] at hlog_ge
  linarith


end MainAsymptotics

end AnalyticNumberTheory
