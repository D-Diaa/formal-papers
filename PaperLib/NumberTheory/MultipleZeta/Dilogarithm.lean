module

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues

/-!
# The Real Dilogarithm, Euler's Reflection Identity, and Tail Bounds

This module develops the real dilogarithm $\mathrm{Li}_2(z)$ and higher-order real polylogarithms
$\mathrm{Li}_k(z)$ ($k \ge 2$) on the closed interval $[-1, 1]$ on top of `MultipleZeta.polylog`,
establishing boundary convergence, uniform continuity on $[-1, 1]$, the Basel evaluation
$\mathrm{Li}_2(1) = \pi^2 / 6$, termwise differentiation on $(-1, 1)$, Euler's dilogarithm
reflection identity, Euler's exact evaluation at $1/2$, positivity, strict monotonicity, and
sharp partial-sum tail bounds:
* boundary summability and `HasSum` of $\sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^k}$ for $k \ge 2$
  and $|z| \le 1$, uniform continuity of $\mathrm{Li}_k$ on $[-1, 1]$ via the Weierstrass
  $M$-test, and $\mathrm{Li}_2(1) = \pi^2 / 6$;
* termwise differentiation $\frac{d}{dx}\mathrm{Li}_2(x) = -\frac{\log(1 - x)}{x}$ for
  $x \in (-1, 1) \setminus \{0\}$;
* Euler's dilogarithm reflection identity
  $\mathrm{Li}_2(x) + \mathrm{Li}_2(1 - x) = \frac{\pi^2}{6} - \log x \log(1 - x)$ for
  $x \in (0, 1)$, and the exact evaluation
  $\mathrm{Li}_2(1/2) = \frac{\pi^2 - 6(\log 2)^2}{12}$;
* positivity, the lower bound $x \le \mathrm{Li}_2(x)$, strict monotonicity on $[0, 1]$, and
  two-sided partial-sum tail bounds
  $0 \le \mathrm{Li}_2(x) - \sum_{j=1}^n \frac{x^j}{j^2} \le \frac{x^{n+1}}{n}$ for
  $x \in [0, 1]$ and $n \ge 1$.

## Main declarations

- `MultipleZeta.summable_polylog_of_abs_le_one`, `MultipleZeta.hasSum_polylog_of_abs_le_one`:
  absolute convergence and series sum of `MultipleZeta.polylog` for $k \ge 2$ and $|z| \le 1$
- `MultipleZeta.polylog_two_one`: Basel evaluation $\mathrm{Li}_2(1) = \pi^2 / 6$
- `MultipleZeta.continuousOn_polylog_of_two_le`: continuity of $\mathrm{Li}_k$ on $[-1, 1]$ for
  $k \ge 2$
- `MultipleZeta.hasDerivAt_polylog_two`: derivative
  $\frac{d}{dx}\mathrm{Li}_2(x) = -\frac{\log(1 - x)}{x}$ for $x \in (-1, 1) \setminus \{0\}$
- `MultipleZeta.polylog_two_add_polylog_two_one_sub`: Euler's dilogarithm reflection identity on
  $(0, 1)$
- `MultipleZeta.polylog_two_one_half`: Euler's exact evaluation
  $\mathrm{Li}_2(1/2) = \frac{\pi^2 - 6(\log 2)^2}{12}$
- `MultipleZeta.polylog_two_pos`, `MultipleZeta.self_le_polylog_two`,
  `MultipleZeta.strictMonoOn_polylog_two`: positivity, linear lower bound, and strict monotonicity
  of $\mathrm{Li}_2$ on $[0, 1]$
- `MultipleZeta.polylog_two_sub_sum_Icc_nonneg`, `MultipleZeta.polylog_two_sub_sum_Icc_le`:
  two-sided partial-sum tail bounds for $\mathrm{Li}_2$ on $[0, 1]$
- `MultipleZeta.polylog_two_zero`, `MultipleZeta.polylog_two_one_half_pos`,
  `MultipleZeta.polylog_two_one_half_lt_one`: concrete evaluation and positivity witnesses
-/

@[expose] public section

namespace MultipleZeta

open Filter Set
open scoped Topology

/-! ### Boundary Convergence, Basel Evaluation, and Continuity on $[-1, 1]$ -/

section BoundaryAndContinuity

private lemma hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  exact h

private lemma norm_polylog_term_le {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) :
    ‖z ^ (n + 1) / ((n + 1 : ℝ) ^ k)‖ ≤ (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow_le : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ k := pow_le_pow_right₀ hn1 hk
  have hnum : |z| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) ^ k by positivity)]
  exact div_le_div₀ zero_le_one hnum (by positivity) hpow_le

/-- For $k \ge 2$ and $z \in \mathbb{R}$ with $|z| \le 1$, the series
$\sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^k}$ defining $\mathrm{Li}_k(z)$ is summable. -/
theorem summable_polylog_of_abs_le_one {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : |z| ≤ 1) :
    Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k)) :=
  Summable.of_norm_bounded hasSum_one_div_add_one_sq.summable (norm_polylog_term_le hk hz)

/-- For $k \ge 2$ and $z \in \mathbb{R}$ with $|z| \le 1$, the series
$\sum_{n=0}^\infty \frac{z^{n+1}}{(n+1)^k}$ has sum $\mathrm{Li}_k(z)$. -/
theorem hasSum_polylog_of_abs_le_one {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (polylog k z) := by
  rw [polylog_def]
  exact (summable_polylog_of_abs_le_one hk hz).hasSum

/-- Basel evaluation of the dilogarithm at $z = 1$: $\mathrm{Li}_2(1) = \pi^2 / 6$. -/
theorem polylog_two_one : polylog 2 1 = Real.pi ^ 2 / 6 := by
  rw [polylog_def]
  simpa only [one_pow] using hasSum_one_div_add_one_sq.tsum_eq

/-- For every integer $k \ge 2$, the real polylogarithm $\mathrm{Li}_k$ is continuous on the
closed interval $[-1, 1]$. -/
theorem continuousOn_polylog_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (polylog k) (Set.Icc (-1) 1) := by
  have hfun : polylog k = fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k) :=
    funext fun z ↦ polylog_def k z
  rw [hfun]
  refine continuousOn_tsum (fun n ↦ ((continuous_pow (n + 1)).div_const _).continuousOn)
    hasSum_one_div_add_one_sq.summable fun n z hz ↦ ?_
  exact norm_polylog_term_le hk (abs_le.mpr hz) n

end BoundaryAndContinuity

/-! ### Derivative of the Dilogarithm on $(-1, 1)$ -/

section Derivative

/-- For every $x \in (-1, 1) \setminus \{0\}$, the real dilogarithm $\mathrm{Li}_2$ is
differentiable at $x$ with derivative $-\frac{\log(1 - x)}{x}$. -/
theorem hasDerivAt_polylog_two {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog 2) (-Real.log (1 - x) / x) x := by
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 < r := by linarith [abs_nonneg x]
  have hr1 : r < 1 := by linarith
  have hxr : |x| < r := by linarith
  have hfun : polylog 2 = fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ 2) :=
    funext fun z ↦ polylog_def 2 z
  have hderiv_tsum :
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
        (∑' n : ℕ, x ^ n / (n + 1 : ℝ)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (g' := fun n z ↦ z ^ n / (n + 1 : ℝ))
      (u := fun n : ℕ ↦ r ^ n)
      (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hxr)
    · have h1 : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
          (((n + 1 : ℕ) : ℝ) * y ^ n / ((n + 1 : ℝ) ^ 2)) y :=
        (hasDerivAt_pow (n + 1) y).div_const _
      refine h1.congr_deriv ?_
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn]
    · have hyr : |y| < r := abs_lt.mpr hy
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) by positivity)]
      calc
        |y| ^ n / (n + 1 : ℝ) ≤ |y| ^ n := div_le_self (pow_nonneg (abs_nonneg y) n) hn1
        _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hyr.le n
    · simp only [pow_succ, mul_zero, zero_div]
      exact summable_zero
  have hsum_deriv : ∑' n : ℕ, x ^ n / (n + 1 : ℝ) = -Real.log (1 - x) / x := by
    have h1 : HasSum (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ 1)) / x) (polylog 1 x / x) :=
      (hasSum_polylog 1 hx).div_const x
    have hcongr : (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ 1)) / x) =
        fun n : ℕ ↦ x ^ n / (n + 1 : ℝ) := by
      funext n
      rw [pow_one, pow_succ, div_div, mul_comm (n + 1 : ℝ) x, ← div_div,
        mul_div_cancel_right₀ _ hx0]
    rw [hcongr, polylog_one_eq_neg_log hx] at h1
    exact h1.tsum_eq
  rw [hfun, ← hsum_deriv]
  exact hderiv_tsum

end Derivative

/-! ### Euler's Dilogarithm Reflection Identity and Value at $1/2$ -/

section ReflectionIdentity

private lemma tendsto_log_mul_log_one_sub_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log (by norm_num)
      refine h.congr_deriv ?_
      norm_num
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    refine hs.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log (1 - t) / t))
      (𝓝[>] 0) (𝓝 (0 * (-1))) := hmul.mul hslope
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]

/-- Euler's dilogarithm reflection identity: for every $x \in (0, 1)$,
$\mathrm{Li}_2(x) + \mathrm{Li}_2(1 - x) = \frac{\pi^2}{6} - \log x \log(1 - x)$. -/
theorem polylog_two_add_polylog_two_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    polylog 2 x + polylog 2 (1 - x) = Real.pi ^ 2 / 6 - Real.log x * Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t ↦ polylog 2 t + polylog 2 (1 - t) + Real.log t * Real.log (1 - t)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsub_deriv : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (polylog 2) (-Real.log (1 - t) / t) t :=
      hasDerivAt_polylog_two ht0 ht_abs
    have h2 : HasDerivAt (fun u : ℝ ↦ polylog 2 (1 - u))
        ((-Real.log (1 - (1 - t)) / (1 - t)) * (-1)) t :=
      (hasDerivAt_polylog_two h1t0 h1t_abs).comp t hsub_deriv
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.log u * Real.log (1 - u))
        (t⁻¹ * Real.log (1 - t) + Real.log t * (-1 / (1 - t))) t := by
      have hl1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have hl2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
        hsub_deriv.log h1t0
      exact hl1.mul hl2
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hsub : 1 - (1 - t) = t := by ring
    rw [hsub]
    field_simp [ht0, h1t0]
    ring
  have hg_const : ∀ t ∈ Ioo (0 : ℝ) 1, g t = g x := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv) ht ⟨hx0, hx1⟩
  have hlim_const : Tendsto g (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hg_const t ht).symm
  have hcont : ContinuousOn (polylog 2) (Icc (-1) 1) := continuousOn_polylog_of_two_le le_rfl
  have hlim1 : Tendsto (polylog 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [ContinuousAt, polylog_zero_right] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ ↦ polylog 2 (1 - t)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have h1 : ContinuousWithinAt (polylog 2) (Icc (-1) 1) 1 :=
      hcont 1 ⟨by norm_num, le_rfl⟩
    rw [ContinuousWithinAt, polylog_two_one] at h1
    have hmap : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[Icc (-1) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact h1.comp hmap
  have hlim_sum : Tendsto g (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    simpa only [zero_add, add_zero] using
      (hlim1.add hlim2).add tendsto_log_mul_log_one_sub_nhdsGT_zero
  have hgx : g x = Real.pi ^ 2 / 6 := tendsto_nhds_unique hlim_const hlim_sum
  dsimp only [g] at hgx
  linarith

/-- Euler's exact evaluation of the dilogarithm at $1/2$:
$\mathrm{Li}_2(1/2) = \frac{\pi^2 - 6(\log 2)^2}{12}$. -/
theorem polylog_two_one_half :
    polylog 2 (1 / 2) = (Real.pi ^ 2 - 6 * (Real.log 2) ^ 2) / 12 := by
  have h := polylog_two_add_polylog_two_one_sub (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, one_div, Real.log_inv] at h
  linarith

end ReflectionIdentity

/-! ### Positivity, Monotonicity, and Partial-Sum Tail Bounds for $\mathrm{Li}_2$ -/

section MonotonicityAndTailBounds

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), Finset.sum_range_succ, ih]

private lemma hasSum_inv_sub_inv_succ {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + n : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ))
      (1 / (n : ℝ)) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _ |>.mpr ?_
  · have hpos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by positivity
    have hle : ((k + n : ℕ) : ℝ) ≤ ((k + 1 + n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + n ≤ k + 1 + n)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  · have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + n : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ)) =
          1 / (n : ℝ) - 1 / ((N + n : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    simp_rw [hsum]
    have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + n : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun N : ℕ ↦ ((N + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hcast
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-- For every $x \in [0, 1]$ and $n \in \mathbb{N}$, the $n$-th partial sum of the dilogarithm
series does not exceed $\mathrm{Li}_2(x)$. -/
theorem polylog_two_sub_sum_Icc_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    0 ≤ polylog 2 x - ∑ j ∈ Finset.Icc 1 n, x ^ j / (j : ℝ) ^ 2 := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have hs : Summable (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) :=
    summable_polylog_of_abs_le_one le_rfl habs
  have hle : ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) ≤
      ∑' k : ℕ, x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) :=
    hs.sum_le_tsum (Finset.range n) fun k _ ↦ by positivity
  have hrew : ∑ j ∈ Finset.Icc 1 n, x ^ j / (j : ℝ) ^ 2 =
      ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
    rw [sum_Icc_one_eq_sum_range]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [polylog_def, hrew]
  linarith

/-- For every $x \in [0, 1]$, the dilogarithm satisfies the linear lower bound
$x \le \mathrm{Li}_2(x)$. -/
theorem self_le_polylog_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ polylog 2 x := by
  have h := polylog_two_sub_sum_Icc_nonneg hx0 hx1 1
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, one_pow, div_one] at h
  linarith

/-- For every $x \in (0, 1]$, the dilogarithm $\mathrm{Li}_2(x)$ is strictly positive. -/
theorem polylog_two_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < polylog 2 x :=
  lt_of_lt_of_le hx0 (self_le_polylog_two hx0.le hx1)

/-- The real dilogarithm $\mathrm{Li}_2$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_polylog_two : StrictMonoOn (polylog 2) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hxs : Summable (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_polylog_of_abs_le_one le_rfl (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hys : Summable (fun n : ℕ ↦ y ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    summable_polylog_of_abs_le_one le_rfl (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  rw [polylog_def, polylog_def]
  refine hxs.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hys
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (n + 1)) (by positivity)
  · simpa using hxy

/-- For every $x \in [0, 1]$ and integer $n \ge 1$, the $n$-th dilogarithm tail satisfies
$\mathrm{Li}_2(x) - \sum_{j=1}^n \frac{x^j}{j^2} \le \frac{x^{n+1}}{n}$. -/
theorem polylog_two_sub_sum_Icc_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    polylog 2 x - ∑ j ∈ Finset.Icc 1 n, x ^ j / (j : ℝ) ^ 2 ≤ x ^ (n + 1) / (n : ℝ) := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have hs : Summable (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) :=
    summable_polylog_of_abs_le_one le_rfl habs
  have hrew : ∑ j ∈ Finset.Icc 1 n, x ^ j / (j : ℝ) ^ 2 =
      ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
    rw [sum_Icc_one_eq_sum_range]
    simp only [Nat.cast_add, Nat.cast_one]
  have hsplit : ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) +
      ∑' k : ℕ, x ^ (k + n + 1) / (((k + n : ℕ) + 1 : ℝ) ^ 2) = polylog 2 x := by
    rw [polylog_def]
    simpa only [Nat.cast_add, add_assoc] using hs.sum_add_tsum_nat_add n
  have htail_eq : polylog 2 x - ∑ j ∈ Finset.Icc 1 n, x ^ j / (j : ℝ) ^ 2 =
      ∑' k : ℕ, x ^ (k + n + 1) / (((k + n : ℕ) + 1 : ℝ) ^ 2) := by
    rw [hrew]
    linarith
  have hs_tail : Summable (fun k : ℕ ↦ x ^ (k + n + 1) / (((k + n : ℕ) + 1 : ℝ) ^ 2)) := by
    simpa only [Nat.cast_add, add_assoc] using (summable_nat_add_iff n).mpr hs
  have hmaj_sum :
      HasSum (fun k : ℕ ↦ x ^ (n + 1) * ((1 : ℝ) / ((k + n : ℕ) : ℝ) -
        (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ))) (x ^ (n + 1) / (n : ℝ)) := by
    simpa only [mul_one_div] using (hasSum_inv_sub_inv_succ hn).mul_left (x ^ (n + 1))
  rw [htail_eq, ← hmaj_sum.tsum_eq]
  refine hs_tail.tsum_le_tsum (fun k ↦ ?_) hmaj_sum.summable
  have hxpow : x ^ (k + n + 1) ≤ x ^ (n + 1) := by
    calc
      x ^ (k + n + 1) = x ^ (n + 1) * x ^ k := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (pow_nonneg hx0 _)
      _ = x ^ (n + 1) := mul_one _
  have hkn_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by positivity
  have hkn1_pos : (0 : ℝ) < ((k + n : ℕ) + 1 : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (((k + n : ℕ) + 1 : ℝ) ^ 2) ≤
      (1 : ℝ) / ((k + n : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ) := by
    have hdiff : (1 : ℝ) / ((k + n : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ) =
        1 / (((k + n : ℕ) : ℝ) * ((k + n : ℕ) + 1 : ℝ)) := by
      have hcast : ((k + 1 + n : ℕ) : ℝ) = ((k + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hkn_pos.ne', hkn1_pos.ne']
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hkn_pos hkn1_pos) ?_
    nlinarith
  calc
    x ^ (k + n + 1) / (((k + n : ℕ) + 1 : ℝ) ^ 2)
        = x ^ (k + n + 1) * ((1 : ℝ) / (((k + n : ℕ) + 1 : ℝ) ^ 2)) := by rw [mul_one_div]
    _ ≤ x ^ (n + 1) * ((1 : ℝ) / ((k + n : ℕ) : ℝ) - (1 : ℝ) / ((k + 1 + n : ℕ) : ℝ)) :=
        mul_le_mul hxpow hinv_le (by positivity) (pow_nonneg hx0 _)

/-! ### Concrete Evaluation and Positivity Witnesses -/

/-- The dilogarithm vanishes at $0$: $\mathrm{Li}_2(0) = 0$. -/
theorem polylog_two_zero : polylog 2 0 = 0 :=
  polylog_zero_right 2

/-- Concrete positivity witness: $\mathrm{Li}_2(1/2) > 0$. -/
theorem polylog_two_one_half_pos : 0 < polylog 2 (1 / 2) :=
  polylog_two_pos (by norm_num) (by norm_num)

/-- Concrete strict monotonicity witness: $\mathrm{Li}_2(1/2) < \mathrm{Li}_2(1)$. -/
theorem polylog_two_one_half_lt_one : polylog 2 (1 / 2) < polylog 2 1 :=
  strictMonoOn_polylog_two ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

end MonotonicityAndTailBounds

end MultipleZeta
