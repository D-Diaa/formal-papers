module

public import PaperLib.NumberTheory.LSeries.LerchTranscendent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotics of the Lerch Transcendent as $s \to -\infty$

This module establishes the asymptotic formula of Navas, Ruiz, and Varona
(*J. Approx. Theory* 170 (2013), Corollary 4) in the positive-parameter regime
$0 < \lambda < 1$, $a > 0$:
$$
  \lim_{s \to -\infty}
    \frac{(-\log \lambda)^{1 - s}}{\Gamma(1 - s)}\, \Phi(\lambda, s, a)
  = \lambda^{-a}.
$$

The proof is completely elementary and avoids contour integration. Setting
$x = -\log \lambda > 0$ and $u = -s \ge 1$, the shifted summand
$g(u, x, t) = t^u e^{-x t}$ is unimodal on $[0, \infty)$ with peak at $t_0 = u / x$.
Comparing the series with $\int_a^\infty g(u, x, t)\,dt$, evaluating
$\int_0^\infty g(u, x, t)\,dt = \Gamma(u + 1) / x^{u + 1}$, and bounding $\Gamma(u + 1)$
from below on $[u, u + \sqrt{u}]$ yields the limit.

## Main declarations

* `Real.summable_of_antitoneOn_Ioi`: integral-test summability for a function on $(0, \infty)$
  that is antitone on $[x_0, \infty)$.
* `Real.integral_sub_le_tsum_of_monotoneOn_antitoneOn`,
  `Real.tsum_le_integral_add_of_monotoneOn_antitoneOn`: two-sided integral--sum comparison for
  unimodal nonnegative integrable functions on $[0, \infty)$.
* `Real.sqrt_mul_exp_neg_half_mul_rpow_le_Gamma_add_one`: elementary lower bound
  $\sqrt{u}\,e^{-1/2}\,u^u\,e^{-u} \le \Gamma(u + 1)$ for all $u > 0$.
* `Real.summable_pow_div_add_rpow`, `Real.tsum_pow_div_add_rpow_pos`,
  `Real.tsum_pow_div_add_rpow_half_zero_one`: convergence, positivity, and a concrete geometric
  witness for $\sum_{j=0}^\infty \lambda^j (j + a)^{-s}$.
* `Real.tendsto_neg_log_rpow_mul_tsum_div_gamma_atBot`,
  `Real.tendsto_neg_log_rpow_mul_tsum_div_gamma_nat`: continuous and discrete asymptotic formulas
  in `ℝ` as $s \to -\infty$.
* `Complex.lerchPhi_ofReal_eq_tsum`, `Complex.tendsto_lerchPhi_mul_gamma_div_atBot`,
  `Complex.tendsto_lerchPhi_mul_gamma_div_nat`: bridge to `Complex.lerchPhi` and its continuous
  and discrete asymptotic limits.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace Real

/-! ### Unimodal integral-sum comparison -/

/-- A function that is integrable and nonnegative on `(0, ∞)` and antitone on `[x₀, ∞)` has
summable integer restrictions `fun n : ℕ ↦ f n`. -/
theorem summable_of_antitoneOn_Ioi {f : ℝ → ℝ} {x₀ : ℝ}
    (hf_anti : AntitoneOn f (Ici x₀)) (hf_int : IntegrableOn f (Ioi 0))
    (hf_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) :
    Summable (fun n : ℕ ↦ f n) := by
  let N : ℕ := ⌈max 1 x₀⌉₊
  have hN1 : (1 : ℝ) ≤ N := (le_max_left 1 x₀).trans (Nat.le_ceil _)
  have hNx : x₀ ≤ N := (le_max_right 1 x₀).trans (Nat.le_ceil _)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  exact AntitoneOn.summable_of_integrableOn_Ioi (N := N)
    (hf_anti.mono fun t ht ↦ hNx.trans ht)
    (hf_int.mono_set (Ioi_subset_Ioi hN0))
    (fun t ht ↦ hf_nonneg t (Ioi_subset_Ioi hN0 ht))

private lemma unimodal_integral_decompose {f : ℝ → ℝ} (N : ℕ)
    (hf_int : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f t =
      (∫ t in (0 : ℝ)..(N : ℝ), f t) +
        (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t) +
        ∫ t in Ioi ((N + 1 : ℕ) : ℝ), f t := by
  have h0N1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg (N + 1)
  have h_sub := intervalIntegral.integral_Ioi_sub_Ioi hf_int h0N1
  have h_int_0N : IntervalIntegrable f volume 0 (N : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mpr
      (hf_int.mono_set Ioc_subset_Ioi_self)
  have h_int_NN1 : IntervalIntegrable f volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp)).mpr
      (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg N))))
  have h_add := intervalIntegral.integral_add_adjacent_intervals h_int_0N h_int_NN1
  linarith

/-- Lower integral-sum bound for a nonnegative integrable unimodal function on `[0, ∞)`:
if `f` is monotone on `[0, x₀]`, antitone on `[x₀, ∞)`, and bounded above by `M` on `[0, ∞)`,
then `∫ t in Ioi 0, f t - M ≤ ∑' n : ℕ, f n`. -/
theorem integral_sub_le_tsum_of_monotoneOn_antitoneOn {f : ℝ → ℝ} {x₀ M : ℝ}
    (hx₀ : 0 ≤ x₀) (hf_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hf_le : ∀ t ∈ Ici (0 : ℝ), f t ≤ M)
    (hf_mono : MonotoneOn f (Icc 0 x₀)) (hf_anti : AntitoneOn f (Ici x₀))
    (hf_int : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi 0, f t) - M ≤ ∑' n : ℕ, f n := by
  let N : ℕ := ⌊x₀⌋₊
  have hNx : (N : ℝ) ≤ x₀ := Nat.floor_le hx₀
  have hxN1 : x₀ < ((N + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x₀
  have hf_sum : Summable (fun n : ℕ ↦ f n) :=
    summable_of_antitoneOn_Ioi hf_anti hf_int fun t ht ↦ hf_nonneg t ht.le
  have hf_monoN : MonotoneOn f (Icc (0 : ℝ) (0 + (N : ℕ))) :=
    hf_mono.mono fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩
  have hf_antiN : AntitoneOn f (Ici ((N + 1 : ℕ) : ℝ)) :=
    hf_anti.mono fun t ht ↦ hxN1.le.trans ht
  have hf_nonnegN : ∀ t ∈ Ioi ((N + 1 : ℕ) : ℝ), 0 ≤ f t :=
    fun t ht ↦ hf_nonneg t ((Nat.cast_nonneg (N + 1)).trans (mem_Ioi.mp ht).le)
  have h_mono_int : ∫ t in (0 : ℝ)..(N : ℝ), f t ≤ ∑ i ∈ Finset.range N, f (i + 1 : ℕ) := by
    simpa only [zero_add, Nat.cast_add, Nat.cast_one] using hf_monoN.integral_le_sum
  have h_sum_shift : ∑ i ∈ Finset.range N, f (i + 1 : ℕ) ≤ ∑ i ∈ Finset.range (N + 1), f i := by
    rw [Finset.sum_range_succ']
    have hf0 : 0 ≤ f ((0 : ℕ) : ℝ) := by simpa only [Nat.cast_zero] using hf_nonneg 0 le_rfl
    exact le_add_of_nonneg_right hf0
  have h_int_NN1 : IntervalIntegrable f volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp)).mpr
      (hf_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg N))))
  have h_mid : ∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t ≤ M := by
    have hle := intervalIntegral.integral_mono_on (by simp) h_int_NN1
      intervalIntegrable_const fun t ht ↦ hf_le t ((Nat.cast_nonneg N).trans ht.1)
    simpa only [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left, smul_eq_mul, one_mul] using hle
  have h_tail :
      ∫ t in Ioi ((N + 1 : ℕ) : ℝ), f t ≤ ∑' n : ℕ, f ((n + (N + 1) : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      hf_antiN.integral_le_tsum_comp_add (N + 1) hf_sum hf_nonnegN
  have h_tsum :
      (∑ i ∈ Finset.range (N + 1), f i) + ∑' n : ℕ, f ((n + (N + 1) : ℕ) : ℝ) =
        ∑' n : ℕ, f n := by
    simpa only [Nat.cast_add, Nat.cast_one] using hf_sum.sum_add_tsum_nat_add (N + 1)
  have h_dec := unimodal_integral_decompose N hf_int
  linarith

/-- Upper integral-sum bound for a nonnegative integrable unimodal function on `[0, ∞)`:
if `f` is monotone on `[0, x₀]`, antitone on `[x₀, ∞)`, and bounded above by `M` on `[0, ∞)`,
then `∑' n : ℕ, f n ≤ (∫ t in Ioi 0, f t) + 2 * M`. -/
theorem tsum_le_integral_add_of_monotoneOn_antitoneOn {f : ℝ → ℝ} {x₀ M : ℝ}
    (hx₀ : 0 ≤ x₀) (hf_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hf_le : ∀ t ∈ Ici (0 : ℝ), f t ≤ M)
    (hf_mono : MonotoneOn f (Icc 0 x₀)) (hf_anti : AntitoneOn f (Ici x₀))
    (hf_int : IntegrableOn f (Ioi 0)) :
    ∑' n : ℕ, f n ≤ (∫ t in Ioi 0, f t) + 2 * M := by
  let N : ℕ := ⌊x₀⌋₊
  have hNx : (N : ℝ) ≤ x₀ := Nat.floor_le hx₀
  have hxN1 : x₀ < ((N + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x₀
  have hf_sum : Summable (fun n : ℕ ↦ f n) :=
    summable_of_antitoneOn_Ioi hf_anti hf_int fun t ht ↦ hf_nonneg t ht.le
  have hf_monoN : MonotoneOn f (Icc (0 : ℝ) (0 + (N : ℕ))) :=
    hf_mono.mono fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩
  have hf_antiN : AntitoneOn f (Ici ((N + 1 : ℕ) : ℝ)) :=
    hf_anti.mono fun t ht ↦ hxN1.le.trans ht
  have hf_intN : IntegrableOn f (Ioi ((N + 1 : ℕ) : ℝ)) :=
    hf_int.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (N + 1)))
  have hf_nonnegN : ∀ t ∈ Ioi ((N + 1 : ℕ) : ℝ), 0 ≤ f t :=
    fun t ht ↦ hf_nonneg t ((Nat.cast_nonneg (N + 1)).trans (mem_Ioi.mp ht).le)
  have h_mono_sum : ∑ i ∈ Finset.range N, f i ≤ ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    simpa only [zero_add] using hf_monoN.sum_le_integral
  have h_mid_nonneg : 0 ≤ ∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t :=
    intervalIntegral.integral_nonneg (by simp) fun t ht ↦
      hf_nonneg t ((Nat.cast_nonneg N).trans ht.1)
  have h_tail :
      ∑' n : ℕ, f ((n + (N + 1) + 1 : ℕ) : ℝ) ≤ ∫ t in Ioi ((N + 1 : ℕ) : ℝ), f t := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      hf_antiN.tsum_comp_add_le_integral (N + 1) hf_intN hf_nonnegN
  have hs_N : Summable (fun n : ℕ ↦ f ((n + N : ℕ) : ℝ)) :=
    (summable_nat_add_iff N).mpr hf_sum
  have hs_N1 : Summable (fun n : ℕ ↦ f ((n + (N + 1) : ℕ) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mpr hf_sum
  have h_tsum_N : ∑' n : ℕ, f n =
      (∑ i ∈ Finset.range N, f i) + ∑' n : ℕ, f ((n + N : ℕ) : ℝ) :=
    (hf_sum.sum_add_tsum_nat_add N).symm
  have h_pop1 : ∑' n : ℕ, f ((n + N : ℕ) : ℝ) =
      f (N : ℝ) + ∑' n : ℕ, f ((n + (N + 1) : ℕ) : ℝ) := by
    rw [hs_N.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun n ↦ ?_
      congr 1
      push_cast
      ring
  have h_pop2 : ∑' n : ℕ, f ((n + (N + 1) : ℕ) : ℝ) =
      f ((N + 1 : ℕ) : ℝ) + ∑' n : ℕ, f ((n + (N + 1) + 1 : ℕ) : ℝ) := by
    rw [hs_N1.tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun n ↦ ?_
      congr 1
      push_cast
      ring
  have hM1 : f (N : ℝ) ≤ M := hf_le (N : ℝ) (Nat.cast_nonneg N)
  have hM2 : f ((N + 1 : ℕ) : ℝ) ≤ M := hf_le ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg (N + 1))
  have h_dec := unimodal_integral_decompose N hf_int
  linarith

/-! ### Elementary Gamma lower bound -/

private lemma sub_sq_div_two_le_log_one_add {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 / 2 ≤ log (1 + v) := by
  have hlog := le_log_one_add_of_nonneg hv
  have hv2 : 0 < v + 2 := by linarith
  have halg : v - v ^ 2 / 2 ≤ 2 * v / (v + 2) := by
    rw [le_div_iff₀ hv2]
    nlinarith [sq_nonneg v]
  exact halg.trans hlog

/-- Elementary lower bound on `Real.Gamma (u + 1)` obtained by integrating
$t^u e^{-t}$ over $[u, u + \sqrt{u}]$: for all $u > 0$,
$\sqrt{u}\, e^{-1/2}\, u^u\, e^{-u} \le \Gamma(u + 1)$. -/
theorem sqrt_mul_exp_neg_half_mul_rpow_le_Gamma_add_one {u : ℝ} (hu : 0 < u) :
    sqrt u * exp (-1 / 2) * u ^ u * exp (-u) ≤ Gamma (u + 1) := by
  have hu1 : 0 < u + 1 := by linarith
  have hGamma : Gamma (u + 1) = ∫ t in Ioi 0, exp (-t) * t ^ u := by
    simpa only [add_sub_cancel_right] using Gamma_eq_integral hu1
  have hint : IntegrableOn (fun t : ℝ ↦ exp (-t) * t ^ u) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using GammaIntegral_convergent hu1
  let C : ℝ := exp (-1 / 2) * u ^ u * exp (-u)
  have h_ptwise : ∀ t ∈ Icc u (u + sqrt u), C ≤ exp (-t) * t ^ u := by
    intro t ht
    have ht_pos : 0 < t := hu.trans_le ht.1
    let v : ℝ := (t - u) / u
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hu.le
    have h1v : 1 + v = t / u := by
      dsimp [v]
      field_simp [hu.ne']
      ring
    have hlog := sub_sq_div_two_le_log_one_add hv
    rw [h1v, log_div ht_pos.ne' hu.ne'] at hlog
    have hdiff_le : t - u ≤ sqrt u := by linarith [ht.2]
    have huv2 : u * v ^ 2 ≤ 1 := by
      have hsq : (t - u) ^ 2 ≤ (sqrt u) ^ 2 :=
        sq_le_sq' (by linarith [sub_nonneg.mpr ht.1, sqrt_nonneg u]) hdiff_le
      rw [sq_sqrt hu.le] at hsq
      have heq : u * v ^ 2 = (t - u) ^ 2 / u := by
        dsimp [v]
        field_simp [hu.ne']
      rw [heq, div_le_one hu]
      exact hsq
    have hu_mul : u * v - u * v ^ 2 / 2 ≤ u * (log t - log u) := by
      nlinarith
    have huv_eq : u * v = t - u := by
      dsimp [v]
      field_simp [hu.ne']
    have h_exp_arg : u * log u - u - 1 / 2 ≤ u * log t - t := by
      linarith
    have hexp := exp_le_exp.mpr h_exp_arg
    have h_lhs : exp (u * log u - u - 1 / 2) = C := by
      rw [show u * log u - u - 1 / 2 = (-1 / 2) + (log u * u) + (-u) by ring,
        exp_add, exp_add, ← rpow_def_of_pos hu]
    have h_rhs : exp (u * log t - t) = exp (-t) * t ^ u := by
      rw [show u * log t - t = (-t) + (log t * u) by ring,
        exp_add, ← rpow_def_of_pos ht_pos]
    rwa [h_lhs, h_rhs] at hexp
  have h_le_sqrt : u ≤ u + sqrt u := le_add_of_nonneg_right (sqrt_nonneg u)
  have h_int_sub :
      IntervalIntegrable (fun t : ℝ ↦ exp (-t) * t ^ u) volume u (u + sqrt u) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h_le_sqrt]
    exact hint.mono_set fun t ht ↦ mem_Ioi.mpr (hu.trans ht.1)
  have h_int_mono :
      sqrt u * C ≤ ∫ t in u..(u + sqrt u), exp (-t) * t ^ u := by
    have h := intervalIntegral.integral_mono_on h_le_sqrt intervalIntegrable_const h_int_sub
      h_ptwise
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] using h
  have h_set_mono :
      ∫ t in u..(u + sqrt u), exp (-t) * t ^ u ≤ ∫ t in Ioi 0, exp (-t) * t ^ u := by
    rw [intervalIntegral.integral_of_le h_le_sqrt]
    refine setIntegral_mono_set hint ?_ ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (exp_pos _).le (rpow_nonneg (mem_Ioi.mp ht).le _)
    · exact Eventually.of_forall fun t ht ↦ mem_Ioi.mpr (hu.trans ht.1)
  have h_eq : sqrt u * C = sqrt u * exp (-1 / 2) * u ^ u * exp (-u) := by
    dsimp [C]; ring
  linarith

/-! ### Summability and concrete properties of the positive-`λ` Lerch series -/

/-- Summability of the real Dirichlet series $\sum_{j=0}^\infty \lambda^j / (j + a)^s$
for $0 \le \lambda < 1$, $a > 0$, and arbitrary $s \in \mathbb{R}$. -/
theorem summable_pow_div_add_rpow {lam a : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ha : 0 < a) (s : ℝ) :
    Summable (fun j : ℕ ↦ lam ^ j / ((j : ℝ) + a) ^ s) := by
  have hz : ‖(lam : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, norm_of_nonneg hlam0] using hlam1
  have hsum := Complex.reCLM.summable (Complex.summable_lerchPhi_term (s : ℂ) (a : ℂ) hz)
  refine hsum.congr fun j ↦ ?_
  have hja : 0 < (j : ℝ) + a := by positivity
  have hcast : (a : ℂ) + (j : ℂ) = (((j : ℝ) + a : ℝ) : ℂ) := by
    push_cast
    ring
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [hcast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hja.le,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    rpow_neg hja.le, div_eq_mul_inv, mul_comm]

/-- Strict positivity of the real Lerch series $\sum_{j=0}^\infty \lambda^j (j + a)^{-s}$
for $0 \le \lambda < 1$, $a > 0$, and $s \in \mathbb{R}$. -/
theorem tsum_pow_div_add_rpow_pos {lam a : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ha : 0 < a) (s : ℝ) :
    0 < ∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s := by
  have hsum := summable_pow_div_add_rpow hlam0 hlam1 ha s
  have hterm0 : 0 < lam ^ 0 / (((0 : ℕ) : ℝ) + a) ^ s := by
    simp only [pow_zero, Nat.cast_zero, zero_add, one_div, inv_pos]
    exact rpow_pos_of_pos ha s
  have hle : lam ^ 0 / (((0 : ℕ) : ℝ) + a) ^ s ≤ ∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s :=
    hsum.le_tsum 0 fun j _ ↦ div_nonneg (pow_nonneg hlam0 j) (rpow_nonneg (by positivity) s)
  exact hterm0.trans_le hle

/-- Concrete evaluation witness at $\lambda = 1/2$, $s = 0$, $a = 1$:
$\sum_{j=0}^\infty (1/2)^j / (j + 1)^0 = 2$. -/
theorem tsum_pow_div_add_rpow_half_zero_one :
    ∑' j : ℕ, (1 / 2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (0 : ℝ) = 2 := by
  simp only [rpow_zero, div_one]
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

/-! ### Main real asymptotic theorem as $s \to -\infty$ -/

private noncomputable def scaledKernel (u x t : ℝ) : ℝ :=
  t ^ u * exp (-x * t)

private lemma scaledKernel_nonneg {u x t : ℝ} (ht : 0 ≤ t) :
    0 ≤ scaledKernel u x t :=
  mul_nonneg (rpow_nonneg ht u) (exp_pos _).le

private lemma scaledKernel_continuousOn (u x : ℝ) (hu : 0 < u) :
    ContinuousOn (scaledKernel u x) (Ici 0) :=
  ((continuous_id.rpow_const fun _ ↦ Or.inr hu.le).mul
    (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

private lemma hasDerivAt_scaledKernel {u x t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaledKernel u x) (t ^ (u - 1) * exp (-x * t) * (u - x * t)) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ ^ u) (u * t ^ (u - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd2 : HasDerivAt (fun τ : ℝ ↦ exp (-x * τ)) (-x * exp (-x * t)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -x * τ) (-x) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-x)
    exact hlin.exp.congr_deriv (by ring)
  have htu : t ^ u = t ^ (u - 1) * t := by
    conv_lhs => rw [show u = (u - 1) + 1 by ring, rpow_add_one ht.ne']
  refine (hd1.mul hd2).congr_deriv ?_
  rw [htu]
  ring

private lemma scaledKernel_monotoneOn {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    MonotoneOn (scaledKernel u x) (Icc 0 (u / x)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (u / x))
    ((scaledKernel_continuousOn u x hu).mono Icc_subset_Ici_self) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_scaledKernel ht.1).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_scaledKernel ht.1).deriv]
    have hux : 0 ≤ u - x * t := by
      have : x * t < u := (lt_div_iff₀' hx).mp ht.2
      linarith
    exact mul_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le) hux

private lemma scaledKernel_antitoneOn {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    AntitoneOn (scaledKernel u x) (Ici (u / x)) := by
  have hux_nonneg : 0 ≤ u / x := (div_pos hu hx).le
  refine antitoneOn_of_deriv_nonpos (convex_Ici (u / x))
    ((scaledKernel_continuousOn u x hu).mono (Ici_subset_Ici.mpr hux_nonneg)) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_scaledKernel
      ((div_pos hu hx).trans ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_scaledKernel ((div_pos hu hx).trans ht)).deriv]
    have hux : u - x * t ≤ 0 := by
      have : u < x * t := (div_lt_iff₀' hx).mp ht
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (rpow_nonneg ((div_pos hu hx).trans ht).le _) (exp_pos _).le) hux

private lemma scaledKernel_le_peak {u x t : ℝ} (hu : 0 < u) (hx : 0 < x) (ht : 0 ≤ t) :
    scaledKernel u x t ≤ scaledKernel u x (u / x) := by
  have hmono := scaledKernel_monotoneOn hu hx
  have hanti := scaledKernel_antitoneOn hu hx
  have hux_pos : 0 < u / x := div_pos hu hx
  rcases le_total t (u / x) with hle | hge
  · exact hmono ⟨ht, hle⟩ ⟨hux_pos.le, le_rfl⟩ hle
  · exact hanti le_rfl hge hge

private lemma integrableOn_scaledKernel {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    IntegrableOn (scaledKernel u x) (Ioi 0) := by
  have hGamma : IntegrableOn (fun y : ℝ ↦ exp (-y) * y ^ u) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using GammaIntegral_convergent (by linarith : 0 < u + 1)
  have hcomp : IntegrableOn (fun t : ℝ ↦ exp (-(x * t)) * (x * t) ^ u) (Ioi 0) := by
    have hiff := integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ exp (-y) * y ^ u) 0 hx
    rw [mul_zero] at hiff
    exact hiff.mpr hGamma
  have hmul : IntegrableOn (fun t : ℝ ↦ x ^ (-u) * (exp (-(x * t)) * (x * t) ^ u)) (Ioi 0) :=
    hcomp.const_mul (x ^ (-u))
  refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := mem_Ioi.mp ht
  dsimp only [scaledKernel]
  rw [mul_rpow hx.le ht_pos.le]
  have hxx : x ^ (-u) * x ^ u = 1 := by
    rw [← rpow_add hx, neg_add_cancel, rpow_zero]
  calc
    x ^ (-u) * (exp (-(x * t)) * (x ^ u * t ^ u))
      = (x ^ (-u) * x ^ u) * (t ^ u * exp (-x * t)) := by
          rw [neg_mul]
          ring
    _ = t ^ u * exp (-x * t) := by rw [hxx, one_mul]

private lemma integral_Ioi_add_right {g : ℝ → ℝ} (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), g (t + a) = ∫ t in Ioi a, g t := by
  have A : MeasurableEmbedding fun t : ℝ ↦ t + a :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ ↦ t + a) ⁻¹' Ioi a = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmap := A.setIntegral_map g (Ioi a) (μ := volume)
  rw [hpre, map_add_right_eq_self] at hmap
  exact hmap.symm

private lemma integrableOn_Ioi_add_right_iff {g : ℝ → ℝ} (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ g (t + a)) (Ioi 0) ↔ IntegrableOn g (Ioi a) := by
  have A : MeasurableEmbedding fun t : ℝ ↦ t + a :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ ↦ t + a) ⁻¹' Ioi a = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff := A.integrableOn_map_iff (f := g) (μ := volume) (s := Ioi a)
  rw [map_add_right_eq_self, hpre] at hiff
  exact hiff.symm

private lemma integral_scaledKernel_Ioi {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), scaledKernel u x t = Gamma (u + 1) / x ^ (u + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := u + 1) (r := x) (by linarith) hx
  simp only [add_sub_cancel_right] at h
  have h_eq : ∫ t in Ioi (0 : ℝ), scaledKernel u x t =
      ∫ t in Ioi (0 : ℝ), t ^ u * exp (-(x * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [scaledKernel]
    rw [neg_mul]
  rw [h_eq, h, one_div, inv_rpow hx.le, inv_mul_eq_div]

private lemma tendsto_scaledKernel_atTop {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Tendsto
      (fun u : ℝ ↦
        x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1))
      atTop (nhds 1) := by
  let B : ℝ := max 1 (a * x * exp 1)
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hBax : a * x * exp 1 ≤ B := le_max_right 1 _
  have h_lower :
      (fun u : ℝ ↦ 1 - (a * x * exp (1 / 2) + x * exp (1 / 2)) / sqrt u) ≤ᶠ[atTop]
        (fun u : ℝ ↦
          x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1)) := by
    filter_upwards [eventually_ge_atTop B] with u huB
    have hu1 : 1 ≤ u := hB1.trans huB
    have hu : 0 < u := by linarith
    have hint_g : IntegrableOn (scaledKernel u x) (Ioi 0) := integrableOn_scaledKernel hu hx
    have hint_f : IntegrableOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Ioi 0) :=
      (integrableOn_Ioi_add_right_iff a).mpr (hint_g.mono_set (Ioi_subset_Ioi ha.le))
    let x₀ : ℝ := max 0 (u / x - a)
    have hx₀ : 0 ≤ x₀ := le_max_left 0 _
    have hmono : MonotoneOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Icc 0 x₀) := by
      intro s hs t ht hst
      have hs_ge : s + a ≤ t + a := by linarith
      by_cases hta : u / x ≤ a
      · have hx₀0 : x₀ = 0 := max_eq_left (by linarith)
        rw [hx₀0] at hs ht
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [hs0, ht0]
      · push Not at hta
        have hx₀_eq : x₀ = u / x - a := max_eq_right (by linarith)
        rw [hx₀_eq] at ht
        exact scaledKernel_monotoneOn hu hx ⟨by linarith [hs.1], by linarith [hs.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ hs_ge
    have hanti : AntitoneOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Ici x₀) := by
      intro s hs t ht hst
      have hsa : u / x ≤ s + a := by linarith [le_trans (le_max_right 0 (u / x - a)) hs]
      have hta : u / x ≤ t + a := by linarith [le_trans (le_max_right 0 (u / x - a)) ht]
      exact scaledKernel_antitoneOn hu hx hsa hta (by linarith)
    let M : ℝ := scaledKernel u x (u / x)
    have h_low := integral_sub_le_tsum_of_monotoneOn_antitoneOn hx₀
      (fun t ht ↦ scaledKernel_nonneg (by linarith [mem_Ici.mp ht]))
      (fun t ht ↦ scaledKernel_le_peak hu hx (by linarith [mem_Ici.mp ht]))
      hmono hanti hint_f
    rw [integral_Ioi_add_right a] at h_low
    have h_split := intervalIntegral.integral_Ioi_sub_Ioi hint_g ha.le
    have hI : ∫ t in Ioi (0 : ℝ), scaledKernel u x t = Gamma (u + 1) / x ^ (u + 1) :=
      integral_scaledKernel_Ioi hu hx
    have h_int_0a : IntervalIntegrable (scaledKernel u x) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
        (hint_g.mono_set Ioc_subset_Ioi_self)
    have hJ_le : ∫ t in (0 : ℝ)..a, scaledKernel u x t ≤ a ^ (u + 1) := by
      have h_pt : ∀ t ∈ Icc (0 : ℝ) a, scaledKernel u x t ≤ a ^ u := by
        intro t ht
        dsimp [scaledKernel]
        have hexp1 : exp (-x * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hrpow : t ^ u ≤ a ^ u := rpow_le_rpow ht.1 ht.2 hu.le
        simpa only [mul_one] using mul_le_mul hrpow hexp1 (exp_pos _).le (rpow_nonneg ha.le u)
      have hmono_int := intervalIntegral.integral_mono_on ha.le h_int_0a
        intervalIntegrable_const h_pt
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_int
      have ha_pow : a * a ^ u = a ^ (u + 1) := by
        rw [rpow_add ha, rpow_one, mul_comm]
      linarith
    have hGamma_lb := sqrt_mul_exp_neg_half_mul_rpow_le_Gamma_add_one hu
    have hGamma_pos : 0 < Gamma (u + 1) := Gamma_pos_of_pos (by linarith)
    have hsqrt_pos : 0 < sqrt u := sqrt_pos.mpr hu
    have hexp_half : (exp (-1 / 2))⁻¹ = exp (1 / 2) := by
      rw [← exp_neg]; ring_nf
    have hM_bound : M * x ^ (u + 1) / Gamma (u + 1) ≤ x * exp (1 / 2) / sqrt u := by
      have hM_eq : M * x ^ (u + 1) = x * (u ^ u * exp (-u)) := by
        dsimp [M, scaledKernel]
        rw [div_rpow hu.le hx.le, rpow_add hx, rpow_one]
        have hxu_ne : x ^ u ≠ 0 := (rpow_pos_of_pos hx u).ne'
        have h_cancel : -x * (u / x) = -u := by field_simp [hx.ne']
        rw [h_cancel]
        field_simp [hxu_ne]
      rw [hM_eq]
      calc
        x * (u ^ u * exp (-u)) / Gamma (u + 1)
          ≤ x * (u ^ u * exp (-u)) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) hGamma_lb
        _ = x * exp (1 / 2) / sqrt u := by
              have huu_ne : u ^ u ≠ 0 := (rpow_pos_of_pos hu u).ne'
              have heu_ne : exp (-u) ≠ 0 := (exp_pos (-u)).ne'
              have heh_ne : exp (-1 / 2) ≠ 0 := (exp_pos _).ne'
              calc
                x * (u ^ u * exp (-u)) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u))
                  = x / (sqrt u * exp (-1 / 2)) := by
                      field_simp [huu_ne, heu_ne, hsqrt_pos.ne', heh_ne]
                _ = x * exp (1 / 2) / sqrt u := by
                      rw [div_eq_mul_inv, mul_inv, hexp_half]
                      ring
    have hJ_bound :
        (∫ t in (0 : ℝ)..a, scaledKernel u x t) * x ^ (u + 1) / Gamma (u + 1) ≤
          a * x * exp (1 / 2) / sqrt u := by
      have hax_eq : a ^ (u + 1) * x ^ (u + 1) = (a * x) ^ (u + 1) :=
        (mul_rpow ha.le hx.le).symm
      have hax_le_u : a * x * exp 1 / u ≤ 1 := (div_le_one hu).mpr (hBax.trans huB)
      have hrpow_le_one : (a * x * exp 1 / u) ^ u ≤ 1 :=
        rpow_le_one (by positivity) hax_le_u hu.le
      have hexp_u : (exp (-u))⁻¹ = (exp 1) ^ u := by
        rw [← exp_neg, neg_neg, ← exp_one_rpow]
      have huu_ne : u ^ u ≠ 0 := (rpow_pos_of_pos hu u).ne'
      have heu_ne : exp (-u) ≠ 0 := (exp_pos (-u)).ne'
      have heh_ne : exp (-1 / 2) ≠ 0 := (exp_pos _).ne'
      have halg :
          (a * x) ^ (u + 1) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u)) =
            (a * x * exp (1 / 2) / sqrt u) * (a * x * exp 1 / u) ^ u := by
        rw [rpow_add (mul_pos ha hx), rpow_one, div_rpow (by positivity) hu.le,
          mul_rpow (mul_pos ha hx).le (exp_pos 1).le,
          div_eq_mul_inv ((a * x) ^ u * (a * x)), mul_inv, mul_inv, mul_inv, hexp_half, hexp_u]
        ring
      calc
        (∫ t in (0 : ℝ)..a, scaledKernel u x t) * x ^ (u + 1) / Gamma (u + 1)
          ≤ a ^ (u + 1) * x ^ (u + 1) / Gamma (u + 1) := by
              gcongr
        _ ≤ (a * x) ^ (u + 1) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u)) := by
              rw [hax_eq]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hGamma_lb
        _ = (a * x * exp (1 / 2) / sqrt u) * (a * x * exp 1 / u) ^ u := halg
        _ ≤ (a * x * exp (1 / 2) / sqrt u) * 1 := by
              gcongr
        _ = a * x * exp (1 / 2) / sqrt u := mul_one _
    have hxpow_pos : 0 < x ^ (u + 1) := rpow_pos_of_pos hx (u + 1)
    have h_mul :
        Gamma (u + 1) - (∫ t in (0 : ℝ)..a, scaledKernel u x t) * x ^ (u + 1) -
            M * x ^ (u + 1) ≤
          x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) := by
      have h1 :
          (∫ t in Ioi a, scaledKernel u x t) * x ^ (u + 1) - M * x ^ (u + 1) ≤
            (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) * x ^ (u + 1) := by
        nlinarith [h_low]
      have h2 :
          (∫ t in Ioi a, scaledKernel u x t) * x ^ (u + 1) =
            Gamma (u + 1) - (∫ t in (0 : ℝ)..a, scaledKernel u x t) * x ^ (u + 1) := by
        have hIoi_a :
            ∫ t in Ioi a, scaledKernel u x t =
              Gamma (u + 1) / x ^ (u + 1) - ∫ t in (0 : ℝ)..a, scaledKernel u x t := by
          linarith [h_split, hI]
        rw [hIoi_a, sub_mul, div_mul_cancel₀ _ hxpow_pos.ne']
      linarith [h1, h2]
    have h_div :
        1 - (∫ t in (0 : ℝ)..a, scaledKernel u x t) * x ^ (u + 1) / Gamma (u + 1) -
            M * x ^ (u + 1) / Gamma (u + 1) ≤
          x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1) := by
      have := div_le_div_of_nonneg_right h_mul hGamma_pos.le
      rwa [sub_div, sub_div, div_self hGamma_pos.ne'] at this
    have hsum_div :
        (a * x * exp (1 / 2) + x * exp (1 / 2)) / sqrt u =
          a * x * exp (1 / 2) / sqrt u + x * exp (1 / 2) / sqrt u :=
      add_div _ _ _
    linarith
  have h_upper :
      (fun u : ℝ ↦
        x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1)) ≤ᶠ[atTop]
        (fun u : ℝ ↦ 1 + 2 * (x * exp (1 / 2)) / sqrt u) := by
    filter_upwards [eventually_ge_atTop B] with u huB
    have hu1 : 1 ≤ u := hB1.trans huB
    have hu : 0 < u := by linarith
    have hint_g : IntegrableOn (scaledKernel u x) (Ioi 0) := integrableOn_scaledKernel hu hx
    have hint_f : IntegrableOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Ioi 0) :=
      (integrableOn_Ioi_add_right_iff a).mpr (hint_g.mono_set (Ioi_subset_Ioi ha.le))
    let x₀ : ℝ := max 0 (u / x - a)
    have hx₀ : 0 ≤ x₀ := le_max_left 0 _
    have hmono : MonotoneOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Icc 0 x₀) := by
      intro s hs t ht hst
      have hs_ge : s + a ≤ t + a := by linarith
      by_cases hta : u / x ≤ a
      · have hx₀0 : x₀ = 0 := max_eq_left (by linarith)
        rw [hx₀0] at hs ht
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [hs0, ht0]
      · push Not at hta
        have hx₀_eq : x₀ = u / x - a := max_eq_right (by linarith)
        rw [hx₀_eq] at ht
        exact scaledKernel_monotoneOn hu hx ⟨by linarith [hs.1], by linarith [hs.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ hs_ge
    have hanti : AntitoneOn (fun t : ℝ ↦ scaledKernel u x (t + a)) (Ici x₀) := by
      intro s hs t ht hst
      have hsa : u / x ≤ s + a := by linarith [le_trans (le_max_right 0 (u / x - a)) hs]
      have hta : u / x ≤ t + a := by linarith [le_trans (le_max_right 0 (u / x - a)) ht]
      exact scaledKernel_antitoneOn hu hx hsa hta (by linarith)
    let M : ℝ := scaledKernel u x (u / x)
    have h_up := tsum_le_integral_add_of_monotoneOn_antitoneOn hx₀
      (fun t ht ↦ scaledKernel_nonneg (by linarith [mem_Ici.mp ht]))
      (fun t ht ↦ scaledKernel_le_peak hu hx (by linarith [mem_Ici.mp ht]))
      hmono hanti hint_f
    rw [integral_Ioi_add_right a] at h_up
    have hIoi_le : ∫ t in Ioi a, scaledKernel u x t ≤ ∫ t in Ioi (0 : ℝ), scaledKernel u x t :=
      setIntegral_mono_set hint_g
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          scaledKernel_nonneg (mem_Ioi.mp ht).le)
        (Eventually.of_forall fun t ht ↦ Ioi_subset_Ioi ha.le ht)
    have hI : ∫ t in Ioi (0 : ℝ), scaledKernel u x t = Gamma (u + 1) / x ^ (u + 1) :=
      integral_scaledKernel_Ioi hu hx
    have hGamma_lb := sqrt_mul_exp_neg_half_mul_rpow_le_Gamma_add_one hu
    have hGamma_pos : 0 < Gamma (u + 1) := Gamma_pos_of_pos (by linarith)
    have hsqrt_pos : 0 < sqrt u := sqrt_pos.mpr hu
    have hexp_half : (exp (-1 / 2))⁻¹ = exp (1 / 2) := by
      rw [← exp_neg]; ring_nf
    have hM_bound : M * x ^ (u + 1) / Gamma (u + 1) ≤ x * exp (1 / 2) / sqrt u := by
      have hM_eq : M * x ^ (u + 1) = x * (u ^ u * exp (-u)) := by
        dsimp [M, scaledKernel]
        rw [div_rpow hu.le hx.le, rpow_add hx, rpow_one]
        have hxu_ne : x ^ u ≠ 0 := (rpow_pos_of_pos hx u).ne'
        have h_cancel : -x * (u / x) = -u := by field_simp [hx.ne']
        rw [h_cancel]
        field_simp [hxu_ne]
      rw [hM_eq]
      calc
        x * (u ^ u * exp (-u)) / Gamma (u + 1)
          ≤ x * (u ^ u * exp (-u)) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) hGamma_lb
        _ = x * exp (1 / 2) / sqrt u := by
              have huu_ne : u ^ u ≠ 0 := (rpow_pos_of_pos hu u).ne'
              have heu_ne : exp (-u) ≠ 0 := (exp_pos (-u)).ne'
              have heh_ne : exp (-1 / 2) ≠ 0 := (exp_pos _).ne'
              calc
                x * (u ^ u * exp (-u)) / (sqrt u * exp (-1 / 2) * u ^ u * exp (-u))
                  = x / (sqrt u * exp (-1 / 2)) := by
                      field_simp [huu_ne, heu_ne, hsqrt_pos.ne', heh_ne]
                _ = x * exp (1 / 2) / sqrt u := by
                      rw [div_eq_mul_inv, mul_inv, hexp_half]
                      ring
    have hxpow_pos : 0 < x ^ (u + 1) := rpow_pos_of_pos hx (u + 1)
    have h_mul :
        x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) ≤
          Gamma (u + 1) + 2 * (M * x ^ (u + 1)) := by
      have h1 :
          (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) * x ^ (u + 1) ≤
            (Gamma (u + 1) / x ^ (u + 1) + 2 * M) * x ^ (u + 1) := by
        nlinarith [h_up, hIoi_le, hI]
      rw [add_mul, div_mul_cancel₀ _ hxpow_pos.ne'] at h1
      linarith
    have h_div :
        x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1) ≤
          1 + 2 * (M * x ^ (u + 1) / Gamma (u + 1)) := by
      have h_le := div_le_div_of_nonneg_right h_mul hGamma_pos.le
      rw [add_div, div_self hGamma_pos.ne'] at h_le
      calc
        x ^ (u + 1) * (∑' j : ℕ, scaledKernel u x ((j : ℝ) + a)) / Gamma (u + 1)
          ≤ 1 + 2 * (M * x ^ (u + 1)) / Gamma (u + 1) := h_le
        _ = 1 + 2 * (M * x ^ (u + 1) / Gamma (u + 1)) := by rw [mul_div_assoc]
    have h2m : 2 * (M * x ^ (u + 1) / Gamma (u + 1)) ≤ 2 * (x * exp (1 / 2)) / sqrt u := by
      calc
        2 * (M * x ^ (u + 1) / Gamma (u + 1))
          ≤ 2 * (x * exp (1 / 2) / sqrt u) := mul_le_mul_of_nonneg_left hM_bound zero_le_two
        _ = 2 * (x * exp (1 / 2)) / sqrt u := by ring
    linarith
  have hsqrt_top : Tendsto sqrt atTop atTop := by
    have : sqrt = fun u : ℝ ↦ u ^ (1 / 2 : ℝ) := by ext u; exact sqrt_eq_rpow u
    rw [this]
    exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlim_low :
      Tendsto (fun u : ℝ ↦ 1 - (a * x * exp (1 / 2) + x * exp (1 / 2)) / sqrt u)
        atTop (nhds 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ (a * x * exp (1 / 2) + x * exp (1 / 2)) / sqrt u)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hlim_up :
      Tendsto (fun u : ℝ ↦ 1 + 2 * (x * exp (1 / 2)) / sqrt u) atTop (nhds 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ 2 * (x * exp (1 / 2)) / sqrt u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_up h_lower h_upper

/-- **Navas--Ruiz--Varona asymptotic formula** (positive $\lambda$ case) as $s \to -\infty$:
for $0 < \lambda < 1$ and $a > 0$,
$$
  \lim_{s \to -\infty}
    \frac{(-\log \lambda)^{1 - s}}{\Gamma(1 - s)}
    \sum_{j=0}^\infty \frac{\lambda^j}{(j + a)^s}
  = \lambda^{-a}.
$$ -/
theorem tendsto_neg_log_rpow_mul_tsum_div_gamma_atBot {lam a : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ha : 0 < a) :
    Tendsto
      (fun s : ℝ ↦
        (-log lam) ^ (1 - s) * (∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s) / Gamma (1 - s))
      atBot (nhds (lam ^ (-a))) := by
  let x : ℝ := -log lam
  have hx : 0 < x := neg_pos.mpr (log_neg hlam0 hlam1)
  have hlam_exp : exp (-x) = lam := by
    dsimp [x]
    rw [neg_neg, exp_log hlam0]
  have hlam_neg_a : lam ^ (-a) = exp (x * a) := by
    rw [rpow_def_of_pos hlam0]
    congr 1
    dsimp [x]
    ring
  have h_rewrite :
      ∀ s : ℝ,
        (-log lam) ^ (1 - s) * (∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s) / Gamma (1 - s) =
          lam ^ (-a) *
            (x ^ (-s + 1) * (∑' j : ℕ, scaledKernel (-s) x ((j : ℝ) + a)) / Gamma (-s + 1)) := by
    intro s
    have h1s : 1 - s = -s + 1 := by ring
    have hsum_eq :
        ∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s =
          lam ^ (-a) * ∑' j : ℕ, scaledKernel (-s) x ((j : ℝ) + a) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hja : 0 < (j : ℝ) + a := by positivity
      have hpow_lam : lam ^ j = lam ^ (-a) * exp (-x * ((j : ℝ) + a)) := by
        conv_lhs => rw [← hlam_exp]
        rw [← exp_nat_mul, hlam_neg_a, ← exp_add]
        congr 1
        ring
      have hrpow_inv : (((j : ℝ) + a) ^ s)⁻¹ = ((j : ℝ) + a) ^ (-s) :=
        (rpow_neg hja.le s).symm
      dsimp [scaledKernel]
      rw [div_eq_mul_inv, hrpow_inv, hpow_lam]
      ring
    rw [hsum_eq, h1s]
    dsimp [x]
    ring
  simp_rw [h_rewrite]
  have hlim_u := tendsto_scaledKernel_atTop hx ha
  have hlim_s :
      Tendsto
        (fun s : ℝ ↦
          x ^ (-s + 1) * (∑' j : ℕ, scaledKernel (-s) x ((j : ℝ) + a)) / Gamma (-s + 1))
        atBot (nhds 1) :=
    hlim_u.comp tendsto_neg_atBot_atTop
  simpa only [mul_one] using hlim_s.const_mul (lam ^ (-a))

private lemma tendsto_const_sub_natCast_atBot (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c - (n : ℝ)) atTop atBot := by
  rw [tendsto_atBot]
  intro b
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge (c - b)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : c - b ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  linarith

/-- Discrete corollary of `Real.tendsto_neg_log_rpow_mul_tsum_div_gamma_atBot` along
sequences $s_n = c - n$ ($n \to \infty$). -/
theorem tendsto_neg_log_rpow_mul_tsum_div_gamma_nat {lam a : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ha : 0 < a) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (-log lam) ^ (1 - (c - (n : ℝ))) *
            (∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ (c - (n : ℝ))) /
          Gamma (1 - (c - (n : ℝ))))
      atTop (nhds (lam ^ (-a))) :=
  (tendsto_neg_log_rpow_mul_tsum_div_gamma_atBot hlam0 hlam1 ha).comp
    (tendsto_const_sub_natCast_atBot c)

end Real

namespace Complex

/-! ### Bridge to `Complex.lerchPhi` -/

/-- For real parameters $0 \le \lambda < 1$, $a > 0$, and $s \in \mathbb{R}$,
`Complex.lerchPhi (lam : ℂ) (s : ℂ) (a : ℂ)` agrees with the coerced real Lerch series
$\sum_{j=0}^\infty \lambda^j (j + a)^{-s}$. -/
theorem lerchPhi_ofReal_eq_tsum {lam a s : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ha : 0 < a) :
    Complex.lerchPhi (lam : ℂ) (s : ℂ) (a : ℂ) =
      ((∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s : ℝ) : ℂ) := by
  have hz : ‖(lam : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg hlam0] using hlam1
  rw [Complex.lerchPhi_eq_tsum_of_norm_lt_one hz, Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_
  have hja : 0 < (j : ℝ) + a := by positivity
  have hcast : (a : ℂ) + (j : ℂ) = (((j : ℝ) + a : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hja.le, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj, Real.rpow_neg hja.le, div_eq_mul_inv, mul_comm]

/-- **Navas--Ruiz--Varona asymptotic formula** in `ℂ` for `Complex.lerchPhi`:
for $0 < \lambda < 1$ and $a > 0$,
$$
  \lim_{s \to -\infty}
    \frac{(-\log \lambda)^{1 - s}}{\Gamma(1 - s)}\, \Phi(\lambda, s, a)
  = \lambda^{-a}.
$$ -/
theorem tendsto_lerchPhi_mul_gamma_div_atBot {lam a : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ha : 0 < a) :
    Tendsto
      (fun s : ℝ ↦
        (((-Real.log lam) ^ (1 - s) / Real.Gamma (1 - s) : ℝ) : ℂ) *
          Complex.lerchPhi (lam : ℂ) (s : ℂ) (a : ℂ))
      atBot (nhds ((lam ^ (-a) : ℝ) : ℂ)) := by
  have h_eq :
      (fun s : ℝ ↦
        (((-Real.log lam) ^ (1 - s) / Real.Gamma (1 - s) : ℝ) : ℂ) *
          Complex.lerchPhi (lam : ℂ) (s : ℂ) (a : ℂ)) =
        fun s : ℝ ↦
          (((-Real.log lam) ^ (1 - s) * (∑' j : ℕ, lam ^ j / ((j : ℝ) + a) ^ s) /
            Real.Gamma (1 - s) : ℝ) : ℂ) := by
    ext s
    rw [lerchPhi_ofReal_eq_tsum hlam0.le hlam1 ha, ← Complex.ofReal_mul, div_mul_eq_mul_div]
  rw [h_eq]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_neg_log_rpow_mul_tsum_div_gamma_atBot hlam0 hlam1 ha)

/-- Discrete corollary of `Complex.tendsto_lerchPhi_mul_gamma_div_atBot` along
sequences $s_n = c - n$ ($n \to \infty$). -/
theorem tendsto_lerchPhi_mul_gamma_div_nat {lam a : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ha : 0 < a) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (((-Real.log lam) ^ (1 - (c - (n : ℝ))) / Real.Gamma (1 - (c - (n : ℝ))) : ℝ) : ℂ) *
          Complex.lerchPhi (lam : ℂ) ((c - (n : ℝ) : ℝ) : ℂ) (a : ℂ))
      atTop (nhds ((lam ^ (-a) : ℝ) : ℂ)) := by
  have h_seq : Tendsto (fun n : ℕ ↦ c - (n : ℝ)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_ge (c - b)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : c - b ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    linarith
  exact (tendsto_lerchPhi_mul_gamma_div_atBot hlam0 hlam1 ha).comp h_seq

end Complex
