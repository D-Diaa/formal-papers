module

public import PaperLib.InformationTheory.Coding.EntropyTail
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Quadratic $q$-ary Entropy Expansion and Robbins–Stirling Binomial Bounds

This module establishes the asymptotic and non-asymptotic analytic estimates underlying generalized
covering radius bounds in coding theory:

1. **Quadratic Taylor expansion of real-base and integer-base $q$-ary entropy**: symmetry of binary
   normalized entropy `Real.qaryEntropyBase 2`, first and second derivatives of
   `Real.qaryEntropyReal s` on `(0, 1)` and at the maximum `1 - 1 / s`, and the quadratic
   expansion
   $H_s(1 - s^{-1} - \varepsilon) = 1 - \frac{s^2}{2(s - 1)\ln s}\,\varepsilon^2 + o(\varepsilon^2)$
   as $\varepsilon \to 0$ (with its integer-base specialization for `Real.qaryEntropyBase`).
2. **Robbins–Stirling bounds for factorials and real/integer binomial coefficients**: Robbins'
   two-sided error bounds $\frac{1}{12 m + 1} \le a_m \le \frac{1}{12 m}$ for the logarithmic
   Stirling remainder, the strict-monotonicity extension to real binomial coefficients
   `Ring.choose x k` for `1 ≤ k` and `(k : ℝ) + 1 ≤ x`, integer `Nat.choose` specializations for
   `1 ≤ k < n`, and the elementary multiplicative bounds
   $(n / k)^k \le \binom{n}{k} \le (e n / k)^k$ for `1 ≤ k ≤ n`.
3. **Hamming ball volume entropy bounds**: the non-asymptotic prefactor lower bound
   $\frac{1}{\sqrt{8 n \alpha (1 - \alpha)}} q^{n H_q(\alpha)} \le V_{q, n, k}$ and combined
   sandwich for `2 ≤ q`, `1 ≤ k ≤ n`, and `k / n ≤ 1 - 1 / q`, together with concrete non-vacuity
   witnesses at `(n, k) = (4, 2)` and `(q, n, k) = (4, 4, 2)`.

## Main declarations

* `Real.qaryEntropyBase_two_one_sub`, `Real.deriv_qaryEntropyReal_one_sub_inv`,
  `Real.hasDerivAt_deriv_qaryEntropyReal`, `Real.deriv_deriv_qaryEntropyReal`,
  `Real.deriv_deriv_qaryEntropyReal_one_sub_inv`,
  `Real.isLittleO_qaryEntropyReal_one_sub_inv_sub`,
  `Real.isLittleO_qaryEntropyBase_one_sub_inv_sub`.
* `Real.log_factorial_stirling_error_mem_Icc`,
  `Real.one_div_twelve_mul_add_one_le_log_factorial_sub`,
  `Real.log_factorial_sub_le_one_div_twelve_mul`,
  `Real.div_sqrt_eight_mul_rpow_le_choose`, `Real.choose_le_div_sqrt_two_pi_mul_rpow`,
  `Real.div_sqrt_eight_mul_rpow_le_natChoose`, `Real.natChoose_le_div_sqrt_two_pi_mul_rpow`,
  `Real.div_pow_le_natChoose`, `Real.natChoose_le_exp_mul_div_pow`,
  `Real.natChoose_robbins_stirling_four_two`.
* `CodingTheory.div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingSphereVolume`,
  `CodingTheory.div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingBallVolume`,
  `CodingTheory.hammingBallVolume_entropy_bounds`,
  `CodingTheory.hammingBallVolume_entropy_bounds_four_four_two`.
-/

public section

open Asymptotics Filter Polynomial Set
open scoped Real Topology

namespace Real

/-! ### Part 1: Symmetry and quadratic Taylor expansion of $s$-ary entropy -/

section EntropyTaylor

/-- Base-$2$ normalized entropy is symmetric under `x ↦ 1 - x`. -/
theorem qaryEntropyBase_two_one_sub (x : ℝ) :
    qaryEntropyBase 2 (1 - x) = qaryEntropyBase 2 x := by
  rw [qaryEntropyBase_def, qaryEntropyBase_def, qaryEntropy_two, binEntropy_one_sub]

private lemma qaryEntropyBase_two_eq (x : ℝ) :
    qaryEntropyBase 2 x = binEntropy x / log 2 := by
  rw [qaryEntropyBase_def, qaryEntropy_two, Nat.cast_ofNat]

/-- At the entropy maximum `1 - 1 / s`, the first derivative of `qaryEntropyReal s` vanishes for
every real base `1 < s`. -/
theorem deriv_qaryEntropyReal_one_sub_inv {s : ℝ} (hs : 1 < s) :
    deriv (qaryEntropyReal s) (1 - 1 / s) = 0 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hx_eq : 1 - 1 / s = (s - 1) / s := by field_simp [hs0.ne']
  have hx0 : 1 - 1 / s ≠ 0 := by rw [hx_eq]; positivity
  have hx1 : 1 - 1 / s ≠ 1 := by
    intro h
    have : 1 / s = 0 := by linarith
    exact (one_div_ne_zero hs0.ne') this
  rw [(hasDerivAt_qaryEntropyReal s hx0 hx1).deriv, show 1 - (1 - 1 / s) = 1 / s by ring, hx_eq,
    one_div, log_inv, log_div hs1.ne' hs0.ne']
  ring

/-- Second derivative (`HasDerivAt` of `deriv`) of `qaryEntropyReal s` on `(0, 1)` for `1 < s`. -/
theorem hasDerivAt_deriv_qaryEntropyReal {s x : ℝ} (hs : 1 < s) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (deriv (qaryEntropyReal s)) (-1 / (x * (1 - x) * log s)) x := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have hlogs : 0 < log s := log_pos hs
  let d₁ : ℝ → ℝ := fun y ↦ (log (s - 1) + log (1 - y) - log y) / log s
  have hev : deriv (qaryEntropyReal s) =ᶠ[nhds x] d₁ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_qaryEntropyReal s hy.1.ne' hy.2.ne).deriv
  have hd_sub : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - x)) x :=
    (((hasDerivAt_id x).const_sub 1).log h1mx.ne').congr_deriv (by simp)
  have hd_log : HasDerivAt log (1 / x) x := by simpa [one_div] using hasDerivAt_log hx.1.ne'
  have hd₁ : HasDerivAt d₁ (-1 / (x * (1 - x) * log s)) x := by
    refine (((hasDerivAt_const x (log (s - 1))).fun_add hd_sub |>.fun_sub hd_log).div_const
      (log s)).congr_deriv ?_
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1mx0 : 1 - x ≠ 0 := h1mx.ne'
    have hlogs0 : log s ≠ 0 := hlogs.ne'
    field_simp
    ring
  exact hd₁.congr_of_eventuallyEq hev

/-- Explicit formula for the second derivative of `qaryEntropyReal s` on `(0, 1)` for `1 < s`. -/
theorem deriv_deriv_qaryEntropyReal {s x : ℝ} (hs : 1 < s) (hx : x ∈ Ioo 0 1) :
    deriv (deriv (qaryEntropyReal s)) x = -1 / (x * (1 - x) * log s) :=
  (hasDerivAt_deriv_qaryEntropyReal hs hx).deriv

/-- Value of the second derivative of `qaryEntropyReal s` at `1 - 1 / s` for `1 < s`. -/
theorem deriv_deriv_qaryEntropyReal_one_sub_inv {s : ℝ} (hs : 1 < s) :
    deriv (deriv (qaryEntropyReal s)) (1 - 1 / s) = -s ^ 2 / ((s - 1) * log s) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hlogs : log s ≠ 0 := (log_pos hs).ne'
  have hmem : 1 - 1 / s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, by linarith [show 0 < 1 / s by positivity]⟩
    rw [show 1 - 1 / s = (s - 1) / s by field_simp [hs0.ne']]
    positivity
  rw [deriv_deriv_qaryEntropyReal hs hmem]
  field_simp [hs0.ne', hs1.ne', hlogs]
  ring

/-- **Quadratic Taylor expansion of real-base $s$-ary entropy near $1 - 1 / s$**: for every `1 < s`,
`H_s(1 - 1 / s - ε) - (1 - s ^ 2 / (2 * (s - 1) * log s) * ε ^ 2) = o(ε ^ 2)` as `ε → 0`. -/
theorem isLittleO_qaryEntropyReal_one_sub_inv_sub {s : ℝ} (hs : 1 < s) :
    (fun ε : ℝ ↦
      qaryEntropyReal s (1 - 1 / s - ε) - (1 - s ^ 2 / (2 * (s - 1) * log s) * ε ^ 2)) =o[nhds 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hlogs : 0 < log s := log_pos hs
  set c : ℝ := s ^ 2 / (2 * (s - 1) * log s)
  let g : ℝ → ℝ := fun ε ↦ qaryEntropyReal s (1 - 1 / s - ε) - (1 - c * ε ^ 2)
  let g₁ : ℝ → ℝ := fun ε ↦
    -(log (s - 1) + log (1 / s + ε) - log (1 - 1 / s - ε)) / log s + 2 * c * ε
  let g₂ : ℝ → ℝ := fun ε ↦ -1 / ((1 - 1 / s - ε) * (1 / s + ε) * log s) + 2 * c
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [sub_zero, sq, mul_zero, mul_zero, sub_zero, qaryEntropyReal_one_sub_inv hs, sub_self]
  have hg₁0 : g₁ 0 = 0 := by
    dsimp [g₁]
    rw [add_zero, sub_zero, mul_zero, add_zero,
      show 1 - 1 / s = (s - 1) / s by field_simp [hs0.ne'],
      one_div, log_inv, log_div hs1.ne' hs0.ne']
    ring
  have hg₂0 : g₂ 0 = 0 := by
    dsimp [g₂, c]
    rw [sub_zero, add_zero, show 1 - 1 / s = (s - 1) / s by field_simp [hs0.ne']]
    field_simp [hs0.ne', hs1.ne', hlogs.ne']
    ring
  set r₀ : ℝ := min (1 / (2 * s)) ((s - 1) / (2 * s))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hdom : ∀ {t : ℝ}, |t| < r₀ → 0 < 1 / s + t ∧ 0 < 1 - 1 / s - t := fun {t} ht ↦ by
    have ht1 : |t| < 1 / (2 * s) := ht.trans_le (min_le_left _ _)
    have ht2 : |t| < (s - 1) / (2 * s) := ht.trans_le (min_le_right _ _)
    obtain ⟨hl1, _⟩ := abs_lt.mp ht1
    obtain ⟨_, hu2⟩ := abs_lt.mp ht2
    have h1ms : 1 - 1 / s = (s - 1) / s := by field_simp [hs0.ne']
    refine ⟨?_, ?_⟩
    · have : 1 / (2 * s) < 1 / s + t := by
        have hhalf : 1 / s - 1 / (2 * s) = 1 / (2 * s) := by field_simp [hs0.ne']; ring
        linarith
      exact lt_trans (by positivity) this
    · rw [h1ms]
      have hhalf : (s - 1) / s - (s - 1) / (2 * s) = (s - 1) / (2 * s) := by
        field_simp [hs0.ne']; ring
      linarith [show (0 : ℝ) < (s - 1) / (2 * s) by positivity]
  have hderiv_g : ∀ {t : ℝ}, |t| < r₀ → HasDerivAt g (g₁ t) t := fun {t} ht ↦ by
    obtain ⟨ha, hb⟩ := hdom ht
    have hu : HasDerivAt (fun ε : ℝ ↦ 1 - 1 / s - ε) (-1) t :=
      ((hasDerivAt_id t).const_sub (1 - 1 / s)).congr_deriv (by ring)
    have hne1 : 1 - 1 / s - t ≠ 1 := by linarith
    have hq := (hasDerivAt_qaryEntropyReal s hb.ne' hne1).comp t hu
    have hquad : HasDerivAt (fun ε : ℝ ↦ 1 - c * ε ^ 2) (-2 * c * t) t := by
      have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_sub (hsq.const_mul c)).congr_deriv (by ring)
    refine (hq.fun_sub hquad).congr_deriv ?_
    dsimp [g₁]
    rw [show 1 - (1 - 1 / s - t) = 1 / s + t by ring]
    ring
  have hderiv_g₁ : ∀ {t : ℝ}, |t| < r₀ → HasDerivAt g₁ (g₂ t) t := fun {t} ht ↦ by
    obtain ⟨ha, hb⟩ := hdom ht
    have hlog_a : HasDerivAt (fun ε : ℝ ↦ log (1 / s + ε)) (1 / (1 / s + t)) t := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ 1 / s + ε) 1 t :=
        ((hasDerivAt_id t).const_add (1 / s)).congr_deriv (by ring)
      exact (hlin.log ha.ne').congr_deriv (by simp [one_div])
    have hlog_b : HasDerivAt (fun ε : ℝ ↦ log (1 - 1 / s - ε)) (-1 / (1 - 1 / s - t)) t := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ 1 - 1 / s - ε) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 - 1 / s)).congr_deriv (by ring)
      exact (hlin.log hb.ne').congr_deriv (by ring)
    have hnum := ((hasDerivAt_const t (log (s - 1))).fun_add hlog_a).fun_sub hlog_b
    have hdiv := (hnum.fun_neg.div_const (log s)).fun_add ((hasDerivAt_id t).const_mul (2 * c))
    refine hdiv.congr_deriv ?_
    dsimp [g₂]
    set a : ℝ := 1 / s + t
    set b : ℝ := 1 - 1 / s - t
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hlogs0 : log s ≠ 0 := hlogs.ne'
    field_simp [ha0, hb0, hlogs0]
    linear_combination -hab
  have hcont_g₂ : ContinuousAt g₂ 0 := by
    dsimp [g₂]
    have hden0 : (1 - 1 / s - 0) * (1 / s + 0) * log s ≠ 0 := by
      rw [sub_zero, add_zero, show 1 - 1 / s = (s - 1) / s by field_simp [hs0.ne']]
      positivity
    fun_prop (disch := exact hden0)
  rw [isLittleO_iff]
  intro δ hδ
  have hmem_nhds : {t : ℝ | ‖g₂ t - g₂ 0‖ < δ} ∈ nhds 0 :=
    hcont_g₂.tendsto (Metric.ball_mem_nhds (g₂ 0) hδ)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  set r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hsub_dom : ∀ t ∈ Icc (-|ε|) |ε|, |t| < r₀ := fun t ht ↦
    (abs_le.mpr ht).trans_lt (hε.trans_le (min_le_left _ _))
  have hg₂_le : ∀ t ∈ Icc (-|ε|) |ε|, ‖g₂ t‖ ≤ δ := fun t ht ↦ by
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.mpr ht).trans_lt (hε.trans_le (min_le_right _ _))
    have hlt : ‖g₂ t - g₂ 0‖ < δ := hball₁ ht_ball
    rw [hg₂0, sub_zero] at hlt
    exact hlt.le
  have h0_mem : (0 : ℝ) ∈ Icc (-|ε|) |ε| := ⟨neg_nonpos.mpr (abs_nonneg ε), abs_nonneg ε⟩
  have hε_mem : ε ∈ Icc (-|ε|) |ε| := ⟨neg_abs_le ε, le_abs_self ε⟩
  have hg₁_le : ∀ t ∈ Icc (-|ε|) |ε|, ‖g₁ t‖ ≤ δ * |ε| := fun t ht ↦ by
    have hmvt₁ := (convex_Icc (-|ε|) |ε|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hderiv_g₁ (hsub_dom u hu)).hasDerivWithinAt) hg₂_le h0_mem ht
    rw [hg₁0, sub_zero, sub_zero, Real.norm_eq_abs t] at hmvt₁
    exact hmvt₁.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hδ.le)
  have hmvt₂ := (convex_Icc (-|ε|) |ε|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hderiv_g (hsub_dom u hu)).hasDerivWithinAt) hg₁_le h0_mem hε_mem
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs ε] at hmvt₂
  refine hmvt₂.trans_eq ?_
  rw [Real.norm_eq_abs, abs_pow, mul_assoc, sq]

/-- **Quadratic Taylor expansion of integer-base $q$-ary entropy near $1 - 1 / q$**: for `2 ≤ q`,
`H_q(1 - 1 / q - ε) - (1 - q ^ 2 / (2 * (q - 1) * log q) * ε ^ 2) = o(ε ^ 2)` as `ε → 0`. -/
theorem isLittleO_qaryEntropyBase_one_sub_inv_sub {q : ℕ} (hq : 2 ≤ q) :
    (fun ε : ℝ ↦
      qaryEntropyBase q (1 - 1 / (q : ℝ) - ε) -
        (1 - (q : ℝ) ^ 2 / (2 * ((q : ℝ) - 1) * log q) * ε ^ 2)) =o[nhds 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  simpa only [qaryEntropyReal_natCast] using isLittleO_qaryEntropyReal_one_sub_inv_sub hq1

end EntropyTaylor

/-! ### Part 2: Robbins–Stirling bounds for factorials and binomial coefficients -/

section RobbinsStirling

private noncomputable def stirlingLogError (m : ℕ) : ℝ :=
  log (m.factorial : ℝ) - ((m : ℝ) + 1 / 2) * log m + m - 1 / 2 * log (2 * π)

private lemma stirlingLogError_eq_log_stirlingSeq_sub {m : ℕ} (hm : 1 ≤ m) :
    stirlingLogError m = log (Stirling.stirlingSeq m) - log √π := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [stirlingLogError, Stirling.log_stirlingSeq_formula,
    log_mul two_ne_zero hm0.ne', log_div hm0.ne' (exp_pos 1).ne', log_exp,
    log_sqrt pi_pos.le, log_mul two_ne_zero pi_pos.ne']
  ring

private lemma tendsto_stirlingLogError_atTop : Tendsto stirlingLogError atTop (nhds 0) := by
  have hsqrt_ne : (√π : ℝ) ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hlog : Tendsto (fun m : ℕ ↦ log (Stirling.stirlingSeq m) - log √π) atTop (nhds 0) := by
    simpa [sub_self] using
      ((continuousAt_log hsqrt_ne).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).sub
        (tendsto_const_nhds (x := log √π))
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (stirlingLogError_eq_log_stirlingSeq_sub hm).symm

private lemma stirlingLogError_sdiff_eq {n : ℕ} (hn : 1 ≤ n) :
    stirlingLogError n - stirlingLogError (n + 1) =
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + 1)) := by
  rw [stirlingLogError_eq_log_stirlingSeq_sub hn,
    stirlingLogError_eq_log_stirlingSeq_sub (by omega : 1 ≤ n + 1)]
  ring

private lemma stirlingLogError_sdiff_le {n : ℕ} (hn : 1 ≤ n) :
    stirlingLogError n - stirlingLogError (n + 1) ≤
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stirlingLogError_sdiff_eq hn]
  refine (Stirling.log_stirlingSeq_sdiff_le n).trans_eq ?_
  push_cast
  field_simp [hn0.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
  ring

private lemma le_stirlingLogError_sdiff {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) ≤
      stirlingLogError n - stirlingLogError (n + 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stirlingLogError_sdiff_eq (by omega)]
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum l
  have h0 : 1 / (3 * (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
      log (Stirling.stirlingSeq (l + 1)) - log (Stirling.stirlingSeq (l + 2)) := by
    have hsingle := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦ by positivity) hsum
    rw [Finset.sum_singleton] at hsingle
    refine (le_of_eq ?_).trans hsingle
    have hden_ne : (2 * ((l + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast at hden_ne ⊢
    field_simp [hden_ne]
    ring
  refine le_trans ?_ h0
  have hu1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + 1)
  set u : ℝ := ((l + 1 : ℕ) : ℝ)
  have hd1 : 0 < 12 * u + 1 := by linarith
  have hd2 : 0 < 12 * (u + 1) + 1 := by linarith
  have hd3 : 0 < 3 * (2 * u + 1) ^ 2 := by positivity
  rw [show ((l + 1 + 1 : ℕ) : ℝ) = u + 1 by dsimp [u]; push_cast; ring,
    div_sub_div 1 1 hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
  nlinarith

/-- **Robbins' logarithmic Stirling error bounds**: for every `1 ≤ m`,
`log (m!) - (m + 1 / 2) * log m + m - 1 / 2 * log (2 * π)` lies in
`[1 / (12 * m + 1), 1 / (12 * m)]`. -/
theorem log_factorial_stirling_error_mem_Icc {m : ℕ} (hm : 1 ≤ m) :
    log (m.factorial : ℝ) - ((m : ℝ) + 1 / 2) * log m + m - 1 / 2 * log (2 * π) ∈
      Icc (1 / (12 * (m : ℝ) + 1)) (1 / (12 * (m : ℝ))) := by
  change stirlingLogError m ∈ Icc _ _
  have herr_shift : Tendsto (fun K : ℕ ↦ stirlingLogError (K + m)) atTop (nhds 0) :=
    tendsto_stirlingLogError_atTop.comp (tendsto_add_atTop_nat m)
  refine ⟨?_, ?_⟩
  · have hstep : ∀ K : ℕ,
        1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((K + m : ℕ) : ℝ) + 1) ≤
          stirlingLogError m - stirlingLogError (K + m) := fun K ↦ by
      have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ by
        have hs := le_stirlingLogError_sdiff (by omega : 1 ≤ k + m)
        rwa [show k + m + 1 = (k + 1) + m by omega] at hs
      have htel₁ := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (12 * ((k + m : ℕ) : ℝ) + 1)) K
      have htel₂ := Finset.sum_range_sub' (fun k : ℕ ↦ stirlingLogError (k + m)) K
      simp only [Nat.zero_add] at htel₁ htel₂
      linarith
    have hinv_tendsto : Tendsto (fun K : ℕ ↦ 1 / (12 * ((K + m : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have hlin : Tendsto (fun K : ℕ ↦ 12 * ((K + m : ℕ) : ℝ) + 1) atTop atTop := by
        have h1 : Tendsto (fun K : ℕ ↦ ((K + m : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat m)
        exact (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) h1).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hlin
    have hlim : Tendsto (fun K : ℕ ↦
        1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((K + m : ℕ) : ℝ) + 1) + stirlingLogError (K + m))
        atTop (nhds (1 / (12 * (m : ℝ) + 1))) := by
      simpa using ((tendsto_const_nhds (x := 1 / (12 * (m : ℝ) + 1))).sub hinv_tendsto).add
        herr_shift
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun K ↦ by linarith [hstep K])
  · have hstep : ∀ K : ℕ,
        stirlingLogError m ≤ stirlingLogError (K + m) + 1 / (12 * (m : ℝ)) := fun K ↦ by
      have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ by
        have hs := stirlingLogError_sdiff_le (by omega : 1 ≤ k + m)
        rwa [show k + m + 1 = (k + 1) + m by omega] at hs
      have htel₁ := Finset.sum_range_sub' (fun k : ℕ ↦ stirlingLogError (k + m)) K
      have htel₂ := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (12 * ((k + m : ℕ) : ℝ))) K
      simp only [Nat.zero_add] at htel₁ htel₂
      have hpos : (0 : ℝ) ≤ 1 / (12 * ((K + m : ℕ) : ℝ)) := by positivity
      linarith
    have hlim : Tendsto (fun K : ℕ ↦ stirlingLogError (K + m) + 1 / (12 * (m : ℝ)))
        atTop (nhds (1 / (12 * (m : ℝ)))) := by
      simpa using herr_shift.add (tendsto_const_nhds (x := 1 / (12 * (m : ℝ))))
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)

/-- Lower Robbins bound on `log (m!)` for `1 ≤ m`. -/
theorem one_div_twelve_mul_add_one_le_log_factorial_sub {m : ℕ} (hm : 1 ≤ m) :
    1 / (12 * (m : ℝ) + 1) ≤
      log (m.factorial : ℝ) - ((m : ℝ) + 1 / 2) * log m + m - 1 / 2 * log (2 * π) :=
  (log_factorial_stirling_error_mem_Icc hm).1

/-- Upper Robbins bound on `log (m!)` for `1 ≤ m`. -/
theorem log_factorial_sub_le_one_div_twelve_mul {m : ℕ} (hm : 1 ≤ m) :
    log (m.factorial : ℝ) - ((m : ℝ) + 1 / 2) * log m + m - 1 / 2 * log (2 * π) ≤
      1 / (12 * (m : ℝ)) :=
  (log_factorial_stirling_error_mem_Icc hm).2

private lemma ringChoose_real_eq_prod (x : ℝ) (k : ℕ) :
    Ring.choose x k = (∏ j ∈ Finset.range k, (x - j)) / (k.factorial : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x k
  have heval : (descPochhammer ℤ k).smeval x = ∏ j ∈ Finset.range k, (x - j) := by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, algebraMap_int_eq,
      ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]
  rw [heval, nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm, h]

private lemma ringChoose_real_pos {k : ℕ} {x : ℝ} (hx : (k : ℝ) < x) :
    0 < Ring.choose x k := by
  rw [ringChoose_real_eq_prod]
  refine div_pos (Finset.prod_pos fun j hj ↦ ?_) (Nat.cast_pos.mpr k.factorial_pos)
  have hj_lt : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
  linarith

private lemma log_succ_div_lt_half_inv_add {u : ℝ} (hu : 0 < u) :
    log ((u + 1) / u) < 1 / 2 * (1 / (u + 1) + 1 / u) := by
  set t : ℝ := 1 / (2 * u + 1)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  let f : ℝ → ℝ := fun s ↦ 2 * s / (1 - s ^ 2) - log (1 + s) + log (1 - s)
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    dsimp [f]
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · refine (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.sub (continuousOn_pow 2)) fun s hs ↦ ?_
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
      nlinarith [hs.1]
    · exact continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [hs.1])
    · exact continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [lt_of_le_of_lt hs.2 ht1])
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (4 * s ^ 2 / (1 - s ^ 2) ^ 2) s := fun s hs ↦ by
    have hs1 : s < 1 := hs.2.trans ht1
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have h1ms : 0 < 1 - s := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y / (1 - y ^ 2))
        ((2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2) s := by
      have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 s :=
        ((hasDerivAt_id s).const_mul 2).congr_deriv (by ring)
      have hden : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * s) s :=
        ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
      exact hnum.div hden h1ms2.ne'
    have hd2 : HasDerivAt (fun y : ℝ ↦ log (1 + y)) (1 / (1 + s)) s := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 s :=
        ((hasDerivAt_id s).const_add 1).congr_deriv (by ring)
      exact (hlin.log h1ps.ne').congr_deriv (by simp [one_div])
    have hd3 : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1 / (1 - s)) s := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s :=
        ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
      exact (hlin.log h1ms.ne').congr_deriv (by ring)
    refine ((hd1.fun_sub hd2).fun_add hd3).congr_deriv ?_
    field_simp [h1ms2.ne', h1ps.ne', h1ms.ne']
    ring
  have hf_mono : StrictMonoOn f (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hf_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hf_deriv s hs).deriv]
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2.trans ht1
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
    positivity
  have hf_pos : 0 < f t := by
    have h0 : f 0 = 0 := by simp [f]
    exact h0 ▸ hf_mono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  dsimp [f] at hf_pos
  have h1pt : 1 + t = 2 * (u + 1) / (2 * u + 1) := by
    dsimp [t]; field_simp [show (2 * u + 1 : ℝ) ≠ 0 by positivity]; ring
  have h1mt : 1 - t = 2 * u / (2 * u + 1) := by
    dsimp [t]; field_simp [show (2 * u + 1 : ℝ) ≠ 0 by positivity]; ring
  have hlog_eq : log (1 + t) - log (1 - t) = log ((u + 1) / u) := by
    rw [← log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0), h1pt, h1mt]
    congr 1
    field_simp [hu.ne', (show u + 1 ≠ 0 by positivity), (show 2 * u + 1 ≠ 0 by positivity)]
  have hrat_eq : 2 * t / (1 - t ^ 2) = 1 / 2 * (1 / (u + 1) + 1 / u) := by
    dsimp [t]
    have h2u1 : (2 * u + 1 : ℝ) ≠ 0 := by positivity
    have hu1 : u + 1 ≠ 0 := by positivity
    have hden : 1 - (1 / (2 * u + 1)) ^ 2 = 4 * u * (u + 1) / (2 * u + 1) ^ 2 := by
      field_simp [h2u1]; ring
    rw [hden]
    field_simp [hu.ne', hu1, h2u1]
    ring
  linarith

private noncomputable def binomStirlingGap (k : ℕ) (x : ℝ) : ℝ :=
  log (Ring.choose x k) + 1 / 2 * log ((k : ℝ) * (1 - (k : ℝ) / x)) -
    x * log 2 * qaryEntropyBase 2 ((k : ℝ) / x)

private lemma sum_neg_half_log_diff_eq (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range k, -((x - j - 1 + 1 / 2) * (log (x - j) - log (x - j - 1))) =
      (∑ j ∈ Finset.range k, log (x - j)) +
        (x - k + 1 / 2) * log (x - k) - (x + 1 / 2) * log x := by
  have hterm : ∀ j : ℕ, -((x - j - 1 + 1 / 2) * (log (x - j) - log (x - j - 1))) =
      log (x - j) - ((x - j + 1 / 2) * log (x - j) -
        (x - ((j + 1 : ℕ) : ℝ) + 1 / 2) * log (x - ((j + 1 : ℕ) : ℝ))) := fun j ↦ by
    have hj1 : x - ((j + 1 : ℕ) : ℝ) = x - (j : ℝ) - 1 := by push_cast; ring
    rw [hj1]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun j : ℕ ↦ (x - j + 1 / 2) * log (x - j)) k]
  simp only [Nat.cast_zero, sub_zero]
  ring

private lemma binomStirlingGap_eq_sum_aux {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : (k : ℝ) < x) :
    binomStirlingGap k x =
      (∑ j ∈ Finset.range k, -((x - j - 1 + 1 / 2) * (log (x - j) - log (x - j - 1)))) +
        ((k : ℝ) + 1 / 2) * log k - log (k.factorial : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := lt_trans hk0 hx
  have hxk : 0 < x - k := sub_pos.mpr hx
  have hlog_ch : log (Ring.choose x k) =
      (∑ j ∈ Finset.range k, log (x - j)) - log (k.factorial : ℝ) := by
    rw [ringChoose_real_eq_prod, log_div
      (Finset.prod_pos fun j hj ↦ by
        have : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
        linarith).ne'
      (Nat.cast_pos.mpr k.factorial_pos).ne',
      log_prod fun j hj ↦ by
        have : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
        linarith]
  have hlog_var : 1 / 2 * log ((k : ℝ) * (1 - (k : ℝ) / x)) =
      1 / 2 * log k + 1 / 2 * log (x - k) - 1 / 2 * log x := by
    rw [show (k : ℝ) * (1 - (k : ℝ) / x) = (k : ℝ) * (x - k) / x by field_simp [hx0.ne'],
      log_div (mul_pos hk0 hxk).ne' hx0.ne', log_mul hk0.ne' hxk.ne']
    ring
  have hent : x * log 2 * qaryEntropyBase 2 ((k : ℝ) / x) =
      x * log x - (k : ℝ) * log k - (x - k) * log (x - k) := by
    rw [qaryEntropyBase_two_eq, show x * log 2 * (binEntropy ((k : ℝ) / x) / log 2) =
      x * binEntropy ((k : ℝ) / x) by field_simp [(log_pos one_lt_two).ne'],
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog_def]
    rw [show 1 - (k : ℝ) / x = (x - k) / x by field_simp [hx0.ne'],
      log_div hk0.ne' hx0.ne', log_div hxk.ne' hx0.ne']
    field_simp [hx0.ne']
    ring
  rw [binomStirlingGap, hlog_ch, hlog_var, hent, sum_neg_half_log_diff_eq]
  ring

private lemma strictMonoOn_binomStirlingGap {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (binomStirlingGap k) (Ici ((k : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun x ↦
    (∑ j ∈ Finset.range k, -((x - j - 1 + 1 / 2) * (log (x - j) - log (x - j - 1)))) +
      ((k : ℝ) + 1 / 2) * log k - log (k.factorial : ℝ)
  have heq : EqOn g (binomStirlingGap k) (Ici ((k : ℝ) + 1)) := fun x hx ↦
    (binomStirlingGap_eq_sum_aux hk (by linarith [Set.mem_Ici.mp hx])).symm
  refine StrictMonoOn.congr ?_ heq
  have hg_deriv : ∀ x : ℝ, (k : ℝ) < x → HasDerivAt g
      (∑ j ∈ Finset.range k,
        (1 / 2 * (1 / (x - j) + 1 / (x - j - 1)) - log ((x - j) / (x - j - 1)))) x :=
    fun x hx ↦ by
      have hterm : ∀ j ∈ Finset.range k, HasDerivAt
          (fun y : ℝ ↦ -((y - j - 1 + 1 / 2) * (log (y - j) - log (y - j - 1))))
          (1 / 2 * (1 / (x - j) + 1 / (x - j - 1)) - log ((x - j) / (x - j - 1))) x :=
        fun j hj ↦ by
          have hj_lt : (j : ℝ) + 1 ≤ k := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hu : 0 < x - j - 1 := by linarith
          have hu1 : 0 < x - j := by linarith
          have hlin1 : HasDerivAt (fun y : ℝ ↦ y - j - 1 + 1 / 2) 1 x :=
            ((((hasDerivAt_id x).sub_const (j : ℝ)).sub_const (1 : ℝ)).add_const
              (1 / 2 : ℝ)).congr_deriv (by ring)
          have hlog1 : HasDerivAt (fun y : ℝ ↦ log (y - j)) (1 / (x - j)) x :=
            (((hasDerivAt_id x).sub_const (j : ℝ)).log hu1.ne').congr_deriv (by simp [one_div])
          have hlog2 : HasDerivAt (fun y : ℝ ↦ log (y - j - 1)) (1 / (x - j - 1)) x := by
            have hsub : HasDerivAt (fun y : ℝ ↦ y - j - 1) 1 x :=
              (((hasDerivAt_id x).sub_const (j : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
            exact (hsub.log hu.ne').congr_deriv (by ring)
          refine (hlin1.fun_mul (hlog1.fun_sub hlog2)).fun_neg.congr_deriv ?_
          rw [log_div hu1.ne' hu.ne']
          field_simp [hu.ne', hu1.ne']
          ring
      have hsum := HasDerivAt.fun_sum hterm
      exact ((hsum.add_const (((k : ℝ) + 1 / 2) * log k)).sub_const
        (log (k.factorial : ℝ))).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Ici ((k : ℝ) + 1)) := fun x hx ↦
    (hg_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici ((k : ℝ) + 1)) hg_cont fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hxk : (k : ℝ) < x := by linarith
  rw [(hg_deriv x hxk).deriv]
  refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega))
  have hj_lt : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hu : 0 < x - j - 1 := by linarith
  have hlt := log_succ_div_lt_half_inv_add hu
  rw [show x - j - 1 + 1 = x - j by ring] at hlt
  linarith

private lemma neg_half_log_eight_le_binomStirlingGap_succ {k : ℕ} (hk : 1 ≤ k) :
    -1 / 2 * log 8 ≤ binomStirlingGap k ((k : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hgap_val : binomStirlingGap (m + 1) (((m + 1 : ℕ) : ℝ) + 1) =
      -((((m + 1 : ℕ) : ℝ) + 1 / 2) * (log ((m + 2 : ℕ) : ℝ) - log ((m + 1 : ℕ) : ℝ))) := by
    rw [binomStirlingGap_eq_sum_aux (by omega : 1 ≤ m + 1) (by linarith),
      sum_neg_half_log_diff_eq, ← log_prod fun j hj ↦ by
        have : (j : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Finset.mem_range.mp hj
        linarith]
    have hprod_eq : (∏ j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) + 1 - j)) =
        (((m + 2 : ℕ).factorial : ℝ)) := by
      have hch := ringChoose_real_eq_prod (((m + 2 : ℕ) : ℝ)) (m + 1)
      rw [Ring.choose_natCast, show (m + 2).choose (m + 1) = m + 2 by simp] at hch
      have hfac_ne : (((m + 1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hmul := ((eq_div_iff hfac_ne).mp hch).symm
      rw [show (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) by push_cast; ring, hmul,
        show (m + 2).factorial = (m + 2) * (m + 1).factorial by rfl, Nat.cast_mul, mul_comm]
    rw [hprod_eq, add_sub_cancel_left, log_one,
      show (m + 2).factorial = (m + 2) * (m + 1).factorial by rfl, Nat.cast_mul,
      log_mul hm1_pos.ne' (Nat.cast_pos.mpr (m + 1).factorial_pos).ne',
      show (((m + 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
    push_cast; ring
  have hsdiff_eq : ∀ r : ℕ, log (Stirling.stirlingSeq (r + 1)) -
      log (Stirling.stirlingSeq (r + 2)) =
      (((r + 1 : ℕ) : ℝ) + 1 / 2) * (log ((r + 2 : ℕ) : ℝ) - log ((r + 1 : ℕ) : ℝ)) - 1 :=
    fun r ↦ by
    rw [← stirlingLogError_sdiff_eq (by omega : 1 ≤ r + 1)]; dsimp [stirlingLogError]
    have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
    rw [show (r + 1 + 1 : ℕ) = r + 2 by omega,
      show (r + 2).factorial = (r + 2) * (r + 1).factorial by rfl, Nat.cast_mul,
      log_mul hr2.ne' (Nat.cast_pos.mpr (r + 1).factorial_pos).ne']
    push_cast; ring
  have hsdiff_le : log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2)) ≤
      log (Stirling.stirlingSeq 1) - log (Stirling.stirlingSeq 2) := by
    refine hasSum_le (fun j ↦ ?_) (Stirling.log_stirlingSeq_sdiff_hasSum m)
      (Stirling.log_stirlingSeq_sdiff_hasSum 0)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (sq_le_sq₀ (by positivity)
      (by positivity) |>.mpr ?_) _) (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  rw [hsdiff_eq m, hsdiff_eq 0] at hsdiff_le
  have hlog8 : 1 / 2 * log 8 = (1 + 1 / 2) * (log ((2 : ℕ) : ℝ) - log ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one, log_one, sub_zero, Nat.cast_ofNat,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, log_pow]; ring
  rw [hgap_val]; simp only [zero_add] at hsdiff_le; linarith [hlog8]

private lemma binomStirlingGap_natCast {N k : ℕ} (hk : 1 ≤ k) (hkn : k < N) :
    binomStirlingGap k (N : ℝ) =
      stirlingLogError N - stirlingLogError k - stirlingLogError (N - k) -
        1 / 2 * log (2 * π) := by
  have hk_lt_N : (k : ℝ) < N := by exact_mod_cast hkn
  have hprod_eq : (∏ j ∈ Finset.range k, ((N : ℝ) - j)) =
      (N.factorial : ℝ) / ((N - k).factorial : ℝ) := by
    have hch := ringChoose_real_eq_prod (N : ℝ) k
    rw [Ring.choose_natCast] at hch
    have hfac_eq := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn.le)
    push_cast at hfac_eq
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hNk_fac : ((N - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
    have hch_mul := (eq_div_iff hk_fac).mp hch
    rw [eq_div_iff hNk_fac, ← hch_mul, hfac_eq]
  have hsum_log : ∑ j ∈ Finset.range k, log ((N : ℝ) - j) =
      log (N.factorial : ℝ) - log ((N - k).factorial : ℝ) := by
    rw [← log_prod fun j hj ↦ by
      have : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
      linarith, hprod_eq,
      log_div (Nat.cast_pos.mpr N.factorial_pos).ne' (Nat.cast_pos.mpr (N - k).factorial_pos).ne']
  rw [binomStirlingGap_eq_sum_aux hk hk_lt_N, sum_neg_half_log_diff_eq, hsum_log]
  dsimp [stirlingLogError]
  rw [Nat.cast_sub hkn.le]
  ring

private lemma binomStirlingGap_lt_neg_half_log_two_pi {k : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    binomStirlingGap k x < -1 / 2 * log (2 * π) := by
  set N : ℕ := ⌊x⌋₊ + 2 * k + 1
  have hxN : x < (N : ℝ) := by
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN : (⌊x⌋₊ : ℝ) + 1 ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith [show (0 : ℝ) ≤ k by positivity]
    exact lt_of_lt_of_le hfl hN
  have hkN : k < N := by omega
  have hNk : 1 ≤ N - k := by omega
  have hmono : binomStirlingGap k x < binomStirlingGap k (N : ℝ) :=
    strictMonoOn_binomStirlingGap hk hx (hx.trans hxN.le) hxN
  rw [binomStirlingGap_natCast hk hkN] at hmono
  have haN := (log_factorial_stirling_error_mem_Icc (by omega : 1 ≤ N)).2
  have hak := (log_factorial_stirling_error_mem_Icc hk).1
  have haNk := (log_factorial_stirling_error_mem_Icc hNk).1
  change stirlingLogError N ≤ _ at haN
  change _ ≤ stirlingLogError k at hak
  change _ ≤ stirlingLogError (N - k) at haNk
  have hcmp : 1 / (12 * (N : ℝ)) < 1 / (12 * (k : ℝ) + 1) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h2k : (2 * k + 1 : ℝ) ≤ N := by
      dsimp [N]; push_cast; linarith [show (0 : ℝ) ≤ ⌊x⌋₊ by positivity]
    linarith
  have hNk_pos : 0 < 1 / (12 * ((N - k : ℕ) : ℝ) + 1) := by positivity
  linarith

private lemma exp_binomStirlingGap_eq {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hxk : (k : ℝ) < x) :
    exp (binomStirlingGap k x) =
      Ring.choose x k * sqrt (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) /
        (2 : ℝ) ^ (x * qaryEntropyBase 2 ((k : ℝ) / x)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := lt_trans hk0 hxk
  have h1mα : 0 < 1 - (k : ℝ) / x := by rw [sub_pos, div_lt_one hx0]; exact hxk
  have hvar_eq : (k : ℝ) * (1 - (k : ℝ) / x) = x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) := by
    field_simp [hx0.ne']
  have hvar_pos : 0 < x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) := hvar_eq ▸ mul_pos hk0 h1mα
  have hsqrt_var : exp (1 / 2 * log ((k : ℝ) * (1 - (k : ℝ) / x))) =
      sqrt (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) := by
    have hlog_sv : 1 / 2 * log ((k : ℝ) * (1 - (k : ℝ) / x)) =
        log (sqrt (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x))) := by
      rw [hvar_eq, log_sqrt hvar_pos.le]; ring
    rw [hlog_sv, exp_log (sqrt_pos.mpr hvar_pos)]
  dsimp [binomStirlingGap]
  rw [sub_eq_add_neg, exp_add, exp_add, exp_log (ringChoose_real_pos hxk), hsqrt_var, exp_neg,
    show x * log 2 * qaryEntropyBase 2 ((k : ℝ) / x) =
      log 2 * (x * qaryEntropyBase 2 ((k : ℝ) / x)) by ring,
    ← rpow_def_of_pos two_pos]
  ring

/-- **Robbins–Stirling lower bound for real binomial coefficients**: for every integer `1 ≤ k` and
every real `x ≥ k + 1`, with `α = k / x`,
`1 / √(8 * x * α * (1 - α)) * 2 ^ (x * H_2(α)) ≤ Ring.choose x k`. -/
theorem div_sqrt_eight_mul_rpow_le_choose {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    1 / sqrt (8 * x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) *
      (2 : ℝ) ^ (x * qaryEntropyBase 2 ((k : ℝ) / x)) ≤ Ring.choose x k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hxk : (k : ℝ) < x := by linarith
  have hvar_pos : 0 < x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) := by
    have h1mα : 0 < 1 - (k : ℝ) / x := by rw [sub_pos, div_lt_one hx0]; exact hxk
    exact mul_pos (mul_pos hx0 (div_pos hk0 hx0)) h1mα
  have hexp := exp_le_exp.mpr ((neg_half_log_eight_le_binomStirlingGap_succ hk).trans
    ((strictMonoOn_binomStirlingGap hk).monotoneOn le_rfl hx hx))
  rw [exp_binomStirlingGap_eq hk hxk,
    show -1 / 2 * log (8 : ℝ) = -(log √8) by rw [log_sqrt (by norm_num)]; ring,
    exp_neg, exp_log (by positivity)] at hexp
  have hpos_rpow : 0 < (2 : ℝ) ^ (x * qaryEntropyBase 2 ((k : ℝ) / x)) := by positivity
  have hpos_sv : 0 < sqrt (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) := sqrt_pos.mpr hvar_pos
  have hdiv := (div_le_iff₀ hpos_sv).mpr ((le_div_iff₀ hpos_rpow).mp hexp)
  refine (le_of_eq ?_).trans hdiv
  rw [show 8 * x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) =
    8 * (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) by ring, sqrt_mul (by norm_num)]
  field_simp [hpos_sv.ne', (show sqrt (8 : ℝ) ≠ 0 by positivity)]

/-- **Robbins–Stirling upper bound for real binomial coefficients**: for every integer `1 ≤ k` and
every real `x ≥ k + 1`, with `α = k / x`,
`Ring.choose x k ≤ 1 / √(2 * π * x * α * (1 - α)) * 2 ^ (x * H_2(α))`. -/
theorem choose_le_div_sqrt_two_pi_mul_rpow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    Ring.choose x k ≤
      1 / sqrt (2 * π * x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) *
        (2 : ℝ) ^ (x * qaryEntropyBase 2 ((k : ℝ) / x)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hxk : (k : ℝ) < x := by linarith
  have hvar_pos : 0 < x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) := by
    have h1mα : 0 < 1 - (k : ℝ) / x := by rw [sub_pos, div_lt_one hx0]; exact hxk
    exact mul_pos (mul_pos hx0 (div_pos hk0 hx0)) h1mα
  have hexp := exp_le_exp.mpr (binomStirlingGap_lt_neg_half_log_two_pi hk hx).le
  rw [exp_binomStirlingGap_eq hk hxk,
    show -1 / 2 * log (2 * π) = -(log (sqrt (2 * π))) by
      rw [log_sqrt (by positivity)]; ring, exp_neg, exp_log (by positivity)] at hexp
  have hpos_rpow : 0 < (2 : ℝ) ^ (x * qaryEntropyBase 2 ((k : ℝ) / x)) := by positivity
  have hpos_sv : 0 < sqrt (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) := sqrt_pos.mpr hvar_pos
  refine ((le_div_iff₀ hpos_sv).mpr ((div_le_iff₀ hpos_rpow).mp hexp)).trans_eq ?_
  rw [show 2 * π * x * ((k : ℝ) / x) * (1 - (k : ℝ) / x) =
    (2 * π) * (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)) by ring,
    sqrt_mul (by positivity) (x * ((k : ℝ) / x) * (1 - (k : ℝ) / x)),
    inv_mul_eq_div, div_div, one_div, inv_mul_eq_div]

/-- **Robbins–Stirling lower bound for integer binomial coefficients** (`1 ≤ k < n`). -/
theorem div_sqrt_eight_mul_rpow_le_natChoose {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    1 / sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
      (2 : ℝ) ^ ((n : ℝ) * qaryEntropyBase 2 ((k : ℝ) / n)) ≤ (n.choose k : ℝ) := by
  have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hkn)
  simpa only [Ring.choose_natCast] using div_sqrt_eight_mul_rpow_le_choose hk hx

/-- **Robbins–Stirling upper bound for integer binomial coefficients** (`1 ≤ k < n`). -/
theorem natChoose_le_div_sqrt_two_pi_mul_rpow {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) ≤
      1 / sqrt (2 * π * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
        (2 : ℝ) ^ ((n : ℝ) * qaryEntropyBase 2 ((k : ℝ) / n)) := by
  have hx : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hkn)
  simpa only [Ring.choose_natCast] using choose_le_div_sqrt_two_pi_mul_rpow hk hx

/-- Elementary multiplicative lower bound `((n : ℝ) / k) ^ k ≤ n.choose k` for `1 ≤ k ≤ n`. -/
theorem div_pow_le_natChoose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (n.choose k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hch : (n.choose k : ℝ) = (∏ j ∈ Finset.range k, ((n : ℝ) - j)) / (∏ j ∈ Finset.range k,
      ((k : ℝ) - j)) := by
    have h1 := ringChoose_real_eq_prod (n : ℝ) k
    have h2 := ringChoose_real_eq_prod (k : ℝ) k
    rw [Ring.choose_natCast] at h1 h2
    rw [Nat.choose_self, Nat.cast_one] at h2
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hfk : (∏ j ∈ Finset.range k, ((k : ℝ) - j)) = (k.factorial : ℝ) := by
      have hm := (eq_div_iff hfac_ne).mp h2
      linarith
    rw [h1, hfk]
  rw [hch, ← Finset.prod_div_distrib]
  have hind : ∀ m : ℕ, m ≤ k →
      ((n : ℝ) / k) ^ m ≤ ∏ j ∈ Finset.range m, (((n : ℝ) - j) / ((k : ℝ) - j)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hj_lt : (m : ℝ) < k := by exact_mod_cast (Nat.lt_of_succ_le hm)
      have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hkm : 0 < (k : ℝ) - m := by linarith
      have hstep : (n : ℝ) / k ≤ ((n : ℝ) - m) / ((k : ℝ) - m) := by
        rw [div_le_div_iff₀ hk0 hkm]; nlinarith
      exact mul_le_mul (ih (Nat.le_of_succ_le hm)) hstep (div_nonneg (Nat.cast_nonneg n) hk0.le)
        (Finset.prod_nonneg fun j hj ↦ div_nonneg
          (by have hj_m := Finset.mem_range.mp hj
              have : (j : ℝ) < k := by exact_mod_cast (by omega : j < k)
              linarith)
          (by have hj_m := Finset.mem_range.mp hj
              have : (j : ℝ) < k := by exact_mod_cast (by omega : j < k)
              linarith))
  exact hind k le_rfl

/-- Elementary multiplicative upper bound `n.choose k ≤ (exp 1 * n / k) ^ k` for `1 ≤ k ≤ n`. -/
theorem natChoose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k := by
  have hn : 1 ≤ n := hk.trans hkn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsingle : (n.choose k : ℝ) * ((k : ℝ) / n) ^ k ≤ (1 + (k : ℝ) / n) ^ n := by
    have hpow := add_pow ((k : ℝ) / n) 1 n
    rw [add_comm] at hpow
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    refine (le_of_eq (by simp [mul_comm])).trans ((Finset.single_le_sum
      (f := fun j ↦ ((k : ℝ) / n) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ))
      (fun j _ ↦ by positivity) hmem).trans_eq hpow.symm)
  have hexp_n : (1 + (k : ℝ) / n) ^ n ≤ exp 1 ^ k := by
    calc
      (1 + (k : ℝ) / n) ^ n ≤ (exp ((k : ℝ) / n)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((k : ℝ) / n)]) n
      _ = exp ((n : ℝ) * ((k : ℝ) / n)) := (exp_nat_mul ((k : ℝ) / n) n).symm
      _ = exp (k : ℝ) := by rw [mul_div_cancel₀ (k : ℝ) hn0.ne']
      _ = exp 1 ^ k := by rw [← exp_nat_mul, mul_one]
  have hprod := hsingle.trans hexp_n
  have hkn_pos : 0 < ((k : ℝ) / n) ^ k := by positivity
  refine ((le_div_iff₀ hkn_pos).mpr hprod).trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hk0.ne', hn0.ne']

/-- Concrete non-vacuity witness at `(n, k) = (4, 2)` verifying the Robbins–Stirling real and
integer binomial bounds and the elementary multiplicative bounds. -/
theorem natChoose_robbins_stirling_four_two :
    (4 : ℝ) * √2 ≤ Ring.choose (4 : ℝ) 2 ∧
      Ring.choose (4 : ℝ) 2 ≤ 16 / sqrt (2 * π) ∧
      ((4 : ℕ).choose 2 : ℝ) = 6 ∧
      (4 : ℝ) ≤ ((4 : ℕ).choose 2 : ℝ) ∧
      ((4 : ℕ).choose 2 : ℝ) ≤ (2 * exp 1) ^ 2 := by
  have hlo := div_sqrt_eight_mul_rpow_le_choose (k := 2) (x := 4) (by omega) (by norm_num)
  have hhi := choose_le_div_sqrt_two_pi_mul_rpow (k := 2) (x := 4) (by omega) (by norm_num)
  have helo := div_pow_le_natChoose (n := 4) (k := 2) (by omega) (by omega)
  have hehi := natChoose_le_exp_mul_div_pow (n := 4) (k := 2) (by omega) (by omega)
  push_cast at hlo hhi helo hehi
  have hhalf : ((2 : ℝ) / 4) = 1 / 2 := by norm_num
  rw [hhalf, qaryEntropyBase_two_half, mul_one,
    show (8 : ℝ) * 4 * (1 / 2) * (1 - 1 / 2) = 8 by norm_num,
    show ((2 : ℝ) ^ (4 : ℝ)) = 16 by norm_num,
    show (8 : ℝ) = 4 * 2 by norm_num, sqrt_mul (by norm_num),
    show sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at hlo
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hlo' : (4 : ℝ) * √2 ≤ Ring.choose (4 : ℝ) 2 := by
    have hid : 1 / (2 * √2) * (16 : ℝ) = 4 * √2 := by
      field_simp [hsqrt2]
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  rw [hhalf, qaryEntropyBase_two_half, mul_one,
    show 2 * π * 4 * (1 / 2) * (1 - 1 / 2) = 2 * π by ring,
    show ((2 : ℝ) ^ (4 : ℝ)) = 16 by norm_num] at hhi
  have hch42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by exact_mod_cast (by decide : (4 : ℕ).choose 2 = 6)
  refine ⟨hlo', hhi.trans_eq (by ring), hch42, by norm_num at helo ⊢; exact helo, ?_⟩
  refine hehi.trans_eq ?_
  ring

end RobbinsStirling

end Real

namespace CodingTheory

open TauCeti

/-! ### Part 3: Hamming ball entropy bounds -/

section HammingBallEntropy

private lemma rpow_qaryEntropyBase_eq_pow_mul_rpow_two {q n k : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) =
      ((q : ℝ) - 1) ^ k * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos two_pos,
    Real.qaryEntropyBase_eq_logb q, Real.qaryEntropyBase_eq_logb 2]
  simp only [Real.logb, Nat.cast_ofNat]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero, zero_sub,
    show Real.log (q : ℝ) * ((n : ℝ) * ((k : ℝ) / n * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)) -
      (k : ℝ) / n * (Real.log ((k : ℝ) / n) / Real.log (q : ℝ)) -
      (1 - (k : ℝ) / n) * (Real.log (1 - (k : ℝ) / n) / Real.log (q : ℝ)))) =
      (k : ℝ) * Real.log ((q : ℝ) - 1) +
        Real.log (2 : ℝ) * ((n : ℝ) * (-((k : ℝ) / n * (Real.log ((k : ℝ) / n) / Real.log 2)) -
          (1 - (k : ℝ) / n) * (Real.log (1 - (k : ℝ) / n) / Real.log 2))) by
      field_simp [hlogq, hlog2, hn0.ne']; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hq1]

/-- **Robbins–Stirling lower entropy bound on Hamming sphere volume** (`2 ≤ q`, `1 ≤ k < n`):
`1 / √(8 * n * (k / n) * (1 - k / n)) * q ^ (n * H_q(k / n)) ≤ V_q^\circ(n, k)`. -/
theorem div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingSphereVolume {q n k : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) ≤
      (hammingSphereVolume q n k : ℝ) := by
  have hn : 1 ≤ n := hk.trans hkn.le
  have hq1_nn : (0 : ℝ) ≤ ((q : ℝ) - 1) ^ k := by
    have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
    positivity
  rw [rpow_qaryEntropyBase_eq_pow_mul_rpow_two hq hn, hammingSphereVolume_def]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hch := Real.div_sqrt_eight_mul_rpow_le_natChoose hk hkn
  have hmul := mul_le_mul_of_nonneg_right hch hq1_nn
  linarith [show 1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
    (((q : ℝ) - 1) ^ k * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / n))) =
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((k : ℝ) / n)) * ((q : ℝ) - 1) ^ k by ring]

/-- **Robbins–Stirling lower entropy bound on Hamming ball volume**: for `2 ≤ q`, `1 ≤ k ≤ n`,
and `k / n ≤ 1 - 1 / q`,
`1 / √(8 * n * (k / n) * (1 - k / n)) * q ^ (n * H_q(k / n)) ≤ V_{q, n, k}`. -/
theorem div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingBallVolume {q n k : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n) (hα : (k : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) ≤
      (hammingBallVolume q n k : ℝ) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt1 : (k : ℝ) / n < 1 :=
    lt_of_le_of_lt hα (by linarith [show 0 < 1 / (q : ℝ) by positivity])
  have hkn_lt : k < n := by exact_mod_cast (div_lt_one hn0).mp hlt1
  refine (div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingSphereVolume hq hk hkn_lt).trans ?_
  exact_mod_cast (by
    rw [hammingBallVolume_eq_sum_hammingSphereVolume]
    exact Finset.single_le_sum (f := fun j ↦ hammingSphereVolume q n j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- **Two-sided Hamming ball entropy sandwich**: for `2 ≤ q`, `1 ≤ k ≤ n`, and `k / n ≤ 1 - 1 / q`,
`1 / √(8 * n * α * (1 - α)) * q ^ (n * H_q(α)) ≤ V_{q, n, k} ≤ q ^ (n * H_q(α))` with
`α = k / n`. -/
theorem hammingBallVolume_entropy_bounds {q n k : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n) (hα : (k : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
        (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) ≤
      (hammingBallVolume q n k : ℝ) ∧
    (hammingBallVolume q n k : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) :=
  ⟨div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingBallVolume hq hk hkn hα,
    hammingBallVolume_le_rpow_qaryEntropyBase hq (hk.trans hkn) hα⟩

/-- Concrete non-vacuity witness at `(q, n, k) = (4, 4, 2)` (`α = 1 / 2 < 3 / 4`) verifying
`hammingBallVolume 4 4 2 = 67` and the two-sided entropy sandwich `36 * √2 ≤ 67 ≤ 144`. -/
theorem hammingBallVolume_entropy_bounds_four_four_two :
    hammingBallVolume 4 4 2 = 67 ∧
      (36 : ℝ) * √2 ≤ (hammingBallVolume 4 4 2 : ℝ) ∧
      (hammingBallVolume 4 4 2 : ℝ) ≤ 144 := by
  obtain ⟨hlo, hhi⟩ := hammingBallVolume_entropy_bounds (q := 4) (n := 4) (k := 2)
    (by omega) (by omega) (by omega) (by norm_num)
  push_cast at hlo hhi
  have hpow : (4 : ℝ) ^ ((4 : ℝ) * Real.qaryEntropyBase 4 ((2 : ℝ) / 4)) = 144 := by
    have h := rpow_qaryEntropyBase_eq_pow_mul_rpow_two (q := 4) (n := 4) (k := 2)
      (by omega) (by omega)
    push_cast at h
    norm_num [Real.qaryEntropyBase_two_half] at h ⊢
    exact h
  rw [hpow] at hlo hhi
  rw [show 8 * (4 : ℝ) * ((2 : ℝ) / 4) * (1 - (2 : ℝ) / 4) = 8 by norm_num,
    show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hlo
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hlo' : (36 : ℝ) * √2 ≤ (hammingBallVolume 4 4 2 : ℝ) := by
    have hid : 1 / (2 * √2) * (144 : ℝ) = 36 * √2 := by
      field_simp [hsqrt2]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hval : hammingBallVolume 4 4 2 = 67 := by
    rw [hammingBallVolume_succ, hammingBallVolume_succ, hammingBallVolume_zero_right,
      hammingSphereVolume_def, hammingSphereVolume_def]
    decide
  exact ⟨hval, hlo', hhi⟩

end HammingBallEntropy

end CodingTheory
