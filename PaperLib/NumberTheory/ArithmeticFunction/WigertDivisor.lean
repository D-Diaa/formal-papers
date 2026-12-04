module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Wigert's Sub-Polynomial Divisor Bound

This module defines the Wigert weight function $W_s(t) = \exp(s \log t / \log \log t)$,
establishes its basic algebraic, monotonicity, and sub-polynomial asymptotic properties, and proves
Wigert's sharp divisor bound $\tau(n) \le C_\zeta \exp(\zeta \log n / \log \log n)$ for every
$\zeta > \log 2$ and all $n \ge 3$ (Wigert 1907; Hardy--Wright Theorem 317) by an elementary
prime-factorization cutoff argument without invoking prime-counting estimates.

## Main declarations

* `Real.wigertWeight`: the Wigert weight function
  `Real.exp (s * Real.log t / Real.log (Real.log t))`.
* `Real.wigertWeight_def`, `Real.wigertWeight_zero_left`, `Real.wigertWeight_pos`,
  `Real.wigertWeight_mul`, `Real.wigertWeight_div`, `Real.wigertWeight_mono_left`,
  `Real.wigertWeight_mono_right`: normalization, positivity, parameter additivity, and monotonicity.
* `Real.tendsto_wigertWeight_div_rpow`, `Real.isLittleO_wigertWeight_rpow`: sub-polynomial growth
  $W_s(t) = o(t^\varepsilon)$ for every $\varepsilon > 0$.
* `Real.exists_antitoneOn_rpow_neg_mul_wigertWeight`: eventual antitonicity of
  $t \mapsto t^{-s} W_\zeta(t)$ on $[T_0, \infty)$ for $s > 0$ and $\zeta \ge 0$.
* `Real.tendsto_wigertWeight_mul_rpow_log_div_wigertWeight_of_lt`,
  `Real.tendsto_wigertWeight_div_wigertWeight_of_lt`: relative exponential decay
  $W_{\zeta_1}(t) (\log t)^p / W_{\zeta_2}(t) \to 0$ whenever $\zeta_1 < \zeta_2$.
* `Nat.eventually_card_divisors_le_wigertWeight`: asymptotic Wigert bound
  `n.divisors.card ≤ Real.wigertWeight ζ n` for all sufficiently large `n` when `Real.log 2 < ζ`.
* `Nat.exists_card_divisors_le_wigertWeight`: uniform Wigert bound
  `n.divisors.card ≤ C * Real.wigertWeight ζ n` for all `n ≥ 3` when `Real.log 2 < ζ`.
* `Nat.card_divisors_twelve`, `Nat.not_exists_card_divisors_le_wigertWeight_zero`: concrete divisor
  evaluation and failure of the bound at exponent `0`.
-/

@[expose] public section

/-! ### The Wigert Weight Function and Its Asymptotics -/

namespace Real

/-- The Wigert weight function $W_s(t) = \exp(s \log t / \log \log t)$ for real parameters
`s` and `t`. -/
noncomputable def wigertWeight (s t : ℝ) : ℝ :=
  Real.exp (s * Real.log t / Real.log (Real.log t))

/-- Definitional unfolding of `Real.wigertWeight`. -/
theorem wigertWeight_def (s t : ℝ) :
    wigertWeight s t = Real.exp (s * Real.log t / Real.log (Real.log t)) :=
  rfl

@[simp]
theorem wigertWeight_zero_left (t : ℝ) : wigertWeight 0 t = 1 := by
  simp [wigertWeight]

/-- The Wigert weight function is strictly positive for all `s, t : ℝ`. -/
theorem wigertWeight_pos (s t : ℝ) : 0 < wigertWeight s t :=
  Real.exp_pos _

/-- Multiplicativity of `Real.wigertWeight` in its first argument:
`wigertWeight s₁ t * wigertWeight s₂ t = wigertWeight (s₁ + s₂) t`. -/
theorem wigertWeight_mul (s₁ s₂ t : ℝ) :
    wigertWeight s₁ t * wigertWeight s₂ t = wigertWeight (s₁ + s₂) t := by
  simp only [wigertWeight, ← Real.exp_add]
  congr 1
  ring

/-- Quotient identity for `Real.wigertWeight` in its first argument:
`wigertWeight s₁ t / wigertWeight s₂ t = wigertWeight (s₁ - s₂) t`. -/
theorem wigertWeight_div (s₁ s₂ t : ℝ) :
    wigertWeight s₁ t / wigertWeight s₂ t = wigertWeight (s₁ - s₂) t := by
  simp only [wigertWeight, ← Real.exp_sub]
  congr 1
  ring

/-- Monotonicity of `Real.wigertWeight` in its exponent parameter for `Real.exp 1 < t`. -/
theorem wigertWeight_mono_left {s₁ s₂ t : ℝ} (ht : Real.exp 1 < t) (hs : s₁ ≤ s₂) :
    wigertWeight s₁ t ≤ wigertWeight s₂ t := by
  have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
  have hlog : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have hlog_pos : 0 < Real.log t := lt_trans zero_lt_one hlog
  have hloglog_pos : 0 < Real.log (Real.log t) := Real.log_pos hlog
  refine Real.exp_le_exp.mpr ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hlog_pos.le) hloglog_pos.le

private lemma hasDerivAt_div_log {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun x : ℝ ↦ x / Real.log x) ((Real.log u - 1) / (Real.log u) ^ 2) u := by
  have hu_ne : u ≠ 0 := (lt_trans zero_lt_one hu).ne'
  have hlog_ne : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h := (hasDerivAt_id' u).fun_div (Real.hasDerivAt_log hu_ne) hlog_ne
  convert h using 1
  field_simp [hu_ne, hlog_ne]

/-- Monotonicity of `Real.wigertWeight s` on `[Real.exp (Real.exp 1), ∞)` when `0 ≤ s`. -/
theorem wigertWeight_mono_right {s t₁ t₂ : ℝ} (hs : 0 ≤ s)
    (ht₁ : Real.exp (Real.exp 1) ≤ t₁) (h : t₁ ≤ t₂) :
    wigertWeight s t₁ ≤ wigertWeight s t₂ := by
  have hmono : MonotoneOn (fun u : ℝ ↦ u / Real.log u) (Set.Ici (Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
    · refine continuousOn_id.div (Real.continuousOn_log.mono ?_) ?_
      · intro u hu
        exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) hu)
      · intro u hu
        have hu1 : 1 < u := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hu
        exact (Real.log_pos hu1).ne'
    · intro u hu
      rw [interior_Ici] at hu
      have hu1 : 1 < u := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hu
      exact (hasDerivAt_div_log hu1).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu1 : 1 < u := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hu
      rw [(hasDerivAt_div_log hu1).deriv]
      have hlog_ge : 1 ≤ Real.log u := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hu.le
      exact div_nonneg (sub_nonneg.mpr hlog_ge) (sq_nonneg _)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (Real.exp_pos _) ht₁
  have hlog₁ : Real.exp 1 ≤ Real.log t₁ := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) ht₁
  have hlog_le : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁_pos h
  have hlog₂ : Real.exp 1 ≤ Real.log t₂ := le_trans hlog₁ hlog_le
  have hdiv : Real.log t₁ / Real.log (Real.log t₁) ≤ Real.log t₂ / Real.log (Real.log t₂) :=
    hmono hlog₁ hlog₂ hlog_le
  refine Real.exp_le_exp.mpr ?_
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hdiv hs

/-- The Wigert weight function grows slower than every positive real power:
`wigertWeight s t / t ^ ε → 0` as `t → ∞` for every `s : ℝ` and `0 < ε`. -/
theorem tendsto_wigertWeight_div_rpow (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun t : ℝ ↦ wigertWeight s t / t ^ ε) Filter.atTop (nhds 0) := by
  have hloglog : Filter.Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ s / Real.log (Real.log t)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hloglog
  have hsub : Filter.Tendsto (fun t : ℝ ↦ s / Real.log (Real.log t) - ε) Filter.atTop
      (nhds (-ε)) := by
    simpa using hdiv.sub (tendsto_const_nhds (x := ε))
  have hexp_arg : Filter.Tendsto
      (fun t : ℝ ↦ Real.log t * (s / Real.log (Real.log t) - ε)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.atTop_mul_neg (neg_lt_zero.mpr hε) Real.tendsto_log_atTop hsub
  have hexp : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (Real.log t * (s / Real.log (Real.log t) - ε)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hexp_arg
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [wigertWeight_def, Real.rpow_def_of_pos ht, ← Real.exp_sub]
  congr 1
  ring

/-- Little-$o$ sub-polynomial growth of the Wigert weight function:
`wigertWeight s =o[Filter.atTop] (fun t ↦ t ^ ε)` for every `s : ℝ` and `0 < ε`. -/
theorem isLittleO_wigertWeight_rpow (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wigertWeight s =o[Filter.atTop] (fun t : ℝ ↦ t ^ ε) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_wigertWeight_div_rpow s hε
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht hzero
    exact absurd hzero (Real.rpow_pos_of_pos ht ε).ne'

/-- Eventual antitonicity of the power-damped Wigert weight `t ↦ t ^ (-s) * wigertWeight ζ t`
on `[T₀, ∞)` for some `T₀ ≥ 3`, whenever `0 < s` and `0 ≤ ζ`. -/
theorem exists_antitoneOn_rpow_neg_mul_wigertWeight {s ζ : ℝ} (hs : 0 < s) (hζ : 0 ≤ ζ) :
    ∃ T₀ : ℝ, 3 ≤ T₀ ∧
      AntitoneOn (fun t : ℝ ↦ t ^ (-s) * wigertWeight ζ t) (Set.Ici T₀) := by
  let M : ℝ := max 1 (ζ / s)
  let U₀ : ℝ := Real.exp M
  let T₀ : ℝ := Real.exp U₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMζ : ζ / s ≤ M := le_max_right _ _
  have hU₀_ge : Real.exp 1 ≤ U₀ := Real.exp_le_exp.mpr hM1
  have hT₀_ge3 : 3 ≤ T₀ := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2' : (2 : ℝ) ≤ U₀ := le_trans h2 hU₀_ge
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact le_trans h3 (Real.exp_le_exp.mpr h2')
  have hanti_u : AntitoneOn (fun u : ℝ ↦ ζ * (u / Real.log u) - s * u) (Set.Ici U₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici U₀) ?_ ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_id.div (Real.continuousOn_log.mono ?_) ?_)).sub
        (continuousOn_const.mul continuousOn_id)
      · intro u hu
        exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos M) hu)
      · intro u hu
        have hu1 : 1 < u :=
          lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one hM1)) hu
        exact (Real.log_pos hu1).ne'
    · intro u hu
      rw [interior_Ici] at hu
      have hu1 : 1 < u :=
        lt_trans (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one hM1)) hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ ζ * (x / Real.log x))
          (ζ * ((Real.log u - 1) / (Real.log u) ^ 2)) u :=
        (hasDerivAt_div_log hu1).const_mul ζ
      have hd2 : HasDerivAt (fun x : ℝ ↦ s * x) (s * 1) u := (hasDerivAt_id u).const_mul s
      exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu1 : 1 < u :=
        lt_trans (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one hM1)) hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ ζ * (x / Real.log x))
          (ζ * ((Real.log u - 1) / (Real.log u) ^ 2)) u :=
        (hasDerivAt_div_log hu1).const_mul ζ
      have hd2 : HasDerivAt (fun x : ℝ ↦ s * x) s u := by
        simpa using (hasDerivAt_id u).const_mul s
      rw [(hd1.fun_sub hd2).deriv]
      have hlog_ge_M : M ≤ Real.log u := by
        rw [← Real.log_exp M]
        exact Real.log_le_log (Real.exp_pos M) hu.le
      have hlog_pos : 0 < Real.log u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hM1) hlog_ge_M
      have hζ_le : ζ ≤ s * Real.log u := by
        have h1 : ζ / s ≤ Real.log u := le_trans hMζ hlog_ge_M
        linarith [(div_le_iff₀ hs).mp h1]
      have hnum : ζ * (Real.log u - 1) ≤ s * (Real.log u) ^ 2 := by
        calc ζ * (Real.log u - 1)
            ≤ ζ * Real.log u := by nlinarith
          _ ≤ (s * Real.log u) * Real.log u :=
              mul_le_mul_of_nonneg_right hζ_le hlog_pos.le
          _ = s * (Real.log u) ^ 2 := by ring
      have hdiv_le : ζ * ((Real.log u - 1) / (Real.log u) ^ 2) ≤ s := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (sq_pos_of_pos hlog_pos)).mpr hnum
      linarith
  refine ⟨T₀, hT₀_ge3, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (Real.exp_pos U₀) ht₁
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos hle
  have hlog₁ : U₀ ≤ Real.log t₁ := by
    rw [← Real.log_exp U₀]
    exact Real.log_le_log (Real.exp_pos U₀) ht₁
  have hlog_le : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁_pos hle
  have hlog₂ : U₀ ≤ Real.log t₂ := le_trans hlog₁ hlog_le
  have hstep := hanti_u hlog₁ hlog₂ hlog_le
  have heq : ∀ t : ℝ, 0 < t →
      t ^ (-s) * wigertWeight ζ t =
        Real.exp (ζ * (Real.log t / Real.log (Real.log t)) - s * Real.log t) := by
    intro t ht
    rw [wigertWeight_def, Real.rpow_def_of_pos ht, ← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [heq t₁ ht₁_pos, heq t₂ ht₂_pos]
  exact Real.exp_le_exp.mpr hstep

/-- Exponential dominance of a larger Wigert weight over a smaller one times any real power of
`Real.log t`: `wigertWeight ζ₁ t * (Real.log t) ^ p / wigertWeight ζ₂ t → 0` as `t → ∞`
whenever `ζ₁ < ζ₂`. -/
theorem tendsto_wigertWeight_mul_rpow_log_div_wigertWeight_of_lt {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ < ζ₂)
    (p : ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ wigertWeight ζ₁ t * (Real.log t) ^ p / wigertWeight ζ₂ t)
      Filter.atTop (nhds 0) := by
  have hlog_sq_div : Filter.Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
  have hlog_div_self : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hlog_div_pos : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhdsWithin 0
      (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlog_div_self, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
    exact div_pos (Real.log_pos hu) (lt_trans zero_lt_one hu)
  have hu_div_log : Filter.Tendsto (fun u : ℝ ↦ u / Real.log u) Filter.atTop Filter.atTop := by
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hlog_div_pos
    exact hinv.congr (fun u ↦ by simp [inv_div])
  have hinner_u : Filter.Tendsto
      (fun u : ℝ ↦ (ζ₁ - ζ₂) + p * ((Real.log u) ^ 2 / u)) Filter.atTop (nhds (ζ₁ - ζ₂)) := by
    simpa using tendsto_const_nhds.add (hlog_sq_div.const_mul p)
  have hexp_u : Filter.Tendsto
      (fun u : ℝ ↦ (u / Real.log u) * ((ζ₁ - ζ₂) + p * ((Real.log u) ^ 2 / u)))
      Filter.atTop Filter.atBot :=
    Filter.Tendsto.atTop_mul_neg (sub_neg.mpr hζ) hu_div_log hinner_u
  have hexp_t : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp ((Real.log t / Real.log (Real.log t)) *
        ((ζ₁ - ζ₂) + p * ((Real.log (Real.log t)) ^ 2 / Real.log t))))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp hexp_u).comp Real.tendsto_log_atTop
  refine hexp_t.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Real.exp (Real.exp 1))] with t ht
  have ht_pos : 0 < t := lt_trans (Real.exp_pos _) ht
  have hlog_gt : Real.exp 1 < Real.log t := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) ht
  have hlog_pos : 0 < Real.log t := lt_trans (Real.exp_pos 1) hlog_gt
  have hlog_gt1 : 1 < Real.log t := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hlog_gt
  have hloglog_pos : 0 < Real.log (Real.log t) := Real.log_pos hlog_gt1
  rw [mul_div_right_comm, wigertWeight_div, wigertWeight_def, Real.rpow_def_of_pos hlog_pos,
    ← Real.exp_add]
  congr 1
  field_simp [hlog_pos.ne', hloglog_pos.ne']

/-- Relative decay of Wigert weights with strictly smaller exponent:
`wigertWeight ζ₁ t / wigertWeight ζ₂ t → 0` as `t → ∞` whenever `ζ₁ < ζ₂`. -/
theorem tendsto_wigertWeight_div_wigertWeight_of_lt {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ < ζ₂) :
    Filter.Tendsto (fun t : ℝ ↦ wigertWeight ζ₁ t / wigertWeight ζ₂ t) Filter.atTop (nhds 0) := by
  simpa using tendsto_wigertWeight_mul_rpow_log_div_wigertWeight_of_lt hζ 0

end Real

/-! ### Wigert's Divisor Bound -/

namespace Nat

private lemma eventually_small_prime_log_bound {α c : ℝ} (hα : α < 1) (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop,
      u ^ α * Real.log (2 * u / Real.log 2) ≤ c * (u / Real.log u) := by
  let r : ℝ := (1 - α) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlog_div : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u ^ r) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hsq : Filter.Tendsto (fun u : ℝ ↦ (Real.log u / u ^ r) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hlog_div.pow 2
  have hsmall := hsq.eventually (gt_mem_nhds (half_pos hc))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hsmall, Filter.eventually_gt_atTop (max (2 / Real.log 2) (Real.exp 1))]
    with u hu_small hu_large
  have hu_gt_div : 2 / Real.log 2 < u := lt_of_le_of_lt (le_max_left _ _) hu_large
  have hu_gt_e : Real.exp 1 < u := lt_of_le_of_lt (le_max_right _ _) hu_large
  have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu_gt_e
  have hu_gt1 : 1 < u := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hu_gt_e
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have h2u_pos : 0 < 2 * u / Real.log 2 := _root_.div_pos (mul_pos zero_lt_two hu_pos) hlog2_pos
  have h2u_lt : 2 * u / Real.log 2 < u ^ 2 := by
    have hmul : 2 / Real.log 2 * u < u * u := mul_lt_mul_of_pos_right hu_gt_div hu_pos
    simpa [div_mul_eq_mul_div, sq] using hmul
  have hlog_le : Real.log (2 * u / Real.log 2) ≤ 2 * Real.log u := by
    have h1 : Real.log (2 * u / Real.log 2) ≤ Real.log (u ^ 2) :=
      Real.log_le_log h2u_pos h2u_lt.le
    simpa [Real.log_pow] using h1
  have hrpow_sq : (u ^ r) ^ 2 = u ^ (1 - α) := by
    rw [← Real.rpow_natCast (u ^ r) 2, ← Real.rpow_mul hu_pos.le]
    congr 1
    dsimp [r]
    ring
  have hsq_le : (Real.log u) ^ 2 / u ^ (1 - α) ≤ c / 2 := by
    rw [div_pow, hrpow_sq] at hu_small
    exact hu_small.le
  have hur_pos : 0 < u ^ (1 - α) := Real.rpow_pos_of_pos hu_pos _
  have h2logsq : 2 * (Real.log u) ^ 2 ≤ c * u ^ (1 - α) := by
    have := (div_le_iff₀ hur_pos).mp hsq_le
    linarith
  have hu_alpha_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
  have hprod_rpow : u ^ (1 - α) * u ^ α = u := by
    rw [← Real.rpow_add hu_pos]
    simp
  calc u ^ α * Real.log (2 * u / Real.log 2)
      ≤ u ^ α * (2 * Real.log u) := mul_le_mul_of_nonneg_left hlog_le hu_alpha_pos.le
    _ = (2 * (Real.log u) ^ 2) * (u ^ α / Real.log u) := by
        field_simp [hlog_u_pos.ne']
    _ ≤ (c * u ^ (1 - α)) * (u ^ α / Real.log u) :=
        mul_le_mul_of_nonneg_right h2logsq (div_nonneg hu_alpha_pos.le hlog_u_pos.le)
    _ = c * (u / Real.log u) := by
        rw [mul_assoc, ← mul_div_assoc, hprod_rpow]

private lemma log_prod_small_primes_le {n : ℕ} (hn3 : 3 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ x),
        ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      x * Real.log (2 * Real.log n / Real.log 2) := by
  classical
  set S := n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ x)
  have hn_pos : 0 < n := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hbase_ge2 : 2 ≤ 2 * Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have hbase_pos : 0 < 2 * Real.log n / Real.log 2 := by linarith
  have hbase_log_nonneg : 0 ≤ Real.log (2 * Real.log n / Real.log 2) :=
    Real.log_nonneg (by linarith)
  have hterm : ∀ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) ≤ 2 * Real.log n / Real.log 2 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have h2pow : (2 : ℕ) ^ (n.factorization p) ≤ n := by
      calc (2 : ℕ) ^ (n.factorization p)
          ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp_prime.two_le _
        _ ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
    have h2pow_real : ((2 : ℝ) ^ (n.factorization p)) ≤ (n : ℝ) := by exact_mod_cast h2pow
    have hvp_log : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow_real
      simpa [Real.log_pow] using h
    have hvp_le : (n.factorization p : ℝ) ≤ Real.log n / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hvp_log
    have hone_le : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
    calc ((n.factorization p + 1 : ℕ) : ℝ)
        = (n.factorization p : ℝ) + 1 := by push_cast; ring
      _ ≤ Real.log n / Real.log 2 + Real.log n / Real.log 2 := _root_.add_le_add hvp_le hone_le
      _ = 2 * Real.log n / Real.log 2 := by ring
  have hprod_pos : 0 < ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) :=
    Finset.prod_pos (fun p _ ↦ by positivity)
  have hprod_le : ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (2 * Real.log n / Real.log 2) ^ S.card := by
    calc ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ _p ∈ S, (2 * Real.log n / Real.log 2) :=
          Finset.prod_le_prod₀ (fun p _ ↦ by positivity) hterm
      _ = (2 * Real.log n / Real.log 2) ^ S.card := by rw [Finset.prod_const]
  have hcard_le : (S.card : ℝ) ≤ x := by
    have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_le_x : (p : ℝ) ≤ x := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_floor hp_le_x⟩
    have hnat : S.card ≤ ⌊x⌋₊ := by
      calc S.card ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_le_card hsub
        _ = ⌊x⌋₊ := by simp
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hx)
  calc Real.log (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ Real.log ((2 * Real.log n / Real.log 2) ^ S.card) :=
        Real.log_le_log hprod_pos hprod_le
    _ = (S.card : ℝ) * Real.log (2 * Real.log n / Real.log 2) := by rw [Real.log_pow]
    _ ≤ x * Real.log (2 * Real.log n / Real.log 2) :=
        mul_le_mul_of_nonneg_right hcard_le hbase_log_nonneg

private lemma log_prod_large_primes_le {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 1 < x) :
    Real.log (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x),
        ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      (Real.log 2 / Real.log x) * Real.log n := by
  classical
  set L := n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x)
  set E : ℕ := ∑ p ∈ L, n.factorization p
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_pos : 0 < ∏ p ∈ L, ((n.factorization p + 1 : ℕ) : ℝ) :=
    Finset.prod_pos (fun p _ ↦ by positivity)
  have hprod_le_two : ∏ p ∈ L, ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by
    calc ∏ p ∈ L, ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ L, (2 : ℝ) ^ (n.factorization p) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) (fun p _ ↦ ?_)
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      _ = (2 : ℝ) ^ E := by rw [Finset.prod_pow_eq_pow_sum]
  have hx_pow_le : x ^ E ≤ (n : ℝ) := by
    have hsub_le : (∏ p ∈ L, p ^ (n.factorization p)) ≤
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hsub_le_n : (∏ p ∈ L, p ^ (n.factorization p)) ≤ n := by
      rwa [← Nat.prod_primeFactors_pow_factorization hn] at hsub_le
    calc x ^ E
        = ∏ p ∈ L, x ^ (n.factorization p) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ L, (p : ℝ) ^ (n.factorization p) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ pow_nonneg hx_pos.le _) (fun p hp ↦ ?_)
          have hxp : x ≤ (p : ℝ) := le_of_not_ge (Finset.mem_filter.mp hp).2
          exact pow_le_pow_left₀ hx_pos.le hxp _
      _ = ((∏ p ∈ L, p ^ (n.factorization p) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (n : ℝ) := by exact_mod_cast hsub_le_n
  have hE_le : (E : ℝ) ≤ Real.log n / Real.log x := by
    have h := Real.log_le_log (pow_pos hx_pos E) hx_pow_le
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hlogx_pos).mpr h
  calc Real.log (∏ p ∈ L, ((n.factorization p + 1 : ℕ) : ℝ))
      ≤ Real.log ((2 : ℝ) ^ E) := Real.log_le_log hprod_pos hprod_le_two
    _ = (E : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (Real.log n / Real.log x) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hE_le hlog2_pos.le
    _ = (Real.log 2 / Real.log x) * Real.log n := by ring

/-- Asymptotic form of Wigert's divisor bound: for every real `ζ > Real.log 2`,
`(n.divisors.card : ℝ) ≤ Real.wigertWeight ζ n` holds for all sufficiently large `n : ℕ`. -/
theorem eventually_card_divisors_le_wigertWeight {ζ : ℝ} (hζ : Real.log 2 < ζ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n.divisors.card : ℝ) ≤ Real.wigertWeight ζ n := by
  classical
  let β : ℝ := (Real.log 2 + ζ) / 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_gt : Real.log 2 < β := by dsimp [β]; linarith
  have hβ_lt : β < ζ := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_trans hlog2_pos hβ_gt
  let α : ℝ := Real.log 2 / β
  have hα_pos : 0 < α := _root_.div_pos hlog2_pos hβ_pos
  have hα_lt : α < 1 := (div_lt_one hβ_pos).mpr hβ_gt
  have hsmall_u := eventually_small_prime_log_bound hα_lt (sub_pos.mpr hβ_lt)
  have hlog_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_nat.eventually hsmall_u,
      hlog_nat.eventually (Filter.eventually_gt_atTop (Real.exp 1)),
      Filter.eventually_ge_atTop (3 : ℕ)] with n hn_small hn_log hn3
  have hn_ne : n ≠ 0 := by omega
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hn_log
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  let x : ℝ := (Real.log (n : ℝ)) ^ α
  have hx_gt1 : 1 < x := Real.one_lt_rpow hlogn_gt1 hα_pos
  have hx_nonneg : 0 ≤ x := le_trans zero_le_one hx_gt1.le
  have hlogx : Real.log x = α * Real.log (Real.log (n : ℝ)) :=
    Real.log_rpow hlogn_pos α
  have hcard_eq : (n.divisors.card : ℝ) =
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ x),
        ((n.factorization p + 1 : ℕ) : ℝ)) *
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x),
        ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [Nat.card_divisors hn_ne, Nat.cast_prod]
    exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ x)
      (fun p ↦ ((n.factorization p + 1 : ℕ) : ℝ))).symm
  have hpos₁ : 0 < ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ x),
      ((n.factorization p + 1 : ℕ) : ℝ) := Finset.prod_pos (fun p _ ↦ by positivity)
  have hpos₂ : 0 < ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x),
      ((n.factorization p + 1 : ℕ) : ℝ) := Finset.prod_pos (fun p _ ↦ by positivity)
  have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
    rw [hcard_eq]
    exact mul_pos hpos₁ hpos₂
  have hsmall_bound := log_prod_small_primes_le hn3 hx_nonneg
  have hlarge_bound := log_prod_large_primes_le hn_ne hx_gt1
  have hlarge_eq : (Real.log 2 / Real.log x) * Real.log (n : ℝ) =
      β * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    rw [hlogx]
    dsimp [α]
    field_simp [hlog2_pos.ne', hβ_pos.ne', hloglogn_pos.ne']
  have hlog_card : Real.log (n.divisors.card : ℝ) ≤
      ζ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    rw [hcard_eq, Real.log_mul hpos₁.ne' hpos₂.ne']
    calc Real.log (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ x),
            ((n.factorization p + 1 : ℕ) : ℝ)) +
          Real.log (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ x),
            ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ x * Real.log (2 * Real.log (n : ℝ) / Real.log 2) +
          (Real.log 2 / Real.log x) * Real.log (n : ℝ) :=
          _root_.add_le_add hsmall_bound hlarge_bound
      _ ≤ (ζ - β) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) +
          β * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
          rw [hlarge_eq]
          dsimp [x]
          exact _root_.add_le_add_left hn_small _
      _ = ζ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring
  rw [← Real.exp_log hcard_pos, Real.wigertWeight_def]
  exact Real.exp_le_exp.mpr hlog_card

/-- Uniform form of Wigert's divisor bound: for every real `ζ > Real.log 2`, there exists a
positive constant `C` such that `(n.divisors.card : ℝ) ≤ C * Real.wigertWeight ζ n` for all
integers `n ≥ 3`. -/
theorem exists_card_divisors_le_wigertWeight {ζ : ℝ} (hζ : Real.log 2 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → (n.divisors.card : ℝ) ≤ C * Real.wigertWeight ζ n := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_card_divisors_le_wigertWeight hζ)
  rcases (Finset.Ico 3 N₀).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    have hn_ge : N₀ ≤ n := by
      by_contra hlt
      have hmem : n ∈ Finset.Ico 3 N₀ := Finset.mem_Ico.mpr ⟨hn, lt_of_not_ge hlt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty n hmem
    simpa using hN₀ n hn_ge
  · let M : ℝ := (Finset.Ico 3 N₀).sup' hne
      (fun k : ℕ ↦ (k.divisors.card : ℝ) / Real.wigertWeight ζ k)
    refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left 1 M), fun n hn ↦ ?_⟩
    by_cases hlt : n < N₀
    · have hmem : n ∈ Finset.Ico 3 N₀ := Finset.mem_Ico.mpr ⟨hn, hlt⟩
      have hdiv_le : (n.divisors.card : ℝ) / Real.wigertWeight ζ n ≤ max 1 M :=
        le_trans (Finset.le_sup' (f := fun k : ℕ ↦ (k.divisors.card : ℝ) / Real.wigertWeight ζ k)
          hmem) (le_max_right 1 M)
      exact (div_le_iff₀ (Real.wigertWeight_pos ζ n)).mp hdiv_le
    · have h1 : (n.divisors.card : ℝ) ≤ Real.wigertWeight ζ n := hN₀ n (le_of_not_gt hlt)
      calc (n.divisors.card : ℝ)
          ≤ 1 * Real.wigertWeight ζ n := by simpa using h1
        _ ≤ max 1 M * Real.wigertWeight ζ n :=
            mul_le_mul_of_nonneg_right (le_max_left 1 M) (Real.wigertWeight_pos ζ n).le

/-- Concrete evaluation witness for the divisor-counting function: `12` has `6` positive divisors
(`1, 2, 3, 4, 6, 12`). -/
theorem card_divisors_twelve : (12 : ℕ).divisors.card = 6 := by
  decide

/-- Failure of a uniform Wigert bound at exponent `0`: since `Real.wigertWeight 0 n = 1` while
`(2 ^ k).divisors.card = k + 1` is unbounded, no constant `C` bounds `(n.divisors.card : ℝ)` by
`C * Real.wigertWeight 0 n` for all `n ≥ 3`. -/
theorem not_exists_card_divisors_le_wigertWeight_zero :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → (n.divisors.card : ℝ) ≤ C * Real.wigertWeight 0 n := by
  rintro ⟨C, hC⟩
  let k : ℕ := max 2 (⌊C⌋₊ + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hpow_ge : 3 ≤ 2 ^ k := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hbound := hC (2 ^ k) hpow_ge
  rw [Real.wigertWeight_zero_left, mul_one, Nat.divisors_prime_pow Nat.prime_two,
    Finset.card_map, Finset.card_range] at hbound
  have hk_gt : C < (k : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one C) (by exact_mod_cast le_max_right 2 (⌊C⌋₊ + 1))
  push_cast at hbound
  linarith

end Nat
