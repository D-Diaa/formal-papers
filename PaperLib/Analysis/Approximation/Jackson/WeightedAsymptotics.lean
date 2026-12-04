module

public import PaperLib.Analysis.Approximation.Jackson.Weighted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tail Estimates, Second-Moment Asymptotics, and Sharp Thresholds for Weighted Jackson Kernels

Complements `PaperLib.Analysis.Approximation.Jackson.Weighted` with:
* Two-sided tail estimates on $[\delta, \pi]$ of exact rate $k^{-(2s - \mu - 1)}$.
* Sharp two-sided second-moment asymptotics
  $\int_0^\pi \sin^2(\theta/2)\,\mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \asymp k^{-2}$
  when $2s > \mu + 3$.
* Critical-threshold logarithmic lower bounds
  $\int_0^\gamma \theta^\beta \mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \gtrsim
  k^{-\beta}\log k$ when $2s = \beta + \mu + 1$, and in particular
  $\int_0^\pi \sin^2(\theta/2)\,\mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \gtrsim
  k^{-2}\log k$ at $2s = \mu + 3$ (governing saturation order).
* Sub-threshold divergence ($2s \le \mu + 3$), sharp moment boundary counterexamples
  ($2s \le \beta + \mu + 1$ and $2s = \mu + 1$), and non-concentration ($2s \le \mu + 2$).

## Main declarations

* `Real.weightedJacksonTailConst`, `Real.integral_weightedJacksonKernel_tail_le`,
  `Real.exists_pos_integral_weightedJacksonKernel_tail_le`,
  `Real.integral_rpow_mul_weightedJacksonKernel_tail_le`,
  `Real.le_integral_weightedJacksonKernel_tail`.
* `Real.le_integral_sin_half_sq_mul_weightedJacksonKernel`,
  `Real.integral_sin_half_sq_mul_weightedJacksonKernel_le`,
  `Real.exists_pos_integral_sin_half_sq_mul_weightedJacksonKernel_bounds`.
* `Real.exists_pos_log_mul_rpow_le_integral_rpow_mul_weightedJacksonKernel`,
  `Real.exists_pos_log_div_sq_le_integral_sin_half_sq_mul_weightedJacksonKernel`.
* `Real.not_exists_weightedJacksonKernel_moment_upper_bound_of_le`,
  `Real.not_exists_weightedJacksonKernel_moment_upper_bound_two_two_two`,
  `Real.not_exists_weightedJacksonKernel_moment_lower_bound_three_two_neg_one`,
  `Real.not_exists_integral_sin_half_sq_mul_weightedJacksonKernel_le`,
  `Real.not_isBigO_integral_sin_half_sq_mul_weightedJacksonKernel`,
  `Real.exists_pos_tail_ge_mul_secondMoment_of_le`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Real

/-! ### Local trigonometric and integrability helpers -/

private lemma sin_nonneg_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2

private lemma sin_half_pos_Ioc {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])

private lemma div_pi_le_sin_half {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) := by
  linarith [Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith),
    show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]

private lemma sin_half_pow_nonneg (k s : ℕ) (θ : ℝ) :
    0 ≤ Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s

private lemma continuous_sin_half_pow (k s : ℕ) :
    Continuous (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ / 2) ^ (2 * s)) :=
  (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).pow _

private lemma rpow_sin_continuousOn {μ : ℝ} (hμ : 0 ≤ μ) :
    ContinuousOn (fun θ : ℝ ↦ Real.sin θ ^ μ) (Icc 0 Real.pi) :=
  (Real.continuous_rpow_const hμ).comp_continuousOn Real.continuous_sin.continuousOn

private lemma sin_half_sq_factor_intervalIntegrable (k s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    IntervalIntegrable
      (fun θ ↦ Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ)
      volume 0 Real.pi :=
  ((((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).continuousOn.mul
    (continuous_weightedJacksonFactor k s).continuousOn).mul
    (rpow_sin_continuousOn hμ)).intervalIntegrable_of_Icc Real.pi_pos.le

private lemma sin_half_sq_kernel_intervalIntegrable (k s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    IntervalIntegrable
      (fun θ ↦ Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ)
      volume 0 Real.pi :=
  ((((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).continuousOn.mul
    (continuous_weightedJacksonKernel k s μ).continuousOn).mul
    (rpow_sin_continuousOn hμ)).intervalIntegrable_of_Icc Real.pi_pos.le

private lemma sq_kernel_intervalIntegrable (k s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    IntervalIntegrable
      (fun θ ↦ θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) volume 0 Real.pi :=
  (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).continuousOn.mul
    (continuous_weightedJacksonKernel k s μ).continuousOn).mul
    (rpow_sin_continuousOn hμ)).intervalIntegrable_of_Icc Real.pi_pos.le

private lemma integral_subinterval_le {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hint : IntervalIntegrable f volume a d) (hnn : ∀ θ ∈ Icc a d, 0 ≤ f θ) :
    ∫ θ in b..c, f θ ≤ ∫ θ in a..d, f θ := by
  have hb := mem_uIcc.mpr (Or.inl ⟨hab, hbc.trans hcd⟩)
  have hc := mem_uIcc.mpr (Or.inl ⟨hab.trans hbc, hcd⟩)
  have h1 := hint.mono_set (uIcc_subset_uIcc_left hb)
  have h2 := hint.mono_set (uIcc_subset_uIcc hb hc)
  have h3 := hint.mono_set (uIcc_subset_uIcc_right hc)
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3).symm
  have hnn1 : 0 ≤ ∫ θ in a..b, f θ :=
    intervalIntegral.integral_nonneg hab fun θ hθ ↦ hnn θ ⟨hθ.1, hθ.2.trans (hbc.trans hcd)⟩
  have hnn3 : 0 ≤ ∫ θ in c..d, f θ :=
    intervalIntegral.integral_nonneg hcd fun θ hθ ↦ hnn θ ⟨(hab.trans hbc).trans hθ.1, hθ.2⟩
  linarith

/-! ### Tail estimates on $[\delta, \pi]$ and sharp second-moment asymptotics -/

/-- Explicit positive tail constant for the $[\delta, \pi]$-mass of `weightedJacksonKernel`. -/
def weightedJacksonTailConst (s : ℕ) (μ δ : ℝ) : ℝ :=
  (Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ)))) / weightedJacksonNormLowerConst s μ

theorem weightedJacksonTailConst_def (s : ℕ) (μ δ : ℝ) :
    weightedJacksonTailConst s μ δ =
      (Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ)))) / weightedJacksonNormLowerConst s μ := by rfl

/-- Positivity of `weightedJacksonTailConst s μ δ` for `0 ≤ μ` and `0 < δ`. -/
theorem weightedJacksonTailConst_pos (s : ℕ) {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ₀ : 0 < δ) :
    0 < weightedJacksonTailConst s μ δ := by
  rw [weightedJacksonTailConst_def]; have := weightedJacksonNormLowerConst_pos s hμ; positivity

/-- Sharp upper bound on the tail integral over $[\delta, \pi]$:
$\int_\delta^\pi \mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \le
C_{s,\mu,\delta} k^{-(2s - \mu - 1)}$. -/
theorem integral_weightedJacksonKernel_tail_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ δ : ℝ}
    (hμ : 0 ≤ μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi) :
    ∫ θ in δ..Real.pi, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      weightedJacksonTailConst s μ δ * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [integral_weightedJacksonKernel_mul_sin_rpow_eq_inv_mul,
    inv_mul_le_iff₀ (weightedJacksonNormConst_pos hk s hμ), weightedJacksonTailConst_def]
  have htail_unnorm : ∫ θ in δ..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ))) := by
    have hle : ∫ θ in δ..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
        ∫ _ in δ..Real.pi, Real.pi ^ (2 * s) * δ ^ (-(2 * (s : ℝ))) := by
      refine intervalIntegral.integral_mono_on hδ₁
        (intervalIntegrable_weightedJacksonFactor_mul_sin_rpow hμ hδ₀.le hδ₁ le_rfl)
        intervalIntegrable_const fun θ hθ ↦ ?_
      have hθ₀ : 0 < θ := lt_of_lt_of_le hδ₀ hθ.1
      have hsin_nn := sin_nonneg_Icc ⟨hθ₀.le, hθ.2⟩
      have hsin_le1 : Real.sin θ ^ μ ≤ 1 :=
        (Real.rpow_le_rpow hsin_nn (Real.sin_le_one θ) hμ).trans_eq (Real.one_rpow μ)
      have hθ_rpow := Real.rpow_le_rpow_of_nonpos hδ₀ hθ.1
        (by linarith [Nat.cast_nonneg (α := ℝ) s] : -(2 * (s : ℝ)) ≤ 0)
      have := Real.rpow_nonneg hsin_nn μ
      calc weightedJacksonFactor k s θ * Real.sin θ ^ μ
          ≤ (Real.pi ^ (2 * s) * θ ^ (-(2 * (s : ℝ)))) * 1 := by
            gcongr; exact weightedJacksonFactor_le_pi_rpow k s hθ₀ hθ.2
        _ ≤ Real.pi ^ (2 * s) * δ ^ (-(2 * (s : ℝ))) := by rw [mul_one]; gcongr
    refine hle.trans ?_; rw [intervalIntegral.integral_const, smul_eq_mul]
    calc (Real.pi - δ) * (Real.pi ^ (2 * s) * δ ^ (-(2 * (s : ℝ))))
        ≤ Real.pi * (Real.pi ^ (2 * s) * δ ^ (-(2 * (s : ℝ)))) := by gcongr; linarith
      _ = Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ))) := by rw [pow_succ]; ring
  have hA_ge := le_weightedJacksonNormConst hk s hμ
  have hL_pos := weightedJacksonNormLowerConst_pos s hμ
  have hc_nn : 0 ≤ (Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ)))) /
      weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) := by positivity
  have hk1 : (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) = 1 := by
    rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
  calc ∫ θ in δ..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ
      ≤ (Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ)))) *
          ((k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1))) := by
        rwa [hk1, mul_one]
    _ = (weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
          ((Real.pi ^ (2 * s + 1) * δ ^ (-(2 * (s : ℝ)))) / weightedJacksonNormLowerConst s μ *
            (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1))) := by field_simp [hL_pos.ne']
    _ ≤ _ := by gcongr

/-- Existential tail decay bound `O_δ(k ^ (-(2s - μ - 1)))` on `[δ, π]`. -/
theorem exists_pos_integral_weightedJacksonKernel_tail_le (s : ℕ) {μ δ : ℝ}
    (hμ : 0 ≤ μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      ∫ θ in δ..Real.pi, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
        C * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) :=
  ⟨weightedJacksonTailConst s μ δ, weightedJacksonTailConst_pos s hμ hδ₀,
    fun _ hk ↦ integral_weightedJacksonKernel_tail_le hk s hμ hδ₀ hδ₁⟩

/-- Weighted tail decay bound on $[\delta, \pi]$ for arbitrary exponent $\beta \in \mathbb{R}$. -/
theorem integral_rpow_mul_weightedJacksonKernel_tail_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.pi) :
    ∫ θ in δ..Real.pi, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      (max (δ ^ β) (Real.pi ^ β) * weightedJacksonTailConst s μ δ) *
        (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) := by
  have hint₁ : IntervalIntegrable
      (fun θ ↦ θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) volume δ Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hδ₁]
    exact ((ContinuousOn.rpow_const continuousOn_id (fun x (hx : x ∈ Icc δ Real.pi) ↦
      Or.inl (lt_of_lt_of_le hδ₀ hx.1).ne')).mul
      (continuous_weightedJacksonKernel k s μ).continuousOn).mul
      ((rpow_sin_continuousOn hμ).mono (Icc_subset_Icc hδ₀.le le_rfl))
  have hint₂ : IntervalIntegrable
      (fun θ ↦ weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) volume δ Real.pi :=
    ((continuous_weightedJacksonKernel k s μ).continuousOn.mul
      ((rpow_sin_continuousOn hμ).mono (Icc_subset_Icc hδ₀.le le_rfl))).intervalIntegrable_of_Icc
      hδ₁
  have hmono : ∫ θ in δ..Real.pi, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      ∫ θ in δ..Real.pi,
        max (δ ^ β) (Real.pi ^ β) * (weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) := by
    refine intervalIntegral.integral_mono_on hδ₁ hint₁ (hint₂.const_mul _) fun θ hθ ↦ ?_
    have hθβ : θ ^ β ≤ max (δ ^ β) (Real.pi ^ β) := by
      rcases le_total 0 β with hβ | hβ
      · exact (Real.rpow_le_rpow (hδ₀.le.trans hθ.1) hθ.2 hβ).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hδ₀ hθ.1 hβ).trans (le_max_left _ _)
    have := weightedJacksonKernel_nonneg k s μ θ
    have := Real.rpow_nonneg (sin_nonneg_Icc ⟨hδ₀.le.trans hθ.1, hθ.2⟩) μ
    rw [← mul_assoc]; gcongr
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans ((mul_le_mul_of_nonneg_left
    (integral_weightedJacksonKernel_tail_le hk s hμ hδ₀ hδ₁)
    (le_trans (Real.rpow_nonneg hδ₀.le β) (le_max_left _ _))).trans_eq (by ring))

private lemma integral_sq_le_pi_sq_mul_sin_half_sq (k s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ θ in (0 : ℝ)..Real.pi, θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      Real.pi ^ 2 * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (sq_kernel_intervalIntegrable k s hμ)
    ((sin_half_sq_kernel_intervalIntegrable k s hμ).const_mul _) fun θ hθ ↦ ?_
  have h1 := pow_le_pow_left₀ (div_nonneg hθ.1 Real.pi_pos.le) (div_pi_le_sin_half hθ.1 hθ.2) 2
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at h1
  have hsq : θ ^ (2 : ℝ) ≤ Real.pi ^ 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ ^ (2 : ℝ) = θ ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast θ 2]; linarith
  have := weightedJacksonKernel_nonneg k s μ θ; have := Real.rpow_nonneg (sin_nonneg_Icc hθ) μ
  calc θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ
      ≤ (Real.pi ^ 2 * Real.sin (θ / 2) ^ 2) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
        gcongr
    _ = Real.pi ^ 2 * (Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) := by
        ring

/-- Sharp lower bound on the $\sin^2(\theta/2)$ second moment for `0 ≤ μ`, `μ + 1 < 2 * s`. -/
theorem le_integral_sin_half_sq_mul_weightedJacksonKernel {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : μ + 1 < 2 * (s : ℝ)) :
    (weightedJacksonMomentLowerConst s μ 2 Real.pi / Real.pi ^ 2) * (k : ℝ) ^ (-(2 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  have hmom := le_integral_rpow_mul_weightedJacksonKernel hk s hμ (β := 2) (by linarith) hs
    Real.pi_pos le_rfl
  have hcmp := integral_sq_le_pi_sq_mul_sin_half_sq k s hμ
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith

/-- Sharp upper bound on the $\sin^2(\theta/2)$ second moment for `0 ≤ μ`, `μ + 3 < 2 * s`. -/
theorem integral_sin_half_sq_mul_weightedJacksonKernel_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : μ + 3 < 2 * (s : ℝ)) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      (weightedJacksonMomentUpperConst s μ 2 / 4) * (k : ℝ) ^ (-(2 : ℝ)) := by
  have hmom := integral_rpow_mul_weightedJacksonKernel_le hk s hμ (β := 2) (by linarith)
    (by linarith) Real.pi_pos le_rfl
  have hmono : ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (1 / 4 : ℝ) * (θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (sin_half_sq_kernel_intervalIntegrable k s hμ)
      ((sq_kernel_intervalIntegrable k s hμ).const_mul _) fun θ hθ ↦ ?_
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos] : θ / 2 ≤ Real.pi)
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (1 / 4 : ℝ) * θ ^ (2 : ℝ) := by
      rw [show θ ^ (2 : ℝ) = θ ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast θ 2]
      linarith [pow_le_pow_left₀ hsin_nn (Real.sin_le (by linarith [hθ.1])) 2]
    have := weightedJacksonKernel_nonneg k s μ θ; have := Real.rpow_nonneg (sin_nonneg_Icc hθ) μ
    calc Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ
        ≤ ((1 / 4 : ℝ) * θ ^ (2 : ℝ)) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by gcongr
      _ = (1 / 4 : ℝ) * (θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) := by ring
  rw [intervalIntegral.integral_const_mul] at hmono; linarith

/-- Sharp two-sided $\Theta(k^{-2})$ asymptotics for the $\sin^2(\theta/2)$ second moment when
`0 ≤ μ` and `μ + 3 < 2 * s`. -/
theorem exists_pos_integral_sin_half_sq_mul_weightedJacksonKernel_bounds (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : μ + 3 < 2 * (s : ℝ)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (-(2 : ℝ)) ≤
          ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ∧
        ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
          c₂ * (k : ℝ) ^ (-(2 : ℝ)) :=
  ⟨weightedJacksonMomentLowerConst s μ 2 Real.pi / Real.pi ^ 2,
    div_pos (weightedJacksonMomentLowerConst_pos s hμ (by linarith) (by linarith) Real.pi_pos)
      (sq_pos_of_pos Real.pi_pos),
    weightedJacksonMomentUpperConst s μ 2 / 4,
    div_pos (weightedJacksonMomentUpperConst_pos s hμ (by linarith) (by linarith)) (by norm_num),
    fun _ hk ↦ ⟨le_integral_sin_half_sq_mul_weightedJacksonKernel hk s hμ (by linarith),
      integral_sin_half_sq_mul_weightedJacksonKernel_le hk s hμ hs⟩⟩

/-! ### Periodic sine-power lower bounds and tail lower bound -/

private lemma integral_sin_half_pow_period_ge (k s m : ℕ) (hk : 1 ≤ k) :
    (1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ)) ≤
      ∫ θ in (2 * (m : ℝ) * Real.pi / (k : ℝ))..(2 * ((m : ℝ) + 1) * Real.pi / (k : ℝ)),
        Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set l : ℝ := 2 * (m : ℝ) * Real.pi / (k : ℝ)
  set a : ℝ := (2 * (m : ℝ) + 1 / 2) * Real.pi / (k : ℝ)
  set b : ℝ := (2 * (m : ℝ) + 3 / 2) * Real.pi / (k : ℝ)
  set r : ℝ := 2 * ((m : ℝ) + 1) * Real.pi / (k : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk_pos.le
  have h1 := integral_subinterval_le
    (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk_pos.le : l ≤ a) hab
    (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk_pos.le : b ≤ r)
    ((continuous_sin_half_pow k s).intervalIntegrable l r (μ := volume))
    fun _ _ ↦ sin_half_pow_nonneg k s _
  have h2 : ∫ _ in a..b, (1 / 2 : ℝ) ^ (2 * s) ≤
      ∫ θ in a..b, Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((continuous_sin_half_pow k s).intervalIntegrable a b (μ := volume)) fun θ hθ ↦ ?_
    have harg1 : (m : ℝ) * Real.pi + Real.pi / 4 ≤ (k : ℝ) * θ / 2 := by
      have := (div_le_iff₀ hk_pos).mp hθ.1; linarith
    have harg2 : (k : ℝ) * θ / 2 ≤ (m : ℝ) * Real.pi + 3 * Real.pi / 4 := by
      have := (le_div_iff₀ hk_pos).mp hθ.2; linarith
    set u : ℝ := (k : ℝ) * θ / 2 - (m : ℝ) * Real.pi
    have hsin_eq : |Real.sin ((k : ℝ) * θ / 2)| = |Real.sin u| := by
      rw [show (k : ℝ) * θ / 2 = u + (m : ℝ) * Real.pi by simp only [u]; ring,
        Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsin_ge : 1 / 2 ≤ |Real.sin u| := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by simp only [u]; linarith [Real.pi_pos]) (by simp only [u]; linarith [Real.pi_pos]))]
      by_cases hu : u ≤ Real.pi / 2
      · exact (by field_simp; ring : (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4)).trans_le <|
          (mul_le_mul_of_nonneg_left (by simp only [u]; linarith) (by positivity)).trans
            (Real.mul_le_sin (by simp only [u]; linarith [Real.pi_pos]) hu)
      · push Not at hu
        exact (by field_simp; ring : (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4)).trans_le <|
          (mul_le_mul_of_nonneg_left (by simp only [u]; linarith) (by positivity)).trans <|
            (Real.mul_le_sin (by simp only [u]; linarith [Real.pi_pos]) (by linarith)).trans_eq
              (Real.sin_pi_sub u)
    rw [pow_mul, pow_mul, ← sq_abs (Real.sin ((k : ℝ) * θ / 2)), hsin_eq]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hsin_ge 2) s
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show b - a = Real.pi / (k : ℝ) by simp only [a, b]; field_simp; ring, one_div_pow] at h2
  linarith

private lemma integral_sin_half_pow_Icc_ge {a b : ℝ} {k s : ℕ} (hk : 1 ≤ k)
    (ha : 0 ≤ a) (hab : 6 * Real.pi / (k : ℝ) ≤ b - a) :
    (b - a) / (6 * (2 : ℝ) ^ (2 * s)) ≤
      ∫ θ in a..b, Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hab_pos : 0 < b - a := lt_of_lt_of_le (by positivity) hab
  have hb_nn : 0 ≤ b := by linarith
  set m₀ : ℕ := Nat.ceil (a * (k : ℝ) / (2 * Real.pi))
  set m₁ : ℕ := Nat.floor (b * (k : ℝ) / (2 * Real.pi))
  have hm₀_ge : a ≤ 2 * (m₀ : ℝ) * Real.pi / (k : ℝ) := by
    have h := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (a * (k : ℝ) / (2 * Real.pi)))
    rw [le_div_iff₀ hk_pos]; linarith
  have hm₁_le : 2 * (m₁ : ℝ) * Real.pi / (k : ℝ) ≤ b := by
    have h := (le_div_iff₀ (by positivity)).mp
      (Nat.floor_le (by positivity : 0 ≤ b * (k : ℝ) / (2 * Real.pi)))
    rw [div_le_iff₀ hk_pos]; linarith
  have hX_ge : 3 ≤ (b - a) * (k : ℝ) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ hk_pos).mp hab; linarith
  have hdiff_ge : (b - a) * (k : ℝ) / (6 * Real.pi) ≤ (m₁ : ℝ) - (m₀ : ℝ) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (k : ℝ) / (2 * Real.pi))
    have := Nat.lt_floor_add_one (b * (k : ℝ) / (2 * Real.pi))
    linarith [show (b - a) * (k : ℝ) / (2 * Real.pi) =
        b * (k : ℝ) / (2 * Real.pi) - a * (k : ℝ) / (2 * Real.pi) by ring,
      show (b - a) * (k : ℝ) / (6 * Real.pi) = ((b - a) * (k : ℝ) / (2 * Real.pi)) / 3 by ring]
  have hm_le : m₀ ≤ m₁ := by
    have : (0 : ℝ) < (m₁ : ℝ) - (m₀ : ℝ) := lt_of_lt_of_le (by positivity) hdiff_ge
    exact_mod_cast (show (m₀ : ℝ) ≤ (m₁ : ℝ) by linarith)
  set g : ℕ → ℝ := fun m ↦ 2 * (m : ℝ) * Real.pi / (k : ℝ)
  have hsub := integral_subinterval_le hm₀_ge
    (div_le_div_of_nonneg_right
      (by have : (m₀ : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr hm_le; nlinarith [Real.pi_pos]) hk_pos.le :
      g m₀ ≤ g m₁)
    hm₁_le ((continuous_sin_half_pow k s).intervalIntegrable a b (μ := volume))
    fun _ _ ↦ sin_half_pow_nonneg k s _
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals_Ico (a := g)
    (f := fun θ ↦ Real.sin ((k : ℝ) * θ / 2) ^ (2 * s)) hm_le fun _ _ ↦
    (continuous_sin_half_pow k s).intervalIntegrable _ _ (μ := volume)).symm
  have hsum_ge : ∑ _m ∈ Finset.Ico m₀ m₁, (1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ)) ≤
      ∑ m ∈ Finset.Ico m₀ m₁, ∫ θ in g m..g (m + 1), Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) :=
    Finset.sum_le_sum fun m _ ↦ by
      simpa [g, Nat.cast_add, Nat.cast_one] using integral_sin_half_pow_period_ge k s m hk
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm_le] at hsum_ge
  calc (b - a) / (6 * (2 : ℝ) ^ (2 * s))
      = ((b - a) * (k : ℝ) / (6 * Real.pi)) * ((1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ))) := by
        field_simp [hk_pos.ne', Real.pi_pos.ne']
    _ ≤ ((m₁ : ℝ) - (m₀ : ℝ)) * ((1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ))) := by gcongr
    _ ≤ ∫ θ in g m₀..g m₁, Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by rwa [← hsum] at hsum_ge
    _ ≤ ∫ θ in a..b, Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := hsub

private lemma min_sin_le_sin {a b θ : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hθ : θ ∈ Icc a b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin θ := by
  by_cases hθ_mid : θ ≤ Real.pi / 2
  · exact (min_le_left _ _).trans (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [hθ.1]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], hθ_mid⟩ hθ.1)
  · push Not at hθ_mid; rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub θ]
    exact (min_le_right _ _).trans (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [hθ.2]⟩
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩ (by linarith [hθ.2]))

private lemma unnorm_Icc_lower_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k → 6 * Real.pi / (k : ℝ) ≤ b - a →
      c ≤ ∫ θ in a..b, weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
  set m_sin : ℝ := min (Real.sin a) (Real.sin b)
  have hm_pos : 0 < m_sin := lt_min (Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb))
    (Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb)
  refine ⟨m_sin ^ μ * ((b - a) / (6 * (2 : ℝ) ^ (2 * s))),
    by have : 0 < b - a := sub_pos.mpr hab; positivity, fun k hk hk_gap ↦ ?_⟩
  have hmono : ∫ θ in a..b, m_sin ^ μ * Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) ≤
      ∫ θ in a..b, weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
    refine intervalIntegral.integral_mono_on hab.le
      (((continuous_sin_half_pow k s).intervalIntegrable a b (μ := volume)).const_mul _)
      (intervalIntegrable_weightedJacksonFactor_mul_sin_rpow hμ ha.le hab.le hb.le) fun θ hθ ↦ ?_
    have hsin_half_pos := sin_half_pos_Ioc ⟨lt_of_lt_of_le ha hθ.1, (lt_of_le_of_lt hθ.2 hb).le⟩
    have hfac_ge : Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) ≤ weightedJacksonFactor k s θ := by
      rw [weightedJacksonFactor_eq_div_pow k s hsin_half_pos.ne', div_pow,
        le_div_iff₀ (pow_pos hsin_half_pos _)]
      have hden_le : Real.sin (θ / 2) ^ (2 * s) ≤ 1 := by
        simpa using pow_le_pow_left₀ hsin_half_pos.le (Real.sin_le_one _) (2 * s)
      nlinarith [sin_half_pow_nonneg k s θ]
    have hsin_rpow := Real.rpow_le_rpow hm_pos.le (min_sin_le_sin ha.le hb.le hθ) hμ
    have := weightedJacksonFactor_nonneg k s θ
    calc m_sin ^ μ * Real.sin ((k : ℝ) * θ / 2) ^ (2 * s)
        = Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) * m_sin ^ μ := mul_comm _ _
      _ ≤ weightedJacksonFactor k s θ * Real.sin θ ^ μ := by gcongr
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left (integral_sin_half_pow_Icc_ge hk ha.le hk_gap)
    (by positivity)).trans hmono

/-- Lower bound on the tail integral over `[δ, π]` whenever `0 < δ < π` and `μ + 1 < 2 * s`,
matching the upper decay rate `k ^ (-(2s - μ - 1))`. -/
theorem le_integral_weightedJacksonKernel_tail (s : ℕ) {μ δ : ℝ} (hμ : 0 ≤ μ)
    (hs : μ + 1 < 2 * (s : ℝ)) (hδ₀ : 0 < δ) (hδ₁ : δ < Real.pi) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) ≤
        ∫ θ in δ..Real.pi, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  set b : ℝ := (δ + Real.pi) / 2
  have hδb : δ < b := by simp only [b]; linarith
  have hb_lt : b < Real.pi := by simp only [b]; linarith
  rcases unnorm_Icc_lower_bound hδ₀ hδb hb_lt s hμ with ⟨c₀, hc₀, hlow⟩
  have hU_pos := weightedJacksonNormUpperConst_pos s hμ hs
  refine ⟨c₀ / weightedJacksonNormUpperConst s μ, div_pos hc₀ hU_pos,
    max 1 (Nat.ceil (6 * Real.pi / (b - δ))), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_gap : 6 * Real.pi / (k : ℝ) ≤ b - δ := by
    have h1 := (div_le_iff₀ (sub_pos.mpr hδb)).mp <|
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    rw [div_le_iff₀ hk_pos]; linarith
  have hunnorm : c₀ ≤ ∫ θ in δ..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ :=
    (hlow k hk1 hk_gap).trans (integral_subinterval_le le_rfl hδb.le hb_lt.le
      (intervalIntegrable_weightedJacksonFactor_mul_sin_rpow hμ hδ₀.le hδ₁.le le_rfl)
      fun θ hθ ↦ mul_nonneg (weightedJacksonFactor_nonneg k s θ)
        (Real.rpow_nonneg (sin_nonneg_Icc ⟨hδ₀.le.trans hθ.1, hθ.2⟩) _))
  rw [integral_weightedJacksonKernel_mul_sin_rpow_eq_inv_mul,
    le_inv_mul_iff₀ (weightedJacksonNormConst_pos hk1 s hμ)]
  have hA_le := weightedJacksonNormConst_le hk1 s hμ hs
  have hk1_eq : (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) = 1 := by
    rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
  have hc_nn : 0 ≤ c₀ / weightedJacksonNormUpperConst s μ *
      (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)) := by positivity
  calc weightedJacksonNormConst k s μ *
          (c₀ / weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1)))
      ≤ (weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
          (c₀ / weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1))) := by
        gcongr
    _ = c₀ * ((k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-(2 * (s : ℝ) - μ - 1))) := by
        field_simp [hU_pos.ne']
    _ ≤ _ := by rwa [hk1_eq, mul_one]

/-! ### Critical-threshold logarithmic lower bounds and boundary counterexamples -/

private lemma log_le_sum_inv_Ico (M : ℕ) :
    Real.log (((M : ℝ) + 2) / 2) ≤ ∑ m ∈ Finset.Ico 1 (M + 1), ((m : ℝ) + 1)⁻¹ := by
  have hint_step : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
      ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 1) := fun m ↦
    (show ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc ((m : ℝ) + 1) (((m + 1 : ℕ) : ℝ) + 1)) from
      continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le (by positivity) hx.1).ne'
    ).intervalIntegrable_of_Icc (by push_cast; linarith)
  have hsum : ∑ m ∈ Finset.Ico 1 (M + 1), ∫ x in ((m : ℝ) + 1)..(((m + 1 : ℕ) : ℝ) + 1), x⁻¹ =
      ∫ x in (2 : ℝ)..((M : ℝ) + 2), x⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using
      intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun m : ℕ ↦ (m : ℝ) + 1)
        (f := fun x : ℝ ↦ x⁻¹) (μ := volume) (by omega : 1 ≤ M + 1) (fun m _ ↦ hint_step m)
  rw [← integral_inv_of_pos (by norm_num) (by positivity), ← hsum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  simpa [intervalIntegral.integral_const, smul_eq_mul,
    show (((m + 1 : ℕ) : ℝ) + 1 - ((m : ℝ) + 1)) = 1 by push_cast; ring] using
    intervalIntegral.integral_mono_on (by push_cast; linarith) (hint_step m)
      intervalIntegrable_const fun x hx ↦ inv_anti₀ (by positivity) hx.1

private lemma unnorm_moment_log_lower_of_eq {s : ℕ} {μ β γ : ℝ} (hμ : 0 ≤ μ)
    (hβ : -(μ + 1) < β) (hs : 2 * (s : ℝ) = β + μ + 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∃ c > 0, ∃ c' > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * Real.log (c' * (k : ℝ)) ≤
        ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
  set L : ℝ := min γ (Real.pi / 2)
  have hL_pos : 0 < L := lt_min hγ₀ (half_pos Real.pi_pos)
  set c : ℝ := (2 / Real.pi) ^ μ / 2; set c' : ℝ := L / (4 * Real.pi)
  refine ⟨c, by positivity, c', by positivity, max 4 (Nat.ceil (8 * Real.pi / L)), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hkL : 8 * Real.pi ≤ L * (k : ℝ) := by
    have := (div_le_iff₀ hL_pos).mp <|
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    linarith
  set M : ℕ := Nat.floor (L * (k : ℝ) / (2 * Real.pi)) - 1
  have hfl_ge : 4 ≤ Nat.floor (L * (k : ℝ) / (2 * Real.pi)) := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]; push_cast; linarith
  set g : ℕ → ℝ := fun m ↦ 2 * (m : ℝ) * Real.pi / (k : ℝ)
  have hg_mono : ∀ {a b : ℕ}, a ≤ b → g a ≤ g b := fun {a b} hab ↦
    div_le_div_of_nonneg_right
      (by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; nlinarith [Real.pi_pos]) hk_pos.le
  have hgM_le_L : g (M + 1) ≤ L := by
    have hfl := (le_div_iff₀ (by positivity)).mp
      (Nat.floor_le (by positivity : 0 ≤ L * (k : ℝ) / (2 * Real.pi)))
    have hcast : ((M + 1 : ℕ) : ℝ) = (Nat.floor (L * (k : ℝ) / (2 * Real.pi)) : ℝ) := by
      exact_mod_cast (show M + 1 = Nat.floor (L * (k : ℝ) / (2 * Real.pi)) by omega)
    simp only [g, hcast]; rw [div_le_iff₀ hk_pos]; linarith
  have hM_add_gt : L * (k : ℝ) / (2 * Real.pi) ≤ (M : ℝ) + 2 := by
    rw [show (M : ℝ) + 2 = (Nat.floor (L * (k : ℝ) / (2 * Real.pi)) : ℝ) + 1 by
      exact_mod_cast (show M + 2 = Nat.floor (L * (k : ℝ) / (2 * Real.pi)) + 1 by omega)]
    exact (Nat.lt_floor_add_one _).le
  have hint_full :=
    intervalIntegrable_rpow_mul_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s)
      hμ hβ hγ₀.le hγ₁
  have hgM_le_γ : g (M + 1) ≤ γ := hgM_le_L.trans (min_le_left _ _)
  have hrestrict := integral_subinterval_le (by simp only [g]; positivity : 0 ≤ g 1)
    (hg_mono (by omega : 1 ≤ M + 1)) hgM_le_γ hint_full fun θ hθ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.1 _) (weightedJacksonFactor_nonneg k s θ))
        (Real.rpow_nonneg (sin_nonneg_Icc ⟨hθ.1, hθ.2.trans hγ₁⟩) _)
  have hsum_eq := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := g)
    (f := fun θ ↦ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ) (by omega : 1 ≤ M + 1)
    fun m hm ↦ by
      have hm2 : m + 1 ≤ M + 1 := hm.2
      exact hint_full.mono_set (uIcc_subset_uIcc
        (mem_uIcc.mpr (Or.inl ⟨by simp only [g]; positivity,
          (hg_mono (by omega : m ≤ M + 1)).trans hgM_le_γ⟩))
        (mem_uIcc.mpr (Or.inl ⟨by simp only [g]; positivity, (hg_mono hm2).trans hgM_le_γ⟩)))
  have hsum_low : c * ∑ m ∈ Finset.Ico 1 (M + 1), ((m : ℝ) + 1)⁻¹ ≤
      ∑ m ∈ Finset.Ico 1 (M + 1),
        ∫ θ in g m..g (m + 1), θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hgm_pos : 0 < g m := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1; simp only [g]; positivity
    have hgm_le : g m ≤ g (m + 1) := hg_mono (by omega)
    have hgm1_le_L : g (m + 1) ≤ L := (hg_mono (Finset.mem_Ico.mp hm).2).trans hgM_le_L
    have hmono : ∫ θ in g m..g (m + 1),
          ((2 / Real.pi) ^ μ * (2 : ℝ) ^ (2 * s) * (g (m + 1))⁻¹) *
            Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) ≤
        ∫ θ in g m..g (m + 1), θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
      refine intervalIntegral.integral_mono_on hgm_le
        (((continuous_sin_half_pow k s).intervalIntegrable _ _ (μ := volume)).const_mul _)
        (hint_full.mono_set (uIcc_subset_uIcc
          (mem_uIcc.mpr (Or.inl ⟨hgm_pos.le, (hgm_le.trans hgm1_le_L).trans (min_le_left _ _)⟩))
          (mem_uIcc.mpr (Or.inl ⟨hgm_pos.le.trans hgm_le, hgm1_le_L.trans (min_le_left _ _)⟩))))
        fun θ hθ ↦ ?_
      have hθ₀ : 0 < θ := lt_of_lt_of_le hgm_pos hθ.1
      have hθ_le_pi2 : θ ≤ Real.pi / 2 := (hθ.2.trans hgm1_le_L).trans (min_le_right _ _)
      have hsin_half_pos := sin_half_pos_Ioc ⟨hθ₀, by linarith [Real.pi_pos]⟩
      have hfac_ge : (2 / θ) ^ (2 * s) * Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) ≤
          weightedJacksonFactor k s θ := by
        have hinv : (2 / θ) ^ (2 * s) ≤ (Real.sin (θ / 2) ^ (2 * s))⁻¹ := by
          rw [show (2 / θ) ^ (2 * s) = ((θ / 2) ^ (2 * s))⁻¹ by rw [← inv_pow, inv_div]]
          exact inv_anti₀ (pow_pos hsin_half_pos _)
            (pow_le_pow_left₀ hsin_half_pos.le (Real.sin_le (by linarith)) (2 * s))
        rw [weightedJacksonFactor_eq_div_pow k s hsin_half_pos.ne']
        exact (mul_le_mul_of_nonneg_right hinv (sin_half_pow_nonneg k s θ)).trans_eq
          (by rw [div_pow, mul_comm, ← div_eq_mul_inv])
      have hsin_ge : (2 / Real.pi) ^ μ * θ ^ μ ≤ Real.sin θ ^ μ := by
        rw [← Real.mul_rpow (by positivity) hθ₀.le]
        exact Real.rpow_le_rpow (by positivity) (Real.mul_le_sin hθ₀.le hθ_le_pi2) hμ
      have hθ_comb : θ ^ β * (2 / θ) ^ (2 * s) * θ ^ μ = (2 : ℝ) ^ (2 * s) * θ⁻¹ := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast θ (2 * s), ← Real.rpow_neg hθ₀.le,
          show θ ^ β * ((2 : ℝ) ^ (2 * s) * θ ^ (-((2 * s : ℕ) : ℝ))) * θ ^ μ =
            (2 : ℝ) ^ (2 * s) * (θ ^ β * θ ^ μ * θ ^ (-((2 * s : ℕ) : ℝ))) by ring,
          ← Real.rpow_add hθ₀, ← Real.rpow_add hθ₀,
          show β + μ + -((2 * s : ℕ) : ℝ) = -1 by push_cast; linarith, Real.rpow_neg_one]
      have := Real.rpow_nonneg hθ₀.le β; have := weightedJacksonFactor_nonneg k s θ
      have := sin_half_pow_nonneg k s θ
      calc ((2 / Real.pi) ^ μ * (2 : ℝ) ^ (2 * s) * (g (m + 1))⁻¹) *
              Real.sin ((k : ℝ) * θ / 2) ^ (2 * s)
          ≤ ((2 / Real.pi) ^ μ * (2 : ℝ) ^ (2 * s) * θ⁻¹) *
              Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by gcongr; exact hθ.2
        _ = (2 / Real.pi) ^ μ * ((2 : ℝ) ^ (2 * s) * θ⁻¹) *
              Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by ring
        _ = θ ^ β * ((2 / θ) ^ (2 * s) * Real.sin ((k : ℝ) * θ / 2) ^ (2 * s)) *
              ((2 / Real.pi) ^ μ * θ ^ μ) := by rw [← hθ_comb]; ring
        _ ≤ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by gcongr
    rw [intervalIntegral.integral_const_mul] at hmono
    have hper' : (1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ)) ≤
        ∫ θ in g m..g (m + 1), Real.sin ((k : ℝ) * θ / 2) ^ (2 * s) := by
      simpa [g, Nat.cast_add, Nat.cast_one] using integral_sin_half_pow_period_ge k s m hk1
    have hconst_simp : ((2 / Real.pi) ^ μ * (2 : ℝ) ^ (2 * s) * (g (m + 1))⁻¹) *
        ((1 / (2 : ℝ) ^ (2 * s)) * (Real.pi / (k : ℝ))) = c * ((m : ℝ) + 1)⁻¹ := by
      simp only [c, g, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hk_pos.ne', Real.pi_pos.ne', this.ne']
    exact (by rw [← hconst_simp]; gcongr : c * ((m : ℝ) + 1)⁻¹ ≤ _).trans hmono
  have hlog_le : Real.log (c' * (k : ℝ)) ≤ Real.log (((M : ℝ) + 2) / 2) :=
    Real.log_le_log (by positivity)
      (by rw [show c' * (k : ℝ) = (L * (k : ℝ) / (2 * Real.pi)) / 2 by simp only [c']; ring]
          linarith [hM_add_gt])
  calc c * Real.log (c' * (k : ℝ))
      ≤ c * ∑ m ∈ Finset.Ico 1 (M + 1), ((m : ℝ) + 1)⁻¹ := by
        gcongr; exact hlog_le.trans (log_le_sum_inv_Ico M)
    _ ≤ ∫ θ in g 1..g (M + 1), θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
        rwa [hsum_eq] at hsum_low
    _ ≤ ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := hrestrict

/-- Logarithmic lower bound on the normalized $\beta$-moment at the critical threshold
`2 * s = β + μ + 1` (with `0 ≤ μ`, `0 < β`, `0 < γ ≤ π`):
$\int_0^\gamma \theta^\beta \mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \ge
c\,k^{-\beta}\log k$ for all sufficiently large $k$. -/
theorem exists_pos_log_mul_rpow_le_integral_rpow_mul_weightedJacksonKernel (s : ℕ) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 < β) (hs : 2 * (s : ℝ) = β + μ + 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (Real.log (k : ℝ) * (k : ℝ) ^ (-β)) ≤
        ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  have hs_low : μ + 1 < 2 * (s : ℝ) := by linarith
  have hU_pos := weightedJacksonNormUpperConst_pos s hμ hs_low
  rcases unnorm_moment_log_lower_of_eq hμ (by linarith) hs hγ₀ hγ₁ with
    ⟨c₀, hc₀, c', hc', K, hlow⟩
  refine ⟨c₀ / (2 * weightedJacksonNormUpperConst s μ), by positivity,
    max (max 2 K) (Nat.ceil ((c' ^ 2)⁻¹)), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk1 : 1 ≤ k := by omega
  have hkK : K ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hlog_half : Real.log (k : ℝ) / 2 ≤ Real.log (c' * (k : ℝ)) := by
    have hinv : (c' ^ 2)⁻¹ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    have hmul : 1 ≤ c' ^ 2 * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinv (sq_pos_of_pos hc').le
      rwa [mul_inv_cancel₀ (sq_pos_of_pos hc').ne'] at this
    have hsq : (k : ℝ) ≤ (c' * (k : ℝ)) ^ 2 := by nlinarith
    have hlog := Real.log_le_log hk_pos hsq
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  rw [integral_mul_weightedJacksonKernel_mul_sin_rpow,
    le_inv_mul_iff₀ (weightedJacksonNormConst_pos hk1 s hμ)]
  have hA_le := weightedJacksonNormConst_le hk1 s hμ hs_low
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge_one
  have hrhs_nn : 0 ≤ c₀ / (2 * weightedJacksonNormUpperConst s μ) *
      (Real.log (k : ℝ) * (k : ℝ) ^ (-β)) := by positivity
  have hk_cancel : (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-β) = 1 := by
    rw [← Real.rpow_add hk_pos, show 2 * (s : ℝ) - μ - 1 + -β = 0 by linarith, Real.rpow_zero]
  calc weightedJacksonNormConst k s μ *
          (c₀ / (2 * weightedJacksonNormUpperConst s μ) * (Real.log (k : ℝ) * (k : ℝ) ^ (-β)))
      ≤ (weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
          (c₀ / (2 * weightedJacksonNormUpperConst s μ) * (Real.log (k : ℝ) * (k : ℝ) ^ (-β))) := by
        gcongr
    _ = c₀ * (Real.log (k : ℝ) / 2) * ((k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-β)) := by
        field_simp [hU_pos.ne']
    _ = c₀ * (Real.log (k : ℝ) / 2) := by rw [hk_cancel, mul_one]
    _ ≤ c₀ * Real.log (c' * (k : ℝ)) := by gcongr
    _ ≤ ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := hlow k hkK

/-- Logarithmic lower bound on the $\sin^2(\theta/2)$ second moment at the critical saturation
threshold `2 * s = μ + 3` (with `0 ≤ μ`):
$\int_0^\pi \sin^2(\theta/2)\,\mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \ge
c\,k^{-2}\log k$ for all sufficiently large $k$. -/
theorem exists_pos_log_div_sq_le_integral_sin_half_sq_mul_weightedJacksonKernel (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : 2 * (s : ℝ) = μ + 3) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (Real.log (k : ℝ) / (k : ℝ) ^ 2) ≤
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  rcases exists_pos_log_mul_rpow_le_integral_rpow_mul_weightedJacksonKernel s hμ (β := 2)
    (by norm_num) (by linarith) Real.pi_pos le_rfl with ⟨c, hc, K, hlow⟩
  refine ⟨c / Real.pi ^ 2, div_pos hc (sq_pos_of_pos Real.pi_pos), max 1 K, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hk)
  have hcmp := integral_sq_le_pi_sq_mul_sin_half_sq k s hμ
  have hlow_k := hlow k (le_trans (le_max_right _ _) hk)
  have hpow : (k : ℝ) ^ (-(2 : ℝ)) = ((k : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hk_pos.le,
      show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (k : ℝ) 2]
  rw [hpow, ← div_eq_mul_inv] at hlow_k
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith

/-- Sharp upper-bound failure for the $\beta$-moment whenever `0 ≤ μ`, `0 < β`, `0 < γ ≤ π`,
`μ + 1 < 2 * s`, and `2 * s ≤ β + μ + 1`. -/
theorem not_exists_weightedJacksonKernel_moment_upper_bound_of_le (s : ℕ) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 < β) (hs_low : μ + 1 < 2 * (s : ℝ))
    (hs_hi : 2 * (s : ℝ) ≤ β + μ + 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ¬ ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
        C * (k : ℝ) ^ (-β) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hU_pos := weightedJacksonNormUpperConst_pos s hμ hs_low
  rcases lt_or_eq_of_le hs_hi with hlt | heq
  · set a : ℝ := γ / 4; set b : ℝ := γ / 2
    have ha : 0 < a := by simp only [a]; positivity
    have hab : a < b := by simp only [a, b]; linarith
    have hb : b < Real.pi := by simp only [b]; linarith
    rcases unnorm_Icc_lower_bound ha hab hb s hμ with ⟨c₀, hc₀, hlow⟩
    set δ : ℝ := β + μ + 1 - 2 * (s : ℝ)
    have hδ_pos : 0 < δ := by simp only [δ]; linarith
    have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    rcases ((htend.eventually_gt_atTop (C * weightedJacksonNormUpperConst s μ / (a ^ β * c₀))).and
      (eventually_ge_atTop (max 1 (Nat.ceil (6 * Real.pi / (b - a)))))).exists with
      ⟨k, hk_pow, hk_ge⟩
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_gap : 6 * Real.pi / (k : ℝ) ≤ b - a := by
      have h1 := (div_le_iff₀ (sub_pos.mpr hab)).mp <|
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk_ge))
      rw [div_le_iff₀ hk_pos]; linarith
    have hint_full :=
      intervalIntegrable_rpow_mul_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s) (β := β)
        hμ (by linarith) hγ₀.le hγ₁
    have hrestrict := integral_subinterval_le ha.le hab.le (by simp only [b]; linarith) hint_full
      fun θ hθ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.1 _)
        (weightedJacksonFactor_nonneg k s θ))
        (Real.rpow_nonneg (sin_nonneg_Icc ⟨hθ.1, hθ.2.trans hγ₁⟩) _)
    have hmul_ab : a ^ β * c₀ ≤
        ∫ θ in a..b, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
      have hmono : ∫ θ in a..b, a ^ β * (weightedJacksonFactor k s θ * Real.sin θ ^ μ) ≤
          ∫ θ in a..b, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
        refine intervalIntegral.integral_mono_on hab.le
          ((intervalIntegrable_weightedJacksonFactor_mul_sin_rpow hμ ha.le hab.le hb.le).const_mul
            _)
          (hint_full.mono_set (uIcc_subset_uIcc
            (mem_uIcc.mpr (Or.inl ⟨ha.le, by simp only [a]; linarith⟩))
            (mem_uIcc.mpr (Or.inl ⟨(ha.trans hab).le, by simp only [b]; linarith⟩)))) fun θ hθ ↦ ?_
        have := weightedJacksonFactor_nonneg k s θ
        have := Real.rpow_nonneg (sin_nonneg_Icc ⟨ha.le.trans hθ.1, hθ.2.trans hb.le⟩) μ
        rw [← mul_assoc]; gcongr; exact hθ.1
      rw [intervalIntegral.integral_const_mul] at hmono
      exact (mul_le_mul_of_nonneg_left (hlow k hk1 hk_gap) (by positivity)).trans hmono
    have hbound_k := hbound k hk1
    rw [integral_mul_weightedJacksonKernel_mul_sin_rpow,
      inv_mul_le_iff₀ (weightedJacksonNormConst_pos hk1 s hμ)] at hbound_k
    have hcomb : (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-β) = (k : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hk_pos]; congr 1; simp only [δ]; ring
    have h2 : a ^ β * c₀ ≤ C * weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-δ) := by
      have hA_le := weightedJacksonNormConst_le hk1 s hμ hs_low
      calc a ^ β * c₀ ≤ weightedJacksonNormConst k s μ * (C * (k : ℝ) ^ (-β)) :=
            (hmul_ab.trans hrestrict).trans hbound_k
        _ ≤ (weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
              (C * (k : ℝ) ^ (-β)) := by gcongr
        _ = C * weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-δ) := by rw [← hcomb]; ring
    have h3 : (k : ℝ) ^ δ ≤ C * weightedJacksonNormUpperConst s μ / (a ^ β * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hk_pos δ).le
      have hcancel : (k : ℝ) ^ (-δ) * (k : ℝ) ^ δ = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      linarith [show C * weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-δ) * (k : ℝ) ^ δ =
        C * weightedJacksonNormUpperConst s μ by rw [mul_assoc, hcancel, mul_one]]
    linarith
  · rcases exists_pos_log_mul_rpow_le_integral_rpow_mul_weightedJacksonKernel s hμ hβ heq hγ₀ hγ₁
      with ⟨c, hc, K, hlow⟩
    have htend : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rcases ((htend.eventually_gt_atTop (C / c)).and
      (eventually_ge_atTop (max 1 K))).exists with ⟨k, hk_log, hk_ge⟩
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hle := (hlow k (le_trans (le_max_right _ _) hk_ge)).trans (hbound k hk1)
    have hlog_le : c * Real.log (k : ℝ) ≤ C :=
      le_of_mul_le_mul_right (by linarith : c * Real.log (k : ℝ) * (k : ℝ) ^ (-β) ≤ _)
        (Real.rpow_pos_of_pos hk_pos (-β))
    have : Real.log (k : ℝ) ≤ C / c := by rw [le_div_iff₀ hc]; linarith
    linarith

/-- Concrete upper-bound counterexample at `(μ, s, β, γ) = (2, 2, 2, π)` where `2s = 4 < β + μ + 1`
(in fact `2s = 4 = 2 + 2 < 5`). -/
theorem not_exists_weightedJacksonKernel_moment_upper_bound_two_two_two :
    ¬ ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      ∫ θ in (0 : ℝ)..Real.pi, θ ^ (2 : ℝ) * weightedJacksonKernel k 2 2 θ * Real.sin θ ^ (2 : ℝ) ≤
        C * (k : ℝ) ^ (-(2 : ℝ)) :=
  not_exists_weightedJacksonKernel_moment_upper_bound_of_le 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Real.pi_pos le_rfl

/-- Concrete lower-bound counterexample at `(μ, s, β, γ) = (3, 2, -1, π)` where `2s = 4 = μ + 1`:
`A_{k,2,3} ≳ log k` forces the `(-1)`-moment to be `O(k / log k)`. -/
theorem not_exists_weightedJacksonKernel_moment_lower_bound_three_two_neg_one :
    ¬ ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      c * (k : ℝ) ^ (-(-1 : ℝ)) ≤
        ∫ θ in (0 : ℝ)..Real.pi,
          θ ^ (-1 : ℝ) * weightedJacksonKernel k 2 3 θ * Real.sin θ ^ (3 : ℝ) := by
  rintro ⟨c, hc_pos, hbound⟩
  rcases unnorm_moment_log_lower_of_eq (s := 2) (μ := 3) (β := 0) (γ := Real.pi)
    (by norm_num) (by norm_num) (by norm_num) Real.pi_pos le_rfl with
    ⟨c₀, hc₀, c', hc', K, hA_low⟩
  have hU_num : ∀ k : ℕ, 1 ≤ k →
      ∫ θ in (0 : ℝ)..Real.pi,
          θ ^ (-1 : ℝ) * weightedJacksonFactor k 2 θ * Real.sin θ ^ (3 : ℝ) ≤
        (1 / 3 + Real.pi ^ 4) * (k : ℝ) := fun k hk ↦
    (integral_rpow_mul_weightedJacksonFactor_le (k := k) (s := 2) hk (μ := 3) (β := -1)
      (by norm_num) (by norm_num) (by norm_num) Real.pi_pos le_rfl).trans_eq (by norm_num)
  have htend : Tendsto (fun k : ℕ ↦ Real.log (c' * (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hc' tendsto_natCast_atTop_atTop)
  rcases ((htend.eventually_gt_atTop ((1 / 3 + Real.pi ^ 4) / (c * c₀))).and
    (eventually_ge_atTop (max 1 K))).exists with ⟨k, hk_log, hk_ge⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hA_ge : c₀ * Real.log (c' * (k : ℝ)) ≤ weightedJacksonNormConst k 2 3 := by
    simpa [weightedJacksonNormConst_def, Real.rpow_zero] using
      hA_low k (le_trans (le_max_right _ _) hk_ge)
  have hbound_k := hbound k hk1
  simp only [neg_neg, Real.rpow_one] at hbound_k
  rw [integral_mul_weightedJacksonKernel_mul_sin_rpow,
    le_inv_mul_iff₀ (weightedJacksonNormConst_pos hk1 2 (by norm_num))] at hbound_k
  have h2 := (mul_le_mul_of_nonneg_right hA_ge (by positivity)).trans
    (hbound_k.trans (hU_num k hk1))
  have h3 : c * c₀ * Real.log (c' * (k : ℝ)) ≤ 1 / 3 + Real.pi ^ 4 :=
    le_of_mul_le_mul_right (by linarith : c * c₀ * Real.log (c' * (k : ℝ)) * (k : ℝ) ≤ _) hk_pos
  have : Real.log (c' * (k : ℝ)) ≤ (1 / 3 + Real.pi ^ 4) / (c * c₀) := by
    rw [le_div_iff₀ (mul_pos hc_pos hc₀)]; linarith
  linarith

/-! ### Sub-threshold second-moment failure (`2s ≤ μ + 3`) and non-concentration (`2s ≤ μ + 2`) -/

private lemma weightedJacksonNormConst_le_log_of_le {k s : ℕ} (hk : 2 ≤ k) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : 2 * (s : ℝ) ≤ μ + 1) :
    weightedJacksonNormConst k s μ ≤
      1 / (μ + 1) + Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hinv_le_pi : 1 / (k : ℝ) ≤ Real.pi :=
    ((div_le_div_of_nonneg_left zero_le_one zero_lt_one hk_ge_one).trans_eq (div_one _)).trans
      (by linarith [Real.two_le_pi])
  rw [weightedJacksonNormConst_def]
  have hint1 := intervalIntegrable_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s) hμ le_rfl
    (by positivity) hinv_le_pi
  have hint2 := intervalIntegrable_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s) hμ
    (by positivity) hinv_le_pi le_rfl
  rw [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm]
  have hpart1 : ∫ θ in (0 : ℝ)..(1 / (k : ℝ)), weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      1 / (μ + 1) := by
    have hle : ∫ θ in (0 : ℝ)..(1 / (k : ℝ)), weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
        ∫ θ in (0 : ℝ)..(1 / (k : ℝ)), (k : ℝ) ^ (2 * s) * θ ^ μ := by
      refine intervalIntegral.integral_mono_on (by positivity) hint1
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _) fun θ hθ ↦ ?_
      have hsin_nn := sin_nonneg_Icc ⟨hθ.1, hθ.2.trans hinv_le_pi⟩
      have := Real.rpow_nonneg hsin_nn μ
      gcongr; exacts [weightedJacksonFactor_le_pow k s θ, Real.sin_le hθ.1]
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < μ)),
      Real.zero_rpow (by linarith : μ + 1 ≠ 0), sub_zero]
    have hk_pow : (k : ℝ) ^ (2 * s) * (1 / (k : ℝ)) ^ (μ + 1) ≤ 1 := by
      rw [one_div, Real.inv_rpow hk_pos.le, ← Real.rpow_natCast (k : ℝ) (2 * s),
        ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hk_ge_one (by push_cast; linarith)).trans_eq
        (Real.rpow_zero _)
    calc (k : ℝ) ^ (2 * s) * ((1 / (k : ℝ)) ^ (μ + 1) / (μ + 1))
        = ((k : ℝ) ^ (2 * s) * (1 / (k : ℝ)) ^ (μ + 1)) / (μ + 1) := by ring
      _ ≤ 1 / (μ + 1) := by gcongr
  have hpart2 : ∫ θ in (1 / (k : ℝ))..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ)) := by
    have hdom : IntervalIntegrable (fun θ : ℝ ↦ Real.pi ^ (μ + 1) * θ⁻¹) volume
        (1 / (k : ℝ)) Real.pi :=
      (show ContinuousOn (fun θ : ℝ ↦ θ⁻¹) (Icc (1 / (k : ℝ)) Real.pi) from
        continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le (by positivity) hx.1).ne'
      ).intervalIntegrable_of_Icc hinv_le_pi |>.const_mul _
    have hle : ∫ θ in (1 / (k : ℝ))..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
        ∫ θ in (1 / (k : ℝ))..Real.pi, Real.pi ^ (μ + 1) * θ⁻¹ := by
      refine intervalIntegral.integral_mono_on hinv_le_pi hint2 hdom fun θ hθ ↦ ?_
      have hθ₀ : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
      have hsin_nn := sin_nonneg_Icc ⟨hθ₀.le, hθ.2⟩
      have := Real.rpow_nonneg hsin_nn μ
      have hpi_comb : Real.pi ^ (2 * s) * Real.pi ^ (μ + 1 - 2 * (s : ℝ)) = Real.pi ^ (μ + 1) := by
        rw [← Real.rpow_natCast Real.pi (2 * s), ← Real.rpow_add Real.pi_pos]
        congr 1; push_cast; ring
      have hθ_split : θ ^ (-(2 * (s : ℝ))) * θ ^ μ = θ ^ (μ + 1 - 2 * (s : ℝ)) * θ⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hθ₀, ← Real.rpow_add hθ₀]; congr 1; ring
      have hθ_pi := Real.rpow_le_rpow hθ₀.le hθ.2 (by linarith : 0 ≤ μ + 1 - 2 * (s : ℝ))
      calc weightedJacksonFactor k s θ * Real.sin θ ^ μ
          ≤ (Real.pi ^ (2 * s) * θ ^ (-(2 * (s : ℝ)))) * θ ^ μ := by
            gcongr; exacts [weightedJacksonFactor_le_pi_rpow k s hθ₀ hθ.2, Real.sin_le hθ₀.le]
        _ = Real.pi ^ (2 * s) * (θ ^ (μ + 1 - 2 * (s : ℝ)) * θ⁻¹) := by rw [← hθ_split]; ring
        _ ≤ Real.pi ^ (2 * s) * (Real.pi ^ (μ + 1 - 2 * (s : ℝ)) * θ⁻¹) := by gcongr
        _ = Real.pi ^ (μ + 1) * θ⁻¹ := by rw [← mul_assoc, hpi_comb]
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) Real.pi_pos,
      show Real.pi / (1 / (k : ℝ)) = Real.pi * (k : ℝ) by field_simp]
  linarith

/-- Sub-threshold failure of the $O(k^{-2})$ second-moment bound for **every** `0 ≤ μ` and
`2 * s ≤ μ + 3`. -/
theorem not_exists_integral_sin_half_sq_mul_weightedJacksonKernel_le (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : 2 * (s : ℝ) ≤ μ + 3) :
    ¬ ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
        C * (k : ℝ) ^ (-(2 : ℝ)) := by
  rintro ⟨C, hC_pos, hbound⟩
  by_cases hs_low : μ + 1 < 2 * (s : ℝ)
  · apply not_exists_weightedJacksonKernel_moment_upper_bound_of_le s hμ (β := 2)
      (by norm_num) hs_low (by linarith) Real.pi_pos le_rfl
    refine ⟨Real.pi ^ 2 * C, by positivity, fun k hk ↦ ?_⟩
    calc ∫ θ in (0 : ℝ)..Real.pi, θ ^ (2 : ℝ) * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ
        ≤ Real.pi ^ 2 * ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ :=
          integral_sq_le_pi_sq_mul_sin_half_sq k s hμ
      _ ≤ Real.pi ^ 2 * (C * (k : ℝ) ^ (-(2 : ℝ))) := by gcongr; exact hbound k hk
      _ = Real.pi ^ 2 * C * (k : ℝ) ^ (-(2 : ℝ)) := by ring
  · push Not at hs_low
    rcases unnorm_Icc_lower_bound (a := Real.pi / 3) (b := 2 * Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) s hμ with
      ⟨c₀, hc₀, hlow⟩
    have htend : Tendsto
        (fun k : ℕ ↦ (1 / (μ + 1) + Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ))) *
          (k : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 / (μ + 1)) * (k : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (1 / (μ + 1))
      have h2_pi : Tendsto (fun k : ℕ ↦ Real.log (Real.pi * (k : ℝ)) /
          (Real.pi * (k : ℝ)) ^ (2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.comp
          (Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ ↦ Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ)) *
          (k : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 0) := by
        have hmul := h2_pi.const_mul (Real.pi ^ (μ + 1) * Real.pi ^ (2 : ℝ))
        simp only [mul_zero] at hmul
        refine hmul.congr' (by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          rw [Real.mul_rpow Real.pi_pos.le hk_pos.le, Real.rpow_neg hk_pos.le]
          field_simp [(Real.rpow_pos_of_pos Real.pi_pos (2 : ℝ)).ne'])
      simpa [add_mul] using h1.add h2
    rcases ((htend.eventually (gt_mem_nhds (by positivity : 0 < c₀ / (4 * C)))).and
      (eventually_ge_atTop 18)).exists with ⟨k, hk_lt, hk18⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_gap : 6 * Real.pi / (k : ℝ) ≤ 2 * Real.pi / 3 - Real.pi / 3 := by
      have : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
      rw [div_le_iff₀ hk_pos]; nlinarith [Real.pi_pos]
    have hA_le := weightedJacksonNormConst_le_log_of_le (k := k) (s := s) (by omega) hμ hs_low
    have hbound_k := hbound k hk1
    rw [integral_mul_weightedJacksonKernel_mul_sin_rpow,
      inv_mul_le_iff₀ (weightedJacksonNormConst_pos hk1 s hμ)] at hbound_k
    have hint_u := sin_half_sq_factor_intervalIntegrable k s hμ
    have hrestrict := integral_subinterval_le (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ 2 * Real.pi / 3)
      (by linarith [Real.pi_pos]) hint_u fun θ hθ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (weightedJacksonFactor_nonneg k s θ))
          (Real.rpow_nonneg (sin_nonneg_Icc hθ) _)
    have hsin_quarter : (1 / 4 : ℝ) * c₀ ≤
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
      have hint_sub : IntervalIntegrable
          (fun θ ↦ Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ)
          volume (Real.pi / 3) (2 * Real.pi / 3) :=
        hint_u.mono_set (uIcc_subset_uIcc
          (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩))
          (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
      have hmono : ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            (1 / 4 : ℝ) * (weightedJacksonFactor k s θ * Real.sin θ ^ μ) ≤
          ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((intervalIntegrable_weightedJacksonFactor_mul_sin_rpow hμ (by positivity)
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).const_mul _) hint_sub
          fun θ hθ ↦ ?_
        have hsin_ge : 1 / 2 ≤ Real.sin (θ / 2) :=
          Real.sin_pi_div_six.symm.trans_le (Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            (by linarith [hθ.1]))
        have hfac_nn := weightedJacksonFactor_nonneg k s θ
        have hS_nn : 0 ≤ Real.sin θ ^ μ := Real.rpow_nonneg
          (sin_nonneg_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩) _
        rw [← mul_assoc]; gcongr; nlinarith
      rw [intervalIntegral.integral_const_mul] at hmono
      exact (mul_le_mul_of_nonneg_left (hlow k hk1 hk_gap) (by norm_num)).trans hmono
    have h2 : (1 / 4 : ℝ) * c₀ ≤
        C * ((1 / (μ + 1) + Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ))) *
          (k : ℝ) ^ (-(2 : ℝ))) := by
      calc (1 / 4 : ℝ) * c₀
          ≤ weightedJacksonNormConst k s μ * (C * (k : ℝ) ^ (-(2 : ℝ))) :=
            (hsin_quarter.trans hrestrict).trans hbound_k
        _ ≤ (1 / (μ + 1) + Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ))) *
              (C * (k : ℝ) ^ (-(2 : ℝ))) := by gcongr
        _ = _ := by ring
    have : c₀ / (4 * C) ≤ (1 / (μ + 1) + Real.pi ^ (μ + 1) * Real.log (Real.pi * (k : ℝ))) *
        (k : ℝ) ^ (-(2 : ℝ)) := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- `Asymptotics.IsBigO` formulation of sub-threshold second-moment failure for `0 ≤ μ` and
`2 * s ≤ μ + 3`. -/
theorem not_isBigO_integral_sin_half_sq_mul_weightedJacksonKernel (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hs : 2 * (s : ℝ) ≤ μ + 3) :
    ¬ (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨C₀, hEv⟩
  rw [Filter.eventually_atTop] at hEv; rcases hEv with ⟨K, hK⟩
  apply not_exists_integral_sin_half_sq_mul_weightedJacksonKernel_le s hμ hs
  refine ⟨max (max C₀ 1) ((K : ℝ) ^ 2), by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hge : K ≤ k
  · have h := hK k hge
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (weightedJacksonKernel_nonneg k s μ θ))
          (Real.rpow_nonneg (sin_nonneg_Icc hθ) _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ 1).trans (le_max_left _ _)) (Real.rpow_nonneg hk_pos.le _))
  · push Not at hge
    have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤ 1 := by
      have hint2 : IntervalIntegrable
          (fun θ ↦ weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) volume 0 Real.pi :=
        ((continuous_weightedJacksonKernel k s μ).continuousOn.mul
          (rpow_sin_continuousOn hμ)).intervalIntegrable_of_Icc Real.pi_pos.le
      calc ∫ θ in (0 : ℝ)..Real.pi,
              Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ
          ≤ ∫ θ in (0 : ℝ)..Real.pi, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              (sin_half_sq_kernel_intervalIntegrable k s hμ) hint2 fun θ hθ ↦ ?_
            have := weightedJacksonKernel_nonneg k s μ θ
            have := Real.rpow_nonneg (sin_nonneg_Icc hθ) μ
            calc Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ
                ≤ 1 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
                  gcongr; nlinarith [Real.sin_le_one (θ / 2), Real.neg_one_le_sin (θ / 2)]
              _ = weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by ring
        _ = 1 := integral_weightedJacksonKernel_mul_sin_rpow hk s hμ
    have h2 : 1 ≤ (K : ℝ) ^ 2 * (k : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le,
        show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (k : ℝ) 2,
        ← div_eq_mul_inv, one_le_div (sq_pos_of_pos hk_pos)]
      exact pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hge.le) 2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hk_pos.le _)))

/-- Non-concentration of `weightedJacksonKernel k s μ` at order $\sin^2(\theta/2)$ whenever
`0 ≤ μ` and `2 * s ≤ μ + 2`: the tail mass on $[\pi/3, 2\pi/3]$ stays at least a positive
constant fraction of the full second moment for all sufficiently large $k$. -/
theorem exists_pos_tail_ge_mul_secondMoment_of_le (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : 2 * (s : ℝ) ≤ μ + 2) :
    ∃ c > 0, ∃ K : ℕ, ∀ k ≥ K,
      c * (∫ θ in (0 : ℝ)..Real.pi,
            Real.sin (θ / 2) ^ 2 * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) ≤
        ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
          weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  rcases unnorm_Icc_lower_bound (a := Real.pi / 3) (b := 2 * Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) s hμ with
    ⟨c₀, hc₀, hlow⟩
  set C_num : ℝ := Real.pi ^ (μ + 1)
  have hC_pos : 0 < C_num := by positivity
  refine ⟨c₀ / C_num, div_pos hc₀ hC_pos, 18, fun k hk18 ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_gap : 6 * Real.pi / (k : ℝ) ≤ 2 * Real.pi / 3 - Real.pi / 3 := by
    have : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
    rw [div_le_iff₀ hk_pos]; nlinarith [Real.pi_pos]
  have hlow_k := hlow k hk1 hk_gap
  have hsec_upper : ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤ C_num := by
    have hmono : ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
        ∫ _ in (0 : ℝ)..Real.pi, Real.pi ^ μ := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
        (sin_half_sq_factor_intervalIntegrable k s hμ) intervalIntegrable_const fun θ hθ ↦ ?_
      have hθ₀ : 0 < θ := hθ.1; have hθ₁ : θ ≤ Real.pi := hθ.2.le
      have hsin_nn := sin_nonneg_Icc ⟨hθ₀.le, hθ₁⟩
      have := Real.rpow_nonneg hsin_nn μ
      cases s with
      | zero =>
        rw [weightedJacksonFactor_zero_right, mul_one]
        calc Real.sin (θ / 2) ^ 2 * Real.sin θ ^ μ ≤ 1 * Real.pi ^ μ := by
              gcongr
              · nlinarith [Real.sin_le_one (θ / 2), Real.neg_one_le_sin (θ / 2)]
              · exact (Real.sin_le hθ₀.le).trans hθ₁
          _ = Real.pi ^ μ := one_mul _
      | succ s' =>
        have hsin_half_pos := sin_half_pos_Ioc ⟨hθ₀, hθ₁⟩
        rw [weightedJacksonFactor_eq_div_pow k (s' + 1) hsin_half_pos.ne', div_pow,
          show Real.sin (θ / 2) ^ (2 * (s' + 1)) =
            Real.sin (θ / 2) ^ 2 * Real.sin (θ / 2) ^ (2 * s') by rw [← pow_add]; congr 1; omega,
          show Real.sin (θ / 2) ^ 2 * (Real.sin ((k : ℝ) * θ / 2) ^ (2 * (s' + 1)) /
            (Real.sin (θ / 2) ^ 2 * Real.sin (θ / 2) ^ (2 * s'))) =
            Real.sin ((k : ℝ) * θ / 2) ^ (2 * (s' + 1)) / Real.sin (θ / 2) ^ (2 * s') by
              field_simp [(sq_pos_of_pos hsin_half_pos).ne']]
        have hnum_le1 : Real.sin ((k : ℝ) * θ / 2) ^ (2 * (s' + 1)) ≤ 1 := by
          rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _)
            (by nlinarith [Real.sin_le_one ((k : ℝ) * θ / 2),
              Real.neg_one_le_sin ((k : ℝ) * θ / 2)])
        have hquot_le : Real.sin ((k : ℝ) * θ / 2) ^ (2 * (s' + 1)) /
            Real.sin (θ / 2) ^ (2 * s') ≤ Real.pi ^ (2 * s') * θ ^ (-(2 * (s' : ℝ))) := by
          refine (div_le_div₀ zero_le_one hnum_le1 (by positivity)
            (pow_le_pow_left₀ (by positivity) (div_pi_le_sin_half hθ₀.le hθ₁) (2 * s'))).trans_eq ?_
          rw [div_pow, one_div_div, div_eq_mul_inv, ← Real.rpow_natCast θ (2 * s'),
            ← Real.rpow_neg hθ₀.le]; push_cast; rfl
        have hcomb : θ ^ (-(2 * (s' : ℝ))) * θ ^ μ ≤ Real.pi ^ (μ - 2 * (s' : ℝ)) := by
          rw [← Real.rpow_add hθ₀, show -(2 * (s' : ℝ)) + μ = μ - 2 * (s' : ℝ) by ring]
          exact Real.rpow_le_rpow hθ₀.le hθ₁ (by
            have : 2 * ((s' + 1 : ℕ) : ℝ) ≤ μ + 2 := hs; push_cast at this; linarith)
        have hpi_comb : Real.pi ^ (2 * s') * Real.pi ^ (μ - 2 * (s' : ℝ)) = Real.pi ^ μ := by
          rw [← Real.rpow_natCast Real.pi (2 * s'), ← Real.rpow_add Real.pi_pos]
          congr 1; push_cast; ring
        calc Real.sin ((k : ℝ) * θ / 2) ^ (2 * (s' + 1)) / Real.sin (θ / 2) ^ (2 * s') *
                Real.sin θ ^ μ
            ≤ (Real.pi ^ (2 * s') * θ ^ (-(2 * (s' : ℝ)))) * θ ^ μ := by
              gcongr; exact Real.sin_le hθ₀.le
          _ = Real.pi ^ (2 * s') * (θ ^ (-(2 * (s' : ℝ))) * θ ^ μ) := by ring
          _ ≤ Real.pi ^ (2 * s') * Real.pi ^ (μ - 2 * (s' : ℝ)) := by gcongr
          _ = Real.pi ^ μ := hpi_comb
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp only [C_num]; rw [Real.rpow_add Real.pi_pos, Real.rpow_one, mul_comm]
  have hA_pos := weightedJacksonNormConst_pos hk1 s hμ
  rw [integral_mul_weightedJacksonKernel_mul_sin_rpow,
    integral_weightedJacksonKernel_mul_sin_rpow_eq_inv_mul]
  calc (c₀ / C_num) * ((weightedJacksonNormConst k s μ)⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi,
            Real.sin (θ / 2) ^ 2 * weightedJacksonFactor k s θ * Real.sin θ ^ μ)
      ≤ (c₀ / C_num) * ((weightedJacksonNormConst k s μ)⁻¹ * C_num) := by gcongr
    _ = (weightedJacksonNormConst k s μ)⁻¹ * c₀ := by field_simp [hC_pos.ne']
    _ ≤ (weightedJacksonNormConst k s μ)⁻¹ *
          ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
            weightedJacksonFactor k s θ * Real.sin θ ^ μ := by gcongr

end Real
