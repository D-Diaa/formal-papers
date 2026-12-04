/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.KohnAdjoint

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Affine Killing Flows and Second-Order Cubic Taylor Calculus

This module provides elementary second-derivative tools (symmetric second difference quotients and
cubic Taylor identification of second derivatives) together with the smooth global flow
`ProbabilityTheory.affineFlow` of an affine vector field $V(x) = A x + b$ realized via the
augmented Banach-algebra exponential `NormedSpace.exp` of `ProbabilityTheory.augCLM`.

When $A$ is skew-symmetric on a real inner product space, `affineFlow A b t` is a global isometry.
We also establish cubic Taylor remainder bounds for `affineFlow` and for composed exponential
transports `t ↦ (NormedSpace.exp (Φ (γ t - x₀)) (y₀, 1)).1`, which drive the second-order
cancellation in `DensityPositivity`.

## Main declarations

* `ProbabilityTheory.deriv_deriv_nonneg_of_isLocalMin`:
  second-derivative test $h''(0) \ge 0$ at a local minimum of a $C^2$ function.
* `ProbabilityTheory.deriv_deriv_eq_of_taylor_cubic`:
  identification $h''(0) = a_2$ from a cubic Taylor remainder bound.
* `ProbabilityTheory.augCLM`, `ProbabilityTheory.affineFlow`:
  augmented endomorphism $(x, s) \mapsto (A x + s b, 0)$ and global affine flow
  $\Phi_t^{A,b}(x) = (\exp(t K)(x, 1))_1$.
* `ProbabilityTheory.isometry_affineFlow_of_skew`:
  every skew-symmetric affine flow is a global isometry.
* `ProbabilityTheory.vecFieldAct_affineFlow`:
  first and second derivatives of $t \mapsto F(\Phi_t^{A,b}(x))$ at $t = 0$ equal $V F(x)$ and
  $V(V F)(x)$.
-/

@[expose] public section

open Set Filter Topology LineDeriv
open scoped ContDiff RealInnerProductSpace

namespace ProbabilityTheory

section SecondDerivTools

/-- Symmetric second difference quotients of a $C^2$ function converge to its second derivative. -/
theorem tendsto_second_diff_quot {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Tendsto (fun t : ℝ ↦ (h t + h (-t) - 2 * h 0) / t ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv h) 0)) := by
  have hd1 : Differentiable ℝ h := hh.differentiable (by decide)
  have hh1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
  have hd2 : HasDerivAt (deriv h) (deriv (deriv h) 0) 0 :=
    (hh1.differentiable one_ne_zero 0).hasDerivAt
  have hpos : Tendsto (fun c : ℝ ↦ (deriv h c - deriv h 0) / c) (𝓝[>] 0)
      (𝓝 (deriv (deriv h) 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hc ↦ ne_of_gt hc))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp [slope, vsub_eq_sub, div_eq_inv_mul]
  have hneg : Tendsto (fun c : ℝ ↦ (deriv h (-c) - deriv h 0) / (-c)) (𝓝[>] 0)
      (𝓝 (deriv (deriv h) 0)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd2
    have hcont : Tendsto (fun c : ℝ ↦ -c) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun c : ℝ ↦ -c) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
        continuous_neg.continuousAt.tendsto
      rw [neg_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hmap : Tendsto (fun c : ℝ ↦ -c) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
        (by filter_upwards [self_mem_nhdsWithin] with c hc; exact neg_ne_zero.mpr (ne_of_gt hc))
    refine (h.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp [slope, vsub_eq_sub, div_eq_inv_mul]
  have havg : Tendsto (fun c : ℝ ↦ (deriv h c - deriv h (-c)) / (2 * c)) (𝓝[>] 0)
      (𝓝 (deriv (deriv h) 0)) := by
    have h1 := (hpos.add hneg).const_mul (1 / 2 : ℝ)
    have hlim : (1 / 2 : ℝ) * (deriv (deriv h) 0 + deriv (deriv h) 0) = deriv (deriv h) 0 := by
      ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    ring
  rw [Metric.tendsto_nhds] at havg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (havg ε hε)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun t ⟨ht, htpos⟩ ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ h s + h (-s) - 2 * h 0
  let g : ℝ → ℝ := fun s ↦ s ^ 2
  have hfc : ContinuousOn f (Icc 0 t) :=
    ((hd1.continuous.add (hd1.continuous.comp continuous_neg)).sub continuous_const).continuousOn
  have hgc : ContinuousOn g (Icc 0 t) := (continuous_pow 2).continuousOn
  have hff' : ∀ s ∈ Ioo 0 t, HasDerivAt f (deriv h s - deriv h (-s)) s := fun s _ ↦ by
    have h1 := (hd1 s).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ h (-u)) (deriv h (-s) * (-1)) s :=
      (hd1 (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    have h3 := (h1.fun_add h2).fun_sub (hasDerivAt_const s (2 * h 0))
    convert h3 using 1
    ring
  have hgg' : ∀ s ∈ Ioo 0 t, HasDerivAt g (2 * s) s := fun s _ ↦ by
    simpa [g] using hasDerivAt_pow 2 s
  obtain ⟨c, hc, hratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope f _ htpos hfc hff' g _ hgc hgg'
  have hc_pos : 0 < c := hc.1
  have hc_lt : c < t := hc.2
  have hc_ball : c ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hc_pos.le]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (show 0 ≤ t from htpos.le)] at ht
    exact hc_lt.trans ht
  have heq : (h t + h (-t) - 2 * h 0) / t ^ 2 = (deriv h c - deriv h (-c)) / (2 * c) := by
    have hf0 : f 0 = 0 := by simp [f]; ring
    have hg0 : g 0 = 0 := by simp [g]
    simp only [hf0, hg0, sub_zero, f, g] at hratio
    have ht0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt htpos)
    have hc0 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hc_pos)
    rw [div_eq_div_iff ht0 hc0]
    linarith
  change dist ((h t + h (-t) - 2 * h 0) / t ^ 2) (deriv (deriv h) 0) < ε
  rw [heq]
  exact hδ_prop ⟨hc_ball, hc_pos⟩

/-- Second-derivative test at a local minimum of a $C^2$ real function. -/
theorem deriv_deriv_nonneg_of_isLocalMin {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hmin : IsLocalMin h 0) : 0 ≤ deriv (deriv h) 0 := by
  have hlim := tendsto_second_diff_quot hh
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (h t + h (-t) - 2 * h 0) / t ^ 2 := by
    have hneg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), h 0 ≤ h (-t) := by
      have h1 : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
          continuous_neg.continuousAt.tendsto
        rwa [neg_zero] at h0
      exact h1.eventually hmin
    have hboth : ∀ᶠ t in 𝓝 (0 : ℝ), h 0 ≤ h t ∧ h 0 ≤ h (-t) := hmin.and hneg_ev
    filter_upwards [nhdsWithin_le_nhds hboth, self_mem_nhdsWithin] with t ⟨h1, h2⟩ _
    exact div_nonneg (by linarith) (sq_nonneg t)
  exact ge_of_tendsto hlim hge

/-- Identification of the second derivative at $0$ from a cubic Taylor remainder bound. -/
theorem deriv_deriv_eq_of_taylor_cubic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {a₀ a₁ a₂ C δ : ℝ} (hδ : 0 < δ)
    (htay : ∀ t : ℝ, |t| < δ →
      |h t - (a₀ + a₁ * t + (1 / 2 : ℝ) * a₂ * t ^ 2)| ≤ C * |t| ^ 3) :
    deriv (deriv h) 0 = a₂ := by
  have ha0 : a₀ = h 0 := by
    have h0 := htay 0 (by simpa using hδ)
    simp only [mul_zero, zero_pow two_ne_zero, add_zero, abs_zero, zero_pow (by decide : 3 ≠ 0),
      abs_nonpos_iff, sub_eq_zero] at h0
    exact h0.symm
  have hC : 0 ≤ C := by
    have h1 := htay (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    have hpow : 0 < |δ / 2| ^ 3 := pow_pos (abs_pos.mpr (ne_of_gt (half_pos hδ))) 3
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hpow
  have htend2 :
      Tendsto (fun t : ℝ ↦ (h t + h (-t) - 2 * h 0) / t ^ 2) (𝓝[>] 0) (𝓝 a₂) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨min δ (ε / (2 * C + 1)), lt_min hδ (div_pos hε (by linarith)),
        fun t ⟨ht, htpos⟩ ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (show 0 ≤ t from htpos.le)] at ht
    have htδ : |t| < δ := by rw [abs_of_pos htpos]; exact lt_of_lt_of_le ht (min_le_left _ _)
    have h1 := htay t htδ
    have h2 := htay (-t) (by rwa [abs_neg])
    have hdiff : h t + h (-t) - 2 * h 0 - a₂ * t ^ 2 =
        (h t - (a₀ + a₁ * t + (1 / 2 : ℝ) * a₂ * t ^ 2)) +
        (h (-t) - (a₀ + a₁ * (-t) + (1 / 2 : ℝ) * a₂ * (-t) ^ 2)) := by
      rw [ha0]; ring
    have hbound : |h t + h (-t) - 2 * h 0 - a₂ * t ^ 2| ≤ 2 * C * t ^ 3 := by
      rw [hdiff]
      have htri := abs_add_le
        (h t - (a₀ + a₁ * t + (1 / 2 : ℝ) * a₂ * t ^ 2))
        (h (-t) - (a₀ + a₁ * (-t) + (1 / 2 : ℝ) * a₂ * (-t) ^ 2))
      rw [abs_of_pos htpos] at h1
      rw [abs_neg, abs_of_pos htpos] at h2
      linarith
    change dist ((h t + h (-t) - 2 * h 0) / t ^ 2) a₂ < ε
    rw [Real.dist_eq]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt htpos)
    have hdiv : (h t + h (-t) - 2 * h 0) / t ^ 2 - a₂ =
        (h t + h (-t) - 2 * h 0 - a₂ * t ^ 2) / t ^ 2 := by
      rw [eq_div_iff ht2, sub_mul, div_mul_cancel₀ _ ht2]
    rw [hdiv, abs_div, abs_of_pos (pow_pos htpos 2)]
    have hle : |h t + h (-t) - 2 * h 0 - a₂ * t ^ 2| / t ^ 2 ≤ 2 * C * t := by
      rw [div_le_iff₀ (pow_pos htpos 2)]
      linarith
    have hlt_eps : 2 * C * t < ε := by
      have ht_eps : t < ε / (2 * C + 1) := lt_of_lt_of_le ht (min_le_right _ _)
      have h1' : (2 * C + 1) * t < ε := (lt_div_iff₀' (by linarith : 0 < 2 * C + 1)).mp ht_eps
      nlinarith
    exact lt_of_le_of_lt hle hlt_eps
  exact tendsto_nhds_unique (tendsto_second_diff_quot hh) htend2

/-- Cubic Taylor remainder bound for `‖d t‖ ^ 2 - ‖d₀‖ ^ 2` from a cubic Taylor expansion
of `d t`. -/
theorem cubic_taylor_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℝ → E} {d₀ d₁ d₂ : E} {C δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ t : ℝ, |t| < δ →
      ‖d t - (d₀ + t • d₁ + (t ^ 2 / 2) • d₂)‖ ≤ C * |t| ^ 3) :
    ∃ C' : ℝ, ∀ t : ℝ, |t| < min δ 1 →
      |(‖d t‖ ^ 2 - ‖d₀‖ ^ 2) -
        (0 + (2 * inner ℝ d₀ d₁) * t +
          (1 / 2 : ℝ) * (2 * (‖d₁‖ ^ 2 + inner ℝ d₀ d₂)) * t ^ 2)| ≤
        C' * |t| ^ 3 := by
  have hC_nn : 0 ≤ C := by
    have h1 := hd (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    have hpow : 0 < |δ / 2| ^ 3 := pow_pos (abs_pos.mpr (ne_of_gt (half_pos hδ))) 3
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hpow
  let M : ℝ := ‖d₀‖ + ‖d₁‖ + ‖d₂‖ / 2
  refine ⟨(|inner ℝ d₁ d₂| + ‖d₂‖ ^ 2 / 4) + (2 * M + C) * C, fun t ht ↦ ?_⟩
  have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_right _ _)).le
  let p : E := d₀ + t • d₁ + (t ^ 2 / 2) • d₂
  let r : E := d t - p
  have hr : ‖r‖ ≤ C * |t| ^ 3 := hd t htδ
  have hdt : d t = p + r := (add_sub_cancel p (d t)).symm
  have hp_norm : ‖p‖ ≤ M := by
    have h1 : ‖p‖ ≤ ‖d₀‖ + ‖t • d₁‖ + ‖(t ^ 2 / 2) • d₂‖ := by
      have ha := norm_add_le (d₀ + t • d₁) ((t ^ 2 / 2) • d₂)
      have hb := norm_add_le d₀ (t • d₁)
      linarith
    have h2 : ‖t • d₁‖ ≤ ‖d₁‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have h3 : ‖(t ^ 2 / 2) • d₂‖ ≤ ‖d₂‖ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg t) zero_le_two)]
      have ht2 : t ^ 2 ≤ 1 := by
        calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht1 2
          _ = 1 := one_pow 2
      have hdiv : t ^ 2 / 2 ≤ 1 / 2 := by linarith
      calc t ^ 2 / 2 * ‖d₂‖ ≤ (1 / 2) * ‖d₂‖ :=
            mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        _ = ‖d₂‖ / 2 := by ring
    dsimp only [M]; linarith
  have hp_sq : ‖p‖ ^ 2 - ‖d₀‖ ^ 2 =
      2 * inner ℝ d₀ d₁ * t + (‖d₁‖ ^ 2 + inner ℝ d₀ d₂) * t ^ 2 +
        t ^ 3 * inner ℝ d₁ d₂ + (t ^ 4 / 4) * ‖d₂‖ ^ 2 := by
    have hinner : ‖p‖ ^ 2 = inner ℝ p p := (real_inner_self_eq_norm_sq p).symm
    rw [hinner]
    simp only [p, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm d₁ d₀,
      real_inner_comm d₂ d₀, real_inner_comm d₂ d₁]
    ring
  have hpr_diff : ‖d t‖ ^ 2 - ‖p‖ ^ 2 = 2 * inner ℝ p r + ‖r‖ ^ 2 := by
    rw [hdt, norm_add_sq_real]; ring
  have hbound_pr : |‖d t‖ ^ 2 - ‖p‖ ^ 2| ≤ (2 * M + C) * C * |t| ^ 3 := by
    rw [hpr_diff]
    have h1 :
        |2 * inner ℝ p r + ‖r‖ ^ 2| ≤ 2 * (‖p‖ * ‖r‖) + ‖r‖ * ‖r‖ := by
      have ha := abs_add_le (2 * inner ℝ p r) (‖r‖ ^ 2)
      have hb : |2 * inner ℝ p r| = 2 * |inner ℝ p r| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      have hc : |‖r‖ ^ 2| = ‖r‖ * ‖r‖ := by rw [abs_of_nonneg (sq_nonneg _), sq]
      have hd' := abs_real_inner_le_norm p r
      linarith
    have hr_le_C : ‖r‖ ≤ C := hr.trans
      (mul_le_of_le_one_right hC_nn (pow_le_one₀ (abs_nonneg t) ht1))
    calc |2 * inner ℝ p r + ‖r‖ ^ 2|
        ≤ (2 * ‖p‖ + ‖r‖) * ‖r‖ := by linarith
      _ ≤ (2 * M + C) * (C * |t| ^ 3) := by
          refine mul_le_mul (by linarith) hr (norm_nonneg r) ?_
          have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
          linarith
      _ = (2 * M + C) * C * |t| ^ 3 := by ring
  have hbound_p : |t ^ 3 * inner ℝ d₁ d₂ + (t ^ 4 / 4) * ‖d₂‖ ^ 2| ≤
      (|inner ℝ d₁ d₂| + ‖d₂‖ ^ 2 / 4) * |t| ^ 3 := by
    have h4 : |t| ^ 4 ≤ |t| ^ 3 := by
      calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
        _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg (abs_nonneg t) 3)
        _ = |t| ^ 3 := mul_one _
    have h1 : |t ^ 3 * inner ℝ d₁ d₂| = |t| ^ 3 * |inner ℝ d₁ d₂| := by
      rw [abs_mul, abs_pow]
    have h2 : |(t ^ 4 / 4) * ‖d₂‖ ^ 2| = (|t| ^ 4 / 4) * ‖d₂‖ ^ 2 := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg ‖d₂‖)]
    have ha := abs_add_le (t ^ 3 * inner ℝ d₁ d₂) ((t ^ 4 / 4) * ‖d₂‖ ^ 2)
    have h3 : (|t| ^ 4 / 4) * ‖d₂‖ ^ 2 ≤ (|t| ^ 3 / 4) * ‖d₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖d₂‖)
    linarith
  have hsplit : (‖d t‖ ^ 2 - ‖d₀‖ ^ 2) -
      (0 + (2 * inner ℝ d₀ d₁) * t +
        (1 / 2 : ℝ) * (2 * (‖d₁‖ ^ 2 + inner ℝ d₀ d₂)) * t ^ 2) =
      (‖d t‖ ^ 2 - ‖p‖ ^ 2) +
        (t ^ 3 * inner ℝ d₁ d₂ + (t ^ 4 / 4) * ‖d₂‖ ^ 2) := by
    linarith [hp_sq]
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end SecondDerivTools

section AffineKillingFlowCore

/-- Cubic Taylor remainder bound for `NormedSpace.exp` on any real Banach algebra. -/
theorem norm_exp_cubic_rem {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {X : 𝔸} (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤ Real.exp 1 * ‖X‖ ^ 3 := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hrem := (hasSum_nat_add_iff' 3).mpr hsum
  have hfin : ∑ i ∈ Finset.range 3, ((i.factorial : ℝ)⁻¹) • X ^ i =
      1 + X + (1 / 2 : ℝ) • X ^ 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hfin] at hrem
  have hterm : ∀ k : ℕ, ‖(((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖ ≤
      ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 3 := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ 3 := by
      calc ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) := norm_pow_le' X (Nat.succ_pos _)
        _ = ‖X‖ ^ k * ‖X‖ ^ 3 := pow_add _ _ _
        _ ≤ 1 * ‖X‖ ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg X) hX)
              (pow_nonneg (norm_nonneg X) 3)
        _ = ‖X‖ ^ 3 := one_mul _
    have hfac : ((k + 3).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    exact mul_le_mul hfac hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hrhs_sum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 3)
      (Real.exp 1 * ‖X‖ ^ 3) := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h1
    simpa only [one_pow, smul_eq_mul, mul_one] using h1.mul_right (‖X‖ ^ 3)
  have hsumm_norm :
      Summable (fun k : ℕ ↦ ‖(((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖) :=
    hrhs_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖
      = ‖∑' k : ℕ, (((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖ := by rw [hrem.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((k + 3).factorial : ℝ)⁻¹) • X ^ (k + 3)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ 3 :=
        hsumm_norm.tsum_le_tsum hterm hrhs_sum.summable
    _ = Real.exp 1 * ‖X‖ ^ 3 := hrhs_sum.tsum_eq

/-- Augmented linear endomorphism `(x, s) ↦ (A x + s • b, 0)` encoding an affine vector field
`x ↦ A x + b` on `E` inside the linear algebra `(E × ℝ) →L[ℝ] (E × ℝ)`. -/
noncomputable def augCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ContinuousLinearMap.prod
    (A.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight b)
    0

/-- Pointwise evaluation of `ProbabilityTheory.augCLM`. -/
@[simp] lemma augCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b x : E) (s : ℝ) :
    augCLM A b (x, s) = (A x + s • b, 0) := rfl

/-- Second coordinate of `ProbabilityTheory.augCLM` vanishes identically. -/
@[simp] lemma augCLM_apply_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (p : E × ℝ) :
    (augCLM A b p).2 = 0 := rfl

/-- Definitional formula for `ProbabilityTheory.augCLM`. -/
lemma augCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) :
    augCLM A b = ContinuousLinearMap.prod
      (A.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight b)
      0 := rfl

/-- Square evaluation `(augCLM A b ^ 2) (x, s) = (A (A x + s • b), 0)`. -/
lemma augCLM_sq_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b x : E) (s : ℝ) :
    (augCLM A b ^ 2) (x, s) = (A (A x + s • b), 0) := by
  rw [sq]
  change augCLM A b (augCLM A b (x, s)) = _
  simp [augCLM_apply]

/-- Additivity of `ProbabilityTheory.augCLM` in `(A, b)`. -/
lemma augCLM_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₁ A₂ : E →L[ℝ] E) (b₁ b₂ : E) :
    augCLM (A₁ + A₂) (b₁ + b₂) = augCLM A₁ b₁ + augCLM A₂ b₂ := by
  refine ContinuousLinearMap.ext fun ⟨x, s⟩ ↦ Prod.ext ?_ ?_
  · change (A₁ x + A₂ x) + s • (b₁ + b₂) = (A₁ x + s • b₁) + (A₂ x + s • b₂)
    rw [smul_add]; abel
  · change (0 : ℝ) = 0 + 0; ring

/-- Scalar homogeneity of `ProbabilityTheory.augCLM` in `(A, b)`. -/
lemma augCLM_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A : E →L[ℝ] E) (b : E) :
    augCLM (c • A) (c • b) = c • augCLM A b := by
  refine ContinuousLinearMap.ext fun ⟨x, s⟩ ↦ Prod.ext ?_ ?_
  · change c • A x + s • (c • b) = c • (A x + s • b)
    rw [smul_add, smul_comm c s]
  · change (0 : ℝ) = c • (0 : ℝ); simp

/-- Zero value `augCLM 0 0 = 0`. -/
@[simp] lemma augCLM_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    augCLM (0 : E →L[ℝ] E) (0 : E) = 0 := by
  refine ContinuousLinearMap.ext fun ⟨x, s⟩ ↦ Prod.ext ?_ ?_
  · change (0 : E) + s • (0 : E) = 0; simp
  · rfl

/-- Global smooth flow $\Phi_t^{A,b}(x) = (\exp(t\,\mathrm{augCLM}\,A\,b)(x, 1))_1$ of the affine
vector field $x \mapsto A x + b$ on a Banach space $E$. -/
noncomputable def affineFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (t : ℝ) (x : E) : E :=
  (NormedSpace.exp (t • augCLM A b) (x, 1)).1

/-- Definitional formula for `ProbabilityTheory.affineFlow`. -/
lemma affineFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b : E) (t : ℝ) (x : E) :
    affineFlow A b t x = (NormedSpace.exp (t • augCLM A b) (x, 1)).1 := rfl

private lemma hasDerivAt_exp_smul_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : (E × ℝ) →L[ℝ] (E × ℝ)) (p : E × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • K) p).1)
      ((K (NormedSpace.exp (t • K) p)).1) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K))
      (K * NormedSpace.exp (t • K)) t := hasDerivAt_exp_smul_const' K t
  have h2 := (ContinuousLinearMap.apply ℝ (E × ℝ) p).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact h3

private lemma hasDerivAt_exp_smul_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : (E × ℝ) →L[ℝ] (E × ℝ)) (p : E × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • K) p).2)
      ((K (NormedSpace.exp (t • K) p)).2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K))
      (K * NormedSpace.exp (t • K)) t := hasDerivAt_exp_smul_const' K t
  have h2 := (ContinuousLinearMap.apply ℝ (E × ℝ) p).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact h3

private lemma affineFlow_snd_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b : E) (t : ℝ) (x : E) :
    (NormedSpace.exp (t • augCLM A b) (x, 1)).2 = 1 := by
  let K := augCLM A b
  let g : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • K) (x, 1)).2
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h := hasDerivAt_exp_smul_snd K (x, 1) s
    simpa [g, K, augCLM_apply_snd] using h
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simpa [g] using hconst

/-- Initial condition $\Phi_0^{A,b}(x) = x$ of `ProbabilityTheory.affineFlow`. -/
@[simp] lemma affineFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b x : E) :
    affineFlow A b 0 x = x := by
  simp [affineFlow]

/-- ODE derivative $\frac{d}{dt}\Phi_t^{A,b}(x) = A\Phi_t^{A,b}(x) + b$. -/
theorem hasDerivAt_affineFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ affineFlow A b s x) (A (affineFlow A b t x) + b) t := by
  let K := augCLM A b
  have h := hasDerivAt_exp_smul_fst K (x, 1) t
  have hsnd := affineFlow_snd_eq_one A b t x
  have hval : (K (NormedSpace.exp (t • K) (x, 1))).1 = A (affineFlow A b t x) + b := by
    rcases hpair : NormedSpace.exp (t • K) (x, 1) with ⟨y, s⟩
    have hy : y = affineFlow A b t x := by simp [affineFlow, K, hpair]
    have hs : s = 1 := by simpa [K, hpair] using hsnd
    simp [K, augCLM_apply, hy, hs]
  rwa [hval] at h

/-- Smoothness $t \mapsto \Phi_t^{A,b}(x) \in C^\infty$. -/
theorem contDiff_affineFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b x : E) :
    ContDiff ℝ ∞ (fun t ↦ affineFlow A b t x) := by
  let 𝔸 := (E × ℝ) →L[ℝ] (E × ℝ)
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝔸 → 𝔸) :=
    contDiff_iff_contDiffAt.mpr fun X ↦ (NormedSpace.exp_analytic X).contDiffAt
  have hsmul : ContDiff ℝ ∞ (fun t : ℝ ↦ t • augCLM A b) :=
    contDiff_id.smul contDiff_const
  let ev : ((E × ℝ) →L[ℝ] (E × ℝ)) →L[ℝ] (E × ℝ) :=
    ContinuousLinearMap.apply ℝ (E × ℝ) (x, 1)
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • augCLM A b)) := hexp.comp hsmul
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ ev (NormedSpace.exp (t • augCLM A b))) :=
    ev.contDiff.comp h1
  exact (ContinuousLinearMap.fst ℝ E ℝ).contDiff.comp h2

/-- Group law $\Phi_{s+t}^{A,b}(x) = \Phi_s^{A,b}(\Phi_t^{A,b}(x))$. -/
theorem affineFlow_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b x : E) (s t : ℝ) :
    affineFlow A b (s + t) x = affineFlow A b s (affineFlow A b t x) := by
  let K := augCLM A b
  have hcomm : Commute (s • K) (t • K) := (Commute.refl K).smul_left s |>.smul_right t
  have hrad : (NormedSpace.expSeries ℝ ((E × ℝ) →L[ℝ] (E × ℝ))).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℝ _
  have hmul : NormedSpace.exp (s • K + t • K) =
      NormedSpace.exp (s • K) * NormedSpace.exp (t • K) :=
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      (by simp [hrad]) (by simp [hrad])
  have hpair : NormedSpace.exp (t • K) (x, 1) = (affineFlow A b t x, 1) :=
    Prod.ext rfl (affineFlow_snd_eq_one A b t x)
  change (NormedSpace.exp ((s + t) • K) (x, 1)).1 = _
  rw [add_smul, hmul]
  change (NormedSpace.exp (s • K) (NormedSpace.exp (t • K) (x, 1))).1 = _
  rw [hpair]
  rfl

/-- Time-reversal identity $\Phi_t^{-A,-b}(x) = \Phi_{-t}^{A,b}(x)$. -/
theorem affineFlow_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b x : E) (t : ℝ) :
    affineFlow (-A) (-b) t x = affineFlow A b (-t) x := by
  have hK : augCLM (-A) (-b) = -augCLM A b := by
    have h := augCLM_smul (-1 : ℝ) A b
    simpa only [neg_one_smul] using h
  simp only [affineFlow, hK, smul_neg, neg_smul]

/-- Translation special case $\Phi_t^{0,b}(x) = x + t b$. -/
theorem affineFlow_zero_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b x : E) (t : ℝ) :
    affineFlow (0 : E →L[ℝ] E) b t x = x + t • b := by
  let g : ℝ → E := fun s ↦ affineFlow (0 : E →L[ℝ] E) b s x - (x + s • b)
  have hd : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 := hasDerivAt_affineFlow (0 : E →L[ℝ] E) b x s
    have h2 : HasDerivAt (fun u : ℝ ↦ x + u • b) b s := by
      have ha := (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const b)
      simpa only [zero_add, one_smul, id_eq] using ha
    have h3 := h1.fun_sub h2
    simpa [g] using h3
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have h0 : g 0 = 0 := by simp [g, affineFlow_zero]
  rw [h0] at hc
  exact sub_eq_zero.mp hc

/-- Every skew-symmetric affine flow $\Phi_t^{A,b}$ is a global isometry. -/
theorem isometry_affineFlow_of_skew {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
    (hskew : ∀ v : E, inner ℝ v (A v) = 0) (b : E) (t : ℝ) :
    Isometry (affineFlow A b t) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  let g : ℝ → ℝ := fun s ↦ ‖affineFlow A b s x - affineFlow A b s y‖ ^ 2
  have hd : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hdiff : HasDerivAt (fun u ↦ affineFlow A b u x - affineFlow A b u y)
        (A (affineFlow A b s x - affineFlow A b s y)) s := by
      have h1 := (hasDerivAt_affineFlow A b x s).fun_sub (hasDerivAt_affineFlow A b y s)
      have heq : (A (affineFlow A b s x) + b) - (A (affineFlow A b s y) + b) =
          A (affineFlow A b s x - affineFlow A b s y) := by rw [map_sub]; abel
      rwa [heq] at h1
    have hsq := hdiff.inner ℝ hdiff
    have hval : inner ℝ (affineFlow A b s x - affineFlow A b s y)
        (A (affineFlow A b s x - affineFlow A b s y)) = 0 := hskew _
    have hval2 : inner ℝ (affineFlow A b s x - affineFlow A b s y)
        (A (affineFlow A b s x - affineFlow A b s y)) +
        inner ℝ (A (affineFlow A b s x - affineFlow A b s y))
        (affineFlow A b s x - affineFlow A b s y) = 0 := by
      rw [hval, zero_add, real_inner_comm, hval]
    rw [hval2] at hsq
    convert hsq using 1
    ext u
    exact (real_inner_self_eq_norm_sq _).symm
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simp only [g, affineFlow_zero] at hc
  have hsqrt := congrArg Real.sqrt hc
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- First and second derivatives of $t \mapsto F(\Phi_t^{A,b}(x))$ at $t = 0$ equal
$V F(x)$ and $V(V F)(x)$ for $V(y) = A y + b$. -/
theorem vecFieldAct_affineFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b : E) {F : E → ℝ}
    (hF : ContDiff ℝ ∞ F) (x : E) :
    deriv (fun t ↦ F (affineFlow A b t x)) 0 = vecFieldAct (fun y ↦ A y + b) F x ∧
    deriv (deriv (fun t ↦ F (affineFlow A b t x))) 0 =
      vecFieldAct (fun y ↦ A y + b) (vecFieldAct (fun y ↦ A y + b) F) x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ F (affineFlow A b s x))
      (vecFieldAct (fun y ↦ A y + b) F (affineFlow A b t x)) t := fun t ↦ by
    have h := (hdF (affineFlow A b t x)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_affineFlow A b x t)
    rwa [← vecFieldAct_eq_fderiv (fun y ↦ A y + b) (hdF (affineFlow A b t x))] at h
  have hG_sm : ContDiff ℝ ∞ (vecFieldAct (fun y ↦ A y + b) F) :=
    contDiff_vecFieldAct (A.contDiff.add contDiff_const) hF
  have hdG : Differentiable ℝ (vecFieldAct (fun y ↦ A y + b) F) :=
    hG_sm.differentiable (by simp)
  have hderiv_eq : deriv (fun s ↦ F (affineFlow A b s x)) =
      fun t ↦ vecFieldAct (fun y ↦ A y + b) F (affineFlow A b t x) :=
    funext fun t ↦ (h1 t).deriv
  have h2 : HasDerivAt (fun t ↦ vecFieldAct (fun y ↦ A y + b) F (affineFlow A b t x))
      (vecFieldAct (fun y ↦ A y + b) (vecFieldAct (fun y ↦ A y + b) F) x) 0 := by
    have hγ0 : HasDerivAt (fun s ↦ affineFlow A b s x) (A x + b) 0 := by
      simpa [affineFlow_zero] using hasDerivAt_affineFlow A b x 0
    have h0 : HasFDerivAt (vecFieldAct (fun y ↦ A y + b) F)
        (fderiv ℝ (vecFieldAct (fun y ↦ A y + b) F) x) (affineFlow A b 0 x) := by
      rw [affineFlow_zero]; exact (hdG x).hasFDerivAt
    have h := h0.comp_hasDerivAt 0 hγ0
    rw [← vecFieldAct_eq_fderiv (fun y ↦ A y + b) (hdG x)] at h
    exact h
  refine ⟨?_, ?_⟩
  · simpa [affineFlow_zero] using (h1 0).deriv
  · rw [hderiv_eq]; exact h2.deriv

/-- Cubic Taylor remainder bound for `t ↦ affineFlow A b t x₀` around `t = 0`. -/
theorem affineFlow_cubic_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (b x₀ : E) :
    ∃ Cx δx : ℝ, 0 < δx ∧ ∀ t : ℝ, |t| < δx →
      ‖affineFlow A b t x₀ -
        (x₀ + t • (A x₀ + b) + (t ^ 2 / 2) • (A (A x₀ + b)))‖ ≤
        Cx * |t| ^ 3 := by
  let K := augCLM A b
  let δx : ℝ := (‖K‖ + 1)⁻¹
  have hδx : 0 < δx := inv_pos.mpr (by positivity)
  refine ⟨Real.exp 1 * ‖K‖ ^ 3 * ‖(x₀, (1 : ℝ))‖, δx, hδx, fun t ht ↦ ?_⟩
  have hnorm_le : ‖t • K‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hlt : |t| * (‖K‖ + 1) < 1 := by
      rwa [← lt_div_iff₀ (by positivity : 0 < ‖K‖ + 1), one_div]
    nlinarith [abs_nonneg t]
  have hrem := norm_exp_cubic_rem hnorm_le
  let P : (E × ℝ) →L[ℝ] (E × ℝ) := 1 + t • K + (1 / 2 : ℝ) • (t • K) ^ 2
  have hlin : P (x₀, (1 : ℝ)) =
      (x₀ + t • (A x₀ + b) + (t ^ 2 / 2) • A (A x₀ + b), (1 : ℝ)) := by
    have hsq : (t • K) ^ 2 = (t ^ 2) • (K ^ 2) := by
      rw [sq, sq, smul_mul_smul_comm, ← sq, ← sq]
    dsimp only [P]
    rw [hsq]
    refine Prod.ext ?_ ?_
    · change (x₀ + t • (K (x₀, 1)).1) +
          ((1 / 2 : ℝ) • (t ^ 2 • ((K ^ 2) (x₀, 1)).1)) = _
      simp only [K, augCLM_apply, augCLM_sq_apply, one_smul, smul_smul]
      rw [show (1 / 2 : ℝ) * t ^ 2 = t ^ 2 / 2 by ring]
    · change ((1 : ℝ) + t • (K (x₀, 1)).2) +
          ((1 / 2 : ℝ) • (t ^ 2 • ((K ^ 2) (x₀, 1)).2)) = 1
      simp [K, augCLM_apply, augCLM_sq_apply]
  have hf1 : affineFlow A b t x₀ - (x₀ + t • (A x₀ + b) + (t ^ 2 / 2) • A (A x₀ + b)) =
      ((NormedSpace.exp (t • K) - P) (x₀, (1 : ℝ))).1 := by
    have hsub := congrArg Prod.fst hlin
    dsimp only at hsub
    rw [← hsub]
    rfl
  rw [hf1]
  calc ‖((NormedSpace.exp (t • K) - P) (x₀, (1 : ℝ))).1‖
      ≤ ‖(NormedSpace.exp (t • K) - P) (x₀, (1 : ℝ))‖ := norm_fst_le _
    _ ≤ ‖NormedSpace.exp (t • K) - P‖ * ‖(x₀, (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Real.exp 1 * ‖t • K‖ ^ 3) * ‖(x₀, (1 : ℝ))‖ :=
        mul_le_mul_of_nonneg_right hrem (norm_nonneg _)
    _ = Real.exp 1 * ‖K‖ ^ 3 * ‖(x₀, (1 : ℝ))‖ * |t| ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]; ring

/-- Cubic Taylor remainder bound for a composed exponential transport
`t ↦ (NormedSpace.exp (Φ (γ t - x₀)) (y₀, 1)).1` along a curve `γ` with cubic remainder. -/
theorem exp_composed_cubic_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Φ : E →L[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)))
    {γ : ℝ → E} {x₀ v₁ v₂ y₀ : E} {Cx δx : ℝ} (hδx : 0 < δx)
    (hγ_rem : ∀ t : ℝ, |t| < δx →
      ‖γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂)‖ ≤ Cx * |t| ^ 3) :
    ∃ Cy δy : ℝ, 0 < δy ∧ ∀ t : ℝ, |t| < δy →
      ‖(NormedSpace.exp (Φ (γ t - x₀)) (y₀, (1 : ℝ))).1 -
        (y₀ + t • (Φ v₁ (y₀, (1 : ℝ))).1 +
          (t ^ 2 / 2) •
            ((Φ v₂ (y₀, (1 : ℝ))).1 + ((Φ v₁ ^ 2) (y₀, (1 : ℝ))).1))‖ ≤
        Cy * |t| ^ 3 := by
  let K₁ := Φ v₁
  let K₂ := Φ v₂
  have hCx_nn : 0 ≤ Cx := by
    have h1 := hγ_rem (δx / 2) (by rw [abs_of_pos (half_pos hδx)]; linarith)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1)
      (pow_pos (abs_pos.mpr (ne_of_gt (half_pos hδx))) 3)
  let MΦ : ℝ := ‖K₁‖ + ‖K₂‖ / 2 + ‖Φ‖ * Cx
  let δy : ℝ := min δx (min 1 (MΦ + 1)⁻¹)
  have hδy : 0 < δy := lt_min hδx (lt_min zero_lt_one (inv_pos.mpr (by positivity)))
  let Cz : ℝ := ‖Φ‖ * Cx + (‖K₁‖ * ‖K₂‖ + ‖K₂‖ ^ 2 / 4 +
    (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx)) / 2 +
    Real.exp 1 * MΦ ^ 3
  refine ⟨Cz * ‖(y₀, (1 : ℝ))‖, δy, hδy, fun t ht ↦ ?_⟩
  have htδx : |t| < δx := lt_of_lt_of_le ht (min_le_left _ _)
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))).le
  have htM : |t| * (MΦ + 1) < 1 := by
    have hlt := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    rwa [← lt_div_iff₀ (by positivity : 0 < MΦ + 1), one_div]
  let X := Φ (γ t - x₀)
  let P := t • K₁ + (t ^ 2 / 2) • K₂
  let R := X - P
  have hR : ‖R‖ ≤ ‖Φ‖ * Cx * |t| ^ 3 := by
    have hR_eq : R = Φ (γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂)) := by
      have hv : γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂) =
          (γ t - x₀) - (t • v₁ + (t ^ 2 / 2) • v₂) := by abel
      dsimp only [R, X, P, K₁, K₂]
      rw [hv, map_sub Φ (γ t - x₀), map_add, map_smul, map_smul]
    rw [hR_eq]
    calc ‖Φ (γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂))‖
        ≤ ‖Φ‖ * ‖γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂)‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * (Cx * |t| ^ 3) :=
          mul_le_mul_of_nonneg_left (hγ_rem t htδx) (norm_nonneg Φ)
      _ = ‖Φ‖ * Cx * |t| ^ 3 := by ring
  have hP_norm : ‖P‖ ≤ (‖K₁‖ + ‖K₂‖ / 2) * |t| := by
    have h2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have ha := norm_add_le (t • K₁) ((t ^ 2 / 2) • K₂)
    have hb : ‖t • K₁‖ = |t| * ‖K₁‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hc : ‖(t ^ 2 / 2) • K₂‖ = (|t| ^ 2 / 2) * ‖K₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg t) zero_le_two), sq_abs]
    have hd : (|t| ^ 2 / 2) * ‖K₂‖ ≤ (|t| / 2) * ‖K₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg K₂)
    linarith
  have hX_norm : ‖X‖ ≤ MΦ * |t| := by
    have hX_eq : X = P + R := (add_sub_cancel P X).symm
    rw [hX_eq]
    have ht3 : |t| ^ 3 ≤ |t| := by
      calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht1) (abs_nonneg t)
        _ = |t| := mul_one _
    have ha := norm_add_le P R
    have hb : ‖Φ‖ * Cx * |t| ^ 3 ≤ ‖Φ‖ * Cx * |t| :=
      mul_le_mul_of_nonneg_left ht3 (mul_nonneg (norm_nonneg Φ) hCx_nn)
    dsimp only [MΦ]
    linarith
  have hX_le1 : ‖X‖ ≤ 1 := hX_norm.trans (by nlinarith [abs_nonneg t])
  have hexp_rem := norm_exp_cubic_rem hX_le1
  have hXsq_diff : ‖X ^ 2 - (t ^ 2) • (K₁ ^ 2)‖ ≤
      (‖K₁‖ * ‖K₂‖ + ‖K₂‖ ^ 2 / 4 +
        (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx)) * |t| ^ 3 := by
    have hPsq : P ^ 2 - (t ^ 2) • (K₁ ^ 2) =
        (t ^ 3 / 2) • (K₁ * K₂ + K₂ * K₁) + (t ^ 4 / 4) • (K₂ ^ 2) := by
      have h1 : P ^ 2 = (t ^ 2) • (K₁ ^ 2) + (t ^ 3 / 2) • (K₁ * K₂) +
          (t ^ 3 / 2) • (K₂ * K₁) + (t ^ 4 / 4) • (K₂ ^ 2) := by
        dsimp only [P]
        rw [sq, mul_add, add_mul, add_mul, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, ← sq K₁, ← sq K₂,
          show t * t = t ^ 2 by ring,
          show t * (t ^ 2 / 2) = t ^ 3 / 2 by ring,
          show (t ^ 2 / 2) * t = t ^ 3 / 2 by ring,
          show (t ^ 2 / 2) * (t ^ 2 / 2) = t ^ 4 / 4 by ring]
        abel
      rw [h1, smul_add]; abel
    have hPsq_b : ‖P ^ 2 - (t ^ 2) • (K₁ ^ 2)‖ ≤
        (‖K₁‖ * ‖K₂‖ + ‖K₂‖ ^ 2 / 4) * |t| ^ 3 := by
      rw [hPsq]
      have h1 : ‖(t ^ 3 / 2) • (K₁ * K₂ + K₂ * K₁)‖ ≤
          ‖K₁‖ * ‖K₂‖ * |t| ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hmul : ‖K₁ * K₂ + K₂ * K₁‖ ≤ 2 * (‖K₁‖ * ‖K₂‖) := by
          have ha := norm_add_le (K₁ * K₂) (K₂ * K₁)
          have hb := norm_mul_le K₁ K₂
          have hc := norm_mul_le K₂ K₁
          linarith
        calc |t| ^ 3 / 2 * ‖K₁ * K₂ + K₂ * K₁‖
            ≤ |t| ^ 3 / 2 * (2 * (‖K₁‖ * ‖K₂‖)) :=
              mul_le_mul_of_nonneg_left hmul (div_nonneg (pow_nonneg (abs_nonneg t) 3)
                zero_le_two)
          _ = ‖K₁‖ * ‖K₂‖ * |t| ^ 3 := by ring
      have h2 : ‖(t ^ 4 / 4) • (K₂ ^ 2)‖ ≤ (‖K₂‖ ^ 2 / 4) * |t| ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity : 0 ≤ t ^ 4) (by norm_num))]
        have ht4 : t ^ 4 ≤ |t| ^ 3 := by
          have h4 : |t| ^ 4 ≤ |t| ^ 3 := by
            calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
              _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg (abs_nonneg t) 3)
              _ = |t| ^ 3 := mul_one _
          have heq4 : t ^ 4 = |t| ^ 4 := by
            calc t ^ 4 = (t ^ 2) ^ 2 := by ring
              _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |t| ^ 4 := by ring
          linarith
        calc t ^ 4 / 4 * ‖K₂ ^ 2‖ ≤ |t| ^ 3 / 4 * ‖K₂‖ ^ 2 :=
              mul_le_mul (by linarith) (norm_pow_le' K₂ zero_lt_two) (norm_nonneg _)
                (div_nonneg (pow_nonneg (abs_nonneg t) 3) (by norm_num))
          _ = (‖K₂‖ ^ 2 / 4) * |t| ^ 3 := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hXR_eq : X ^ 2 - P ^ 2 = P * R + R * P + R * R := by
      have hX_eq : X = P + R := (add_sub_cancel P X).symm
      simp only [hX_eq, sq, mul_add, add_mul]; abel
    have hXR_b : ‖X ^ 2 - P ^ 2‖ ≤
        (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx) * |t| ^ 3 := by
      rw [hXR_eq]
      have hP_le : ‖P‖ ≤ ‖K₁‖ + ‖K₂‖ / 2 :=
        hP_norm.trans (mul_le_of_le_one_right (by positivity) ht1)
      have hR_le : ‖R‖ ≤ ‖Φ‖ * Cx :=
        hR.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg Φ) hCx_nn)
          (pow_le_one₀ (abs_nonneg t) ht1))
      have h1 : ‖P * R + R * P + R * R‖ ≤ (2 * ‖P‖ + ‖R‖) * ‖R‖ := by
        have ha := norm_add_le (P * R + R * P) (R * R)
        have hb := norm_add_le (P * R) (R * P)
        have hc := norm_mul_le P R
        have hd := norm_mul_le R P
        have he := norm_mul_le R R
        linarith
      calc ‖P * R + R * P + R * R‖
          ≤ (2 * ‖P‖ + ‖R‖) * ‖R‖ := h1
        _ ≤ (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx * |t| ^ 3) :=
            mul_le_mul (by linarith) hR (norm_nonneg R) (by positivity)
        _ = (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx) * |t| ^ 3 := by
            ring
    have htri : X ^ 2 - (t ^ 2) • (K₁ ^ 2) =
        (X ^ 2 - P ^ 2) + (P ^ 2 - (t ^ 2) • (K₁ ^ 2)) := by abel
    rw [htri]
    exact (norm_add_le _ _).trans (by linarith)
  let Q := (1 : (E × ℝ) →L[ℝ] (E × ℝ)) + t • K₁ + (t ^ 2 / 2) • (K₂ + K₁ ^ 2)
  have hQX : NormedSpace.exp X - Q =
      (NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)) +
        R + (1 / 2 : ℝ) • (X ^ 2 - (t ^ 2) • (K₁ ^ 2)) := by
    dsimp only [Q, R, P]
    rw [smul_add, smul_sub, smul_smul, show (1 / 2 : ℝ) * t ^ 2 = t ^ 2 / 2 by ring]
    abel
  have hQX_norm : ‖NormedSpace.exp X - Q‖ ≤ Cz * |t| ^ 3 := by
    rw [hQX]
    have h1 := norm_add_le
      ((NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)) + R)
      ((1 / 2 : ℝ) • (X ^ 2 - (t ^ 2) • (K₁ ^ 2)))
    have h2 := norm_add_le (NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)) R
    have h3 : ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤
        Real.exp 1 * MΦ ^ 3 * |t| ^ 3 := by
      calc ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖
          ≤ Real.exp 1 * ‖X‖ ^ 3 := hexp_rem
        _ ≤ Real.exp 1 * (MΦ * |t|) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hX_norm 3)
              (Real.exp_pos 1).le
        _ = Real.exp 1 * MΦ ^ 3 * |t| ^ 3 := by rw [mul_pow]; ring
    have h4 : ‖(1 / 2 : ℝ) • (X ^ 2 - (t ^ 2) • (K₁ ^ 2))‖ ≤
        ((‖K₁‖ * ‖K₂‖ + ‖K₂‖ ^ 2 / 4 +
          (2 * (‖K₁‖ + ‖K₂‖ / 2) + ‖Φ‖ * Cx) * (‖Φ‖ * Cx)) / 2) *
          |t| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    dsimp only [Cz]
    linarith
  have hQ_eval : (Q (y₀, (1 : ℝ))).1 =
      y₀ + t • (K₁ (y₀, (1 : ℝ))).1 +
        (t ^ 2 / 2) • ((K₂ (y₀, (1 : ℝ))).1 + ((K₁ ^ 2) (y₀, (1 : ℝ))).1) := rfl
  have hsub_eq : (NormedSpace.exp X (y₀, (1 : ℝ))).1 -
      (y₀ + t • (K₁ (y₀, (1 : ℝ))).1 +
        (t ^ 2 / 2) • ((K₂ (y₀, (1 : ℝ))).1 + ((K₁ ^ 2) (y₀, (1 : ℝ))).1)) =
      ((NormedSpace.exp X - Q) (y₀, (1 : ℝ))).1 := by
    rw [← hQ_eval]; rfl
  rw [hsub_eq]
  calc ‖((NormedSpace.exp X - Q) (y₀, (1 : ℝ))).1‖
      ≤ ‖(NormedSpace.exp X - Q) (y₀, (1 : ℝ))‖ := norm_fst_le _
    _ ≤ ‖NormedSpace.exp X - Q‖ * ‖(y₀, (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Cz * |t| ^ 3 * ‖(y₀, (1 : ℝ))‖ :=
        mul_le_mul_of_nonneg_right hQX_norm (norm_nonneg _)
    _ = Cz * ‖(y₀, (1 : ℝ))‖ * |t| ^ 3 := by ring

end AffineKillingFlowCore

end ProbabilityTheory
