module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Derivative-Free Trust-Region Global Convergence and Iteration Complexity

First-order global convergence and `O(ε⁻²)` iteration-complexity theory for derivative-free
trust-region methods using fully linear quadratic models on arbitrary real inner product spaces `E`,
covering both the unclamped criticality-safeguarded regime (`Δ_min = 0`, yielding exact asymptotic
stationarity `liminf_{k → ∞} ‖∇ f(x_k)‖ = 0`) and the radius-floored regime (`Δ_min > 0`, yielding
stationarity down to an explicit `O(Δ_min)` threshold), together with concrete 1D sharpness
witnesses for both the radius floor and the model-gradient criticality safeguard.

## Main declarations

- **Small-radius high-success property**:
  `PaperLib.Optimization.dfoRadiusStepCoeff`, `PaperLib.Optimization.dfoRadiusStepCoeff_def`,
  `PaperLib.Optimization.dfoRadiusStepCoeff_pos`,
  `PaperLib.Optimization.dfo_small_radius_high_success`.
- **First-order global convergence**:
  `PaperLib.Optimization.dfo_global_convergence_unclamped`,
  `PaperLib.Optimization.dfo_global_convergence_floored`.
- **`O(ε⁻²)` iteration complexity**:
  `PaperLib.Optimization.dfo_succ_iter_complexity`,
  `PaperLib.Optimization.dfo_total_iter_complexity_unclamped`.
-/

public section

open Filter Finset
open scoped Gradient InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Section 1: Small-radius high-success property -/

section SmallRadiusSuccess

/-- Dimensionless radius-to-gradient threshold constant
`c₀ = min { 1 / (2 * κ_eg), 1 / (2 * μ), 1 / (2 * κ_B), κ_c * (1 - η₂) / (8 * κ_ef) }`
governing the small-radius high-success regime of derivative-free trust-region methods. -/
noncomputable def dfoRadiusStepCoeff (κ_ef κ_eg κ_B μ κ_c η₂ : ℝ) : ℝ :=
  min (1 / (2 * κ_eg))
    (min (1 / (2 * μ))
      (min (1 / (2 * κ_B)) (κ_c * (1 - η₂) / (8 * κ_ef))))

/-- Definitional unfolding of `dfoRadiusStepCoeff`. -/
theorem dfoRadiusStepCoeff_def (κ_ef κ_eg κ_B μ κ_c η₂ : ℝ) :
    dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ =
      min (1 / (2 * κ_eg))
        (min (1 / (2 * μ))
          (min (1 / (2 * κ_B)) (κ_c * (1 - η₂) / (8 * κ_ef)))) := by
  rfl

/-- Positivity of `dfoRadiusStepCoeff` when all model-accuracy, curvature, criticality, Cauchy, and
high-success parameters lie in their standard positive ranges. -/
theorem dfoRadiusStepCoeff_pos {κ_ef κ_eg κ_B μ κ_c η₂ : ℝ}
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c) (hη₂ : η₂ < 1) :
    0 < dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ := by
  rw [dfoRadiusStepCoeff_def]
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
  have h1η : 0 < 1 - η₂ := sub_pos.mpr hη₂
  positivity

/-- **Small-Radius High-Success Property**: whenever `‖∇ f x‖ ≥ ε > 0` and the trust-region radius
satisfies `0 < Δ ≤ c₀ * ε` under fully linear model error bounds and Cauchy-type predicted
decrease, the model gradient satisfies `‖g‖ ≥ ε / 2` and `‖g‖ ≥ μ * Δ`, the predicted decrease
satisfies `pred ≥ (κ_c * ε / 4) * Δ > 0`, and the reduction ratio satisfies `ρ ≥ η₂`. -/
theorem dfo_small_radius_high_success {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f Q : E → ℝ} {x g d : E} {Δ ε κ_ef κ_eg κ_B μ κ_c η₂ : ℝ}
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c) (hη₂ : η₂ < 1)
    (hε : 0 < ε) (hΔ : 0 < Δ)
    (hΔ_le : Δ ≤ dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ * ε)
    (hgrad_lb : ε ≤ ‖∇ f x‖)
    (herr_g : ‖∇ f x - g‖ ≤ κ_eg * Δ)
    (herr_f : ∀ v : E, ‖v‖ ≤ Δ → |f (x + v) - Q (x + v)| ≤ κ_ef * Δ ^ 2)
    (hd_ball : ‖d‖ ≤ Δ)
    (hpred_lb : (κ_c / 2) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤ Q x - Q (x + d)) :
    ε / 2 ≤ ‖g‖ ∧
      μ * Δ ≤ ‖g‖ ∧
      (κ_c * ε / 4) * Δ ≤ Q x - Q (x + d) ∧
      0 < Q x - Q (x + d) ∧
      η₂ ≤ (f x - f (x + d)) / (Q x - Q (x + d)) := by
  have hc₀_le1 : dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ ≤ 1 / (2 * κ_eg) :=
    min_le_left _ _
  have hc₀_le2 : dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ ≤ 1 / (2 * μ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_le3 : dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ ≤ 1 / (2 * κ_B) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₀_le4 :
      dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ ≤ κ_c * (1 - η₂) / (8 * κ_ef) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔ_eg : κ_eg * Δ ≤ ε / 2 := by
    have h1 : Δ ≤ (1 / (2 * κ_eg)) * ε := hΔ_le.trans (mul_le_mul_of_nonneg_right hc₀_le1 hε.le)
    calc κ_eg * Δ ≤ κ_eg * ((1 / (2 * κ_eg)) * ε) := mul_le_mul_of_nonneg_left h1 hκ_eg.le
      _ = ε / 2 := by field_simp [hκ_eg.ne']
  have hg_lb : ε / 2 ≤ ‖g‖ := by
    have htri : ‖∇ f x‖ - ‖∇ f x - g‖ ≤ ‖g‖ := by
      have h := norm_sub_norm_le (∇ f x) (∇ f x - g)
      simpa only [sub_sub_cancel] using h
    linarith
  have hμΔ : μ * Δ ≤ ‖g‖ := by
    have h1 : Δ ≤ (1 / (2 * μ)) * ε := hΔ_le.trans (mul_le_mul_of_nonneg_right hc₀_le2 hε.le)
    have h2 : μ * Δ ≤ ε / 2 := by
      calc μ * Δ ≤ μ * ((1 / (2 * μ)) * ε) := mul_le_mul_of_nonneg_left h1 hμ.le
        _ = ε / 2 := by field_simp [hμ.ne']
    exact h2.trans hg_lb
  have hΔ_le_gB : Δ ≤ ‖g‖ / κ_B := by
    have h1 : Δ ≤ (1 / (2 * κ_B)) * ε := hΔ_le.trans (mul_le_mul_of_nonneg_right hc₀_le3 hε.le)
    have h2 : κ_B * Δ ≤ ε / 2 := by
      calc κ_B * Δ ≤ κ_B * ((1 / (2 * κ_B)) * ε) := mul_le_mul_of_nonneg_left h1 hκ_B.le
        _ = ε / 2 := by field_simp [hκ_B.ne']
    rw [le_div_iff₀ hκ_B]
    linarith
  set pred := Q x - Q (x + d)
  have hpred : (κ_c * ε / 4) * Δ ≤ pred := by
    have hmin : min Δ (‖g‖ / κ_B) = Δ := min_eq_left hΔ_le_gB
    have h1 : (κ_c / 2) * ‖g‖ * Δ ≤ pred := by simpa only [hmin] using hpred_lb
    have h2 : (κ_c * ε / 4) * Δ ≤ (κ_c / 2) * ‖g‖ * Δ := by
      have hmul : (κ_c / 2) * (ε / 2) ≤ (κ_c / 2) * ‖g‖ :=
        mul_le_mul_of_nonneg_left hg_lb (by positivity)
      calc (κ_c * ε / 4) * Δ = ((κ_c / 2) * (ε / 2)) * Δ := by ring
        _ ≤ ((κ_c / 2) * ‖g‖) * Δ := mul_le_mul_of_nonneg_right hmul hΔ.le
    exact h2.trans h1
  have hpred_pos : 0 < pred := lt_of_lt_of_le (by positivity) hpred
  have herr0 : |f x - Q x| ≤ κ_ef * Δ ^ 2 := by
    have h0 := herr_f 0 (by simp [hΔ.le])
    simpa only [add_zero] using h0
  have herrd : |f (x + d) - Q (x + d)| ≤ κ_ef * Δ ^ 2 := herr_f d hd_ball
  have hnum_err : |(f x - f (x + d)) - pred| ≤ 2 * κ_ef * Δ ^ 2 := by
    have heq : (f x - f (x + d)) - pred = (f x - Q x) - (f (x + d) - Q (x + d)) := by
      dsimp only [pred]; ring
    rw [heq]
    calc |(f x - Q x) - (f (x + d) - Q (x + d))|
        ≤ |f x - Q x| + |f (x + d) - Q (x + d)| := abs_sub _ _
      _ ≤ κ_ef * Δ ^ 2 + κ_ef * Δ ^ 2 := add_le_add herr0 herrd
      _ = 2 * κ_ef * Δ ^ 2 := by ring
  have hratio_err : |(f x - f (x + d)) / pred - 1| ≤ 1 - η₂ := by
    have hdiv : (f x - f (x + d)) / pred - 1 = ((f x - f (x + d)) - pred) / pred := by
      field_simp [hpred_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hpred_pos, div_le_iff₀ hpred_pos]
    have h1 : Δ ≤ (κ_c * (1 - η₂) / (8 * κ_ef)) * ε :=
      hΔ_le.trans (mul_le_mul_of_nonneg_right hc₀_le4 hε.le)
    have h2 : 8 * κ_ef * Δ ≤ κ_c * (1 - η₂) * ε := by
      calc 8 * κ_ef * Δ ≤ 8 * κ_ef * ((κ_c * (1 - η₂) / (8 * κ_ef)) * ε) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = κ_c * (1 - η₂) * ε := by field_simp [hκ_ef.ne']
    calc |(f x - f (x + d)) - pred| ≤ 2 * κ_ef * Δ ^ 2 := hnum_err
      _ = (8 * κ_ef * Δ) * (Δ / 4) := by ring
      _ ≤ (κ_c * (1 - η₂) * ε) * (Δ / 4) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 - η₂) * ((κ_c * ε / 4) * Δ) := by ring
      _ ≤ (1 - η₂) * pred := mul_le_mul_of_nonneg_left hpred (sub_nonneg.mpr hη₂.le)
  have hρ_ge : η₂ ≤ (f x - f (x + d)) / pred := by
    have hlow := (abs_sub_le_iff.mp hratio_err).2
    linarith
  exact ⟨hg_lb, hμΔ, hpred, hpred_pos, hρ_ge⟩

end SmallRadiusSuccess

/-! ### Section 2: Global convergence and `O(ε⁻²)` iteration complexity -/

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma dfo_succ_step_decrease {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} {η₁ κ_B μ κ_c : ℝ}
    (hη₁ : 0 < η₁) (hκ_B : 0 < κ_B) (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hΔ_pos : ∀ k, 0 < Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    {k : ℕ} (hk : k ∈ S) :
    η₁ * ((κ_c * μ / 2) * min 1 (μ / κ_B)) * Δ k ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  have hg : μ * Δ k ≤ ‖g k‖ := hsucc_crit k hk
  have hΔk : 0 < Δ k := hΔ_pos k
  have hgB : (μ / κ_B) * Δ k ≤ ‖g k‖ / κ_B := by
    calc (μ / κ_B) * Δ k = (μ * Δ k) / κ_B := by ring
      _ ≤ ‖g k‖ / κ_B := div_le_div_of_nonneg_right hg hκ_B.le
  have hmin : min 1 (μ / κ_B) * Δ k ≤ min (Δ k) (‖g k‖ / κ_B) := by
    rw [min_mul_of_nonneg _ _ hΔk.le, one_mul]
    exact min_le_min le_rfl hgB
  have hpred : ((κ_c * μ / 2) * min 1 (μ / κ_B)) * Δ k ^ 2 ≤ Q k (x k) - Q k (x k + d k) := by
    have h1 : (κ_c / 2) * (μ * Δ k) * (min 1 (μ / κ_B) * Δ k) ≤
        (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) := by
      have hleft : (κ_c / 2) * (μ * Δ k) ≤ (κ_c / 2) * ‖g k‖ :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      exact mul_le_mul hleft hmin (by positivity) (by positivity)
    calc ((κ_c * μ / 2) * min 1 (μ / κ_B)) * Δ k ^ 2
        = (κ_c / 2) * (μ * Δ k) * (min 1 (μ / κ_B) * Δ k) := by ring
      _ ≤ (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) := h1
      _ ≤ Q k (x k) - Q k (x k + d k) := hcauchy k
  calc η₁ * ((κ_c * μ / 2) * min 1 (μ / κ_B)) * Δ k ^ 2
      = η₁ * (((κ_c * μ / 2) * min 1 (μ / κ_B)) * Δ k ^ 2) := by ring
    _ ≤ η₁ * (Q k (x k) - Q k (x k + d k)) := mul_le_mul_of_nonneg_left hpred hη₁.le
    _ ≤ f (x k) - f (x (k + 1)) := hsucc_dec k hk

private lemma dfo_radius_lower_bound {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} {η₁ η₂ γ_dec κ_ef κ_eg κ_B μ κ_c Δ_min ε : ℝ}
    (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hΔ_min : 0 ≤ Δ_min)
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) Δ_min)
    {K₀ K : ℕ} (hε_gt : Δ_min / dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ < ε)
    (hgrad_ge : ∀ k, K₀ ≤ k → k < K → ε ≤ ‖∇ f (x k)‖) :
    ∀ k, K₀ ≤ k → k ≤ K →
      min (Δ K₀) (γ_dec * (dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ * ε)) ≤ Δ k := by
  set c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
  have hc₀_pos : 0 < c₀ := dfoRadiusStepCoeff_pos hκ_ef hκ_eg hκ_B hμ hκ_c hη₂
  have hε_pos : 0 < ε := lt_of_le_of_lt (div_nonneg hΔ_min hc₀_pos.le) hε_gt
  set Δ_bar := c₀ * ε
  set Δ_low := min (Δ K₀) (γ_dec * Δ_bar)
  intro k hk₀ hkK
  induction k, hk₀ using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ k hk₀ ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hkK
    have ih' : Δ_low ≤ Δ k := ih hk_lt.le
    by_cases hbig : Δ_bar < Δ k
    · by_cases hkS : k ∈ S
      · calc Δ_low ≤ γ_dec * Δ_bar := min_le_right _ _
          _ ≤ γ_dec * Δ k := mul_le_mul_of_nonneg_left hbig.le hγ_dec_pos.le
          _ ≤ Δ (k + 1) := hsucc_rad k hkS
      · rw [hunsucc_rad k hkS]
        calc Δ_low ≤ γ_dec * Δ_bar := min_le_right _ _
          _ ≤ γ_dec * Δ k := mul_le_mul_of_nonneg_left hbig.le hγ_dec_pos.le
          _ ≤ max (γ_dec * Δ k) Δ_min := le_max_left _ _
    · push Not at hbig
      obtain ⟨_, hμΔ, _, hpred_pos, hρ_ge⟩ := dfo_small_radius_high_success
        hκ_ef hκ_eg hκ_B hμ hκ_c hη₂ hε_pos (hΔ_pos k) hbig
        (hgrad_ge k hk₀ hk_lt) (herr_g k) (herr_f k) (hstep k) (hcauchy k)
      have hkS : k ∈ S := hsucc_of k hμΔ hpred_pos (hη₁₂.trans hρ_ge)
      exact ih'.trans (hhigh_rad k hkS hρ_ge)

private lemma dfo_eventually_not_all_ge {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} {f_inf η₁ η₂ γ_dec κ_ef κ_eg κ_B μ κ_c Δ_min ε : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_lt : γ_dec < 1)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hΔ_min : 0 ≤ Δ_min)
    (hlower : ∀ k, f_inf ≤ f (x k))
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) Δ_min)
    (hε_gt : Δ_min / dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ < ε) :
    ¬ ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ε ≤ ‖∇ f (x k)‖ := by
  classical
  rintro ⟨K₀, hgrad⟩
  set c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
  have hc₀_pos : 0 < c₀ := dfoRadiusStepCoeff_pos hκ_ef hκ_eg hκ_B hμ hκ_c hη₂
  have hε_pos : 0 < ε := lt_of_le_of_lt (div_nonneg hΔ_min hc₀_pos.le) hε_gt
  set Δ_bar := c₀ * ε
  set Δ_low := min (Δ K₀) (γ_dec * Δ_bar)
  have hΔ_low_pos : 0 < Δ_low := lt_min (hΔ_pos K₀) (by positivity)
  have hΔ_ge : ∀ k, K₀ ≤ k → Δ_low ≤ Δ k := fun k hk₀ ↦
    dfo_radius_lower_bound hη₁₂ hη₂ hγ_dec_pos hκ_ef hκ_eg hκ_B hμ hκ_c hΔ_min
      hΔ_pos herr_g herr_f hstep hcauchy hsucc_of hsucc_rad hhigh_rad hunsucc_rad
      hε_gt (fun j hj _ ↦ hgrad j hj) k hk₀ le_rfl
  have hfreq_succ : ∀ M : ℕ, K₀ ≤ M → ∃ k : ℕ, M ≤ k ∧ k ∈ S := by
    intro M hKM
    by_contra hno
    push Not at hno
    have hΔM_pos : 0 < Δ M := hΔ_pos M
    have hpow : ∀ j : ℕ, Δ (M + (j + 1)) = max (γ_dec ^ (j + 1) * Δ M) Δ_min := by
      intro j
      induction j with
      | zero =>
        rw [pow_one]
        exact hunsucc_rad M (hno M le_rfl)
      | succ j ih =>
        rw [show M + (j + 1 + 1) = (M + (j + 1)) + 1 by omega,
          hunsucc_rad (M + (j + 1)) (hno (M + (j + 1)) (Nat.le_add_right M (j + 1))), ih]
        rcases le_total (γ_dec ^ (j + 1) * Δ M) Δ_min with hle | hge
        · have h1 : γ_dec * Δ_min ≤ Δ_min := by
            calc γ_dec * Δ_min ≤ 1 * Δ_min := mul_le_mul_of_nonneg_right hγ_dec_lt.le hΔ_min
              _ = Δ_min := one_mul _
          have h2 : γ_dec ^ (j + 1 + 1) * Δ M ≤ Δ_min := by
            rw [pow_succ', mul_assoc]
            exact (mul_le_mul_of_nonneg_left hle hγ_dec_pos.le).trans h1
          rw [max_eq_right hle, max_eq_right h1, max_eq_right h2]
        · have heq : γ_dec * (γ_dec ^ (j + 1) * Δ M) = γ_dec ^ (j + 1 + 1) * Δ M := by
            rw [pow_succ' γ_dec (j + 1), mul_assoc]
          rw [max_eq_left hge, heq]
    have htend : Tendsto (fun j : ℕ ↦ γ_dec ^ (j + 1) * Δ M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ γ_dec ^ (j + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_dec_pos.le hγ_dec_lt).comp
          (tendsto_add_atTop_nat 1)
      simpa only [zero_mul] using h1.mul_const (Δ M)
    rcases eq_or_lt_of_le hΔ_min with rfl | hΔ_min_pos
    · have hev := (Metric.tendsto_nhds.mp htend Δ_low hΔ_low_pos).exists
      obtain ⟨j, hj⟩ := hev
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj
      have hMj := hpow j
      rw [max_eq_left (by positivity)] at hMj
      linarith [hΔ_ge (M + (j + 1)) (hKM.trans (Nat.le_add_right M (j + 1)))]
    · have hΔ_min_lt : Δ_min < Δ_bar := by
        dsimp only [Δ_bar]
        rw [mul_comm]
        exact (div_lt_iff₀ hc₀_pos).mp hε_gt
      have hev := (Metric.tendsto_nhds.mp htend Δ_min hΔ_min_pos).exists
      obtain ⟨j, hj⟩ := hev
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj
      have hMj : Δ (M + (j + 1)) = Δ_min := by
        rw [hpow j, max_eq_right hj.le]
      have hk_ge : K₀ ≤ M + (j + 1) := hKM.trans (Nat.le_add_right M (j + 1))
      obtain ⟨_, hμΔ, _, hpred_pos, hρ_ge⟩ := dfo_small_radius_high_success
        hκ_ef hκ_eg hκ_B hμ hκ_c hη₂ hε_pos (hΔ_pos (M + (j + 1))) (hMj ▸ hΔ_min_lt.le)
        (hgrad (M + (j + 1)) hk_ge) (herr_g (M + (j + 1))) (herr_f (M + (j + 1)))
        (hstep (M + (j + 1))) (hcauchy (M + (j + 1)))
      exact hno (M + (j + 1)) (Nat.le_add_right M (j + 1))
        (hsucc_of (M + (j + 1)) hμΔ hpred_pos (hη₁₂.trans hρ_ge))
  set c_pred := (κ_c * μ / 2) * min 1 (μ / κ_B)
  have hc_pred_pos : 0 < c_pred := by
    have hmin_pos : 0 < min 1 (μ / κ_B) := lt_min zero_lt_one (by positivity)
    positivity
  set step_dec := η₁ * c_pred * Δ_low ^ 2
  have hstep_dec_pos : 0 < step_dec := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt ((f (x K₀) - f_inf) / step_dec)
  have hcard_ge : ∀ m : ℕ, ∃ N : ℕ, K₀ ≤ N ∧ m ≤ ((Finset.Ico K₀ N).filter (· ∈ S)).card := by
    intro m
    induction m with
    | zero => exact ⟨K₀, le_rfl, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨N₁, hK₀N₁, hm⟩ := ih
      obtain ⟨k, hN₁k, hkS⟩ := hfreq_succ N₁ hK₀N₁
      refine ⟨k + 1, hK₀N₁.trans (hN₁k.trans (Nat.le_succ k)), ?_⟩
      have hsub : (Finset.Ico K₀ N₁).filter (· ∈ S) ⊂ (Finset.Ico K₀ (k + 1)).filter (· ∈ S) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro z hz
          rw [Finset.mem_filter, Finset.mem_Ico] at hz ⊢
          exact ⟨⟨hz.1.1, hz.1.2.trans_le (hN₁k.trans (Nat.le_succ k))⟩, hz.2⟩
        · intro heq
          have hmem : k ∈ (Finset.Ico K₀ (k + 1)).filter (· ∈ S) := by
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hK₀N₁.trans hN₁k, Nat.lt_succ_self k⟩, hkS⟩
          rw [← heq, Finset.mem_filter, Finset.mem_Ico] at hmem
          omega
      exact Nat.succ_le_of_lt (hm.trans_lt (Finset.card_lt_card hsub))
  obtain ⟨N, hK₀N, hB_card⟩ := hcard_ge B
  have hsum_telescope :
      ∑ k ∈ Finset.Ico K₀ N, (f (x k) - f (x (k + 1))) = f (x K₀) - f (x N) := by
    clear hB_card
    induction N, hK₀N using Nat.le_induction with
    | base => simp
    | succ N hK₀N ih =>
      rw [Finset.sum_Ico_succ_top hK₀N, ih]
      ring
  have hsum_ge :
      (((Finset.Ico K₀ N).filter (· ∈ S)).card : ℝ) * step_dec ≤ f (x K₀) - f (x N) := by
    rw [← hsum_telescope]
    calc (((Finset.Ico K₀ N).filter (· ∈ S)).card : ℝ) * step_dec
        = ∑ _k ∈ (Finset.Ico K₀ N).filter (· ∈ S), step_dec := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.Ico K₀ N).filter (· ∈ S), (f (x k) - f (x (k + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          have h1 := dfo_succ_step_decrease hη₁ hκ_B hμ hκ_c hΔ_pos
            hcauchy hsucc_crit hsucc_dec hk.2
          have h2 : Δ_low ^ 2 ≤ Δ k ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos hΔ_low_pos, abs_of_pos (hΔ_pos k)]; exact hΔ_ge k hk.1.1)
          calc step_dec = (η₁ * c_pred) * Δ_low ^ 2 := by ring
            _ ≤ (η₁ * c_pred) * Δ k ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ f (x k) - f (x (k + 1)) := h1
      _ ≤ ∑ k ∈ Finset.Ico K₀ N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
            sub_nonneg.mpr (hmono k)
  have hB_real : (B : ℝ) ≤ ((Finset.Ico K₀ N).filter (· ∈ S)).card := Nat.cast_le.mpr hB_card
  have hcontra : (B : ℝ) * step_dec ≤ f (x K₀) - f_inf := by
    calc (B : ℝ) * step_dec ≤ (((Finset.Ico K₀ N).filter (· ∈ S)).card : ℝ) * step_dec :=
          mul_le_mul_of_nonneg_right hB_real hstep_dec_pos.le
      _ ≤ f (x K₀) - f (x N) := hsum_ge
      _ ≤ f (x K₀) - f_inf := sub_le_sub_left (hlower N) _
  have hB_gt : f (x K₀) - f_inf < (B : ℝ) * step_dec := (div_lt_iff₀ hstep_dec_pos).mp hB
  linarith

/-- **First-Order Global Convergence (Unclamped Radii `Δ_min = 0`)**: under lower boundedness of
`f`,
fully linear model error bounds, Cauchy-type predicted decrease, criticality-safeguarded step
acceptance (`‖g_k‖ ≥ μ * Δ_k`), and unclamped geometric radius contraction on unsuccessful steps
(`Δ_{k+1} = γ_dec * Δ_k`), the iterates satisfy `liminf_{k → ∞} ‖∇ f(x_k)‖ = 0`. -/
theorem dfo_global_convergence_unclamped {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} {f_inf η₁ η₂ γ_dec κ_ef κ_eg κ_B μ κ_c : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_lt : γ_dec < 1)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hlower : ∀ k, f_inf ≤ f (x k))
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) 0) :
    Filter.liminf (fun k ↦ ‖∇ f (x k)‖) atTop = 0 := by
  have hc₀_pos : 0 < dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ :=
    dfoRadiusStepCoeff_pos hκ_ef hκ_eg hκ_B hμ hκ_c hη₂
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ‖∇ f (x k)‖ ≤ ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro K₀
    by_contra hno
    push Not at hno
    have hε' : 0 / dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ < ε := by simpa using hε
    exact dfo_eventually_not_all_ge hη₁ hη₁₂ hη₂ hγ_dec_pos hγ_dec_lt hκ_ef hκ_eg hκ_B hμ hκ_c
      le_rfl hlower hΔ_pos herr_g herr_f hstep hcauchy hmono hsucc_of hsucc_crit hsucc_dec
      hsucc_rad hhigh_rad hunsucc_rad hε' ⟨K₀, fun k hk ↦ (hno k hk).le⟩
  have h0_mem : (0 : ℝ) ∈ { a : ℝ | ∀ᶠ k in atTop, a ≤ ‖∇ f (x k)‖ } :=
    Eventually.of_forall fun k ↦ norm_nonneg (∇ f (x k))
  have hle : Filter.liminf (fun k ↦ ‖∇ f (x k)‖) atTop ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
    rw [Filter.liminf_eq]
    refine csSup_le ⟨0, h0_mem⟩ fun a ha ↦ ?_
    obtain ⟨k, hka, hkε⟩ := (ha.and_frequently (hfreq ε hε)).exists
    exact hka.trans hkε
  have hge : 0 ≤ Filter.liminf (fun k ↦ ‖∇ f (x k)‖) atTop := by
    rw [Filter.liminf_eq]
    refine le_csSup ⟨1, fun a ha ↦ ?_⟩ h0_mem
    obtain ⟨k, hka, hk1⟩ := (ha.and_frequently (hfreq 1 zero_lt_one)).exists
    exact hka.trans hk1
  exact le_antisymm hle hge

/-- **First-Order Global Convergence Under Radius Floor (`Δ_min > 0`)**: when unsuccessful
steps clamp the trust-region radius at a positive lower bound `Δ_min > 0`
(`Δ_{k+1} = max (γ_dec * Δ_k) Δ_min`), the iterates satisfy
`liminf_{k → ∞} ‖∇ f(x_k)‖ ≤ Δ_min / c₀`. -/
theorem dfo_global_convergence_floored {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} {f_inf η₁ η₂ γ_dec κ_ef κ_eg κ_B μ κ_c Δ_min : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_lt : γ_dec < 1)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hΔ_min : 0 ≤ Δ_min)
    (hlower : ∀ k, f_inf ≤ f (x k))
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) Δ_min) :
    Filter.liminf (fun k ↦ ‖∇ f (x k)‖) atTop ≤
      Δ_min / dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  have hfreq : ∃ᶠ k in atTop, ‖∇ f (x k)‖ ≤ ε := by
    rw [Filter.frequently_atTop]
    intro K₀
    by_contra hno
    push Not at hno
    exact dfo_eventually_not_all_ge hη₁ hη₁₂ hη₂ hγ_dec_pos hγ_dec_lt hκ_ef hκ_eg hκ_B hμ hκ_c
      hΔ_min hlower hΔ_pos herr_g herr_f hstep hcauchy hmono hsucc_of hsucc_crit hsucc_dec
      hsucc_rad hhigh_rad hunsucc_rad hε ⟨K₀, fun k hk ↦ (hno k hk).le⟩
  have h0_mem : (0 : ℝ) ∈ { a : ℝ | ∀ᶠ k in atTop, a ≤ ‖∇ f (x k)‖ } :=
    Eventually.of_forall fun k ↦ norm_nonneg (∇ f (x k))
  rw [Filter.liminf_eq]
  refine csSup_le ⟨0, h0_mem⟩ fun a ha ↦ ?_
  obtain ⟨k, hka, hkε⟩ := (ha.and_frequently hfreq).exists
  exact hka.trans hkε

/-- **Sharpness of Radius-Floor Stationarity (`Δ_min > 0`)**: on `ℝ`, for any `Δ_min > 0` and
`κ_eg > 0`, the quadratic `f(x) = (1 / 2) * κ_eg * (x - Δ_min) ^ 2` with constant iterates
`x_k = 0`, `Δ_k = Δ_min`, constant model `Q_k(x) = (1 / 2) * κ_eg * Δ_min ^ 2` (`g_k = 0`),
`d_k = 0`, and `S = ∅` satisfies every fully linear trust-region hypothesis with
`κ_ef = (3 / 2) * κ_eg`, yet `|deriv f (x_k)| = κ_eg * Δ_min > 0` for all `k`. -/
private theorem dfo_global_convergence_floor_sharpness_witness {Δ_min κ_eg γ_dec η₁ : ℝ}
    (hΔ_min : 0 < Δ_min) (hκ_eg : 0 < κ_eg) (hγ_dec : γ_dec ≤ 1) (_hη₁ : 0 < η₁) :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * κ_eg * (x - Δ_min) ^ 2
    let Q : ℕ → ℝ → ℝ := fun _ _ ↦ (1 / 2 : ℝ) * κ_eg * Δ_min ^ 2
    let x : ℕ → ℝ := fun _ ↦ 0
    let Δ : ℕ → ℝ := fun _ ↦ Δ_min
    let g : ℕ → ℝ := fun _ ↦ 0
    let d : ℕ → ℝ := fun _ ↦ 0
    let S : Set ℕ := ∅
    (∀ k, 0 ≤ f (x k)) ∧
      (∀ k, 0 < Δ k) ∧
      (∀ k, |deriv f (x k) - g k| ≤ κ_eg * Δ k) ∧
      (∀ k v, |v| ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ ((3 / 2 : ℝ) * κ_eg) * Δ k ^ 2) ∧
      (∀ k, |d k| ≤ Δ k) ∧
      (∀ k, (1 / 2 : ℝ) * |g k| * min (Δ k) (|g k| / κ_eg) ≤ Q k (x k) - Q k (x k + d k)) ∧
      (∀ k, f (x (k + 1)) ≤ f (x k)) ∧
      (∀ k, 1 * Δ k ≤ |g k| → 0 < Q k (x k) - Q k (x k + d k) →
        η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S) ∧
      (∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) Δ_min) ∧
      (∀ k, |deriv f (x k)| = κ_eg * Δ_min) := by
  dsimp only
  have hderiv : ∀ y : ℝ, deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * κ_eg * (z - Δ_min) ^ 2) y =
      κ_eg * (y - Δ_min) := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * κ_eg * ((z - Δ_min) * (z - Δ_min)))
        ((1 / 2 : ℝ) * κ_eg * (1 * (y - Δ_min) + (y - Δ_min) * 1)) y :=
      (HasDerivAt.mul ((hasDerivAt_id y).sub_const Δ_min)
        ((hasDerivAt_id y).sub_const Δ_min)).const_mul ((1 / 2 : ℝ) * κ_eg)
    have hfn : (fun z : ℝ ↦ (1 / 2 : ℝ) * κ_eg * (z - Δ_min) ^ 2) =
        (fun z : ℝ ↦ (1 / 2 : ℝ) * κ_eg * ((z - Δ_min) * (z - Δ_min))) := by
      ext z; ring
    rw [hfn, h1.deriv]
    ring
  refine ⟨fun _ ↦ by positivity, fun _ ↦ hΔ_min, fun _ ↦ ?_, fun _ v hv ↦ ?_,
    fun _ ↦ by simp [hΔ_min.le], fun _ ↦ by simp, fun _ ↦ le_rfl,
    fun _ hcrit _ _ ↦ by simp at hcrit; linarith,
    fun _ _ ↦ (max_eq_right (mul_le_of_le_one_left hΔ_min.le hγ_dec)).symm, fun _ ↦ ?_⟩
  · rw [hderiv]
    simp only [zero_sub, sub_zero, mul_neg, abs_neg, abs_mul, abs_of_pos hκ_eg, abs_of_pos hΔ_min,
      le_rfl]
  · have hdiff :
        (1 / 2 : ℝ) * κ_eg * (0 + v - Δ_min) ^ 2 - (1 / 2 : ℝ) * κ_eg * Δ_min ^ 2 =
          ((1 / 2 : ℝ) * κ_eg) * (v ^ 2 - 2 * Δ_min * v) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * κ_eg)]
    have habs : |v ^ 2 - 2 * Δ_min * v| ≤ 3 * Δ_min ^ 2 := by
      calc |v ^ 2 - 2 * Δ_min * v| ≤ |v ^ 2| + |2 * Δ_min * v| := abs_sub _ _
        _ = |v| ^ 2 + 2 * Δ_min * |v| := by
          rw [abs_pow, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hΔ_min]
        _ ≤ Δ_min ^ 2 + 2 * Δ_min * Δ_min := by
          have hv2 : |v| ^ 2 ≤ Δ_min ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_of_pos hΔ_min])
          exact add_le_add hv2 (mul_le_mul_of_nonneg_left hv (by positivity))
        _ = 3 * Δ_min ^ 2 := by ring
    calc ((1 / 2 : ℝ) * κ_eg) * |v ^ 2 - 2 * Δ_min * v|
        ≤ ((1 / 2 : ℝ) * κ_eg) * (3 * Δ_min ^ 2) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ((3 / 2 : ℝ) * κ_eg) * Δ_min ^ 2 := by ring
  · rw [hderiv]
    simp only [zero_sub, mul_neg, abs_neg, abs_mul, abs_of_pos hκ_eg, abs_of_pos hΔ_min]

/-- **`O(ε⁻²)` Successful-Iteration Complexity**: if `‖∇ f(x_k)‖ ≥ ε > Δ_min / c₀` for all
`k < K`, then the number `((Finset.range K).filter (· ∈ S)).card` of successful iterations prior to
`K` is bounded above by `(f(x_0) - f_inf) / (η₁ * c_pred * Δ_low(ε)²) = O(ε⁻²)`. -/
theorem dfo_succ_iter_complexity
    {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    {f_inf η₁ η₂ γ_dec κ_ef κ_eg κ_B μ κ_c Δ_min ε : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hΔ_min : 0 ≤ Δ_min)
    (hlower : ∀ k, f_inf ≤ f (x k))
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) Δ_min)
    (hε_gt : Δ_min / dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂ < ε)
    {K : ℕ} (hgrad_ge : ∀ k < K, ε ≤ ‖∇ f (x k)‖) :
    let c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
    let c_pred := (κ_c * μ / 2) * min 1 (μ / κ_B)
    let Δ_low := min (Δ 0) (γ_dec * (c₀ * ε))
    (((Finset.range K).filter (· ∈ S)).card : ℝ) ≤
      (f (x 0) - f_inf) / (η₁ * c_pred * Δ_low ^ 2) := by
  dsimp only
  set c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
  set c_pred := (κ_c * μ / 2) * min 1 (μ / κ_B)
  set Δ_low := min (Δ 0) (γ_dec * (c₀ * ε))
  have hc₀_pos : 0 < c₀ := dfoRadiusStepCoeff_pos hκ_ef hκ_eg hκ_B hμ hκ_c hη₂
  have hε_pos : 0 < ε := lt_of_le_of_lt (div_nonneg hΔ_min hc₀_pos.le) hε_gt
  have hΔ_low_pos : 0 < Δ_low := lt_min (hΔ_pos 0) (by positivity)
  have hc_pred_pos : 0 < c_pred := by
    have hmin_pos : 0 < min 1 (μ / κ_B) := lt_min zero_lt_one (by positivity)
    positivity
  have hdenom_pos : 0 < η₁ * c_pred * Δ_low ^ 2 := by positivity
  rw [le_div_iff₀ hdenom_pos]
  have hΔ_ge : ∀ k ≤ K, Δ_low ≤ Δ k := fun k hk ↦
    dfo_radius_lower_bound hη₁₂ hη₂ hγ_dec_pos hκ_ef hκ_eg hκ_B hμ hκ_c hΔ_min
      hΔ_pos herr_g herr_f hstep hcauchy hsucc_of hsucc_rad hhigh_rad hunsucc_rad
      hε_gt (fun j _ hjK ↦ hgrad_ge j hjK) k (Nat.zero_le k) hk
  have hsum_telescope :
      ∑ k ∈ Finset.range K, (f (x k) - f (x (k + 1))) = f (x 0) - f (x K) := by
    have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    exact htel K
  calc (((Finset.range K).filter (· ∈ S)).card : ℝ) * (η₁ * c_pred * Δ_low ^ 2)
      = ∑ _k ∈ (Finset.range K).filter (· ∈ S), (η₁ * c_pred * Δ_low ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (Finset.range K).filter (· ∈ S), (f (x k) - f (x (k + 1))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have h1 := dfo_succ_step_decrease hη₁ hκ_B hμ hκ_c hΔ_pos hcauchy hsucc_crit hsucc_dec hk.2
        have h2 : Δ_low ^ 2 ≤ Δ k ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hΔ_low_pos, abs_of_pos (hΔ_pos k)]; exact hΔ_ge k hk.1.le)
        calc η₁ * c_pred * Δ_low ^ 2 = (η₁ * c_pred) * Δ_low ^ 2 := by ring
          _ ≤ (η₁ * c_pred) * Δ k ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ f (x k) - f (x (k + 1)) := h1
    _ ≤ ∑ k ∈ Finset.range K, (f (x k) - f (x (k + 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          sub_nonneg.mpr (hmono k)
    _ = f (x 0) - f (x K) := hsum_telescope
    _ ≤ f (x 0) - f_inf := sub_le_sub_left (hlower K) _

/-- **`O(ε⁻²)` Total-Iteration Complexity (Unclamped Radii `Δ_min = 0`)**: when `Δ_min = 0` and
successful iterations satisfy `Δ_{k+1} ≤ γ_inc * Δ_k` (`γ_inc ≥ 1`), the total iteration count `K`
before first reaching `‖∇ f(x_k)‖ ≤ ε` satisfies
`K ≤ (1 + log γ_inc / log(1 / γ_dec)) * N_S(K) + log(Δ_0 / Δ_low(ε)) / log(1 / γ_dec) = O(ε⁻²)`. -/
theorem dfo_total_iter_complexity_unclamped
    {f : E → ℝ} {Q : ℕ → E → ℝ} {x g d : ℕ → E}
    {Δ : ℕ → ℝ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    {f_inf η₁ η₂ γ_dec γ_inc κ_ef κ_eg κ_B μ κ_c ε : ℝ}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hγ_dec_pos : 0 < γ_dec) (hγ_dec_lt : γ_dec < 1) (hγ_inc : 1 ≤ γ_inc)
    (hκ_ef : 0 < κ_ef) (hκ_eg : 0 < κ_eg) (hκ_B : 0 < κ_B)
    (hμ : 0 < μ) (hκ_c : 0 < κ_c)
    (hlower : ∀ k, f_inf ≤ f (x k))
    (hΔ_pos : ∀ k, 0 < Δ k)
    (herr_g : ∀ k, ‖∇ f (x k) - g k‖ ≤ κ_eg * Δ k)
    (herr_f : ∀ k v, ‖v‖ ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ κ_ef * Δ k ^ 2)
    (hstep : ∀ k, ‖d k‖ ≤ Δ k)
    (hcauchy : ∀ k, (κ_c / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / κ_B) ≤ Q k (x k) - Q k (x k + d k))
    (hmono : ∀ k, f (x (k + 1)) ≤ f (x k))
    (hsucc_of : ∀ k, μ * Δ k ≤ ‖g k‖ → 0 < Q k (x k) - Q k (x k + d k) →
      η₁ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → k ∈ S)
    (hsucc_crit : ∀ k ∈ S, μ * Δ k ≤ ‖g k‖)
    (hsucc_dec : ∀ k ∈ S, η₁ * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1)))
    (hsucc_rad : ∀ k ∈ S, γ_dec * Δ k ≤ Δ (k + 1))
    (hsucc_rad_ub : ∀ k ∈ S, Δ (k + 1) ≤ γ_inc * Δ k)
    (hhigh_rad : ∀ k ∈ S,
      η₂ ≤ (f (x k) - f (x k + d k)) / (Q k (x k) - Q k (x k + d k)) → Δ k ≤ Δ (k + 1))
    (hunsucc_rad : ∀ k ∉ S, Δ (k + 1) = max (γ_dec * Δ k) 0)
    (hε : 0 < ε) {K : ℕ} (hgrad_ge : ∀ k < K, ε ≤ ‖∇ f (x k)‖) :
    let c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
    let c_pred := (κ_c * μ / 2) * min 1 (μ / κ_B)
    let Δ_low := min (Δ 0) (γ_dec * (c₀ * ε))
    let N_S := (((Finset.range K).filter (· ∈ S)).card : ℝ)
    (K : ℝ) ≤ (1 + Real.log γ_inc / Real.log (1 / γ_dec)) * N_S +
      Real.log (Δ 0 / Δ_low) / Real.log (1 / γ_dec) ∧
      N_S ≤ (f (x 0) - f_inf) / (η₁ * c_pred * Δ_low ^ 2) := by
  dsimp only
  set c₀ := dfoRadiusStepCoeff κ_ef κ_eg κ_B μ κ_c η₂
  set c_pred := (κ_c * μ / 2) * min 1 (μ / κ_B)
  set Δ_low := min (Δ 0) (γ_dec * (c₀ * ε))
  have hc₀_pos : 0 < c₀ := dfoRadiusStepCoeff_pos hκ_ef hκ_eg hκ_B hμ hκ_c hη₂
  have hΔ_low_pos : 0 < Δ_low := lt_min (hΔ_pos 0) (by positivity)
  have hε' : 0 / c₀ < ε := by simpa using hε
  have hN_S_ub : (((Finset.range K).filter (· ∈ S)).card : ℝ) ≤
      (f (x 0) - f_inf) / (η₁ * c_pred * Δ_low ^ 2) :=
    dfo_succ_iter_complexity hη₁ hη₁₂ hη₂ hγ_dec_pos hκ_ef hκ_eg hκ_B hμ hκ_c
      le_rfl hlower hΔ_pos herr_g herr_f hstep hcauchy hmono hsucc_of hsucc_crit hsucc_dec
      hsucc_rad hhigh_rad hunsucc_rad hε' hgrad_ge
  have hΔ_ge : Δ_low ≤ Δ K :=
    dfo_radius_lower_bound hη₁₂ hη₂ hγ_dec_pos hκ_ef hκ_eg hκ_B hμ hκ_c le_rfl
      hΔ_pos herr_g herr_f hstep hcauchy hsucc_of hsucc_rad hhigh_rad hunsucc_rad
      hε' (fun j _ hjK ↦ hgrad_ge j hjK) K (Nat.zero_le K) le_rfl
  set sCount := ((Finset.range K).filter (· ∈ S)).card
  set uCount := ((Finset.range K).filter (· ∉ S)).card
  have hpart : sCount + uCount = K := by
    dsimp only [sCount, uCount]
    have h1 : ∀ N : ℕ, ((Finset.range N).filter (· ∈ S)).card +
        ((Finset.range N).filter (· ∉ S)).card = N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]
          omega
        · rw [Finset.card_insert_of_notMem (by simp)]
          omega
    exact h1 K
  have hΔ_prod : ∀ j ≤ K,
      Δ j ≤ Δ 0 * γ_inc ^ ((Finset.range j).filter (· ∈ S)).card *
        γ_dec ^ ((Finset.range j).filter (· ∉ S)).card := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih' := ih (Nat.le_of_succ_le hj)
      by_cases hjS : j ∈ S
      · have hfilt1 : ((Finset.range (j + 1)).filter (· ∈ S)).card =
            ((Finset.range j).filter (· ∈ S)).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          rw [Finset.card_insert_of_notMem (by simp)]
        have hfilt2 : ((Finset.range (j + 1)).filter (· ∉ S)).card =
            ((Finset.range j).filter (· ∉ S)).card := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          rfl
        rw [hfilt1, hfilt2, pow_succ]
        calc Δ (j + 1) ≤ γ_inc * Δ j := hsucc_rad_ub j hjS
          _ ≤ γ_inc * (Δ 0 * γ_inc ^ ((Finset.range j).filter (· ∈ S)).card *
                γ_dec ^ ((Finset.range j).filter (· ∉ S)).card) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
          _ = Δ 0 * (γ_inc ^ ((Finset.range j).filter (· ∈ S)).card * γ_inc) *
                γ_dec ^ ((Finset.range j).filter (· ∉ S)).card := by ring
      · have hfilt1 : ((Finset.range (j + 1)).filter (· ∈ S)).card =
            ((Finset.range j).filter (· ∈ S)).card := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          rfl
        have hfilt2 : ((Finset.range (j + 1)).filter (· ∉ S)).card =
            ((Finset.range j).filter (· ∉ S)).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs
          rw [Finset.card_insert_of_notMem (by simp)]
        rw [hfilt1, hfilt2, pow_succ, hunsucc_rad j hjS,
          max_eq_left (mul_nonneg hγ_dec_pos.le (hΔ_pos j).le)]
        calc γ_dec * Δ j ≤ γ_dec * (Δ 0 * γ_inc ^ ((Finset.range j).filter (· ∈ S)).card *
                γ_dec ^ ((Finset.range j).filter (· ∉ S)).card) :=
              mul_le_mul_of_nonneg_left ih' hγ_dec_pos.le
          _ = Δ 0 * γ_inc ^ ((Finset.range j).filter (· ∈ S)).card *
                (γ_dec ^ ((Finset.range j).filter (· ∉ S)).card * γ_dec) := by ring
  have hprod_K : Δ_low ≤ Δ 0 * γ_inc ^ sCount * γ_dec ^ uCount :=
    hΔ_ge.trans (hΔ_prod K le_rfl)
  have hγ_inc_pos : 0 < γ_inc := zero_lt_one.trans_le hγ_inc
  have hγ_inc_pow_pos : 0 < γ_inc ^ sCount := pow_pos hγ_inc_pos sCount
  have hγ_dec_pow_pos : 0 < γ_dec ^ uCount := pow_pos hγ_dec_pos uCount
  have hmul1_pos : 0 < Δ 0 * γ_inc ^ sCount := mul_pos (hΔ_pos 0) hγ_inc_pow_pos
  have hlog_dec_pos : 0 < Real.log (1 / γ_dec) :=
    Real.log_pos (one_lt_one_div hγ_dec_pos hγ_dec_lt)
  have hlog_le : Real.log Δ_low ≤ Real.log (Δ 0 * γ_inc ^ sCount * γ_dec ^ uCount) :=
    Real.log_le_log hΔ_low_pos hprod_K
  rw [Real.log_mul hmul1_pos.ne' hγ_dec_pow_pos.ne',
    Real.log_mul (hΔ_pos 0).ne' hγ_inc_pow_pos.ne',
    Real.log_pow, Real.log_pow] at hlog_le
  have hlog_inv : Real.log (1 / γ_dec) = -Real.log γ_dec := by
    rw [one_div, Real.log_inv]
  have hdiv_le : Real.log (Δ 0 / Δ_low) = Real.log (Δ 0) - Real.log Δ_low :=
    Real.log_div (hΔ_pos 0).ne' hΔ_low_pos.ne'
  have huCount_le : (uCount : ℝ) * Real.log (1 / γ_dec) ≤
      (sCount : ℝ) * Real.log γ_inc + Real.log (Δ 0 / Δ_low) := by
    rw [hlog_inv, hdiv_le]
    linarith
  have huCount_bound : (uCount : ℝ) ≤
      (Real.log γ_inc / Real.log (1 / γ_dec)) * (sCount : ℝ) +
        Real.log (Δ 0 / Δ_low) / Real.log (1 / γ_dec) := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hlog_dec_pos]
    linarith
  have hK_real : (K : ℝ) = (sCount : ℝ) + (uCount : ℝ) := by exact_mod_cast hpart.symm
  refine ⟨?_, hN_S_ub⟩
  rw [hK_real]
  linarith

/-- **Sharpness of the Criticality Safeguard Under Unclamped Radii (`Δ_min = 0`)**: on `ℝ`, even
when `Δ_min = 0` and every step is accepted (`S = univ`) with ratio `ρ_k > 1 > 3 / 4`, omitting the
model-gradient criticality requirement `‖g_k‖ ≥ μ * Δ_k` allows non-stationary convergence: for
`f(x) = (1 / 2) * (x - 2) ^ 2`, `x_k = 1 - (1 / 2) ^ k`, `Δ_k = 2`, and
`d_k = (1 / 2) ^ (k + 1)`, every fully linear and trust-region acceptance hypothesis holds with
`κ_eg = κ_ef = κ_B = 1`, yet `|deriv f (x_k)| = 1 + (1 / 2) ^ k > 1` for all `k`. -/
private theorem dfo_criticality_safeguard_sharpness_witness :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 2) ^ 2
    let x : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
    let Δ : ℕ → ℝ := fun _ ↦ 2
    let g : ℕ → ℝ := fun k ↦ -((1 / 2 : ℝ) ^ (k + 1))
    let Q : ℕ → ℝ → ℝ := fun k z ↦
      f (x k) + g k * (z - x k) + (1 / 2 : ℝ) * (z - x k) ^ 2
    let d : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let S : Set ℕ := Set.univ
    (∀ k, 0 ≤ f (x k)) ∧
      (∀ k, 0 < Δ k) ∧
      (∀ k, |deriv f (x k) - g k| ≤ 1 * Δ k) ∧
      (∀ k v, |v| ≤ Δ k → |f (x k + v) - Q k (x k + v)| ≤ 1 * Δ k ^ 2) ∧
      (∀ k, |d k| ≤ Δ k) ∧
      (∀ k, (1 / 2 : ℝ) * |g k| * min (Δ k) (|g k| / 1) ≤ Q k (x k) - Q k (x k + d k)) ∧
      (∀ k, k ∈ S) ∧
      (∀ k, x (k + 1) = x k + d k) ∧
      (∀ k, (1 / 4 : ℝ) * (Q k (x k) - Q k (x k + d k)) ≤ f (x k) - f (x (k + 1))) ∧
      (∀ k, (3 / 4 : ℝ) ≤ (f (x k) - f (x (k + 1))) / (Q k (x k) - Q k (x k + d k))) ∧
      (∀ k, 1 < |deriv f (x k)|) := by
  dsimp only
  have hderiv : ∀ y : ℝ, deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 2) ^ 2) y = y - 2 := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * ((z - 2) * (z - 2)))
        ((1 / 2 : ℝ) * (1 * (y - 2) + (y - 2) * 1)) y :=
      (HasDerivAt.mul ((hasDerivAt_id y).sub_const 2)
        ((hasDerivAt_id y).sub_const 2)).const_mul (1 / 2 : ℝ)
    have hfn : (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 2) ^ 2) =
        (fun z : ℝ ↦ (1 / 2 : ℝ) * ((z - 2) * (z - 2))) := by
      ext z; ring
    rw [hfn, h1.deriv]
    ring
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  have hpow_le_one : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpred_eq : ∀ k : ℕ,
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k - 2) ^ 2 +
        -((1 / 2 : ℝ) ^ (k + 1)) * (1 - (1 / 2 : ℝ) ^ k - (1 - (1 / 2 : ℝ) ^ k)) +
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k - (1 - (1 / 2 : ℝ) ^ k)) ^ 2) -
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k - 2) ^ 2 +
        -((1 / 2 : ℝ) ^ (k + 1)) *
          (1 - (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ (k + 1) - (1 - (1 / 2 : ℝ) ^ k)) +
        (1 / 2 : ℝ) *
          (1 - (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ (k + 1) - (1 - (1 / 2 : ℝ) ^ k)) ^ 2) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := fun k ↦ by ring
  have hared_eq : ∀ k : ℕ,
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k - 2) ^ 2 -
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1) - 2) ^ 2 =
        (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 + (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hp : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ (1 / 2 : ℝ) k
    rw [hp]
    ring
  refine ⟨fun _ ↦ by positivity, fun _ ↦ two_pos, fun k ↦ ?_, fun k v hv ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ trivial,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hderiv]
    have heq : 1 - (1 / 2 : ℝ) ^ k - 2 - -((1 / 2 : ℝ) ^ (k + 1)) =
        -(1 + (1 / 2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    linarith [hpow_le_one (k + 1)]
  · have hdiff : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k + v - 2) ^ 2 -
        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k - 2) ^ 2 +
          -((1 / 2 : ℝ) ^ (k + 1)) * (1 - (1 / 2 : ℝ) ^ k + v - (1 - (1 / 2 : ℝ) ^ k)) +
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k + v - (1 - (1 / 2 : ℝ) ^ k)) ^ 2) =
        -(1 + (1 / 2 : ℝ) ^ (k + 1)) * v := by
      rw [pow_succ]; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + (1 / 2 : ℝ) ^ (k + 1))]
    have h1 : 1 + (1 / 2 : ℝ) ^ (k + 1) ≤ 2 := by linarith [hpow_le_one (k + 1)]
    calc (1 + (1 / 2 : ℝ) ^ (k + 1)) * |v| ≤ 2 * 2 :=
          mul_le_mul h1 hv (abs_nonneg _) zero_le_two
      _ = 1 * (2 : ℝ) ^ 2 := by norm_num
  · rw [abs_of_pos (hpow_pos (k + 1))]
    linarith [hpow_le_one (k + 1)]
  · rw [hpred_eq k]
    simp only [div_one, abs_neg, abs_of_pos (hpow_pos (k + 1))]
    have hmin : min (2 : ℝ) ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) :=
      min_eq_right (by linarith [hpow_le_one (k + 1)])
    rw [hmin]
    nlinarith [hpow_pos (k + 1)]
  · rw [pow_succ]; ring
  · rw [hpred_eq k, hared_eq k]
    nlinarith [hpow_pos (k + 1), sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]
  · rw [hpred_eq k, hared_eq k]
    have hpos : 0 < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith [hpow_pos (k + 1), sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]
  · rw [hderiv]
    have heq : 1 - (1 / 2 : ℝ) ^ k - 2 = -(1 + (1 / 2 : ℝ) ^ k) := by ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    linarith [hpow_pos k]

end GlobalConvergence

end PaperLib.Optimization
