module

public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Dynamics.Semigroup.OmegaLimit
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Barrier Method for Ultimate Dissipativity

This module develops the abstract **barrier method** for proving ultimate dissipativity and
constructing closed, bounded, forward-invariant absorbing sets for continuous-time dynamical
semigroups $(S_t, H)$ on pseudometric spaces, covering both the linear-damping case ($\gamma = 0$)
and the nonlinear-damping case ($\gamma > 0$, canonically $0 < \gamma < 1$) with sublinear
balancing growth.

The proofs eliminate two classical gaps in informal expositions: no uniqueness of the barrier
parameter equation is assumed (using the monotone infimum `Dynamics.Semigroup.barrierSigma`), and
no asymptotic supremum $W_R(\infty)$ is assumed to exist (using an explicit energy-halving
induction over time).

## Main declarations

- `Dynamics.Semigroup.expDecay_of_integral_dissipation`,
  `Dynamics.Semigroup.barrierDecay_of_integral_ineq`: integral-to-exponential decay bridges for
  continuous functions satisfying integral dissipation inequalities on $[s, t]$.
- `Dynamics.Semigroup.tendsto_div_rpow_of_tendsto_rpow_div`,
  `Dynamics.Semigroup.tendsto_div_rpow_of_tendsto_rpow_sub_mul`: equivalent formulations of the
  sublinear balancing condition $b(\sigma) / \sigma^{1/\gamma - 1} \to 0$.
- `Dynamics.Semigroup.barrierSigma`, `Dynamics.Semigroup.barrierResidual`,
  `Dynamics.Semigroup.barrierSigma_mem`, `Dynamics.Semigroup.tendsto_barrierResidual_div_atTop`,
  `Dynamics.Semigroup.barrier_elimination_forall_ge`: monotone barrier scale, residual bound with
  sublinear asymptotic ratio $\Phi(E)/E \to 0$, and global-in-time barrier elimination.
- `Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_zero`,
  `Dynamics.Semigroup.isUltimatelyDissipative_of_barrier_zero`,
  `Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_pos`,
  `Dynamics.Semigroup.isUltimatelyDissipative_of_barrier_pos`,
  `Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier`,
  `Dynamics.Semigroup.isUltimatelyDissipative_of_barrier`,
  `Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_perturbed_barrier`,
  `Dynamics.Semigroup.isUltimatelyDissipative_of_perturbed_barrier`: linear, nonlinear, unified
  ($\gamma \ge 0$), and perturbed energy-functional ($V_\varepsilon = E + \varepsilon \Psi$)
  barrier dissipativity theorems.
- `Dynamics.Semigroup.isUltimatelyDissipative_expContractionFlow_of_barrier`,
  `Dynamics.Semigroup.not_isUltimatelyDissipative_id`,
  `Dynamics.Semigroup.not_tendsto_balancing_one`: concrete $\gamma = 1/2$ non-vacuity witness and
  $\gamma = 1$ sharpness counterexamples.
-/

public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Integral-to-exponential decay bridge -/

section IntegralDecay

open Set Filter Topology

/-- If $v : \mathbb{R} \to \mathbb{R}$ is continuous on $[s, t]$ ($s \le t$), $\alpha > 0$, and
$v(b) - v(a) + \alpha \int_a^b v(\tau)\,d\tau \le M(b - a)$ for all $s \le a \le b \le t$, then
$v(t) \le e^{-\alpha(t - s)} v(s) + (M / \alpha)(1 - e^{-\alpha(t - s)})$. -/
theorem expDecay_of_integral_dissipation {v : ℝ → ℝ} {s t α M : ℝ}
    (hst : s ≤ t) (hα : 0 < α) (hv : ContinuousOn v (Icc s t))
    (hineq : ∀ ⦃a b : ℝ⦄, s ≤ a → a ≤ b → b ≤ t →
      v b - v a + α * ∫ τ in a..b, v τ ≤ M * (b - a)) :
    v t ≤ Real.exp (-α * (t - s)) * v s + (M / α) * (1 - Real.exp (-α * (t - s))) := by
  let w : ℝ → ℝ := fun τ ↦ v τ - M / α
  have hw_cont : ContinuousOn w (Icc s t) := hv.sub continuousOn_const
  have hw_ineq : ∀ ⦃a b : ℝ⦄, s ≤ a → a ≤ b → b ≤ t →
      w b - w a ≤ -α * ∫ τ in a..b, w τ := by
    intro a b hsa hab hbt
    have hv_int : IntervalIntegrable v MeasureTheory.volume a b :=
      (hv.mono (Icc_subset_Icc hsa hbt)).intervalIntegrable_of_Icc hab
    have h_int : ∫ τ in a..b, w τ = (∫ τ in a..b, v τ) - (b - a) * (M / α) := by
      simp only [w]
      rw [intervalIntegral.integral_sub hv_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have h1 := hineq hsa hab hbt
    have h_alg : α * ((∫ τ in a..b, v τ) - (b - a) * (M / α)) =
        α * (∫ τ in a..b, v τ) - M * (b - a) := by
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp
    rw [h_int]
    dsimp only [w]
    linarith
  have hgron : w t ≤ gronwallBound (w s) (-α) 0 (t - s) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun x ↦ -α * w x)
      hw_cont ?_ le_rfl (fun _ _ ↦ by simp) t ⟨hst, le_rfl⟩
    intro x hx r hr
    set η := (r - (-α * w x)) / (2 * α)
    have hη : 0 < η := div_pos (sub_pos.mpr hr) (by linarith)
    rcases Metric.continuousWithinAt_iff.mp (hw_cont x ⟨hx.1, hx.2.le⟩) η hη with
      ⟨δ₁, hδ₁, hball⟩
    have hnhds : Ioo x (min t (x + δ₁)) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (lt_min hx.2 (lt_add_of_pos_right x hδ₁))
    refine Filter.Eventually.frequently ?_
    filter_upwards [hnhds] with z hz
    have hxz : x ≤ z := hz.1.le
    have hzt : z ≤ t := hz.2.le.trans (min_le_left _ _)
    have hw_int : IntervalIntegrable w MeasureTheory.volume x z :=
      (hw_cont.mono (Icc_subset_Icc hx.1 hzt)).intervalIntegrable_of_Icc hxz
    have h_mono : (z - x) * (w x - η) ≤ ∫ τ in x..z, w τ := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on hxz intervalIntegrable_const hw_int fun τ hτ ↦ ?_
      have hτ_dist : dist τ x < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        linarith [hτ.2, hz.2.trans_le (min_le_right t (x + δ₁))]
      have h_abs : |w τ - w x| < η := by
        simpa [Real.dist_eq] using hball ⟨hx.1.trans hτ.1, hτ.2.trans hzt⟩ hτ_dist
      linarith [(abs_lt.mp h_abs).1]
    have h_diff : w z - w x ≤ -α * ((z - x) * (w x - η)) :=
      (hw_ineq hx.1 hxz hzt).trans (mul_le_mul_of_nonpos_left h_mono (neg_nonpos.mpr hα.le))
    have hzx_pos : 0 < z - x := sub_pos.mpr hz.1
    have h_quot : (z - x)⁻¹ * (w z - w x) ≤ -α * (w x - η) := by
      calc (z - x)⁻¹ * (w z - w x)
          ≤ (z - x)⁻¹ * (-α * ((z - x) * (w x - η))) :=
            mul_le_mul_of_nonneg_left h_diff (inv_nonneg.mpr hzx_pos.le)
        _ = -α * (w x - η) := by
            have hzx_ne : z - x ≠ 0 := hzx_pos.ne'
            field_simp
    have h_lt : -α * (w x - η) < r := by
      have hα_ne : α ≠ 0 := hα.ne'
      have h_eq : -α * (w x - η) = -α * w x + (r - (-α * w x)) / 2 := by
        simp only [η]
        field_simp
        ring
      linarith
    exact h_quot.trans_lt h_lt
  rw [gronwallBound_ε0] at hgron
  dsimp only [w] at hgron
  linarith

/-- Barrier-integral specialization of `expDecay_of_integral_dissipation`: if
$\varepsilon (1 + E(\tau))^\gamma \le d_3$ and $\psi(\tau) \ge 0$ on $[s, t]$, and $v$ satisfies the
integral barrier inequality on all subintervals $[a, b] \subseteq [s, t]$, then $v(t)$ decays
exponentially at rate $d_2 \varepsilon$ toward
$(d_0 / d_2)(1 + b(d_1 / \varepsilon) / \varepsilon)$. -/
theorem barrierDecay_of_integral_ineq {v E ψ bFun : ℝ → ℝ}
    {s t d₀ d₁ d₂ d₃ ε γ : ℝ} (hst : s ≤ t) (hd₂ : 0 < d₂) (hε : 0 < ε)
    (hv : ContinuousOn v (Icc s t))
    (h_barrier : ∀ τ ∈ Icc s t, ε * (1 + E τ) ^ γ ≤ d₃)
    (hψ_nonneg : ∀ τ ∈ Icc s t, 0 ≤ ψ τ)
    (hineq : ∀ ⦃a b : ℝ⦄, s ≤ a → a ≤ b → b ≤ t →
      v b - v a + d₂ * ε * ∫ τ in a..b, v τ ≤
        d₀ * ε * (1 + bFun (d₁ / ε) / ε) * (b - a) +
          ∫ τ in a..b, (ε * (1 + E τ) ^ γ - d₃) * ψ τ) :
    v t ≤ Real.exp (-d₂ * ε * (t - s)) * v s +
      (d₀ / d₂) * (1 + bFun (d₁ / ε) / ε) * (1 - Real.exp (-d₂ * ε * (t - s))) := by
  have h_red : ∀ ⦃a b : ℝ⦄, s ≤ a → a ≤ b → b ≤ t →
      v b - v a + (d₂ * ε) * ∫ τ in a..b, v τ ≤
        (d₀ * ε * (1 + bFun (d₁ / ε) / ε)) * (b - a) := by
    intro a b hsa hab hbt
    have h_int_nonpos : ∫ τ in a..b, (ε * (1 + E τ) ^ γ - d₃) * ψ τ ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hab fun τ hτ ↦ ?_
      have hτ_st : τ ∈ Icc s t := ⟨hsa.trans hτ.1, hτ.2.trans hbt⟩
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (h_barrier τ hτ_st)) (hψ_nonneg τ hτ_st))
    linarith [hineq hsa hab hbt]
  have h_dec := expDecay_of_integral_dissipation hst (mul_pos hd₂ hε) hv h_red
  have h_alg : (d₀ * ε * (1 + bFun (d₁ / ε) / ε)) / (d₂ * ε) =
      (d₀ / d₂) * (1 + bFun (d₁ / ε) / ε) := by
    have hd₂_ne : d₂ ≠ 0 := hd₂.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  have h_exp : -(d₂ * ε) * (t - s) = -d₂ * ε * (t - s) := by ring
  rwa [h_alg, h_exp] at h_dec

end IntegralDecay

/-! ### Sublinear balancing limit bridges -/

section BalancingLimit

open Filter Topology

/-- If $b(\sigma) > 0$ eventually and $\sigma^{1/\gamma - 1} / b(\sigma) \to +\infty$, then
$b(\sigma) / \sigma^{1/\gamma - 1} \to 0$. -/
theorem tendsto_div_rpow_of_tendsto_rpow_div {b : ℝ → ℝ} {γ : ℝ}
    (hb_pos : ∀ᶠ σ in atTop, 0 < b σ)
    (hb_lim : Tendsto (fun σ : ℝ ↦ σ ^ (1 / γ - 1) / b σ) atTop atTop) :
    Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp hb_lim).congr' ?_
  filter_upwards [hb_pos] with σ _
  simp only [Function.comp_apply, inv_div]

/-- Equivalent form of the sublinear balancing condition:
$\sigma^{1 - 1/\gamma} b(\sigma) \to 0$ implies $b(\sigma) / \sigma^{1/\gamma - 1} \to 0$. -/
theorem tendsto_div_rpow_of_tendsto_rpow_sub_mul {b : ℝ → ℝ} {γ : ℝ}
    (hb_lim : Tendsto (fun σ : ℝ ↦ σ ^ (1 - 1 / γ) * b σ) atTop (𝓝 0)) :
    Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0) := by
  refine hb_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have h_neg : (1 - 1 / γ : ℝ) = -(1 / γ - 1) := by ring
  rw [h_neg, Real.rpow_neg hσ.le, inv_mul_eq_div]

end BalancingLimit

/-! ### Barrier scale, residual bound, and global barrier elimination -/

section BarrierSigma

open Set Filter Topology

/-- Monotone infimal barrier scale $\sigma(E_0) = \inf \{\sigma \ge 1/\varepsilon_0 :
(1 + \max(1, C_2/C_1) E_0 + 2c/C_1 + \frac{d_0}{C_1 d_2}(1 + \sigma b(d_1 \sigma)))^\gamma \le
\frac{d_3}{2} \sigma\}$. -/
@[expose]
noncomputable def barrierSigma (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) (E₀ : ℝ) : ℝ :=
  sInf {σ : ℝ | 1 / ε₀ ≤ σ ∧
    (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ ≤ (d₃ / 2) * σ}

/-- Function-level definitional equality for `Dynamics.Semigroup.barrierSigma`. -/
lemma barrierSigma_def (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) :
    barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b = fun E₀ ↦
      sInf {σ : ℝ | 1 / ε₀ ≤ σ ∧
        (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
          (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ ≤ (d₃ / 2) * σ} :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.Semigroup.barrierSigma`. -/
lemma barrierSigma_apply (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) (E₀ : ℝ) :
    barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ =
      sInf {σ : ℝ | 1 / ε₀ ≤ σ ∧
        (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
          (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ ≤ (d₃ / 2) * σ} :=
  rfl

/-- Residual asymptotic energy bound $\Phi(E_0) = \frac{2c}{C_1} + \frac{d_0}{C_1 d_2}
(1 + \sigma(E_0) b(d_1 \sigma(E_0)))$ associated with `Dynamics.Semigroup.barrierSigma`. -/
@[expose]
noncomputable def barrierResidual (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) (E₀ : ℝ) : ℝ :=
  2 * c / C₁ + (d₀ / (C₁ * d₂)) *
    (1 + barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ *
      b (d₁ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀))

/-- Function-level definitional equality for `Dynamics.Semigroup.barrierResidual`. -/
lemma barrierResidual_def (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) :
    barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b = fun E₀ ↦
      2 * c / C₁ + (d₀ / (C₁ * d₂)) *
        (1 + barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ *
          b (d₁ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀)) :=
  rfl

/-- Unfolding identity for `Dynamics.Semigroup.barrierResidual`. -/
lemma barrierResidual_eq (C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ) (b : ℝ → ℝ) (E₀ : ℝ) :
    barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ =
      2 * c / C₁ + (d₀ / (C₁ * d₂)) *
        (1 + barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ *
          b (d₁ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀)) :=
  rfl

private lemma rpow_one_div_eq_mul {x γ : ℝ} (hx : 0 < x) :
    x ^ (1 / γ) = x * x ^ (1 / γ - 1) := by
  calc x ^ (1 / γ) = x ^ (1 + (1 / γ - 1)) := by ring_nf
    _ = x ^ (1 : ℝ) * x ^ (1 / γ - 1) := Real.rpow_add hx 1 (1 / γ - 1)
    _ = x * x ^ (1 / γ - 1) := by rw [Real.rpow_one]

private lemma tendsto_barrier_rhs_div_atTop
    {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ γ E₀ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hγ₀ : 0 < γ) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE₀ : 0 ≤ E₀) :
    Tendsto (fun σ : ℝ ↦
      (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
        (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ / σ) atTop (𝓝 0) := by
  let A : ℝ := 1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ + d₀ / (C₁ * d₂)
  let B : ℝ := d₀ / (C₁ * d₂)
  have hA_pos : 0 < A := by
    have h1 : 0 ≤ max 1 (C₂ / C₁) * E₀ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE₀
    have h2 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
    have h3 : 0 ≤ d₀ / (C₁ * d₂) := div_nonneg hd₀ (mul_pos hC₁ hd₂).le
    dsimp only [A]; linarith
  have hB_nonneg : 0 ≤ B := div_nonneg hd₀ (mul_pos hC₁ hd₂).le
  have h_sum : Tendsto (fun σ : ℝ ↦
      A / σ ^ (1 / γ) + B * d₁ ^ (1 / γ - 1) * (b (d₁ * σ) / (d₁ * σ) ^ (1 / γ - 1)))
      atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (one_div_pos.mpr hγ₀)) (a := A)
    have h2 := ((hb_lim.comp (tendsto_id.const_mul_atTop hd₁)).const_mul (B * d₁ ^ (1 / γ - 1)))
    simpa using h1.add h2
  have h0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow hγ₀.ne'
  have h_rpow : Tendsto (fun σ : ℝ ↦
      (A / σ ^ (1 / γ) + B * d₁ ^ (1 / γ - 1) * (b (d₁ * σ) / (d₁ * σ) ^ (1 / γ - 1))) ^ γ)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using
      ((Real.continuous_rpow_const hγ₀.le).tendsto 0).comp h_sum
  refine h_rpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have h_base_nn : 0 ≤ A + B * (σ * b (d₁ * σ)) :=
    add_nonneg hA_pos.le (mul_nonneg hB_nonneg (mul_nonneg hσ.le (hb_nonneg _ (mul_pos hd₁ hσ).le)))
  have h_rpow_mul : (σ ^ (1 / γ)) ^ γ = σ := by
    rw [← Real.rpow_mul hσ.le, one_div_mul_cancel hγ₀.ne', Real.rpow_one]
  have h_sig_sub : σ / σ ^ (1 / γ) = (σ ^ (1 / γ - 1))⁻¹ := by
    rw [rpow_one_div_eq_mul hσ, div_mul_cancel_left₀ hσ.ne', one_div]
  have h_eq_in : A / σ ^ (1 / γ) + B * d₁ ^ (1 / γ - 1) * (b (d₁ * σ) / (d₁ * σ) ^ (1 / γ - 1)) =
      (A + B * (σ * b (d₁ * σ))) / σ ^ (1 / γ) := by
    rw [Real.mul_rpow hd₁.le hσ.le]
    have hd1p : d₁ ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hd₁ _).ne'
    have h_alg : B * d₁ ^ (1 / γ - 1) * (b (d₁ * σ) / (d₁ ^ (1 / γ - 1) * σ ^ (1 / γ - 1))) =
        B * (b (d₁ * σ) * (σ ^ (1 / γ - 1))⁻¹) := by field_simp
    rw [h_alg, ← h_sig_sub]; ring
  rw [h_eq_in, Real.div_rpow h_base_nn (Real.rpow_pos_of_pos hσ _).le, h_rpow_mul]
  congr 2; dsimp only [A, B]; ring

private lemma barrierSet_nonempty
    {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ E₀ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hγ₀ : 0 < γ)
    (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE₀ : 0 ≤ E₀) :
    {σ : ℝ | 1 / ε₀ ≤ σ ∧
      (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
        (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ ≤ (d₃ / 2) * σ}.Nonempty := by
  have h_lim := tendsto_barrier_rhs_div_atTop (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hγ₀ hb_nonneg
    hb_lim hE₀
  have h_ev := (eventually_ge_atTop (1 / ε₀)).and
    ((eventually_gt_atTop (0 : ℝ)).and (h_lim.eventually_le_const (half_pos hd₃)))
  rcases h_ev.exists with ⟨σ, hσ_ge, hσ_pos, hσ_ineq⟩
  exact ⟨σ, hσ_ge, (div_le_iff₀ hσ_pos).mp hσ_ineq⟩

/-- For every $E_0 \ge 0$, the barrier infimum `Dynamics.Semigroup.barrierSigma` satisfies
$1 / \varepsilon_0 \le \sigma(E_0)$ and attains the defining barrier inequality at $\sigma(E_0)$,
requiring only monotonicity and nonnegativity of $b$ on $[0, \infty)$ (without continuity of $b$).
-/
theorem barrierSigma_mem {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ E₀ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE₀ : 0 ≤ E₀) :
    1 / ε₀ ≤ barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ ∧
      (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
        (d₀ / (C₁ * d₂)) * (1 + barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ *
          b (d₁ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀))) ^ γ ≤
        (d₃ / 2) * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ := by
  let S : Set ℝ := {σ : ℝ | 1 / ε₀ ≤ σ ∧
    (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ))) ^ γ ≤ (d₃ / 2) * σ}
  have hS_ne : S.Nonempty :=
    barrierSet_nonempty hC₁ hc hd₀ hd₁ hd₂ hd₃ hγ₀ hb_nonneg hb_lim hE₀
  have hS_bdd : BddBelow S := ⟨1 / ε₀, fun _ hσ ↦ hσ.1⟩
  have h_ge : 1 / ε₀ ≤ sInf S := le_csInf hS_ne fun _ hσ ↦ hσ.1
  have h_pos : 0 < sInf S := lt_of_lt_of_le (one_div_pos.mpr hε₀) h_ge
  refine ⟨h_ge, le_of_forall_pos_lt_add fun η hη ↦ ?_⟩
  rcases exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) (div_pos hη hd₃)) with
    ⟨σ, hσ_mem, hσ_lt⟩
  have hσ_ge : sInf S ≤ σ := csInf_le hS_bdd hσ_mem
  have hb_le : b (d₁ * sInf S) ≤ b (d₁ * σ) :=
    hb_mono (mul_pos hd₁ h_pos).le (mul_pos hd₁ (h_pos.trans_le hσ_ge)).le
      (mul_le_mul_of_nonneg_left hσ_ge hd₁.le)
  have h_prod_le : sInf S * b (d₁ * sInf S) ≤ σ * b (d₁ * σ) :=
    mul_le_mul hσ_ge hb_le (hb_nonneg _ (mul_pos hd₁ h_pos).le) (h_pos.le.trans hσ_ge)
  have h_base_nn : 0 ≤ 1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + sInf S * b (d₁ * sInf S)) := by
    have h1 : 0 ≤ max 1 (C₂ / C₁) * E₀ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE₀
    have h2 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
    have h3 : 0 ≤ (d₀ / (C₁ * d₂)) * (1 + sInf S * b (d₁ * sInf S)) :=
      mul_nonneg (div_nonneg hd₀ (mul_pos hC₁ hd₂).le)
        (by linarith [mul_nonneg h_pos.le (hb_nonneg _ (mul_pos hd₁ h_pos).le)])
    linarith
  have h_base_le : 1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + sInf S * b (d₁ * sInf S)) ≤
      1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) := by
    have hB : 0 ≤ d₀ / (C₁ * d₂) := div_nonneg hd₀ (mul_pos hC₁ hd₂).le
    gcongr
  have h_step : (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + sInf S * b (d₁ * sInf S))) ^ γ ≤ (d₃ / 2) * (sInf S + η / d₃) :=
    (Real.rpow_le_rpow h_base_nn h_base_le hγ₀.le).trans
      (hσ_mem.2.trans (mul_le_mul_of_nonneg_left hσ_lt.le (half_pos hd₃).le))
  have hd₃_ne : d₃ ≠ 0 := hd₃.ne'
  have h_eq : (d₃ / 2) * (sInf S + η / d₃) = (d₃ / 2) * sInf S + η / 2 := by field_simp
  have h_goal : (1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + sInf S * b (d₁ * sInf S))) ^ γ < (d₃ / 2) * sInf S + η := by
    linarith
  exact h_goal

/-- Positivity of `Dynamics.Semigroup.barrierSigma` for $E_0 \ge 0$. -/
lemma barrierSigma_pos {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ E₀ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE₀ : 0 ≤ E₀) :
    0 < barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ :=
  lt_of_lt_of_le (one_div_pos.mpr hε₀)
    (barrierSigma_mem (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono hb_nonneg hb_lim hE₀).1

/-- Monotonicity of `Dynamics.Semigroup.barrierSigma` on $[0, \infty)$. -/
lemma barrierSigma_monoOn {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0)) :
    MonotoneOn (barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b) (Ici 0) := by
  intro E₁ hE₁ E₂ hE₂ h12
  refine csInf_le_csInf ⟨1 / ε₀, fun _ hσ ↦ hσ.1⟩
    (barrierSet_nonempty hC₁ hc hd₀ hd₁ hd₂ hd₃ hγ₀ hb_nonneg hb_lim hE₂) ?_
  intro σ ⟨hσ₁, hσ₂⟩
  refine ⟨hσ₁, ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le (one_div_pos.mpr hε₀) hσ₁
  have h_base1_nn : 0 ≤ 1 + max 1 (C₂ / C₁) * E₁ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) := by
    have h1 : 0 ≤ max 1 (C₂ / C₁) * E₁ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE₁
    have h2 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
    have h3 : 0 ≤ (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) :=
      mul_nonneg (div_nonneg hd₀ (mul_pos hC₁ hd₂).le)
        (by linarith [mul_nonneg hσ_pos.le (hb_nonneg _ (mul_pos hd₁ hσ_pos).le)])
    linarith
  have h_base_le : 1 + max 1 (C₂ / C₁) * E₁ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) ≤
      1 + max 1 (C₂ / C₁) * E₂ + 2 * c / C₁ +
      (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) := by
    have hK : 0 ≤ max 1 (C₂ / C₁) := zero_le_one.trans (le_max_left _ _)
    gcongr
  exact (Real.rpow_le_rpow h_base1_nn h_base_le hγ₀.le).trans hσ₂

/-- Nonnegativity of `Dynamics.Semigroup.barrierResidual` for $E_0 \ge 0$. -/
lemma barrierResidual_nonneg {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ E₀ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE₀ : 0 ≤ E₀) :
    0 ≤ barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ := by
  have hσ_pos := barrierSigma_pos (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
    hb_nonneg hb_lim hE₀
  rw [barrierResidual_eq]
  have h1 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
  have h2 : 0 ≤ (d₀ / (C₁ * d₂)) *
      (1 + barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ *
        b (d₁ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀)) :=
    mul_nonneg (div_nonneg hd₀ (mul_pos hC₁ hd₂).le)
      (by linarith [mul_nonneg hσ_pos.le (hb_nonneg _ (mul_pos hd₁ hσ_pos).le)])
  linarith

private lemma tendsto_barrierSigma_atTop {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0)) :
    Tendsto (barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b) atTop atTop := by
  let σf := barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b
  let K : ℝ := max 1 (C₂ / C₁)
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have h_invγ_pos : 0 < 1 / γ := one_div_pos.mpr hγ₀
  have h_rpow_top : Tendsto (fun E : ℝ ↦ (σf E) ^ (1 / γ)) atTop atTop := by
    have h_lin : Tendsto (fun E : ℝ ↦ (K / (d₃ / 2) ^ (1 / γ)) * E) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hK_pos (Real.rpow_pos_of_pos (half_pos hd₃) _))
    refine tendsto_atTop_mono' atTop ?_ h_lin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with E hE
    have hmem := barrierSigma_mem (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
      hb_nonneg hb_lim hE
    have hσ_pos : 0 < σf E := lt_of_lt_of_le (one_div_pos.mpr hε₀) hmem.1
    have h2 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
    have h3 : 0 ≤ (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E)) :=
      mul_nonneg (div_nonneg hd₀ (mul_pos hC₁ hd₂).le)
        (by linarith [mul_nonneg hσ_pos.le (hb_nonneg _ (mul_pos hd₁ hσ_pos).le)])
    have h_nn : 0 ≤ 1 + K * E + 2 * c / C₁ + (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E)) := by
      linarith [mul_nonneg hK_pos.le hE]
    have h_rpow_le : 1 + K * E + 2 * c / C₁ + (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E)) ≤
        ((d₃ / 2) * σf E) ^ (1 / γ) := by
      calc 1 + K * E + 2 * c / C₁ + (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E))
          = ((1 + K * E + 2 * c / C₁ +
              (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E))) ^ γ) ^ (1 / γ) := by
            rw [← Real.rpow_mul h_nn, mul_one_div_cancel hγ₀.ne', Real.rpow_one]
        _ ≤ ((d₃ / 2) * σf E) ^ (1 / γ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg h_nn _) hmem.2 h_invγ_pos.le
    rw [Real.mul_rpow (half_pos hd₃).le hσ_pos.le] at h_rpow_le
    have h_le : K * E ≤ (d₃ / 2) ^ (1 / γ) * (σf E) ^ (1 / γ) :=
      le_trans (by linarith : K * E ≤ 1 + K * E + 2 * c / C₁ +
        (d₀ / (C₁ * d₂)) * (1 + σf E * b (d₁ * σf E))) h_rpow_le
    calc (K / (d₃ / 2) ^ (1 / γ)) * E = (K * E) / (d₃ / 2) ^ (1 / γ) := by ring
      _ ≤ (σf E) ^ (1 / γ) := (div_le_iff₀' (Real.rpow_pos_of_pos (half_pos hd₃) _)).mpr h_le
  have h_eq : σf =ᶠ[atTop] fun E ↦ ((σf E) ^ (1 / γ)) ^ γ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with E hE
    have hσ_pos := barrierSigma_pos (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
      hb_nonneg hb_lim hE
    rw [← Real.rpow_mul hσ_pos.le, one_div_mul_cancel hγ₀.ne', Real.rpow_one]
  exact ((tendsto_rpow_atTop hγ₀).comp h_rpow_top).congr' h_eq.symm

private lemma eventually_barrierSigma_rpow_div_le {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0)) :
    ∀ᶠ E : ℝ in atTop,
      (barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E) ^ (1 / γ) / E ≤
        2 * max 1 (C₂ / C₁) / (d₃ / 4) ^ (1 / γ) := by
  let σf := barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b
  let K : ℝ := max 1 (C₂ / C₁)
  let A : ℝ := 1 + 2 * c / C₁ + d₀ / (C₁ * d₂)
  let B : ℝ := d₀ / (C₁ * d₂)
  let c₀ : ℝ := (d₃ / 4) ^ (1 / γ)
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hB_nonneg : 0 ≤ B := div_nonneg hd₀ (mul_pos hC₁ hd₂).le
  have h_invγ_pos : 0 < 1 / γ := one_div_pos.mpr hγ₀
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by linarith) _
  have h_sigma_top := tendsto_barrierSigma_atTop (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀
    hb_mono hb_nonneg hb_lim
  have h_ev_A : ∀ᶠ σ : ℝ in atTop, A ≤ (c₀ / 4) * σ ^ (1 / γ) :=
    ((tendsto_rpow_atTop h_invγ_pos).const_mul_atTop (by linarith)).eventually_ge_atTop A
  have h_ev_B : ∀ᶠ σ : ℝ in atTop,
      B * ((σ / 2) * b (d₁ * (σ / 2))) ≤ (c₀ / 4) * σ ^ (1 / γ) := by
    have h_div2 : Tendsto (fun σ : ℝ ↦ σ / 2) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun σ ↦ by
        simp only [id_eq]; ring
    have h_lim_half : Tendsto (fun σ : ℝ ↦
        B * (1 / 2) ^ (1 / γ) * (b (d₁ * (σ / 2)) / (d₁ * (σ / 2)) ^ (1 / γ - 1)) *
          d₁ ^ (1 / γ - 1)) atTop (𝓝 0) := by
      simpa using ((hb_lim.comp (h_div2.const_mul_atTop hd₁)).const_mul
        (B * (1 / 2) ^ (1 / γ))).mul_const (d₁ ^ (1 / γ - 1))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h_lim_half.eventually_le_const (by linarith : (0 : ℝ) < c₀ / 4)] with σ hσ hbd
    have h_rpow_half : (d₁ * (σ / 2)) ^ (1 / γ - 1) =
        d₁ ^ (1 / γ - 1) * ((1 / 2) ^ (1 / γ - 1) * σ ^ (1 / γ - 1)) := by
      rw [Real.mul_rpow hd₁.le (half_pos hσ).le]
      congr 1
      have : σ / 2 = (1 / 2) * σ := by ring
      rw [this, Real.mul_rpow (by norm_num) hσ.le]
    have h_eq : B * ((σ / 2) * b (d₁ * (σ / 2))) / σ ^ (1 / γ) =
        B * (1 / 2) ^ (1 / γ) * (b (d₁ * (σ / 2)) / (d₁ * (σ / 2)) ^ (1 / γ - 1)) *
          d₁ ^ (1 / γ - 1) := by
      rw [h_rpow_half, rpow_one_div_eq_mul (by norm_num : (0 : ℝ) < 1 / 2),
        rpow_one_div_eq_mul hσ]
      have hd1p : d₁ ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hd₁ _).ne'
      have hσp_ne : σ ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
      have h2m_ne : (1 / 2 : ℝ) ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hσ _)).mp (by rwa [h_eq])
  have h_ev_sig := (h_sigma_top.eventually_ge_atTop (2 / ε₀)).and
    ((h_sigma_top.eventually h_ev_A).and (h_sigma_top.eventually h_ev_B))
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_ev_sig] with E hE ⟨h2ε, hA_le, hB_le⟩
  have hσ_pos : 0 < σf E := lt_of_lt_of_le (div_pos two_pos hε₀) h2ε
  have h_half_ge : 1 / ε₀ ≤ σf E / 2 := by
    calc 1 / ε₀ = (2 / ε₀) / 2 := by ring
      _ ≤ σf E / 2 := by linarith
  have h_gt : (d₃ / 2) * (σf E / 2) <
      (1 + K * E + 2 * c / C₁ + B * (1 + (σf E / 2) * b (d₁ * (σf E / 2)))) ^ γ := by
    by_contra h_le
    push Not at h_le
    exact not_le_of_gt (half_lt_self hσ_pos)
      (csInf_le ⟨1 / ε₀, fun _ h ↦ h.1⟩ ⟨h_half_ge, h_le⟩)
  have h_lhs_eq : c₀ * (σf E) ^ (1 / γ) = ((d₃ / 2) * (σf E / 2)) ^ (1 / γ) := by
    have : (d₃ / 2) * (σf E / 2) = (d₃ / 4) * σf E := by ring
    rw [this, Real.mul_rpow (by linarith) hσ_pos.le]
  have h_rhs_nn : 0 ≤ 1 + K * E + 2 * c / C₁ + B * (1 + (σf E / 2) * b (d₁ * (σf E / 2))) := by
    have h2 : 0 ≤ 2 * c / C₁ := div_nonneg (by linarith) hC₁.le
    have h_prod : 0 ≤ (σf E / 2) * b (d₁ * (σf E / 2)) :=
      mul_nonneg (half_pos hσ_pos).le (hb_nonneg _ (mul_pos hd₁ (half_pos hσ_pos)).le)
    have h3 : 0 ≤ B * (1 + (σf E / 2) * b (d₁ * (σf E / 2))) := mul_nonneg hB_nonneg (by linarith)
    linarith [mul_nonneg hK_pos.le hE.le]
  have h_rpow_lt : ((d₃ / 2) * (σf E / 2)) ^ (1 / γ) <
      ((1 + K * E + 2 * c / C₁ + B * (1 + (σf E / 2) * b (d₁ * (σf E / 2)))) ^ γ) ^ (1 / γ) :=
    Real.rpow_lt_rpow (mul_nonneg (half_pos hd₃).le (half_pos hσ_pos).le) h_gt h_invγ_pos
  rw [← Real.rpow_mul h_rhs_nn, mul_one_div_cancel hγ₀.ne', Real.rpow_one] at h_rpow_lt
  have h_rhs_eq : 1 + K * E + 2 * c / C₁ + B * (1 + (σf E / 2) * b (d₁ * (σf E / 2))) =
      A + K * E + B * ((σf E / 2) * b (d₁ * (σf E / 2))) := by dsimp only [A]; ring
  rw [← h_lhs_eq, h_rhs_eq] at h_rpow_lt
  have h_key : (c₀ / 2) * (σf E) ^ (1 / γ) ≤ K * E := by linarith
  rw [div_le_iff₀ hE]
  have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
  calc (σf E) ^ (1 / γ)
      = (2 / c₀) * ((c₀ / 2) * (σf E) ^ (1 / γ)) := by field_simp
    _ ≤ (2 / c₀) * (K * E) := mul_le_mul_of_nonneg_left h_key (by positivity)
    _ = 2 * K / c₀ * E := by ring

/-- Sublinear asymptotic growth of the barrier residual:
$\Phi(E) / E \to 0$ as $E \to +\infty$. -/
theorem tendsto_barrierResidual_div_atTop {b : ℝ → ℝ} {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0)) :
    Tendsto (fun E : ℝ ↦ barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E / E) atTop (𝓝 0) := by
  let σf := barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b
  let B : ℝ := d₀ / (C₁ * d₂)
  let c₀ : ℝ := (d₃ / 4) ^ (1 / γ)
  have hB_nonneg : 0 ≤ B := div_nonneg hd₀ (mul_pos hC₁ hd₂).le
  have h_sigma_top := tendsto_barrierSigma_atTop (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀
    hb_mono hb_nonneg hb_lim
  have h_ev_ratio := eventually_barrierSigma_rpow_div_le (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀
    hb_mono hb_nonneg hb_lim
  have h_top_zero : Tendsto (fun E : ℝ ↦
      (2 * c / C₁ + B) / E +
        B * (2 * max 1 (C₂ / C₁) / c₀) * d₁ ^ (1 / γ - 1) *
          (b (d₁ * σf E) / (d₁ * σf E) ^ (1 / γ - 1))) atTop (𝓝 0) := by
    have h_t1 := tendsto_const_nhds.div_atTop tendsto_id (a := 2 * c / C₁ + B)
    have h_t2 := (hb_lim.comp ((tendsto_id.const_mul_atTop hd₁).comp h_sigma_top)).const_mul
      (B * (2 * max 1 (C₂ / C₁) / c₀) * d₁ ^ (1 / γ - 1))
    simpa using h_t1.add h_t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_top_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    exact div_nonneg (barrierResidual_nonneg (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀
      hb_mono hb_nonneg hb_lim hE.le) hE.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h_ev_ratio] with E hE h_rat
    have hσ_pos := barrierSigma_pos (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
      hb_nonneg hb_lim hE.le
    rw [barrierResidual_eq]
    have h_d1 : (d₁ * σf E) ^ (1 / γ - 1) = d₁ ^ (1 / γ - 1) * (σf E) ^ (1 / γ - 1) :=
      Real.mul_rpow hd₁.le hσ_pos.le
    have h_σ : (σf E) ^ (1 / γ) = σf E * (σf E) ^ (1 / γ - 1) := rpow_one_div_eq_mul hσ_pos
    have hd1p : d₁ ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hd₁ _).ne'
    have hσp_ne : (σf E) ^ (1 / γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ_pos _).ne'
    have h_decomp : (2 * c / C₁ + B * (1 + σf E * b (d₁ * σf E))) / E =
        (2 * c / C₁ + B) / E +
          B * ((σf E) ^ (1 / γ) / E) * d₁ ^ (1 / γ - 1) *
            (b (d₁ * σf E) / (d₁ * σf E) ^ (1 / γ - 1)) := by
      rw [h_d1]
      calc (2 * c / C₁ + B * (1 + σf E * b (d₁ * σf E))) / E
          = (2 * c / C₁ + B) / E + B * (σf E / E) * b (d₁ * σf E) := by ring
        _ = (2 * c / C₁ + B) / E + (B * (σf E / E) * b (d₁ * σf E)) *
              ((d₁ ^ (1 / γ - 1) * (σf E) ^ (1 / γ - 1)) /
                (d₁ ^ (1 / γ - 1) * (σf E) ^ (1 / γ - 1))) := by
            rw [div_self (mul_ne_zero hd1p hσp_ne), mul_one]
        _ = (2 * c / C₁ + B) / E +
              B * ((σf E * (σf E) ^ (1 / γ - 1)) / E) * d₁ ^ (1 / γ - 1) *
                (b (d₁ * σf E) / (d₁ ^ (1 / γ - 1) * (σf E) ^ (1 / γ - 1))) := by ring
        _ = (2 * c / C₁ + B) / E +
              B * ((σf E) ^ (1 / γ) / E) * d₁ ^ (1 / γ - 1) *
                (b (d₁ * σf E) / (d₁ ^ (1 / γ - 1) * (σf E) ^ (1 / γ - 1))) := by rw [← h_σ]
    rw [h_decomp]
    have h_b_nn : 0 ≤ b (d₁ * σf E) / (d₁ * σf E) ^ (1 / γ - 1) :=
      div_nonneg (hb_nonneg _ (mul_pos hd₁ hσ_pos).le)
        (Real.rpow_pos_of_pos (mul_pos hd₁ hσ_pos) _).le
    have h_d1_nn : 0 ≤ d₁ ^ (1 / γ - 1) := (Real.rpow_pos_of_pos hd₁ _).le
    gcongr

private lemma energy_bound_of_barrierDecay {C₁ C₂ c d₀ d₂ ε b_val E_s E_t V_s V_t : ℝ}
    (hC₁ : 0 < C₁) (hd₂ : 0 < d₂) (hε : 0 < ε) {t s : ℝ} (hst : s ≤ t)
    (h_lo : C₁ * E_t - c ≤ V_t) (h_hi : V_s ≤ C₂ * E_s + c)
    (h_vdec : V_t ≤ Real.exp (-d₂ * ε * (t - s)) * V_s +
      (d₀ / d₂) * (1 + b_val) * (1 - Real.exp (-d₂ * ε * (t - s)))) :
    E_t ≤ (C₂ / C₁) * Real.exp (-d₂ * ε * (t - s)) * E_s +
      (max 0 (2 * c) / C₁ + max 0 ((d₀ / (C₁ * d₂)) * (1 + b_val))) := by
  have hexp_pos : 0 < Real.exp (-d₂ * ε * (t - s)) := Real.exp_pos _
  have hexp_le : Real.exp (-d₂ * ε * (t - s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_pos hd₂ hε, sub_nonneg.mpr hst]
  have h_res_le : (d₀ / d₂) * (1 + b_val) * (1 - Real.exp (-d₂ * ε * (t - s))) ≤
      max 0 ((d₀ / d₂) * (1 + b_val)) := by
    rcases le_or_gt ((d₀ / d₂) * (1 + b_val)) 0 with hr | hr
    · exact (mul_nonpos_of_nonpos_of_nonneg hr (by linarith)).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_left
        (by linarith : 1 - Real.exp (-d₂ * ε * (t - s)) ≤ 1) hr.le).trans
        (by rw [mul_one]; exact le_max_right _ _)
  have hc_le : (1 + Real.exp (-d₂ * ε * (t - s))) * c ≤ max 0 (2 * c) := by
    rcases le_or_gt c 0 with hc | hc
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hc).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_right (by linarith) hc.le).trans (le_max_right _ _)
  have h_C₁_mul : C₁ * E_t ≤
      C₂ * Real.exp (-d₂ * ε * (t - s)) * E_s + max 0 (2 * c) +
        max 0 ((d₀ / d₂) * (1 + b_val)) := by
    have h_comb : C₁ * E_t - c ≤ Real.exp (-d₂ * ε * (t - s)) * (C₂ * E_s + c) +
        max 0 ((d₀ / d₂) * (1 + b_val)) :=
      h_lo.trans (h_vdec.trans (add_le_add (mul_le_mul_of_nonneg_left h_hi hexp_pos.le) h_res_le))
    linarith
  have h_div := div_le_div_of_nonneg_right h_C₁_mul hC₁.le
  have hC₁_ne : C₁ ≠ 0 := hC₁.ne'
  have hd₂_ne : d₂ ≠ 0 := hd₂.ne'
  have h_lhs : C₁ * E_t / C₁ = E_t := by field_simp
  have h_max_div : max 0 ((d₀ / d₂) * (1 + b_val)) / C₁ =
      max 0 ((d₀ / (C₁ * d₂)) * (1 + b_val)) := by
    rcases le_or_gt ((d₀ / d₂) * (1 + b_val)) 0 with hr | hr
    · have hr' : (d₀ / (C₁ * d₂)) * (1 + b_val) ≤ 0 := by
        have : (d₀ / (C₁ * d₂)) * (1 + b_val) = ((d₀ / d₂) * (1 + b_val)) / C₁ := by field_simp
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg hr hC₁.le
      rw [max_eq_left hr, max_eq_left hr', zero_div]
    · have hr' : 0 ≤ (d₀ / (C₁ * d₂)) * (1 + b_val) := by
        have : (d₀ / (C₁ * d₂)) * (1 + b_val) = ((d₀ / d₂) * (1 + b_val)) / C₁ := by field_simp
        rw [this]
        exact div_nonneg hr.le hC₁.le
      rw [max_eq_right hr.le, max_eq_right hr']
      field_simp
  have h_rhs : (C₂ * Real.exp (-d₂ * ε * (t - s)) * E_s + max 0 (2 * c) +
        max 0 ((d₀ / d₂) * (1 + b_val))) / C₁ =
      (C₂ / C₁) * Real.exp (-d₂ * ε * (t - s)) * E_s +
        (max 0 (2 * c) / C₁ + max 0 ((d₀ / (C₁ * d₂)) * (1 + b_val))) := by
    calc (C₂ * Real.exp (-d₂ * ε * (t - s)) * E_s + max 0 (2 * c) +
          max 0 ((d₀ / d₂) * (1 + b_val))) / C₁
        = (C₂ * Real.exp (-d₂ * ε * (t - s)) * E_s) / C₁ + max 0 (2 * c) / C₁ +
            max 0 ((d₀ / d₂) * (1 + b_val)) / C₁ := by ring
      _ = (C₂ / C₁) * Real.exp (-d₂ * ε * (t - s)) * E_s +
            (max 0 (2 * c) / C₁ + max 0 ((d₀ / (C₁ * d₂)) * (1 + b_val))) := by
          rw [h_max_div]; ring
  rwa [h_lhs, h_rhs] at h_div

/-- **Global-in-time barrier elimination** for $\gamma > 0$: if $E(S_s x) \le E_0$,
$\varepsilon = 1 / \sigma(E_0)$, $V_\varepsilon$ is equivalent to $E$, and $V_\varepsilon(S_t x)$
satisfies the conditional integral barrier inequality whenever the barrier bound holds on $[s, t]$,
then $\varepsilon (1 + E(S_t x))^\gamma \le d_3$ and $E(S_t x)$ satisfies the exponential decay
estimate with residual $\Phi(E_0)$ for **all** $t \ge s$. -/
theorem barrier_elimination_forall_ge {H : Type*}
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ E₀ s : ℝ} {x : H}
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ r ≥ 0, 0 ≤ b r)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ y : H, 0 ≤ E y)
    (hE_cont : ContinuousOn (fun t ↦ E (S t x)) (Ici s))
    (hs : E (S s x) ≤ E₀)
    (hV_cont : ContinuousOn
      (fun t ↦ V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) (S t x)) (Ici s))
    (hV_equiv : ∀ y : H,
      C₁ * E y - c ≤ V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) y ∧
      V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) y ≤ C₂ * E y + c)
    (hψ_nonneg : ∀ τ ∈ Ici s, 0 ≤ ψ τ)
    (h_ineq : ∀ ⦃t : ℝ⦄, s ≤ t →
      (∀ τ ∈ Icc s t,
        (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, s ≤ a → a ≤ b' → b' ≤ t →
        V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) (S b' x) -
          V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) (S a x) +
          d₂ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) *
            ∫ τ in a..b', V (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) (S τ x) ≤
          d₀ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) *
            (1 + b (d₁ / (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀)) /
              (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀)) * (b' - a) +
            ∫ τ in a..b',
              ((1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) * (1 + E (S τ x)) ^ γ - d₃) *
                ψ τ) :
    (∀ t ≥ s,
      (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) * (1 + E (S t x)) ^ γ ≤ d₃) ∧
    (∀ t ≥ s,
      E (S t x) ≤
        (C₂ / C₁) * Real.exp (-d₂ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) * (t - s)) *
          E (S s x) + barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀) := by
  have hE₀ : 0 ≤ E₀ := (hE_nonneg (S s x)).trans hs
  set σ := barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀
  set ε := 1 / σ
  have hσ_mem := barrierSigma_mem (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
    hb_nonneg hb_lim hE₀
  have hσ_pos : 0 < σ := lt_of_lt_of_le (one_div_pos.mpr hε₀) hσ_mem.1
  have hε_pos : 0 < ε := one_div_pos.mpr hσ_pos
  have h_eq_b : b (d₁ / ε) / ε = σ * b (d₁ * σ) := by
    have : d₁ / ε = d₁ * σ := by simp [ε]
    rw [this]; simp [ε, mul_comm]
  have h_decay_of_bar : ∀ ⦃t : ℝ⦄, s ≤ t →
      (∀ τ ∈ Icc s t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      E (S t x) ≤ (C₂ / C₁) * Real.exp (-d₂ * ε * (t - s)) * E (S s x) +
        barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ := by
    intro t hst h_bar
    have h_vdec := barrierDecay_of_integral_ineq (bFun := b) hst hd₂ hε_pos
      (hV_cont.mono Icc_subset_Ici_self) h_bar (fun τ hτ ↦ hψ_nonneg τ hτ.1) (h_ineq hst h_bar)
    have h_eb := energy_bound_of_barrierDecay hC₁ hd₂ hε_pos hst
      (hV_equiv (S t x)).1 (hV_equiv (S s x)).2 h_vdec
    have h_res_nn : 0 ≤ (d₀ / (C₁ * d₂)) * (1 + b (d₁ / ε) / ε) := by
      rw [h_eq_b]
      exact mul_nonneg (div_nonneg hd₀ (mul_pos hC₁ hd₂).le)
        (by linarith [mul_nonneg hσ_pos.le (hb_nonneg _ (mul_pos hd₁ hσ_pos).le)])
    rwa [max_eq_right (by linarith : 0 ≤ 2 * c), max_eq_right h_res_nn,
      h_eq_b, ← barrierResidual_eq] at h_eb
  have h_half_bound : ∀ {y : ℝ}, 0 ≤ y →
      y ≤ max 1 (C₂ / C₁) * E₀ + barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E₀ →
      ε * (1 + y) ^ γ ≤ d₃ / 2 := by
    intro y hy hy_le
    rw [barrierResidual_eq] at hy_le
    have h_base_le : 1 + y ≤ 1 + max 1 (C₂ / C₁) * E₀ + 2 * c / C₁ +
        (d₀ / (C₁ * d₂)) * (1 + σ * b (d₁ * σ)) := by linarith
    have h_rpow : (1 + y) ^ γ ≤ (d₃ / 2) * σ :=
      (Real.rpow_le_rpow (by linarith) h_base_le hγ₀.le).trans hσ_mem.2
    calc ε * (1 + y) ^ γ ≤ ε * ((d₃ / 2) * σ) := mul_le_mul_of_nonneg_left h_rpow hε_pos.le
      _ = d₃ / 2 := by have hσ_ne : σ ≠ 0 := hσ_pos.ne'; simp only [ε]; field_simp
  have h_at_s : ε * (1 + E (S s x)) ^ γ ≤ d₃ / 2 := by
    refine h_half_bound (hE_nonneg _) ?_
    have h1 : E (S s x) ≤ max 1 (C₂ / C₁) * E₀ :=
      calc E (S s x) ≤ 1 * E₀ := by linarith
        _ ≤ max 1 (C₂ / C₁) * E₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE₀
    linarith [barrierResidual_nonneg (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
      hb_nonneg hb_lim hE₀]
  have h_bar_all : ∀ t ≥ s, ε * (1 + E (S t x)) ^ γ ≤ d₃ := by
    by_contra h_neg
    push Not at h_neg
    rcases h_neg with ⟨t₁, ht₁, h_gt⟩
    let B : Set ℝ := Ici s ∩ (fun t ↦ ε * (1 + E (S t x)) ^ γ) ⁻¹' Ici d₃
    have h_fun_cont : ContinuousOn (fun t ↦ ε * (1 + E (S t x)) ^ γ) (Ici s) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (continuousOn_const.add hE_cont)
          fun t _ ↦ Or.inl (by linarith [hE_nonneg (S t x)]))
    have hB_closed : IsClosed B :=
      h_fun_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hB_bdd : BddBelow B := ⟨s, fun _ h ↦ h.1⟩
    have ht_star_mem : sInf B ∈ B := hB_closed.csInf_mem ⟨t₁, ht₁, h_gt.le⟩ hB_bdd
    set tStar := sInf B
    have hs_lt_tStar : s < tStar := by
      refine lt_of_le_of_ne ht_star_mem.1 fun h_eq ↦ ?_
      have h_ge : d₃ ≤ ε * (1 + E (S s x)) ^ γ := by simpa [tStar, ← h_eq] using ht_star_mem.2
      linarith
    have h_below_Ico : ∀ τ ∈ Ico s tStar, ε * (1 + E (S τ x)) ^ γ ≤ d₃ / 2 := by
      intro τ hτ
      have h_sub_bar : ∀ u ∈ Icc s τ, ε * (1 + E (S u x)) ^ γ ≤ d₃ := by
        intro u hu
        by_contra hu_gt
        push Not at hu_gt
        have hle := csInf_le hB_bdd ⟨hu.1, hu_gt.le⟩
        linarith [hu.2, hτ.2]
      have h_dec := h_decay_of_bar hτ.1 h_sub_bar
      have hexp_pos : 0 < Real.exp (-d₂ * ε * (τ - s)) := Real.exp_pos _
      have hexp_le : Real.exp (-d₂ * ε * (τ - s)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hd₂ hε_pos, sub_nonneg.mpr hτ.1]
      have h_term_le : (C₂ / C₁) * Real.exp (-d₂ * ε * (τ - s)) * E (S s x) ≤
          max 1 (C₂ / C₁) * E₀ := by
        rcases le_or_gt (C₂ / C₁) 0 with hC | hC
        · exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC hexp_pos.le) (hE_nonneg _)).trans
            (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE₀)
        · have hE_s := hE_nonneg (S s x)
          calc (C₂ / C₁) * Real.exp (-d₂ * ε * (τ - s)) * E (S s x)
              ≤ (C₂ / C₁) * 1 * E₀ := by gcongr
            _ = (C₂ / C₁) * E₀ := by ring
            _ ≤ max 1 (C₂ / C₁) * E₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE₀
      exact h_half_bound (hE_nonneg _) (h_dec.trans (by linarith))
    have htStar_mem_closure : tStar ∈ closure (Ico s tStar) := by
      rw [closure_Ico hs_lt_tStar.ne]
      exact ⟨hs_lt_tStar.le, le_rfl⟩
    have h_cont_at : ContinuousWithinAt (fun t ↦ ε * (1 + E (S t x)) ^ γ) (Ico s tStar) tStar :=
      (h_fun_cont tStar ht_star_mem.1).mono Ico_subset_Ici_self
    have h_le_half : ε * (1 + E (S tStar x)) ^ γ ≤ d₃ / 2 :=
      h_cont_at.closure_le htStar_mem_closure continuousWithinAt_const h_below_Ico
    have h_ge_d3 : d₃ ≤ ε * (1 + E (S tStar x)) ^ γ := ht_star_mem.2
    linarith
  exact ⟨h_bar_all, fun t ht ↦ h_decay_of_bar ht fun τ hτ ↦ h_bar_all τ hτ.1⟩

end BarrierSigma

/-! ### Barrier method for ultimate dissipativity -/

section BarrierMethod

open Set Filter Topology Bornology

private lemma exists_closed_bounded_forwardInvariant_absorbingSet_of_absorbing
    {H : Type*} [PseudoMetricSpace H] {S : ℝ → H → H} (hS : IsContinuousSemigroup S)
    {B : Set H} (hB_bdd : IsBounded B) (hB_abs : IsAbsorbingSet S B) :
    ∃ B₀ : Set H, IsClosed B₀ ∧ IsBounded B₀ ∧ IsForwardInvariant S B₀ ∧ IsAbsorbingSet S B₀ := by
  refine ⟨closure (absorbingTailOrbit S B), isClosed_closure,
    (isBounded_absorbingTailOrbit hB_bdd hB_abs).closure,
    IsForwardInvariant.closure_of_isContinuousSemigroup hS
      (isForwardInvariant_absorbingTailOrbit hS B), ?_⟩
  rw [isAbsorbingSet_iff]
  intro D hD
  rcases isAbsorbingSet_iff.mp (isAbsorbingSet_absorbingTailOrbit hS hB_abs) D hD with
    ⟨t_D, ht_D, hsub⟩
  exact ⟨t_D, ht_D, fun t ht ↦ (hsub ht).trans subset_closure⟩

/-- **Linear barrier theorem ($\gamma = 0$)**: under equivalence with a bounded-on-bounded-sets,
coercive nonnegative energy $E$ and a conditional integral barrier inequality for $\gamma = 0$
(with no growth restriction on $b$), the continuous semigroup $S$ admits a closed, bounded,
forward-invariant absorbing set. -/
theorem exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_zero
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀)
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ (0 : ℝ) ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ (0 : ℝ) - d₃) * ψ x τ) :
    ∃ B₀ : Set H, IsClosed B₀ ∧ IsBounded B₀ ∧ IsForwardInvariant S B₀ ∧ IsAbsorbingSet S B₀ := by
  let ε := min ε₀ d₃
  have hε_pos : 0 < ε := lt_min hε₀ hd₃
  have hε_mem : ε ∈ Ioc 0 ε₀ := ⟨hε_pos, min_le_left _ _⟩
  let K₀ : ℝ := max 0 (2 * c) / C₁ + max 0 ((d₀ / (C₁ * d₂)) * (1 + b (d₁ / ε) / ε))
  let B_raw : Set H := {y : H | E y ≤ K₀ + 1}
  have hB_abs : IsAbsorbingSet S B_raw := by
    rw [isAbsorbingSet_iff]
    intro B hB
    rcases hE_bdd B hB with ⟨M, hM⟩
    let M' : ℝ := max 0 (C₂ / C₁) * max 0 M
    have h_lim : Tendsto (fun t : ℝ ↦ M' * Real.exp (-d₂ * ε * t)) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (mul_pos hd₂ hε_pos) M'
    rcases eventually_atTop.mp (h_lim.eventually_le_const (by norm_num : (0 : ℝ) < 1)) with
      ⟨t₀, ht₀⟩
    refine ⟨max 0 t₀, le_max_left _ _, ?_⟩
    rintro t ht y ⟨x, hx, rfl⟩
    have ht_nn : 0 ≤ t := (le_max_left 0 t₀).trans ht
    have h_bar : ∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ (0 : ℝ) ≤ d₃ := fun τ _ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact min_le_right ε₀ d₃
    have h_vdec := barrierDecay_of_integral_ineq (bFun := b) ht_nn hd₂ hε_pos
      ((hV_cont ε hε_mem x).mono Icc_subset_Ici_self) h_bar (fun τ hτ ↦ hψ_nonneg x τ hτ.1)
      (h_ineq ε hε_mem x t ht_nn h_bar)
    have h_eb := energy_bound_of_barrierDecay hC₁ hd₂ hε_pos ht_nn (hV_equiv ε hε_mem (S t x)).1
      (hV_equiv ε hε_mem x).2 (by simpa [sub_zero, hS.map_zero] using h_vdec)
    have h_exp_bound : (C₂ / C₁) * Real.exp (-d₂ * ε * (t - 0)) * E x ≤ 1 := by
      rw [sub_zero]
      have h_t := ht₀ t ((le_max_right 0 t₀).trans ht)
      rcases le_or_gt (C₂ / C₁) 0 with hC | hC
      · exact (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le) (hE_nonneg x)).trans zero_le_one
      · have hEx := hE_nonneg x
        have hMx := (hM x hx).trans (le_max_right 0 M)
        have hC_le : C₂ / C₁ ≤ max 0 (C₂ / C₁) := le_max_right 0 _
        calc (C₂ / C₁) * Real.exp (-d₂ * ε * t) * E x
            ≤ max 0 (C₂ / C₁) * Real.exp (-d₂ * ε * t) * max 0 M := by gcongr
          _ = M' * Real.exp (-d₂ * ε * t) := by dsimp only [M']; ring
          _ ≤ 1 := h_t
    change E (S t x) ≤ K₀ + 1
    dsimp only [K₀]
    linarith
  exact exists_closed_bounded_forwardInvariant_absorbingSet_of_absorbing hS
    (hE_coercive (K₀ + 1)) hB_abs

/-- **Linear barrier ultimate dissipativity ($\gamma = 0$)**: under the hypotheses of
`Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_zero`,
the semigroup $S$ is ultimately dissipative. -/
theorem isUltimatelyDissipative_of_barrier_zero
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀)
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ (0 : ℝ) ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ (0 : ℝ) - d₃) * ψ x τ) :
    IsUltimatelyDissipative S := by
  rcases exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_zero
    hS hC₁ hd₂ hd₃ hε₀ hE_nonneg hE_bdd hE_coercive hV_cont hV_equiv hψ_nonneg h_ineq with
    ⟨B₀, _, hB₀_bdd, _, hB₀_abs⟩
  exact ⟨B₀, hB₀_bdd, hB₀_abs⟩

/-- **Nonlinear barrier theorem ($\gamma > 0$, canonically $0 < \gamma < 1$)**: under equivalence
with a coercive nonnegative energy $E$, monotone sublinear growth
$b(\sigma) / \sigma^{1/\gamma - 1} \to 0$, and the conditional integral barrier inequality, the
continuous semigroup $S$ admits a closed, bounded, forward-invariant absorbing set. -/
theorem exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_pos
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    ∃ B₀ : Set H, IsClosed B₀ ∧ IsBounded B₀ ∧ IsForwardInvariant S B₀ ∧ IsAbsorbingSet S B₀ := by
  rcases eventually_atTop.mp
    ((tendsto_barrierResidual_div_atTop (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀
      hb_mono hb_nonneg hb_lim).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)) with
    ⟨N₁, hN₁⟩
  let R_star : ℝ := max 1 N₁
  have hR_one : 1 ≤ R_star := le_max_left 1 N₁
  have hR_pos : 0 < R_star := lt_of_lt_of_le zero_lt_one hR_one
  have hR_res : ∀ E' ≥ R_star, barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b E' ≤ (1 / 4) * E' :=
    fun E' hE' ↦ (div_le_iff₀ (hR_pos.trans_le hE')).mp (hN₁ E' ((le_max_right 1 N₁).trans hE'))
  let E_star : ℝ :=
    max 1 (C₂ / C₁) * R_star + barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b R_star
  have h_eps_mem : ∀ {M : ℝ}, 0 ≤ M →
      (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M) ∈ Ioc 0 ε₀ := by
    intro M hM
    have hσ := barrierSigma_mem (C₂ := C₂) hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono
      hb_nonneg hb_lim hM
    have hσ_pos : 0 < barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M :=
      lt_of_lt_of_le (one_div_pos.mpr hε₀) hσ.1
    refine ⟨one_div_pos.mpr hσ_pos, (div_le_iff₀ hσ_pos).mpr ?_⟩
    calc 1 = ε₀ * (1 / ε₀) := by field_simp [hε₀.ne']
      _ ≤ ε₀ * barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M :=
          mul_le_mul_of_nonneg_left hσ.1 hε₀.le
  have h_elim : ∀ {M : ℝ}, 0 ≤ M → ∀ (x : H), E x ≤ M → ∀ t ≥ 0,
      E (S t x) ≤ (C₂ / C₁) *
        Real.exp (-d₂ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M) * (t - 0)) * E x +
          barrierResidual C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M := by
    intro M hM x hxM t ht
    have hε_mem := h_eps_mem hM
    have hs : E (S 0 x) ≤ M := by rwa [hS.map_zero]
    have h_ex := (barrier_elimination_forall_ge (C₂ := C₂) (V := V) (ψ := ψ x)
      hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono hb_nonneg hb_lim hE_nonneg (hE_cont x) hs
      (hV_cont _ hε_mem x) (hV_equiv _ hε_mem) (fun τ hτ ↦ hψ_nonneg x τ hτ)
      (fun t' ht' hbar a b' ha hab' hb't' ↦ h_ineq _ hε_mem x t' ht' hbar ha hab' hb't')).2 t ht
    rwa [hS.map_zero] at h_ex
  have h_ind : ∀ n : ℕ, ∃ T_wait ≥ 0,
      ∀ x : H, E x ≤ (2 : ℝ) ^ n * R_star → ∀ t ≥ T_wait, E (S t x) ≤ E_star := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun x hx t ht ↦ ?_⟩
      have h_dec := h_elim hR_pos.le x (by simpa using hx) t ht
      have h_exp_le : Real.exp (-d₂ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b R_star) *
          (t - 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hd₂ (h_eps_mem hR_pos.le).1]
      have h_term : (C₂ / C₁) *
          Real.exp (-d₂ * (1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b R_star) * (t - 0)) *
            E x ≤ max 1 (C₂ / C₁) * R_star := by
        rcases le_or_gt (C₂ / C₁) 0 with hC | hC
        · exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le) (hE_nonneg x)).trans
            (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hR_pos.le)
        · have hEx := hE_nonneg x
          have hx' : E x ≤ R_star := by simpa using hx
          calc (C₂ / C₁) * Real.exp _ * E x ≤ (C₂ / C₁) * 1 * R_star := by gcongr
            _ = (C₂ / C₁) * R_star := by ring
            _ ≤ max 1 (C₂ / C₁) * R_star := mul_le_mul_of_nonneg_right (le_max_right _ _) hR_pos.le
      exact h_dec.trans (by dsimp only [E_star]; linarith)
    | succ n ih =>
      rcases ih with ⟨T_n, hT_n, h_ih⟩
      let M : ℝ := (2 : ℝ) ^ (n + 1) * R_star
      have hM_ge : R_star ≤ M := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          exact_mod_cast Nat.one_le_pow (n + 1) 2 (by norm_num)
        nlinarith
      have hM_pos : 0 < M := hR_pos.trans_le hM_ge
      let ε := 1 / barrierSigma C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ b M
      have hε_pos : 0 < ε := (h_eps_mem hM_pos.le).1
      let K : ℝ := 4 * max 1 (C₂ / C₁)
      have hK_pos : 0 < K := by
        have : 1 ≤ max 1 (C₂ / C₁) := le_max_left _ _
        dsimp only [K]; linarith
      let τ : ℝ := Real.log K / (d₂ * ε)
      have hτ_nn : 0 ≤ τ := div_nonneg
        (Real.log_nonneg (by
          have : 1 ≤ max 1 (C₂ / C₁) := le_max_left _ _
          dsimp only [K]; linarith))
        (mul_pos hd₂ hε_pos).le
      refine ⟨τ + T_n, add_nonneg hτ_nn hT_n, fun x hx t ht ↦ ?_⟩
      have h_step := h_elim hM_pos.le x hx τ hτ_nn
      have h_exp_eq : Real.exp (-d₂ * ε * (τ - 0)) = K⁻¹ := by
        have hd₂ε_ne : d₂ * ε ≠ 0 := (mul_pos hd₂ hε_pos).ne'
        have h_arg : -d₂ * ε * (τ - 0) = -Real.log K := by
          simp only [sub_zero, τ]; field_simp
        rw [h_arg, Real.exp_neg, Real.exp_log hK_pos]
      have h_first : (C₂ / C₁) * Real.exp (-d₂ * ε * (τ - 0)) * E x ≤ (1 / 4) * M := by
        rw [h_exp_eq]
        rcases le_or_gt (C₂ / C₁) 0 with hC | hC
        · exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC (inv_nonneg.mpr hK_pos.le)) (hE_nonneg x)).trans
            (by linarith)
        · have h_max_ne : max 1 (C₂ / C₁) ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
          have hEx := hE_nonneg x
          have hKinv : 0 ≤ K⁻¹ := inv_nonneg.mpr hK_pos.le
          have hC_le : C₂ / C₁ ≤ max 1 (C₂ / C₁) := le_max_right _ _
          calc (C₂ / C₁) * K⁻¹ * E x ≤ max 1 (C₂ / C₁) * K⁻¹ * M := by gcongr
            _ = (1 / 4) * M := by dsimp only [K]; field_simp
      have h_halved : E (S τ x) ≤ (2 : ℝ) ^ n * R_star := by
        have h_eq : (1 / 4) * M + (1 / 4) * M = (2 : ℝ) ^ n * R_star := by
          dsimp only [M]; rw [pow_succ']; ring
        linarith [hR_res M hM_ge]
      have ht_sub : T_n ≤ t - τ := by linarith
      have h_sg : S t x = S (t - τ) (S τ x) := by
        rw [← hS.map_add (hT_n.trans ht_sub) hτ_nn x]
        congr 1; ring
      rw [h_sg]
      exact h_ih (S τ x) h_halved (t - τ) ht_sub
  let B_raw : Set H := {y : H | E y ≤ E_star}
  have hB_abs : IsAbsorbingSet S B_raw := by
    rw [isAbsorbingSet_iff]
    intro B hB
    rcases hE_bdd B hB with ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (M / R_star)
    have hM_le : M ≤ (2 : ℝ) ^ n * R_star := by
      have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      exact ((div_le_iff₀ hR_pos).mp hn).trans (mul_le_mul_of_nonneg_right hn_pow hR_pos.le)
    rcases h_ind n with ⟨T_wait, hT_wait, h_bound⟩
    refine ⟨T_wait, hT_wait, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩
    exact h_bound x ((hM x hx).trans hM_le) t ht
  exact exists_closed_bounded_forwardInvariant_absorbingSet_of_absorbing hS
    (hE_coercive E_star) hB_abs

/-- **Nonlinear barrier ultimate dissipativity ($\gamma > 0$)**: under the hypotheses of
`Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_pos`,
the semigroup $S$ is ultimately dissipative. -/
theorem isUltimatelyDissipative_of_barrier_pos
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 < γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    IsUltimatelyDissipative S := by
  rcases exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_pos
    hS hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono hb_nonneg hb_lim hE_nonneg hE_bdd hE_coercive
    hE_cont hV_cont hV_equiv hψ_nonneg h_ineq with ⟨B₀, _, hB₀_bdd, _, hB₀_abs⟩
  exact ⟨B₀, hB₀_bdd, hB₀_abs⟩

/-- **Unified barrier method ($\gamma \ge 0$, canonically $\gamma \in [0, 1)$)**: given a
continuous semigroup $S$ on a pseudometric space $H$, a nonnegative coercive energy $E$ bounded on
bounded sets and continuous along trajectories, and a family of equivalent functionals
$V_\varepsilon$ satisfying the conditional integral barrier inequality for $\gamma \ge 0$ (with
sublinear balancing growth of $b$ when $\gamma > 0$), $S$ possesses a closed, bounded,
forward-invariant absorbing set. -/
theorem exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 ≤ γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : 0 < γ → Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    ∃ B₀ : Set H, IsClosed B₀ ∧ IsBounded B₀ ∧ IsForwardInvariant S B₀ ∧ IsAbsorbingSet S B₀ := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · exact exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_zero
      hS hC₁ hd₂ hd₃ hε₀ hE_nonneg hE_bdd hE_coercive hV_cont hV_equiv hψ_nonneg h_ineq
  · exact exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier_pos
      hS hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ_pos hb_mono hb_nonneg (hb_lim hγ_pos)
      hE_nonneg hE_bdd hE_coercive hE_cont hV_cont hV_equiv hψ_nonneg h_ineq

/-- **Unified barrier ultimate dissipativity ($\gamma \ge 0$)**: under the hypotheses of
`Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier`, the
semigroup $S$ is ultimately dissipative. -/
theorem isUltimatelyDissipative_of_barrier
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E : H → ℝ} {V : ℝ → H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {C₁ C₂ c d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hC₁ : 0 < C₁) (hc : 0 ≤ c) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 ≤ γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : 0 < γ → Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hV_cont : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ContinuousOn (fun t ↦ V ε (S t x)) (Ici 0))
    (hV_equiv : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, C₁ * E x - c ≤ V ε x ∧ V ε x ≤ C₂ * E x + c)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        V ε (S b' x) - V ε (S a x) + d₂ * ε * ∫ τ in a..b', V ε (S τ x) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    IsUltimatelyDissipative S := by
  rcases exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier
    hS hC₁ hc hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono hb_nonneg hb_lim hE_nonneg hE_bdd hE_coercive
    hE_cont hV_cont hV_equiv hψ_nonneg h_ineq with ⟨B₀, _, hB₀_bdd, _, hB₀_abs⟩
  exact ⟨B₀, hB₀_bdd, hB₀_abs⟩

/-- **Perturbed-functional barrier theorem**: for $V_\varepsilon(x) = E(x) + \varepsilon \Psi(x)$
with $|\Psi(x)| \le k_1 E(x) + k_2$ ($k_1, k_2 \ge 0$), the conditional barrier dissipation
inequality for $\gamma \ge 0$ (canonically $\gamma \in [0, 1)$) yields a closed, bounded,
forward-invariant absorbing set. -/
theorem exists_closed_bounded_forwardInvariant_absorbingSet_of_perturbed_barrier
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E Ψ : H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {k₁ k₂ d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 ≤ γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : 0 < γ → Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hΨ_cont : ∀ x : H, ContinuousOn (fun t ↦ Ψ (S t x)) (Ici 0))
    (hΨ_bound : ∀ x : H, |Ψ x| ≤ k₁ * E x + k₂)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        (E (S b' x) + ε * Ψ (S b' x)) - (E (S a x) + ε * Ψ (S a x)) +
          d₂ * ε * ∫ τ in a..b', (E (S τ x) + ε * Ψ (S τ x)) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    ∃ B₀ : Set H, IsClosed B₀ ∧ IsBounded B₀ ∧ IsForwardInvariant S B₀ ∧ IsAbsorbingSet S B₀ := by
  let ε₀' : ℝ := min ε₀ (1 / (2 * k₁ + 2))
  have hε₀' : 0 < ε₀' := lt_min hε₀ (one_div_pos.mpr (by linarith))
  have h_sub : Ioc 0 ε₀' ⊆ Ioc 0 ε₀ := fun ε hε ↦ ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine exists_closed_bounded_forwardInvariant_absorbingSet_of_barrier
    (V := fun ε x ↦ E x + ε * Ψ x) (C₁ := 1 / 2) (C₂ := 3 / 2) (c := ε₀' * k₂)
    hS (by norm_num) (mul_nonneg hε₀'.le hk₂) hd₀ hd₁ hd₂ hd₃ hε₀' hγ₀ hb_mono hb_nonneg hb_lim
    hE_nonneg hE_bdd hE_coercive hE_cont
    (fun ε _ x ↦ (hE_cont x).add (continuousOn_const.mul (hΨ_cont x))) ?_ hψ_nonneg
    (fun ε hε x t ht hbar a b' ha hab' hb't ↦ h_ineq ε (h_sub hε) x t ht hbar ha hab' hb't)
  intro ε hε x
  have hε_le : ε ≤ 1 / (2 * k₁ + 2) := hε.2.trans (min_le_right _ _)
  have hk_mul : ε * k₁ ≤ 1 / 2 := by
    have h_pos : 0 < 2 * k₁ + 2 := by linarith
    calc ε * k₁ ≤ (1 / (2 * k₁ + 2)) * k₁ := mul_le_mul_of_nonneg_right hε_le hk₁
      _ = k₁ / (2 * k₁ + 2) := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ h_pos two_pos]; linarith
  have h_lo_abs : -(k₁ * E x + k₂) ≤ Ψ x := (abs_le.mp (hΨ_bound x)).1
  have h_hi_abs : Ψ x ≤ k₁ * E x + k₂ := (abs_le.mp (hΨ_bound x)).2
  have h_eps_k₂ : ε * k₂ ≤ ε₀' * k₂ := mul_le_mul_of_nonneg_right hε.2 hk₂
  have h_Ex : 0 ≤ E x := hE_nonneg x
  exact ⟨by nlinarith [hε.1], by nlinarith [hε.1]⟩

/-- **Perturbed-functional barrier ultimate dissipativity**: under the hypotheses of
`Dynamics.Semigroup.exists_closed_bounded_forwardInvariant_absorbingSet_of_perturbed_barrier`,
the semigroup $S$ is ultimately dissipative. -/
theorem isUltimatelyDissipative_of_perturbed_barrier
    {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {E Ψ : H → ℝ} {ψ : H → ℝ → ℝ} {b : ℝ → ℝ}
    {k₁ k₂ d₀ d₁ d₂ d₃ ε₀ γ : ℝ}
    (hS : IsContinuousSemigroup S)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) (hε₀ : 0 < ε₀) (hγ₀ : 0 ≤ γ)
    (hb_mono : MonotoneOn b (Ici 0)) (hb_nonneg : ∀ s ≥ 0, 0 ≤ b s)
    (hb_lim : 0 < γ → Tendsto (fun σ : ℝ ↦ b σ / σ ^ (1 / γ - 1)) atTop (𝓝 0))
    (hE_nonneg : ∀ x : H, 0 ≤ E x)
    (hE_bdd : ∀ B : Set H, IsBounded B → ∃ M : ℝ, ∀ x ∈ B, E x ≤ M)
    (hE_coercive : ∀ M : ℝ, IsBounded {x : H | E x ≤ M})
    (hE_cont : ∀ x : H, ContinuousOn (fun t ↦ E (S t x)) (Ici 0))
    (hΨ_cont : ∀ x : H, ContinuousOn (fun t ↦ Ψ (S t x)) (Ici 0))
    (hΨ_bound : ∀ x : H, |Ψ x| ≤ k₁ * E x + k₂)
    (hψ_nonneg : ∀ x : H, ∀ τ ≥ 0, 0 ≤ ψ x τ)
    (h_ineq : ∀ ε ∈ Ioc 0 ε₀, ∀ x : H, ∀ t ≥ 0,
      (∀ τ ∈ Icc 0 t, ε * (1 + E (S τ x)) ^ γ ≤ d₃) →
      ∀ ⦃a b' : ℝ⦄, 0 ≤ a → a ≤ b' → b' ≤ t →
        (E (S b' x) + ε * Ψ (S b' x)) - (E (S a x) + ε * Ψ (S a x)) +
          d₂ * ε * ∫ τ in a..b', (E (S τ x) + ε * Ψ (S τ x)) ≤
          d₀ * ε * (1 + b (d₁ / ε) / ε) * (b' - a) +
            ∫ τ in a..b', (ε * (1 + E (S τ x)) ^ γ - d₃) * ψ x τ) :
    IsUltimatelyDissipative S := by
  rcases exists_closed_bounded_forwardInvariant_absorbingSet_of_perturbed_barrier
    hS hk₁ hk₂ hd₀ hd₁ hd₂ hd₃ hε₀ hγ₀ hb_mono hb_nonneg hb_lim hE_nonneg hE_bdd hE_coercive
    hE_cont hΨ_cont hΨ_bound hψ_nonneg h_ineq with ⟨B₀, _, hB₀_bdd, _, hB₀_abs⟩
  exact ⟨B₀, hB₀_bdd, hB₀_abs⟩

end BarrierMethod

/-! ### Non-vacuity witnesses and sharpness counterexamples -/

section NonVacuityExamples

open Set Filter Topology Bornology Metric

/-- Concrete non-vacuity witness: the linear exponential contraction flow
`PaperLib.Dynamics.Semigroup.expContractionFlow 1` on $\mathbb{R}$ satisfies all hypotheses of
`Dynamics.Semigroup.isUltimatelyDissipative_of_barrier` with $\gamma = 1/2$, $b(\sigma) = 1$,
and nonzero $\psi(x, \tau) = (S_\tau x)^2$, hence is ultimately dissipative. -/
theorem isUltimatelyDissipative_expContractionFlow_of_barrier :
    IsUltimatelyDissipative (expContractionFlow (E := ℝ) 1) := by
  refine isUltimatelyDissipative_of_barrier (S := expContractionFlow (E := ℝ) 1)
    (E := fun x ↦ x ^ 2) (V := fun _ x ↦ x ^ 2)
    (ψ := fun x τ ↦ (expContractionFlow (E := ℝ) 1 τ x) ^ 2)
    (b := fun _ ↦ 1) (C₁ := 1) (C₂ := 1) (c := 0)
    (d₀ := 1) (d₁ := 1) (d₂ := 1) (d₃ := 1) (ε₀ := 1) (γ := 1 / 2)
    (isContinuousSemigroup_expContractionFlow 1)
    zero_lt_one le_rfl zero_le_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one)
    (fun _ ↦ by
      have h_eq : (fun σ : ℝ ↦ (1 : ℝ) / σ ^ (1 / (1 / 2 : ℝ) - 1)) =ᶠ[atTop] fun σ ↦ 1 / σ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ _
        have h1 : (1 / (1 / 2 : ℝ) - 1 : ℝ) = 1 := by norm_num
        rw [h1, Real.rpow_one]
      exact (tendsto_const_nhds.div_atTop tendsto_id).congr' h_eq.symm)
    (fun x ↦ sq_nonneg x) ?_ ?_ ?_ ?_ ?_ (fun _ _ _ ↦ sq_nonneg _) ?_
  · intro B hB
    rcases hB.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨max 0 R ^ 2, fun x hx ↦ ?_⟩
    have h_abs : |x| ≤ max 0 R := by
      simpa [Real.norm_eq_abs] using (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right 0 R)
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ max 0 R ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h_abs 2
  · intro M
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (max M 0), fun x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hx.trans (le_max_left M 0))
  · intro x
    refine Continuous.continuousOn ?_
    simp only [expContractionFlow_apply, smul_eq_mul]
    fun_prop
  · intro _ _ x
    refine Continuous.continuousOn ?_
    simp only [expContractionFlow_apply, smul_eq_mul]
    fun_prop
  · intro _ _ x
    exact ⟨by linarith, by linarith⟩
  · intro ε hε x t _ _ a b' _ hab' _
    have h_deriv : ∀ τ ∈ uIcc a b',
        HasDerivAt (fun r ↦ (expContractionFlow (E := ℝ) 1 r x) ^ 2)
          (-2 * (expContractionFlow (E := ℝ) 1 τ x) ^ 2) τ := by
      intro τ _
      have h1 : HasDerivAt (fun r ↦ Real.exp (-1 * r) * x)
          (Real.exp (-1 * τ) * (-1 * 1) * x) τ :=
        (((hasDerivAt_id τ).const_mul (-1)).exp).mul_const x
      have h2 := h1.mul h1
      convert h2 using 1
      · ext r; simp [expContractionFlow_apply, sq]
      · simp only [expContractionFlow_apply, smul_eq_mul]; ring
    have h_cont : Continuous (fun r ↦ -2 * (expContractionFlow (E := ℝ) 1 r x) ^ 2) := by
      simp only [expContractionFlow_apply, smul_eq_mul]; fun_prop
    have h_ftc : ∫ τ in a..b', (-2 * (expContractionFlow (E := ℝ) 1 τ x) ^ 2) =
        (expContractionFlow (E := ℝ) 1 b' x) ^ 2 - (expContractionFlow (E := ℝ) 1 a x) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        (h_cont.intervalIntegrable (μ := MeasureTheory.volume) a b')
    have h_id : (expContractionFlow (E := ℝ) 1 b' x) ^ 2 - (expContractionFlow (E := ℝ) 1 a x) ^ 2 +
        2 * ∫ τ in a..b', (expContractionFlow (E := ℝ) 1 τ x) ^ 2 = 0 := by
      rw [← h_ftc, intervalIntegral.integral_const_mul]; ring
    have h_int1 : IntervalIntegrable
        (fun τ ↦ (ε * (1 + (expContractionFlow (E := ℝ) 1 τ x) ^ 2) ^ (1 / 2 : ℝ) - 1) *
          (expContractionFlow (E := ℝ) 1 τ x) ^ 2) MeasureTheory.volume a b' := by
      refine Continuous.intervalIntegrable ?_ a b'
      simp only [expContractionFlow_apply, smul_eq_mul]; fun_prop
    have h_int2 : IntervalIntegrable
        (fun τ ↦ (expContractionFlow (E := ℝ) 1 τ x) ^ 2) MeasureTheory.volume a b' := by
      refine Continuous.intervalIntegrable ?_ a b'
      simp only [expContractionFlow_apply, smul_eq_mul]; fun_prop
    have h_int_le :
        (1 * ε * ∫ τ in a..b', (expContractionFlow (E := ℝ) 1 τ x) ^ 2) -
          ∫ τ in a..b', (ε * (1 + (expContractionFlow (E := ℝ) 1 τ x) ^ 2) ^ (1 / 2 : ℝ) - 1) *
            (expContractionFlow (E := ℝ) 1 τ x) ^ 2 ≤
        2 * ∫ τ in a..b', (expContractionFlow (E := ℝ) 1 τ x) ^ 2 := by
      rw [one_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (h_int2.const_mul ε) h_int1,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab' ((h_int2.const_mul ε).sub h_int1)
        (h_int2.const_mul 2) fun τ _ ↦ ?_
      have h_rpow_ge : (1 : ℝ) ≤ (1 + (expContractionFlow (E := ℝ) 1 τ x) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [sq_nonneg (expContractionFlow (E := ℝ) 1 τ x)]) (by norm_num)
      have hε_le : ε ≤ 1 := hε.2
      have h1 : ε - (ε * (1 + (expContractionFlow (E := ℝ) 1 τ x) ^ 2) ^ (1 / 2 : ℝ) - 1) ≤ 2 := by
        nlinarith [hε.1]
      calc ε * (expContractionFlow 1 τ x) ^ 2 -
            (ε * (1 + (expContractionFlow 1 τ x) ^ 2) ^ (1 / 2 : ℝ) - 1) *
              (expContractionFlow 1 τ x) ^ 2
          = (ε - (ε * (1 + (expContractionFlow 1 τ x) ^ 2) ^ (1 / 2 : ℝ) - 1)) *
              (expContractionFlow 1 τ x) ^ 2 := by ring
        _ ≤ 2 * (expContractionFlow 1 τ x) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h_const_nn : 0 ≤ 1 * ε * (1 + (1 : ℝ) / ε) * (b' - a) :=
      mul_nonneg (mul_nonneg (by linarith [hε.1])
        (add_nonneg zero_le_one (div_nonneg zero_le_one hε.1.le))) (sub_nonneg.mpr hab')
    linarith

/-- Sharpness witness: the identity flow $S_t(x) = x$ on $\mathbb{R}$ is not ultimately
dissipative. -/
theorem not_isUltimatelyDissipative_id :
    ¬ IsUltimatelyDissipative (fun (_ : ℝ) (x : ℝ) ↦ x) := by
  rintro ⟨B, hB_bdd, hB_abs⟩
  rcases hB_bdd.subset_closedBall 0 with ⟨R, hR⟩
  let x₀ : ℝ := max R 0 + 1
  rcases hB_abs {x₀} isBounded_singleton with ⟨t₀, _, ht₀⟩
  have hmem : x₀ ∈ B := ht₀ le_rfl ⟨x₀, rfl, rfl⟩
  have h_le : ‖x₀‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hmem)).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (by dsimp only [x₀]; linarith [le_max_right R 0])] at h_le
  dsimp only [x₀] at h_le
  linarith

/-- Sharpness witness at $\gamma = 1$: for any $C > 0$, the balancing ratio
$C / \sigma^{1/\gamma - 1}$ at $\gamma = 1$ equals $C \ne 0$ for $\sigma > 0$, hence does not
converge to $0$. -/
theorem not_tendsto_balancing_one {C : ℝ} (hC : 0 < C) :
    ¬ Tendsto (fun σ : ℝ ↦ C / σ ^ (1 / (1 : ℝ) - 1)) atTop (𝓝 0) := by
  intro h_lim
  have h_eq : (fun σ : ℝ ↦ C / σ ^ (1 / (1 : ℝ) - 1)) = fun _ ↦ C := by ext σ; simp
  rw [h_eq] at h_lim
  exact hC.ne (tendsto_nhds_unique h_lim tendsto_const_nhds)

/-- Sharpness witness at $\gamma = 1$ (part 1): on the non-dissipative identity flow
$S_t(x) = x$ with $E(x) = V_\varepsilon(x) = x^2$, $b(\sigma) = 1$, and $\psi = 0$, the
conditional $\gamma = 1$ integral inequality holds whenever $\varepsilon (1 + x^2)^1 \le 1$,
showing that the strict condition $\gamma < 1$ and balancing limit are essential. -/
theorem barrier_ineq_id_one_of_le {ε t a b' x : ℝ} (hε : 0 < ε) (hab' : a ≤ b')
    (hbar : ∀ τ ∈ Icc 0 t, ε * (1 + x ^ 2) ^ (1 : ℝ) ≤ 1) (ha : 0 ≤ a) (hb't : b' ≤ t) :
    x ^ 2 - x ^ 2 + 1 * ε * ∫ _ in a..b', x ^ 2 ≤
      1 * ε * (1 + (1 : ℝ) / ε) * (b' - a) +
        ∫ _ in a..b', (ε * (1 + x ^ 2) ^ (1 : ℝ) - 1) * (0 : ℝ) := by
  have h_le : ε * (1 + x ^ 2) ≤ 1 := by simpa using hbar a ⟨ha, hab'.trans hb't⟩
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have hε_ne : ε ≠ 0 := hε.ne'
  have h_rhs : 1 * ε * (1 + (1 : ℝ) / ε) * (b' - a) = (ε + 1) * (b' - a) := by field_simp
  rw [sub_self, zero_add, h_rhs]
  simp only [mul_zero, add_zero]
  have h_x2 : ε * x ^ 2 ≤ ε + 1 := by linarith
  calc 1 * ε * ((b' - a) * x ^ 2) = (ε * x ^ 2) * (b' - a) := by ring
    _ ≤ (ε + 1) * (b' - a) := mul_le_mul_of_nonneg_right h_x2 (sub_nonneg.mpr hab')

/-- Sharpness witness at $\gamma = 1$ (part 2): on the non-dissipative identity flow
$S_t(x) = x$ with $E(x) = V_\varepsilon(x) = x^2$ and nonzero $\psi(x, \tau) = x^2$, the
$\gamma = 1$ integral inequality holds on $\{x : d_3 + d_2 \varepsilon \le \varepsilon (1 + x^2)\}$
despite the failure of ultimate dissipativity. -/
theorem barrier_ineq_id_one_psi {d₂ d₃ ε a b' x : ℝ} (hab' : a ≤ b')
    (hx : d₃ + d₂ * ε ≤ ε * (1 + x ^ 2)) :
    x ^ 2 - x ^ 2 + d₂ * ε * ∫ _ in a..b', x ^ 2 ≤
      0 * ε * (1 + (0 : ℝ) / ε) * (b' - a) +
        ∫ _ in a..b', (ε * (1 + x ^ 2) ^ (1 : ℝ) - d₃) * x ^ 2 := by
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  simp only [sub_self, zero_add, zero_mul, Real.rpow_one]
  calc d₂ * ε * ((b' - a) * x ^ 2) = (d₂ * ε) * x ^ 2 * (b' - a) := by ring
    _ ≤ (ε * (1 + x ^ 2) - d₃) * x ^ 2 * (b' - a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)) (sub_nonneg.mpr hab')
    _ = (b' - a) * ((ε * (1 + x ^ 2) - d₃) * x ^ 2) := by ring

end NonVacuityExamples

end Dynamics.Semigroup

