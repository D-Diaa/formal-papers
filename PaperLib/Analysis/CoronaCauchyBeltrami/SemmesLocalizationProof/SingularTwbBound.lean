module

public import PaperLib.Analysis.Complex.ContourCauchyArea
public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.WhitneyFactorization

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Global Weighted Cauchy–Pompeiu Integral Bounds under Singular TWB Integrability

This module proves the global weighted Cauchy–Pompeiu / Beltrami–Wirtinger planar integral
estimates for compactly supported $k$-Beltrami solutions $\rho : \mathbb{C} \simeq \mathbb{C}$
satisfying uniform radial Lipschitz bounds from $\mathbb{R}$ and uniform singular
Teichmüller–Wittich–Belinskii (TWB) real-axis integrability:

1. **Real-axis weighted Cauchy–Pompeiu bound**
   (`Complex.exists_real_weighted_cauchyPompeiu_bound_of_singularTWB`):
   via continuous Whitney-ball averaging and Tonelli's theorem (`lintegral_lintegral_swap`)
   combined with the local Whitney-ball $L^1$ Wirtinger derivative estimate
   `Complex.exists_whitneyBall_integral_mul_planarWirtingerDeriv_le`, the singular integral
   $\int_{\mathbb{C}} \|\mu(z)\| \|\partial_z \rho(z)\| / (\|z - t\| |z.\mathrm{im}|)\, dA(z)$
   is uniformly bounded by $C_R M_{\mathrm{sing}}$ for all $t \in \mathbb{R}$.
2. **Global weighted Cauchy–Pompeiu bound**
   (`Complex.exists_weighted_cauchyPompeiu_bound_of_singularTWB`):
   splitting $\mathbb{C}$ around any off-axis point $z_0 \in \mathbb{C} \setminus \mathbb{R}$
   into the Whitney square $Q_0 = Q(z_0, |z_0.\mathrm{im}| / 2)$ (controlled by Gehring higher
   integrability via `PaperLib.Complex.exists_gehring_whitney_cube_bound`) and its complement
   $Q_0^c$ (controlled against $t = z_0.\mathrm{re}$ via
   `PaperLib.Complex.lintegral_outer_le_five_mul_real`),
   $\int_{\mathbb{C}} \|\mu(z)\| \|\partial_z \rho(z)\| / (\|z - z_0\| |z.\mathrm{im}|)\, dA(z)$
   is uniformly bounded by $C_1 M_{\mathrm{sing}} + C_2$ for all $z_0 \in \mathbb{C}$.

## Main declarations

- `Complex.exists_real_weighted_cauchyPompeiu_bound_of_singularTWB`
- `Complex.exists_weighted_cauchyPompeiu_bound_of_singularTWB`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real Topology MeasureTheory

namespace Complex

open PaperLib.Complex

/-! ### 1. Continuous Whitney-Ball Geometry and Volume Helpers -/

section WhitneyGeometryHelpers

private lemma volume_ball_complex_ofReal (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma integrable_and_integral_le_of_lintegral_ofReal_le {f : ℂ → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (hB : 0 ≤ B)
    (hle : ∫⁻ z : ℂ, ENNReal.ofReal (f z) ∂volume ≤ ENNReal.ofReal B) :
    Integrable f volume ∧ ∫ z : ℂ, f z ∂volume ≤ B := by
  have hne_top : ∫⁻ z : ℂ, ENNReal.ofReal (f z) ∂volume ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hint : Integrable f volume :=
    (lintegral_ofReal_ne_top_iff_integrable hf_meas hf_nn).mp hne_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hf_nn] at hle
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn), ENNReal.toReal_ofReal hB] at hto

/-- Pointwise geometric comparison for `w ∈ ball z (|z.im| / 5)` when `z.im ≠ 0`:
`z ∈ ball w (|w.im| / 4)`, `w.im ≠ 0`, and
`(6 / 5) ^ 4⁻¹ / (‖z - t‖ * |z.im| ^ 3) ≤ 1 / (‖w - t‖ * |w.im| ^ 3)`. -/
private lemma whitney_inner_ball_estimates {z w : ℂ} (hz : z.im ≠ 0) (t : ℝ)
    (hw : w ∈ Metric.ball z (|z.im| / 5)) :
    z ∈ Metric.ball w (|w.im| / 4) ∧ w.im ≠ 0 ∧
      ((6 / 5 : ℝ) ^ 4)⁻¹ / (‖z - (t : ℂ)‖ * |z.im| ^ 3) ≤
        (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹ := by
  have hz_pos : 0 < |z.im| := abs_pos.mpr hz
  have hzw : ‖w - z‖ < |z.im| / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have him_diff : |w.im - z.im| < |z.im| / 5 := by
    have hle : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
    exact hle.trans_lt hzw
  have hw_im_lb : (4 / 5 : ℝ) * |z.im| < |w.im| := by
    have htri : |z.im| ≤ |w.im| + |w.im - z.im| := by
      calc |z.im| = |w.im - (w.im - z.im)| := by ring_nf
        _ ≤ |w.im| + |w.im - z.im| := abs_sub _ _
    linarith
  have hw_im_ub : |w.im| ≤ (6 / 5 : ℝ) * |z.im| := by
    have htri : |w.im| ≤ |z.im| + |w.im - z.im| := by
      calc |w.im| = |z.im + (w.im - z.im)| := by ring_nf
        _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
    linarith
  have hw_im_pos : 0 < |w.im| := lt_trans (by positivity) hw_im_lb
  have hw_ne : w.im ≠ 0 := abs_pos.mp hw_im_pos
  have hz_in_w : z ∈ Metric.ball w (|w.im| / 4) := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    linarith
  have hzt_ge : |z.im| ≤ ‖z - (t : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm (z - (t : ℂ))
  have hzt_pos : 0 < ‖z - (t : ℂ)‖ := hz_pos.trans_le hzt_ge
  have hwt_pos : 0 < ‖w - (t : ℂ)‖ :=
    hw_im_pos.trans_le (by simpa using Complex.abs_im_le_norm (w - (t : ℂ)))
  have hwt_ub : ‖w - (t : ℂ)‖ ≤ (6 / 5 : ℝ) * ‖z - (t : ℂ)‖ := by
    have htri : ‖w - (t : ℂ)‖ ≤ ‖w - z‖ + ‖z - (t : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - (t : ℂ))
    linarith
  have hden_ub : ‖w - (t : ℂ)‖ * |w.im| ^ 3 ≤
      (6 / 5 : ℝ) ^ 4 * (‖z - (t : ℂ)‖ * |z.im| ^ 3) := by
    have hpow : |w.im| ^ 3 ≤ ((6 / 5 : ℝ) * |z.im|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hw_im_ub 3
    calc ‖w - (t : ℂ)‖ * |w.im| ^ 3
        ≤ ((6 / 5 : ℝ) * ‖z - (t : ℂ)‖) * ((6 / 5 : ℝ) * |z.im|) ^ 3 :=
          mul_le_mul hwt_ub hpow (pow_nonneg (abs_nonneg _) 3) (by positivity)
      _ = (6 / 5 : ℝ) ^ 4 * (‖z - (t : ℂ)‖ * |z.im| ^ 3) := by ring
  refine ⟨hz_in_w, hw_ne, ?_⟩
  rw [div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) hden_ub

/-- Lower bound for the continuous Whitney average of `(‖w - t‖ * |w.im| ^ 3)⁻¹`:
for every `z : ℂ` with `z.im ≠ 0`,
`ENNReal.ofReal ((Real.pi / (25 * (6 / 5) ^ 4)) / (‖z - t‖ * |z.im|))` is bounded above by
`∫⁻ w, {w | z ∈ ball w (|w.im| / 4)}.indicator`
`(fun w ↦ ofReal (‖w - t‖ * |w.im| ^ 3)⁻¹) w`. -/
private lemma whitney_kernel_lower_lintegral {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    ENNReal.ofReal ((Real.pi / (25 * (6 / 5 : ℝ) ^ 4)) / (‖z - (t : ℂ)‖ * |z.im|)) ≤
      ∫⁻ w : ℂ,
        {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}.indicator
          (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w ∂volume := by
  have hz_pos : 0 < |z.im| := abs_pos.mpr hz
  set r : ℝ := |z.im| / 5
  have hr_nn : 0 ≤ r := by positivity
  set c₀ : ℝ := ((6 / 5 : ℝ) ^ 4)⁻¹ / (‖z - (t : ℂ)‖ * |z.im| ^ 3)
  have hpt : ∀ w : ℂ,
      (Metric.ball z r).indicator (fun _ ↦ ENNReal.ofReal c₀) w ≤
        {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}.indicator
          (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w := by
    intro w
    by_cases hw : w ∈ Metric.ball z r
    · obtain ⟨hz_in_w, -, hle⟩ := whitney_inner_ball_estimates hz t hw
      have hw' : w ∈ {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)} := hz_in_w
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      exact ENNReal.ofReal_le_ofReal hle
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  calc ENNReal.ofReal ((Real.pi / (25 * (6 / 5 : ℝ) ^ 4)) / (‖z - (t : ℂ)‖ * |z.im|))
      = ENNReal.ofReal c₀ * ENNReal.ofReal (Real.pi * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [c₀, r]
          field_simp [hz_pos.ne']
          ring
    _ = ENNReal.ofReal c₀ * volume (Metric.ball z r) := by
          rw [volume_ball_complex_ofReal z hr_nn]
    _ = ∫⁻ w : ℂ,
          (Metric.ball z r).indicator (fun _ ↦ ENNReal.ofReal c₀) w ∂volume := by
          rw [lintegral_indicator_const measurableSet_ball]
    _ ≤ ∫⁻ w : ℂ,
          {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}.indicator
            (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w ∂volume :=
          lintegral_mono hpt

/-- Pointwise geometric comparison when `ζ ∈ ball w (|w.im| / 2)` and `ζ.im ≠ 0`:
`w ∈ ball ζ |ζ.im|` and
`(‖w - t‖ * |w.im| ^ 3)⁻¹ ≤ (81 / 16) / (‖ζ - t‖ * |ζ.im| ^ 3)`. -/
private lemma whitney_outer_ball_estimates {w ζ : ℂ} (hζ : ζ.im ≠ 0) (t : ℝ)
    (hζw : ζ ∈ Metric.ball w (|w.im| / 2)) :
    w ∈ Metric.ball ζ |ζ.im| ∧
      (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹ ≤
        (81 / 16 : ℝ) / (‖ζ - (t : ℂ)‖ * |ζ.im| ^ 3) := by
  have hζ_pos : 0 < |ζ.im| := abs_pos.mpr hζ
  have hdist : ‖ζ - w‖ < |w.im| / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hζw
  have hw_pos : 0 < |w.im| := by linarith [norm_nonneg (ζ - w)]
  have him_diff : |ζ.im - w.im| < |w.im| / 2 := by
    have hle : |ζ.im - w.im| ≤ ‖ζ - w‖ := by simpa using Complex.abs_im_le_norm (ζ - w)
    exact hle.trans_lt hdist
  have hw_im_lb : (2 / 3 : ℝ) * |ζ.im| < |w.im| := by
    have htri : |ζ.im| ≤ |w.im| + |ζ.im - w.im| := by
      calc |ζ.im| = |w.im + (ζ.im - w.im)| := by ring_nf
        _ ≤ |w.im| + |ζ.im - w.im| := abs_add_le _ _
    linarith
  have hw_im_ub : |w.im| < 2 * |ζ.im| := by
    have htri : |w.im| ≤ |ζ.im| + |ζ.im - w.im| := by
      calc |w.im| = |ζ.im - (ζ.im - w.im)| := by ring_nf
        _ ≤ |ζ.im| + |ζ.im - w.im| := abs_sub _ _
    linarith
  have hw_in_ζ : w ∈ Metric.ball ζ |ζ.im| := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    linarith
  have hwt_ge : |w.im| ≤ ‖w - (t : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm (w - (t : ℂ))
  have hwt_pos : 0 < ‖w - (t : ℂ)‖ := hw_pos.trans_le hwt_ge
  have hζt_pos : 0 < ‖ζ - (t : ℂ)‖ :=
    hζ_pos.trans_le (by simpa using Complex.abs_im_le_norm (ζ - (t : ℂ)))
  have hζt_ub : ‖ζ - (t : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖w - (t : ℂ)‖ := by
    have htri : ‖ζ - (t : ℂ)‖ ≤ ‖ζ - w‖ + ‖w - (t : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - w) (w - (t : ℂ))
    linarith
  have hζ_im_ub : |ζ.im| ≤ (3 / 2 : ℝ) * |w.im| := by linarith
  have hden_lb : ‖ζ - (t : ℂ)‖ * |ζ.im| ^ 3 ≤
      (81 / 16 : ℝ) * (‖w - (t : ℂ)‖ * |w.im| ^ 3) := by
    have hpow : |ζ.im| ^ 3 ≤ ((3 / 2 : ℝ) * |w.im|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hζ_im_ub 3
    calc ‖ζ - (t : ℂ)‖ * |ζ.im| ^ 3
        ≤ ((3 / 2 : ℝ) * ‖w - (t : ℂ)‖) * ((3 / 2 : ℝ) * |w.im|) ^ 3 :=
          mul_le_mul hζt_ub hpow (pow_nonneg (abs_nonneg _) 3) (by positivity)
      _ = (81 / 16 : ℝ) * (‖w - (t : ℂ)‖ * |w.im| ^ 3) := by ring
  refine ⟨hw_in_ζ, ?_⟩
  rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Upper bound for the dual continuous Whitney integral over `w`:
for every `ζ : ℂ` with `ζ.im ≠ 0`,
`∫⁻ w, {w | ζ ∈ ball w (|w.im| / 2)}.indicator`
`(fun w ↦ ofReal (‖w - t‖ * |w.im| ^ 3)⁻¹) w`
is at most `ENNReal.ofReal ((81 * Real.pi / 16) / (‖ζ - t‖ * |ζ.im|))`. -/
private lemma whitney_kernel_upper_lintegral {ζ : ℂ} (hζ : ζ.im ≠ 0) (t : ℝ) :
    (∫⁻ w : ℂ,
      {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}.indicator
        (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w ∂volume) ≤
      ENNReal.ofReal ((81 * Real.pi / 16) / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
  have hζ_pos : 0 < |ζ.im| := abs_pos.mpr hζ
  set c₁ : ℝ := (81 / 16 : ℝ) / (‖ζ - (t : ℂ)‖ * |ζ.im| ^ 3)
  have hpt : ∀ w : ℂ,
      {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}.indicator
        (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w ≤
      (Metric.ball ζ |ζ.im|).indicator (fun _ ↦ ENNReal.ofReal c₁) w := by
    intro w
    by_cases hw : w ∈ {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}
    · obtain ⟨hw_in_ζ, hle⟩ := whitney_outer_ball_estimates hζ t hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw_in_ζ]
      exact ENNReal.ofReal_le_ofReal hle
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  calc (∫⁻ w : ℂ,
          {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}.indicator
            (fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹) w ∂volume)
      ≤ ∫⁻ w : ℂ,
          (Metric.ball ζ |ζ.im|).indicator (fun _ ↦ ENNReal.ofReal c₁) w ∂volume :=
          lintegral_mono hpt
    _ = ENNReal.ofReal c₁ * volume (Metric.ball ζ |ζ.im|) :=
          lintegral_indicator_const measurableSet_ball _
    _ = ENNReal.ofReal c₁ * ENNReal.ofReal (Real.pi * |ζ.im| ^ 2) := by
          rw [volume_ball_complex_ofReal ζ hζ_pos.le]
    _ = ENNReal.ofReal ((81 * Real.pi / 16) / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [c₁]
          field_simp [hζ_pos.ne']

end WhitneyGeometryHelpers

/-! ### 2. Global Real-Axis and Off-Axis Weighted Cauchy–Pompeiu Integral Bounds -/

section SingularTWBBounds

/-- **Real-axis weighted Cauchy–Pompeiu bound under uniform singular TWB integrability**:
for every Beltrami bound `0 ≤ k < 1` and real-axis Lipschitz bound `c₂ > 0`, there exists
`C_R > 0` depending only on `k` and `c₂` such that for every compactly supported `k`-Beltrami
solution `ρ : ℂ ≃ₜ ℂ` with `‖ρ z - ρ t‖ ≤ c₂ * ‖z - t‖` (`t : ℝ`,
`z : ℂ`) and every uniform singular TWB bound `M_sing > 0` satisfying
`∫ w, ‖μ w‖ / (‖w - t‖ * |w.im|) ≤ M_sing` for all `t : ℝ`, the weighted derivative
`z ↦ ‖μ z‖ * ‖∂_z ρ z‖ / (‖z - t‖ * |z.im|)` is integrable on `ℂ` with integral
at most `C_R * M_sing` for every `t : ℝ`. -/
theorem exists_real_weighted_cauchyPompeiu_bound_of_singularTWB
    {k c₂ : ℝ} (hk : IsBeltramiCoeff k) (hc₂ : 0 < c₂) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ),
        IsCompactBeltramiSolution k μ ρ →
        (∀ (t : ℝ) (z : ℂ), ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖) →
        ∀ M_sing : ℝ, 0 < M_sing →
          (∀ t : ℝ,
            Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|)) volume ∧
            ∫ w : ℂ, ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|) ≤ M_sing) →
          ∀ t : ℝ,
            Integrable (fun z : ℂ ↦
              ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ /
                (‖z - (t : ℂ)‖ * |z.im|)) volume ∧
            ∫ z : ℂ,
              ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|) ≤
              C_R * M_sing := by
  obtain ⟨C_W, hCW_pos, hWB⟩ := exists_whitneyBall_integral_mul_planarWirtingerDeriv_le hk hc₂
  set c_low : ℝ := Real.pi / (25 * (6 / 5 : ℝ) ^ 4)
  have hc_low_pos : 0 < c_low := by positivity
  set c_hi : ℝ := 81 * Real.pi / 16
  have hc_hi_pos : 0 < c_hi := by positivity
  set C_R : ℝ := c_low⁻¹ * C_W * c_hi
  refine ⟨C_R, by positivity, fun μ ρ hρ hrad M_sing hM_pos hsing t ↦ ?_⟩
  obtain ⟨hsing_int, hsing_le⟩ := hsing t
  -- Choose a Borel-measurable representative `m₀` of `z ↦ ‖μ z‖` so 2-variable kernels
  -- are genuinely measurable on `ℂ × ℂ`.
  have hμ_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z‖) volume :=
    hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm
  set m₀ : ℂ → ℝ := hμ_meas.mk (fun z : ℂ ↦ ‖μ z‖)
  have hm₀_meas : Measurable m₀ := hμ_meas.measurable_mk
  have hm₀_ae : (fun z : ℂ ↦ ‖μ z‖) =ᵐ[volume] m₀ := hμ_meas.ae_eq_mk
  -- Also check `‖μ‖` is globally integrable since `μ` is compactly supported and bounded.
  have hμ_int_all : Integrable (fun z : ℂ ↦ ‖μ z‖) volume := by
    obtain ⟨R₀, hR₀⟩ :=
      hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
    have hbd : Integrable ((Metric.closedBall (0 : ℂ) R₀).indicator fun _ : ℂ ↦ k) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        isClosed_closedBall.measurableSet
    refine hbd.mono' hμ_meas ?_
    filter_upwards [hρ.isCompactBeltramiCoeff.ae_norm_le] with z hz
    by_cases hzm : z ∈ Metric.closedBall (0 : ℂ) R₀
    · simpa [hzm, Real.norm_of_nonneg (norm_nonneg _)] using hz
    · have h0 : μ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hzm (hR₀ h)
      simp [hzm, h0]
  set F₀ : ℂ → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (m₀ z * ‖planarWirtingerDeriv ρ z‖)
  have hF₀_meas : Measurable F₀ :=
    (hm₀_meas.mul (continuous_norm.measurable.comp (measurable_planarWirtingerDeriv ρ)))
      |>.ennreal_ofReal
  set Kw : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖w - (t : ℂ)‖ * |w.im| ^ 3)⁻¹
  have hKw_meas : Measurable Kw :=
    (((continuous_id.sub continuous_const).norm.mul
      ((continuous_abs.comp Complex.continuous_im).pow 3)).measurable.inv).ennreal_ofReal
  -- Measurability of the two open incidence sets in `ℂ × ℂ`.
  set S₁ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ∈ Metric.ball p.2 (|p.2.im| / 4)}
  have hS₁_meas : MeasurableSet S₁ := by
    have hopen : IsOpen S₁ := by
      simp only [S₁, Metric.mem_ball]
      exact isOpen_lt (continuous_fst.dist continuous_snd)
        (((continuous_abs.comp (Complex.continuous_im.comp continuous_snd)).div_const 4))
    exact hopen.measurableSet
  set S₂ : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.2 ∈ Metric.ball p.1 (|p.1.im| / 2)}
  have hS₂_meas : MeasurableSet S₂ := by
    have hopen : IsOpen S₂ := by
      simp only [S₂, Metric.mem_ball]
      exact isOpen_lt (continuous_snd.dist continuous_fst)
        (((continuous_abs.comp (Complex.continuous_im.comp continuous_fst)).div_const 2))
    exact hopen.measurableSet
  -- Define the two 2-variable kernels for Tonelli's theorem.
  set Φ₁ : ℂ → ℂ → ℝ≥0∞ := fun z w ↦
    S₁.indicator (fun p ↦ F₀ p.1 * Kw p.2) (z, w)
  have hΦ₁_meas : Measurable (Function.uncurry Φ₁) :=
    ((hF₀_meas.comp measurable_fst).mul (hKw_meas.comp measurable_snd)).indicator hS₁_meas
  set Φ₂ : ℂ → ℂ → ℝ≥0∞ := fun w ζ ↦
    S₂.indicator (fun p ↦ Kw p.1 * ENNReal.ofReal (m₀ p.2)) (w, ζ)
  have hΦ₂_meas : Measurable (Function.uncurry Φ₂) :=
    ((hKw_meas.comp measurable_fst).mul
      (hm₀_meas.ennreal_ofReal.comp measurable_snd)).indicator hS₂_meas
  -- Step 1: Lower bound the `z`-lintegral by the double integral of `Φ₁`.
  set g : ℂ → ℝ := fun z ↦
    ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|)
  have hg_meas : AEStronglyMeasurable g volume :=
    (hμ_meas.mul (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable.norm).mul
      (((continuous_id.sub continuous_const).norm.mul
        (continuous_abs.comp Complex.continuous_im)).measurable.inv.aestronglyMeasurable)
  have hg_nn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun _ ↦ by positivity
  have hstep1 : ENNReal.ofReal c_low * (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) ≤
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, Φ₁ z w ∂volume ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_im_ne_zero, hm₀_ae] with z hz_im hm_eq
    have hlow := whitney_kernel_lower_lintegral hz_im t
    have hprod_nn : 0 ≤ m₀ z * ‖planarWirtingerDeriv ρ z‖ := by
      rw [← hm_eq]; positivity
    have hlhs : ENNReal.ofReal c_low * ENNReal.ofReal (g z) =
        F₀ z * ENNReal.ofReal (c_low / (‖z - (t : ℂ)‖ * |z.im|)) := by
      dsimp only [F₀, g]
      rw [hm_eq, ← ENNReal.ofReal_mul hc_low_pos.le, ← ENNReal.ofReal_mul hprod_nn]
      congr 1
      ring
    rw [hlhs]
    calc F₀ z * ENNReal.ofReal (c_low / (‖z - (t : ℂ)‖ * |z.im|))
        ≤ F₀ z * ∫⁻ w : ℂ,
            {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}.indicator Kw w ∂volume :=
          mul_le_mul_right hlow (F₀ z)
      _ = ∫⁻ w : ℂ, F₀ z *
            {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}.indicator Kw w ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ w : ℂ, Φ₁ z w ∂volume := by
          refine lintegral_congr fun w ↦ ?_
          by_cases hw : w ∈ {w : ℂ | z ∈ Metric.ball w (|w.im| / 4)}
          · have hmem : (z, w) ∈ S₁ := hw
            dsimp only [Φ₁]
            rw [Set.indicator_of_mem hw, Set.indicator_of_mem hmem]
          · have hmem : (z, w) ∉ S₁ := hw
            dsimp only [Φ₁]
            rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hmem, mul_zero]
  -- Step 2: Swap `(z, w)` via Tonelli and bound the inner `z`-integral on `ball w (|w.im| / 4)`
  -- using `exists_whitneyBall_integral_mul_planarWirtingerDeriv_le`.
  have hstep2 : (∫⁻ z : ℂ, ∫⁻ w : ℂ, Φ₁ z w ∂volume ∂volume) ≤
      ENNReal.ofReal C_W * ∫⁻ w : ℂ, ∫⁻ ζ : ℂ, Φ₂ w ζ ∂volume ∂volume := by
    rw [lintegral_lintegral_swap hΦ₁_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_im_ne_zero] with w hw_im
    obtain ⟨hWB_int, hWB_le⟩ := hWB μ ρ hρ hrad w hw_im
    set B₁ : Set ℂ := Metric.ball w (|w.im| / 4)
    set B₂ : Set ℂ := Metric.ball w (|w.im| / 2)
    have hinner1 : (∫⁻ z : ℂ, Φ₁ z w ∂volume) =
        Kw w * ∫⁻ z in B₁, F₀ z ∂volume := by
      have hcongr : (fun z : ℂ ↦ Φ₁ z w) = B₁.indicator (fun z ↦ Kw w * F₀ z) := by
        ext z
        by_cases hz : z ∈ B₁
        · have hmem : (z, w) ∈ S₁ := hz
          simp only [Φ₁, Set.indicator_of_mem hmem, Set.indicator_of_mem hz, mul_comm]
        · have hmem : (z, w) ∉ S₁ := hz
          simp only [Φ₁, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      rw [hcongr, lintegral_indicator measurableSet_ball,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hF₀_eq_B₁ : ∫⁻ z in B₁, F₀ z ∂volume =
        ENNReal.ofReal (∫ z in B₁, ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hWB_int
        (Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hm₀_ae] with z hz
      dsimp only [F₀]
      rw [hz]
    have hm₀_eq_B₂ : ENNReal.ofReal (∫ ζ in B₂, ‖μ ζ‖ ∂volume) =
        ∫⁻ ζ in B₂, ENNReal.ofReal (m₀ ζ) ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hμ_int_all.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hm₀_ae] with ζ hζ
      rw [hζ]
    have hinner2 : (∫⁻ ζ : ℂ, Φ₂ w ζ ∂volume) =
        Kw w * ∫⁻ ζ in B₂, ENNReal.ofReal (m₀ ζ) ∂volume := by
      have hcongr : (fun ζ : ℂ ↦ Φ₂ w ζ) =
          B₂.indicator (fun ζ ↦ Kw w * ENNReal.ofReal (m₀ ζ)) := by
        ext ζ
        by_cases hζ : ζ ∈ B₂
        · have hmem : (w, ζ) ∈ S₂ := hζ
          simp only [Φ₂, Set.indicator_of_mem hmem, Set.indicator_of_mem hζ]
        · have hmem : (w, ζ) ∉ S₂ := hζ
          simp only [Φ₂, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hζ]
      rw [hcongr, lintegral_indicator measurableSet_ball,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hinner1, hF₀_eq_B₁, hinner2, ← hm₀_eq_B₂]
    have hle_ofReal :
        ENNReal.ofReal (∫ z in B₁, ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ∂volume) ≤
          ENNReal.ofReal C_W * ENNReal.ofReal (∫ ζ in B₂, ‖μ ζ‖ ∂volume) := by
      rw [← ENNReal.ofReal_mul hCW_pos.le]
      exact ENNReal.ofReal_le_ofReal hWB_le
    calc Kw w *
          ENNReal.ofReal (∫ z in B₁, ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ∂volume)
        ≤ Kw w * (ENNReal.ofReal C_W * ENNReal.ofReal (∫ ζ in B₂, ‖μ ζ‖ ∂volume)) :=
          mul_le_mul_right hle_ofReal (Kw w)
      _ = ENNReal.ofReal C_W *
            (Kw w * ENNReal.ofReal (∫ ζ in B₂, ‖μ ζ‖ ∂volume)) := by ring
  -- Step 3: Swap `(w, ζ)` via Tonelli and bound the `w`-integral using
  -- `whitney_kernel_upper_lintegral`.
  have hstep3 : (∫⁻ w : ℂ, ∫⁻ ζ : ℂ, Φ₂ w ζ ∂volume ∂volume) ≤
      ENNReal.ofReal (c_hi * M_sing) := by
    rw [lintegral_lintegral_swap hΦ₂_meas.aemeasurable]
    have hpt_ae : ∀ᵐ ζ : ℂ ∂volume,
        (∫⁻ w : ℂ, Φ₂ w ζ ∂volume) ≤
          ENNReal.ofReal c_hi *
            ENNReal.ofReal (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
      filter_upwards [ae_im_ne_zero, hm₀_ae] with ζ hζ_im hm_eq
      have hm_nn : 0 ≤ m₀ ζ := by rw [← hm_eq]; exact norm_nonneg _
      have hinner : (∫⁻ w : ℂ, Φ₂ w ζ ∂volume) =
          ENNReal.ofReal (m₀ ζ) * ∫⁻ w : ℂ,
            {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}.indicator Kw w ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}
        · have hmem : (w, ζ) ∈ S₂ := hw
          simp only [Φ₂]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw, mul_comm]
        · have hmem : (w, ζ) ∉ S₂ := hw
          simp only [Φ₂]
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hw, mul_zero]
      rw [hinner]
      calc ENNReal.ofReal (m₀ ζ) * ∫⁻ w : ℂ,
              {w : ℂ | ζ ∈ Metric.ball w (|w.im| / 2)}.indicator Kw w ∂volume
          ≤ ENNReal.ofReal (m₀ ζ) *
              ENNReal.ofReal (c_hi / (‖ζ - (t : ℂ)‖ * |ζ.im|)) :=
            mul_le_mul_right (whitney_kernel_upper_lintegral hζ_im t) _
        _ = ENNReal.ofReal c_hi *
              ENNReal.ofReal (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) := by
            rw [← hm_eq, ← ENNReal.ofReal_mul (norm_nonneg _),
              ← ENNReal.ofReal_mul hc_hi_pos.le]
            congr 1
            ring
    calc (∫⁻ ζ : ℂ, ∫⁻ w : ℂ, Φ₂ w ζ ∂volume ∂volume)
        ≤ ∫⁻ ζ : ℂ, ENNReal.ofReal c_hi *
            ENNReal.ofReal (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ∂volume :=
          lintegral_mono_ae hpt_ae
      _ = ENNReal.ofReal c_hi *
            ∫⁻ ζ : ℂ,
              ENNReal.ofReal (‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|)) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c_hi *
            ENNReal.ofReal
              (∫ ζ : ℂ, ‖μ ζ‖ / (‖ζ - (t : ℂ)‖ * |ζ.im|) ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal hsing_int
            (Eventually.of_forall fun _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal c_hi * ENNReal.ofReal M_sing :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hsing_le) _
      _ = ENNReal.ofReal (c_hi * M_sing) := by
          rw [← ENNReal.ofReal_mul hc_hi_pos.le]
  -- Step 4: Combine Steps 1–3 and divide out `ENNReal.ofReal c_low > 0`.
  have hcomb : ENNReal.ofReal c_low * (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) ≤
      ENNReal.ofReal (C_W * c_hi * M_sing) := by
    calc ENNReal.ofReal c_low * (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume)
        ≤ ENNReal.ofReal C_W * ∫⁻ w : ℂ, ∫⁻ ζ : ℂ, Φ₂ w ζ ∂volume ∂volume :=
          hstep1.trans hstep2
      _ ≤ ENNReal.ofReal C_W * ENNReal.ofReal (c_hi * M_sing) :=
          mul_le_mul_right hstep3 _
      _ = ENNReal.ofReal (C_W * c_hi * M_sing) := by
          rw [← ENNReal.ofReal_mul hCW_pos.le, mul_assoc]
  have hlint_le : (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) ≤
      ENNReal.ofReal (C_R * M_sing) := by
    have hmul_inv : ENNReal.ofReal c_low⁻¹ * ENNReal.ofReal c_low = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le), inv_mul_cancel₀ hc_low_pos.ne',
        ENNReal.ofReal_one]
    calc (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume)
        = (ENNReal.ofReal c_low⁻¹ * ENNReal.ofReal c_low) *
            (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) := by rw [hmul_inv, one_mul]
      _ = ENNReal.ofReal c_low⁻¹ *
            (ENNReal.ofReal c_low * ∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) := by ring
      _ ≤ ENNReal.ofReal c_low⁻¹ * ENNReal.ofReal (C_W * c_hi * M_sing) :=
          mul_le_mul_right hcomb _
      _ = ENNReal.ofReal (C_R * M_sing) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le)]
          congr 1
          dsimp only [C_R]
          ring
  exact integrable_and_integral_le_of_lintegral_ofReal_le hg_meas hg_nn (by positivity) hlint_le

/-- **Global weighted Cauchy–Pompeiu bound under uniform singular TWB integrability**:
for every Beltrami bound `0 ≤ k < 1` and real-axis Lipschitz bound `c₂ > 0`, there exist
`C₁ > 0` and `C₂ > 0` depending only on `k` and `c₂` such that for every compactly supported
`k`-Beltrami solution `ρ : ℂ ≃ₜ ℂ` with `‖ρ z - ρ t‖ ≤ c₂ * ‖z - t‖`
for `t : ℝ`, `z : ℂ`, every uniform singular TWB bound `M_sing > 0`, and every
basepoint `z₀ : ℂ`, the weighted derivative
`z ↦ ‖μ z‖ * ‖∂_z ρ z‖ / (‖z - z₀‖ * |z.im|)` is integrable on `ℂ`
with integral bounded by `C₁ * M_sing + C₂`. -/
theorem exists_weighted_cauchyPompeiu_bound_of_singularTWB
    {k c₂ : ℝ} (hk : IsBeltramiCoeff k) (hc₂ : 0 < c₂) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ),
        IsCompactBeltramiSolution k μ ρ →
        (∀ (t : ℝ) (z : ℂ), ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖) →
        ∀ M_sing : ℝ, 0 < M_sing →
          (∀ t : ℝ,
            Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|)) volume ∧
            ∫ w : ℂ, ‖μ w‖ / (‖w - (t : ℂ)‖ * |w.im|) ≤ M_sing) →
          ∀ z₀ : ℂ,
            Integrable (fun z : ℂ ↦
              ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) volume ∧
            ∫ z : ℂ,
              ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|) ≤
              C₁ * M_sing + C₂ := by
  obtain ⟨C_R, hCR_pos, hreal⟩ :=
    exists_real_weighted_cauchyPompeiu_bound_of_singularTWB hk hc₂
  obtain ⟨C_G, hCG_pos, hgehring⟩ := exists_gehring_whitney_cube_bound hk hc₂
  set C₁ : ℝ := 5 * C_R
  set C₂ : ℝ := C_G
  refine ⟨C₁, C₂, by positivity, hCG_pos,
    fun μ ρ hρ hrad M_sing hM_pos hsing z₀ ↦ ?_⟩
  by_cases hz₀ : z₀.im = 0
  · -- Case `z₀.im = 0`: `z₀ = (z₀.re : ℂ)`, apply the real-axis bound directly.
    have hz₀_eq : z₀ = (z₀.re : ℂ) := by
      apply Complex.ext <;> simp [hz₀]
    rw [hz₀_eq]
    obtain ⟨hint, hle⟩ := hreal μ ρ hρ hrad M_sing hM_pos hsing z₀.re
    refine ⟨hint, ?_⟩
    dsimp only [C₁, C₂]
    nlinarith [hCR_pos, hCG_pos, hM_pos]
  · -- Case `z₀.im ≠ 0`: split `ℂ` into `Q₀ = axisSquare z₀ (|z₀.im| / 2)` and
    -- its complement.
    set Q₀ : Set ℂ := axisSquare z₀ (|z₀.im| / 2)
    have hQ₀_meas : MeasurableSet Q₀ := measurableSet_axisSquare z₀ (|z₀.im| / 2)
    set g : ℂ → ℝ := fun z ↦
      ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)
    have hg_meas : AEStronglyMeasurable g volume :=
      (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.mul
        (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable.norm).mul
        (((continuous_id.sub continuous_const).norm.mul
          (continuous_abs.comp Complex.continuous_im)).measurable.inv.aestronglyMeasurable)
    have hg_nn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun _ ↦ by positivity
    -- Bound on `Q₀` via Gehring–Whitney cube bound and `‖μ z‖ ≤ k < 1` a.e.
    obtain ⟨hG_int, hG_le⟩ := hgehring μ ρ hρ hrad z₀ hz₀
    have hQ₀_ae_le : ∀ᵐ z : ℂ ∂volume.restrict Q₀,
        ENNReal.ofReal (g z) ≤
          ENNReal.ofReal (‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) := by
      filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμz
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]
      have h1 : ‖μ z‖ ≤ 1 := hμz.trans hk.lt_one.le
      have hmul :
          ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ ≤ ‖planarWirtingerDeriv ρ z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) h1
      exact div_le_div_of_nonneg_right hmul (by positivity)
    have hlint_Q₀ : ∫⁻ z in Q₀, ENNReal.ofReal (g z) ∂volume ≤ ENNReal.ofReal C₂ := by
      calc ∫⁻ z in Q₀, ENNReal.ofReal (g z) ∂volume
          ≤ ∫⁻ z in Q₀, ENNReal.ofReal
              (‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|)) ∂volume :=
            lintegral_mono_ae hQ₀_ae_le
        _ = ENNReal.ofReal (∫ z in Q₀,
              ‖planarWirtingerDeriv ρ z‖ / (‖z - z₀‖ * |z.im|) ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hG_int
              (Eventually.of_forall fun _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal C₂ := ENNReal.ofReal_le_ofReal hG_le
    -- Bound on `Q₀ᶜ` via `lintegral_outer_le_five_mul_real` and the real-axis
    -- bound at `z₀.re`.
    obtain ⟨hR_int, hR_le⟩ := hreal μ ρ hρ hrad M_sing hM_pos hsing z₀.re
    have hlint_compl : ∫⁻ z in Q₀ᶜ, ENNReal.ofReal (g z) ∂volume ≤
        ENNReal.ofReal (C₁ * M_sing) := by
      have houter := lintegral_outer_le_five_mul_real Set.univ z₀
        (fun z ↦ ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖)
      have hcompl_eq : (Set.univ : Set ℂ) \ Q₀ = Q₀ᶜ := (Set.compl_eq_univ_sdiff Q₀).symm
      rw [hcompl_eq, Measure.restrict_univ] at houter
      calc ∫⁻ z in Q₀ᶜ, ENNReal.ofReal (g z) ∂volume
          ≤ ENNReal.ofReal 5 * ∫⁻ z : ℂ, ENNReal.ofReal
              (‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ /
                (‖z - (z₀.re : ℂ)‖ * |z.im|)) ∂volume :=
            houter
        _ = ENNReal.ofReal 5 * ENNReal.ofReal
              (∫ z : ℂ, ‖μ z‖ * ‖planarWirtingerDeriv ρ z‖ /
                (‖z - (z₀.re : ℂ)‖ * |z.im|) ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hR_int
              (Eventually.of_forall fun _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal 5 * ENNReal.ofReal (C_R * M_sing) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hR_le) _
        _ = ENNReal.ofReal (C₁ * M_sing) := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
            congr 1
            dsimp only [C₁]
            ring
    -- Add the `Q₀` and `Q₀ᶜ` bounds and convert back to Bochner integrability.
    have hlint_all : (∫⁻ z : ℂ, ENNReal.ofReal (g z) ∂volume) ≤
        ENNReal.ofReal (C₁ * M_sing + C₂) := by
      rw [← lintegral_add_compl _ hQ₀_meas]
      calc (∫⁻ z in Q₀, ENNReal.ofReal (g z) ∂volume) +
            ∫⁻ z in Q₀ᶜ, ENNReal.ofReal (g z) ∂volume
          ≤ ENNReal.ofReal C₂ + ENNReal.ofReal (C₁ * M_sing) :=
            add_le_add hlint_Q₀ hlint_compl
        _ = ENNReal.ofReal (C₁ * M_sing + C₂) := by
            rw [add_comm, ← ENNReal.ofReal_add (by positivity) hCG_pos.le]
    exact integrable_and_integral_le_of_lintegral_ofReal_le hg_meas hg_nn (by positivity) hlint_all

end SingularTWBBounds

end Complex

end
