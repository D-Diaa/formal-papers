module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSobolevScale
public import PaperLib.Probability.JumpDirichletHeatKernel.SteklovHeatKernel

/-!
# Weighted Radial-Cutoff Poincaré Inequality

Establishes the scale-invariant spatial weighted radial-cutoff Poincaré inequality
`ProbabilityTheory.exists_weighted_radialCutoff_poincare` for
$\eta = \mathrm{jphRadialCut}\,x_0\,r_1\,\rho_1$ ($\rho_1 / 2 \le r_1 < \rho_1$) with Dirichlet-form
weight $\min(\eta(x)^2, \eta(y)^2)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Weighted Variance and Radial Cutoff Monotonicity -/

section WeightedVariance

private lemma radialCutoff_antitone {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (h : r₁ < r₂) {x z : EuclideanSpace ℝ (Fin d)} (hxz : ‖z - x₀‖ ≤ ‖x - x₀‖) :
    jphRadialCut x₀ r₁ r₂ x ≤ jphRadialCut x₀ r₁ r₂ z := by
  rw [radialCutoff_def, radialCutoff_def]
  exact max_le_max_left 0
    (min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr h).le))

private lemma weighted_variance_le_center {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {B : Set E} {w f : E → ℝ}
    (hw_int : IntegrableOn w B μ) (hwf_int : IntegrableOn (fun x ↦ w x * f x) B μ)
    (hwf2_int : IntegrableOn (fun x ↦ w x * f x ^ 2) B μ)
    (hW_pos : 0 < ∫ x in B, w x ∂μ) (c : ℝ) :
    let W := ∫ x in B, w x ∂μ
    let m := W⁻¹ * ∫ x in B, w x * f x ∂μ
    ∫ x in B, w x * (f x - m) ^ 2 ∂μ ≤ ∫ x in B, w x * (f x - c) ^ 2 ∂μ := by
  intro W m
  have hexp : ∀ a : ℝ, ∫ x in B, w x * (f x - a) ^ 2 ∂μ =
      (∫ x in B, w x * f x ^ 2 ∂μ) - 2 * a * (∫ x in B, w x * f x ∂μ) + a ^ 2 * W := fun a ↦ by
    have h1 : IntegrableOn (fun x ↦ w x * f x ^ 2 - (2 * a) * (w x * f x)) B μ :=
      hwf2_int.sub (hwf_int.const_mul (2 * a))
    have h2 : IntegrableOn (fun x ↦ a ^ 2 * w x) B μ := hw_int.const_mul (a ^ 2)
    have hfn : (fun x ↦ w x * (f x - a) ^ 2) =
        fun x ↦ (w x * f x ^ 2 - (2 * a) * (w x * f x)) + a ^ 2 * w x := by ext x; ring
    rw [hfn, integral_add h1 h2, integral_sub hwf2_int (hwf_int.const_mul (2 * a)),
      integral_const_mul, integral_const_mul]
  rw [hexp m, hexp c]
  have hWm : ∫ x in B, w x * f x ∂μ = W * m := by
    dsimp only [m]; rw [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul]
  rw [hWm]
  have hdiff : (∫ x in B, w x * f x ^ 2 ∂μ) - 2 * c * (W * m) + c ^ 2 * W -
      ((∫ x in B, w x * f x ^ 2 ∂μ) - 2 * m * (W * m) + m ^ 2 * W) = W * (c - m) ^ 2 := by ring
  have hnn : 0 ≤ W * (c - m) ^ 2 := mul_nonneg hW_pos.le (sq_nonneg _)
  linarith

private lemma weighted_variance_eq_double {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {B : Set E} {w f : E → ℝ}
    (hw_int : IntegrableOn w B μ) (hwf_int : IntegrableOn (fun x ↦ w x * f x) B μ)
    (hwf2_int : IntegrableOn (fun x ↦ w x * f x ^ 2) B μ)
    (hW_pos : 0 < ∫ x in B, w x ∂μ) :
    let W := ∫ x in B, w x ∂μ
    let m := W⁻¹ * ∫ x in B, w x * f x ∂μ
    ∫ x in B, w x * (f x - m) ^ 2 ∂μ =
      (2 * W)⁻¹ * ∫ x in B, ∫ y in B, w x * w y * (f x - f y) ^ 2 ∂μ ∂μ := by
  intro W m
  let S₁ := ∫ y in B, w y * f y ∂μ
  let S₂ := ∫ y in B, w y * f y ^ 2 ∂μ
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hinner : ∀ x, ∫ y in B, w x * w y * (f x - f y) ^ 2 ∂μ =
      W * (w x * f x ^ 2) - (2 * S₁) * (w x * f x) + S₂ * w x := fun x ↦ by
    have h1 : IntegrableOn (fun y ↦ (w x * f x ^ 2) * w y - (2 * w x * f x) * (w y * f y)) B μ :=
      (hw_int.const_mul _).sub (hwf_int.const_mul _)
    have h2 : IntegrableOn (fun y ↦ w x * (w y * f y ^ 2)) B μ := hwf2_int.const_mul _
    have hfn : (fun y ↦ w x * w y * (f x - f y) ^ 2) =
        fun y ↦ ((w x * f x ^ 2) * w y - (2 * w x * f x) * (w y * f y)) +
          w x * (w y * f y ^ 2) := by ext y; ring
    rw [hfn, integral_add h1 h2, integral_sub (hw_int.const_mul _) (hwf_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [W, S₁, S₂]; ring
  have hrhs : ∫ x in B, ∫ y in B, w x * w y * (f x - f y) ^ 2 ∂μ ∂μ =
      2 * W * S₂ - 2 * S₁ ^ 2 := by
    simp_rw [hinner]
    have h1 : IntegrableOn (fun x ↦ W * (w x * f x ^ 2) - (2 * S₁) * (w x * f x)) B μ :=
      (hwf2_int.const_mul _).sub (hwf_int.const_mul _)
    have h2 : IntegrableOn (fun x ↦ S₂ * w x) B μ := hw_int.const_mul _
    rw [integral_add h1 h2, integral_sub (hwf2_int.const_mul _) (hwf_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [W, S₁, S₂]; ring
  have hlhs : ∫ x in B, w x * (f x - m) ^ 2 ∂μ = S₂ - W⁻¹ * S₁ ^ 2 := by
    have h1 : IntegrableOn (fun x ↦ w x * f x ^ 2 - (2 * m) * (w x * f x)) B μ :=
      hwf2_int.sub (hwf_int.const_mul _)
    have h2 : IntegrableOn (fun x ↦ m ^ 2 * w x) B μ := hw_int.const_mul _
    have hfn : (fun x ↦ w x * (f x - m) ^ 2) =
        fun x ↦ (w x * f x ^ 2 - (2 * m) * (w x * f x)) + m ^ 2 * w x := by ext x; ring
    rw [hfn, integral_add h1 h2, integral_sub hwf2_int (hwf_int.const_mul _),
      integral_const_mul, integral_const_mul]
    dsimp only [W, m, S₁, S₂]; field_simp [hW_ne]; ring
  rw [hlhs, hrhs]; field_simp [hW_ne]

private lemma lintegral_finset_range_sum_meas {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (n : ℕ) {f : ℕ → E → ℝ≥0∞} (hf : ∀ i < n, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ Finset.range n, f i x ∂μ = ∑ i ∈ Finset.range n, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [lintegral_add_right _ (hf k (Nat.lt_succ_self k)),
      ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))]

end WeightedVariance

/-! ### 2. Weighted Radial-Cutoff Poincaré Inequality -/

section WeightedRadialPoincare

private lemma weighted_energy_eq_lintegral {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ} (hr₁ρ₁ : r₁ < ρ₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hE_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (jphRadialCut x₀ r₁ ρ₁ q.1 ^ 2) (jphRadialCut x₀ r₁ ρ₁ q.2 ^ 2) *
          (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume)) :
    let η := jphRadialCut x₀ r₁ ρ₁
    ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁,
        ENNReal.ofReal (min (η u ^ 2) (η w ^ 2) * (f u - f w) ^ 2 *
          stableLikeJumpKernel β α ψ κ u w) =
      ENNReal.ofReal (∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
        min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
  intro η
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁ρ₁).continuous.measurable
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp
      ((((((hη_meas.comp measurable_fst).pow_const 2).min
          ((hη_meas.comp measurable_snd).pow_const 2)).mul
        (((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2)).mul
        hJ_meas))
  rw [← lintegral_prod _ hmeas.aemeasurable, Measure.prod_restrict]
  exact (ofReal_integral_eq_lintegral_ofReal hE_int (ae_of_all _ fun q ↦
    mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (hJ_nn q.1 q.2))).symm

/-- Direct weighted radial-cutoff Poincaré inequality when $J(x, y) \ge c_0 \|x - y\|^{-d-\alpha}$
on $B(x_0, \rho_1) \times B(x_0, \rho_1) \setminus \Delta$. -/
private lemma weighted_poincare_direct {d : ℕ} {β : ℝ≥0∞} {α c₀ : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hc₀ : 0 < c₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁)
    (hlow : ∀ x ∈ Metric.ball x₀ ρ₁, ∀ y ∈ Metric.ball x₀ ρ₁, x ≠ y →
      c₀ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume)
    (hE_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (jphRadialCut x₀ r₁ ρ₁ q.1 ^ 2) (jphRadialCut x₀ r₁ ρ₁ q.2 ^ 2) *
          (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume)) :
    let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let η := jphRadialCut x₀ r₁ ρ₁
    let W_vol := ∫ x in Metric.ball x₀ ρ₁, η x ^ 2
    let W_η := W_vol⁻¹ * ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * f x
    ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - W_η) ^ 2 ≤
      ((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α)) * ρ₁ ^ α *
        ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
  intro V₁ η W_vol W_η
  have hα₀ : 0 < α := hadm.alpha_pos
  have hr₁ : 0 < r₁ := by linarith
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  have hB_fin : volume (Metric.ball x₀ ρ₁) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁ρ₁).continuous.measurable
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦ by
    have hb := radialCutoff_bounds x₀ r₁ ρ₁ x
    exact ⟨sq_nonneg _, by nlinarith [hb.1, hb.2]⟩
  have hf1 : IntegrableOn f (Metric.ball x₀ ρ₁) volume :=
    integrableOn_of_sq_integrableOn hB_fin hf_meas hf2
  have hη2_int : IntegrableOn (fun x ↦ η x ^ 2) (Metric.ball x₀ ρ₁) volume :=
    (integrableOn_const hB_fin (C := (1 : ℝ))).mono' (hη_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hη2_bd x).1]; exact (hη2_bd x).2)
  have hη2f_int : IntegrableOn (fun x ↦ η x ^ 2 * f x) (Metric.ball x₀ ρ₁) volume :=
    hf1.norm.mono' ((hη_meas.pow_const 2).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hη2_bd x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη2_bd x).2)
  have hη2f2_int : IntegrableOn (fun x ↦ η x ^ 2 * f x ^ 2) (Metric.ball x₀ ρ₁) volume :=
    hf2.mono' ((hη_meas.pow_const 2).mul (hf_meas.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hη2_bd x).1 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2)
  have hW_ge : (ρ₁ / 2) ^ d * V₁ ≤ W_vol := by
    have hvol_r1 : (ρ₁ / 2) ^ d * V₁ ≤ volume.real (Metric.ball x₀ r₁) := by
      rw [volume_real_ball_eq d x₀ hr₁]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr₁_lo d) hV₁.le
    have h1 : volume.real (Metric.ball x₀ r₁) = ∫ _ in Metric.ball x₀ r₁, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ _ in Metric.ball x₀ r₁, (1 : ℝ) ≤ ∫ x in Metric.ball x₀ r₁, η x ^ 2 :=
      setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (hη2_int.mono_set (Metric.ball_subset_ball hr₁ρ₁.le))
        Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        dsimp only [η]
        rw [radialCutoff_eq_one hr₁ρ₁ hx.le, one_pow]
    have h3 : ∫ x in Metric.ball x₀ r₁, η x ^ 2 ≤ W_vol :=
      setIntegral_mono_set hη2_int (ae_of_all _ fun x ↦ (hη2_bd x).1)
        (Metric.ball_subset_ball hr₁ρ₁.le).eventuallySubset
    linarith
  have hW_pos : 0 < W_vol := lt_of_lt_of_le (by positivity) hW_ge
  rw [weighted_variance_eq_double hη2_int hη2f_int hη2f2_int hW_pos]
  let C_ker : ℝ := c₀⁻¹ * (2 * ρ₁) ^ ((d : ℝ) + α)
  have hC_ker_pos : 0 < C_ker := by dsimp only [C_ker]; positivity
  have hpt : ∀ x ∈ Metric.ball x₀ ρ₁, ∀ y ∈ Metric.ball x₀ ρ₁,
      η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2 ≤
        C_ker * (min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 *
          stableLikeJumpKernel β α ψ κ x y) := fun x hx y hy ↦ by
    have hprod_le_min : η x ^ 2 * η y ^ 2 ≤ min (η x ^ 2) (η y ^ 2) :=
      le_min (mul_le_of_le_one_right (hη2_bd x).1 (hη2_bd y).2)
        (mul_le_of_le_one_left (hη2_bd y).1 (hη2_bd x).2)
    by_cases hxy : x = y
    · subst hxy; simp
    · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hnorm_le : ‖x - y‖ ≤ 2 * ρ₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hx hy
        have : x - y = (x - x₀) - (y - x₀) := by abel
        rw [this]; linarith [norm_sub_le (x - x₀) (y - x₀)]
      have hJ_lb : c₀ * (2 * ρ₁) ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y := by
        have hrpow := Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le
          (show -(d : ℝ) - α ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])
        exact (mul_le_mul_of_nonneg_left hrpow hc₀.le).trans (hlow x hx y hy hxy)
      have h1_le : (1 : ℝ) ≤ C_ker * stableLikeJumpKernel β α ψ κ x y := by
        have hcancel : C_ker * (c₀ * (2 * ρ₁) ^ (-(d : ℝ) - α)) = 1 := by
          dsimp only [C_ker]
          rw [show (-(d : ℝ) - α) = -((d : ℝ) + α) by ring, Real.rpow_neg (by positivity)]
          field_simp [hc₀.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 2 * ρ₁) _).ne']
        calc (1 : ℝ) = C_ker * (c₀ * (2 * ρ₁) ^ (-(d : ℝ) - α)) := hcancel.symm
          _ ≤ C_ker * stableLikeJumpKernel β α ψ κ x y :=
              mul_le_mul_of_nonneg_left hJ_lb hC_ker_pos.le
      calc η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2
          ≤ min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hprod_le_min (sq_nonneg _)
        _ ≤ min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 *
              (C_ker * stableLikeJumpKernel β α ψ κ x y) :=
            mul_le_mul_of_nonneg_left h1_le
              (mul_nonneg (le_min (hη2_bd x).1 (hη2_bd y).1) (sq_nonneg _))
        _ = C_ker * (min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 *
              stableLikeJumpKernel β α ψ κ x y) := by ring
  have hE_nn : 0 ≤ ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
      min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
    setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      fun q _ ↦ mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2)
  have hinner_int : ∀ x, IntegrableOn (fun y ↦ η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2)
      (Metric.ball x₀ ρ₁) volume := fun x ↦ by
    have hfn : (fun y ↦ η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2) =
        fun y ↦ ((η x ^ 2 * f x ^ 2) * η y ^ 2 - (2 * η x ^ 2 * f x) * (η y ^ 2 * f y)) +
          η x ^ 2 * (η y ^ 2 * f y ^ 2) := by ext y; ring
    rw [hfn]
    exact ((hη2_int.const_mul _).sub (hη2f_int.const_mul _)).add (hη2f2_int.const_mul _)
  have houter_int : IntegrableOn (fun x ↦ ∫ y in Metric.ball x₀ ρ₁,
      η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2) (Metric.ball x₀ ρ₁) volume := by
    have hinner_eq : ∀ x, ∫ y in Metric.ball x₀ ρ₁, η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2 =
        W_vol * (η x ^ 2 * f x ^ 2) -
          (2 * ∫ y in Metric.ball x₀ ρ₁, η y ^ 2 * f y) * (η x ^ 2 * f x) +
          (∫ y in Metric.ball x₀ ρ₁, η y ^ 2 * f y ^ 2) * η x ^ 2 := fun x ↦ by
      have h1 : IntegrableOn
          (fun y ↦ (η x ^ 2 * f x ^ 2) * η y ^ 2 - (2 * η x ^ 2 * f x) * (η y ^ 2 * f y))
          (Metric.ball x₀ ρ₁) volume :=
        (hη2_int.const_mul _).sub (hη2f_int.const_mul _)
      have h2 : IntegrableOn (fun y ↦ η x ^ 2 * (η y ^ 2 * f y ^ 2))
          (Metric.ball x₀ ρ₁) volume :=
        hη2f2_int.const_mul _
      have hfn : (fun y ↦ η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2) =
          fun y ↦ ((η x ^ 2 * f x ^ 2) * η y ^ 2 - (2 * η x ^ 2 * f x) * (η y ^ 2 * f y)) +
            η x ^ 2 * (η y ^ 2 * f y ^ 2) := by ext y; ring
      rw [hfn, integral_add h1 h2, integral_sub (hη2_int.const_mul _) (hη2f_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [W_vol]; ring
    simp_rw [hinner_eq]
    exact ((hη2f2_int.const_mul _).sub (hη2f_int.const_mul _)).add (hη2_int.const_mul _)
  have hdbl_le : ∫ x in Metric.ball x₀ ρ₁, ∫ y in Metric.ball x₀ ρ₁,
      η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2 ≤
      C_ker * ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
        min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    have hlint : ENNReal.ofReal (∫ x in Metric.ball x₀ ρ₁, ∫ y in Metric.ball x₀ ρ₁,
        η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2) ≤
        ENNReal.ofReal (C_ker * ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
      rw [ofReal_integral_eq_lintegral_ofReal houter_int
        (ae_of_all _ fun _ ↦ setIntegral_nonneg Metric.isOpen_ball.measurableSet
          fun _ _ ↦ by positivity)]
      calc ∫⁻ x in Metric.ball x₀ ρ₁,
              ENNReal.ofReal (∫ y in Metric.ball x₀ ρ₁, η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2)
          = ∫⁻ x in Metric.ball x₀ ρ₁, ∫⁻ y in Metric.ball x₀ ρ₁,
              ENNReal.ofReal (η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2) :=
            lintegral_congr fun x ↦ ofReal_integral_eq_lintegral_ofReal (hinner_int x)
              (ae_of_all _ fun _ ↦ by positivity)
        _ ≤ ∫⁻ x in Metric.ball x₀ ρ₁, ∫⁻ y in Metric.ball x₀ ρ₁,
              ENNReal.ofReal C_ker *
                ENNReal.ofReal (min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 *
                  stableLikeJumpKernel β α ψ κ x y) :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
              setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ by
                rw [← ENNReal.ofReal_mul hC_ker_pos.le]
                exact ENNReal.ofReal_le_ofReal (hpt x hx y hy)
        _ = ENNReal.ofReal C_ker *
              ∫⁻ x in Metric.ball x₀ ρ₁, ∫⁻ y in Metric.ball x₀ ρ₁,
                ENNReal.ofReal (min (η x ^ 2) (η y ^ 2) * (f x - f y) ^ 2 *
                  stableLikeJumpKernel β α ψ κ x y) := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (C_ker * ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
              min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
            rw [weighted_energy_eq_lintegral hadm x₀ hr₁ρ₁ hf_meas hE_int,
              ← ENNReal.ofReal_mul hC_ker_pos.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_ker_pos.le hE_nn)).mp hlint
  have hconst_le : (2 * W_vol)⁻¹ * C_ker ≤
      ((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α)) * ρ₁ ^ α := by
    have hW_inv : (2 * W_vol)⁻¹ ≤ (2 * ((ρ₁ / 2) ^ d * V₁))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hW_ge zero_le_two)
    calc (2 * W_vol)⁻¹ * C_ker
        ≤ (2 * ((ρ₁ / 2) ^ d * V₁))⁻¹ * C_ker := mul_le_mul_of_nonneg_right hW_inv hC_ker_pos.le
      _ = ((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α)) * ρ₁ ^ α := by
          dsimp only [C_ker]
          rw [Real.mul_rpow zero_le_two hρ₁.le, Real.rpow_add hρ₁, Real.rpow_natCast,
            Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
            show (2 : ℝ) * (d : ℝ) = (d : ℝ) + (d : ℝ) by ring, Real.rpow_add zero_lt_two,
            Real.rpow_natCast, div_pow]
          have h2d : (2 : ℝ) ^ d ≠ 0 := (pow_pos zero_lt_two d).ne'
          have hρd : ρ₁ ^ d ≠ 0 := (pow_pos hρ₁ d).ne'
          field_simp [hc₀.ne', hV₁.ne', h2d, hρd]
  calc (2 * W_vol)⁻¹ * ∫ x in Metric.ball x₀ ρ₁, ∫ y in Metric.ball x₀ ρ₁,
        η x ^ 2 * η y ^ 2 * (f x - f y) ^ 2
      ≤ (2 * W_vol)⁻¹ * (C_ker * ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) :=
        mul_le_mul_of_nonneg_left hdbl_le (inv_nonneg.mpr (by positivity))
    _ = ((2 * W_vol)⁻¹ * C_ker) * ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by ring
    _ ≤ (((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α)) * ρ₁ ^ α) *
          ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
            min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
        mul_le_mul_of_nonneg_right hconst_le hE_nn

/-- Radial pullback scaling factor for the $k$-th link of the annulus chain. -/
private noncomputable def annulusChainCoeff (r₁ ρ₁ : ℝ) (N k : ℕ) : ℝ :=
  (1 - (k : ℝ) / (N : ℝ) * (1 - r₁ / ρ₁)) * (1 - (4 * ρ₁)⁻¹)

/-- $k$-th center along the inward radial chain from $B(x_0, \rho_1) \setminus B(x_0, r_1)$
into $B(x_0, r_1)$. -/
private noncomputable def annulusChainPt {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (r₁ ρ₁ : ℝ) (N k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x₀ + annulusChainCoeff r₁ ρ₁ N k • (x - x₀)

private lemma continuous_annulusChainPt {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (r₁ ρ₁ : ℝ) (N k : ℕ) : Continuous (annulusChainPt x₀ r₁ ρ₁ N k) := by
  unfold annulusChainPt
  fun_prop

private lemma annulusChainCoeff_bounds {r₁ ρ₁ : ℝ} {N k : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN : 0 < N) (hk : k ≤ N) :
    (1 / 4 : ℝ) ≤ annulusChainCoeff r₁ ρ₁ N k ∧
      annulusChainCoeff r₁ ρ₁ N k ≤ 1 - (4 * ρ₁)⁻¹ := by
  have hρ₀ : 0 < ρ₁ := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkN_le : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hkN_nn : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hlam_lo : 1 / 2 ≤ r₁ / ρ₁ := by rw [div_le_div_iff₀ zero_lt_two hρ₀]; linarith
  have hlam_lt : r₁ / ρ₁ < 1 := (div_lt_one hρ₀).mpr hr₁ρ₁
  have h1 : 1 / 2 ≤ 1 - (k : ℝ) / N * (1 - r₁ / ρ₁) := by
    have hmul : (k : ℝ) / N * (1 - r₁ / ρ₁) ≤ 1 * (1 - r₁ / ρ₁) :=
      mul_le_mul_of_nonneg_right hkN_le (by linarith)
    linarith
  have h2 : 1 - (k : ℝ) / N * (1 - r₁ / ρ₁) ≤ 1 := by
    have hmul : 0 ≤ (k : ℝ) / N * (1 - r₁ / ρ₁) := mul_nonneg hkN_nn (by linarith)
    linarith
  have h3 : 1 / 2 < 1 - (4 * ρ₁)⁻¹ := by
    have hinv : (4 * ρ₁)⁻¹ < 1 / 2 := by
      rw [one_div, inv_lt_inv₀ (by linarith) zero_lt_two]; linarith
    linarith
  dsimp only [annulusChainCoeff]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma annulusChainBall_subset_and_cutoff {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r₁ ρ₁ : ℝ} {N k : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN : 0 < N) (hk : k ≤ N)
    {x z : EuclideanSpace ℝ (Fin d)} (hx_lo : r₁ ≤ ‖x - x₀‖) (hx_hi : ‖x - x₀‖ < ρ₁)
    (hz : z ∈ Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8)) :
    z ∈ Metric.ball x₀ ρ₁ ∧ jphRadialCut x₀ r₁ ρ₁ x ≤ jphRadialCut x₀ r₁ ρ₁ z := by
  have hρ₀ : 0 < ρ₁ := by linarith
  have hc := annulusChainCoeff_bounds hρ₁ hr₁_lo hr₁ρ₁ hN hk
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hnorm : ‖z - x₀‖ < ‖x - x₀‖ := by
    have htri : ‖z - x₀‖ ≤ ‖z - annulusChainPt x₀ r₁ ρ₁ N k x‖ +
        ‖annulusChainPt x₀ r₁ ρ₁ N k x - x₀‖ := by
      have : z - x₀ = (z - annulusChainPt x₀ r₁ ρ₁ N k x) +
          (annulusChainPt x₀ r₁ ρ₁ N k x - x₀) := by abel
      rw [this]; exact norm_add_le _ _
    have hq : ‖annulusChainPt x₀ r₁ ρ₁ N k x - x₀‖ = annulusChainCoeff r₁ ρ₁ N k * ‖x - x₀‖ := by
      dsimp only [annulusChainPt]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [hc.1])]
    have hck_le : annulusChainCoeff r₁ ρ₁ N k * ‖x - x₀‖ ≤ (1 - (4 * ρ₁)⁻¹) * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)
    have heps : (1 / 8 : ℝ) ≤ (4 * ρ₁)⁻¹ * ‖x - x₀‖ := by
      have h4 : (1 / 8 : ℝ) = (4 * ρ₁)⁻¹ * (ρ₁ / 2) := by field_simp [hρ₀.ne']; ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (hr₁_lo.trans hx_lo) (inv_nonneg.mpr (by linarith))
    linarith
  exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans hx_hi,
    radialCutoff_antitone hr₁ρ₁ hnorm.le⟩

private lemma annulusChainBall_last_subset {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r₁ ρ₁ : ℝ} {N : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN : 0 < N)
    {x z : EuclideanSpace ℝ (Fin d)} (hx_hi : ‖x - x₀‖ < ρ₁)
    (hz : z ∈ Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8)) :
    z ∈ Metric.ball x₀ r₁ := by
  have hρ₀ : 0 < ρ₁ := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hcN : annulusChainCoeff r₁ ρ₁ N N = (r₁ / ρ₁) * (1 - (4 * ρ₁)⁻¹) := by
    dsimp only [annulusChainCoeff]; rw [div_self hN_ne]; ring
  have hcN_nn : 0 ≤ annulusChainCoeff r₁ ρ₁ N N :=
    le_trans (by norm_num) (annulusChainCoeff_bounds hρ₁ hr₁_lo hr₁ρ₁ hN le_rfl).1
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have htri : ‖z - x₀‖ ≤ ‖z - annulusChainPt x₀ r₁ ρ₁ N N x‖ +
      ‖annulusChainPt x₀ r₁ ρ₁ N N x - x₀‖ := by
    have : z - x₀ = (z - annulusChainPt x₀ r₁ ρ₁ N N x) +
        (annulusChainPt x₀ r₁ ρ₁ N N x - x₀) := by abel
    rw [this]; exact norm_add_le _ _
  have hq : ‖annulusChainPt x₀ r₁ ρ₁ N N x - x₀‖ ≤ annulusChainCoeff r₁ ρ₁ N N * ρ₁ := by
    dsimp only [annulusChainPt]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hcN_nn]
    exact mul_le_mul_of_nonneg_left hx_hi.le hcN_nn
  have hcalc : annulusChainCoeff r₁ ρ₁ N N * ρ₁ = r₁ - r₁ / (4 * ρ₁) := by
    rw [hcN]; field_simp [hρ₀.ne']
  have hlam : (1 / 8 : ℝ) ≤ r₁ / (4 * ρ₁) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith

private lemma annulusChain_step0_dist_le_one {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r₁ ρ₁ : ℝ} {N : ℕ} (hρ₁ : 1 / 2 < ρ₁) {x u : EuclideanSpace ℝ (Fin d)}
    (hx_hi : ‖x - x₀‖ < ρ₁) (hu : u ∈ Metric.ball (annulusChainPt x₀ r₁ ρ₁ N 0 x) (1 / 8)) :
    ‖x - u‖ ≤ 1 := by
  have hρ₀ : 0 < ρ₁ := by linarith
  have hc0 : annulusChainCoeff r₁ ρ₁ N 0 = 1 - (4 * ρ₁)⁻¹ := by
    dsimp only [annulusChainCoeff]; simp
  have hdiff : x - annulusChainPt x₀ r₁ ρ₁ N 0 x = (4 * ρ₁)⁻¹ • (x - x₀) := by
    dsimp only [annulusChainPt]; rw [hc0, sub_smul, one_smul]; abel
  have hq : ‖x - annulusChainPt x₀ r₁ ρ₁ N 0 x‖ < 1 / 4 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc (4 * ρ₁)⁻¹ * ‖x - x₀‖ < (4 * ρ₁)⁻¹ * ρ₁ :=
          mul_lt_mul_of_pos_left hx_hi (inv_pos.mpr (by linarith))
      _ = 1 / 4 := by field_simp [hρ₀.ne']
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have htri : ‖x - u‖ ≤ ‖x - annulusChainPt x₀ r₁ ρ₁ N 0 x‖ +
      ‖annulusChainPt x₀ r₁ ρ₁ N 0 x - u‖ := by
    have : x - u = (x - annulusChainPt x₀ r₁ ρ₁ N 0 x) +
        (annulusChainPt x₀ r₁ ρ₁ N 0 x - u) := by abel
    rw [this]; exact norm_add_le _ _
  rw [norm_sub_rev (annulusChainPt x₀ r₁ ρ₁ N 0 x) u] at htri
  linarith

private lemma annulusChain_step_dist_le_one {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r₁ ρ₁ : ℝ} {N k : ℕ} (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁)
    (hN_ge : 4 * ρ₁ ≤ (N : ℝ)) {x u w : EuclideanSpace ℝ (Fin d)} (hx_hi : ‖x - x₀‖ < ρ₁)
    (hu : u ∈ Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8))
    (hw : w ∈ Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) (1 / 8)) :
    ‖u - w‖ ≤ 1 := by
  have hρ₀ : 0 < ρ₁ := by linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hcdiff : annulusChainCoeff r₁ ρ₁ N k - annulusChainCoeff r₁ ρ₁ N (k + 1) =
      ((1 - r₁ / ρ₁) / N) * (1 - (4 * ρ₁)⁻¹) := by
    dsimp only [annulusChainCoeff]; push_cast; ring
  have hcdiff_nn : 0 ≤ annulusChainCoeff r₁ ρ₁ N k - annulusChainCoeff r₁ ρ₁ N (k + 1) := by
    rw [hcdiff]
    have h1 : 0 ≤ 1 - r₁ / ρ₁ := by rw [sub_nonneg, div_le_one hρ₀]; exact hr₁ρ₁.le
    have h2 : 0 ≤ 1 - (4 * ρ₁)⁻¹ := by
      have : (4 * ρ₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    exact mul_nonneg (div_nonneg h1 hN_pos.le) h2
  have hcdiff_le :
      annulusChainCoeff r₁ ρ₁ N k - annulusChainCoeff r₁ ρ₁ N (k + 1) ≤ (4 * ρ₁)⁻¹ := by
    rw [hcdiff]
    have h1 : 1 - r₁ / ρ₁ ≤ 1 := by
      have : 0 ≤ r₁ / ρ₁ := div_nonneg (by linarith) hρ₀.le; linarith
    have h2 : 1 - (4 * ρ₁)⁻¹ ≤ 1 := by
      have : 0 ≤ (4 * ρ₁)⁻¹ := inv_nonneg.mpr (by linarith); linarith
    have h3 : (1 - r₁ / ρ₁) / N ≤ (N : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hN_pos.le) h1
    calc ((1 - r₁ / ρ₁) / N) * (1 - (4 * ρ₁)⁻¹)
        ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul h3 h2 (by
            have : (4 * ρ₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)
            (inv_nonneg.mpr hN_pos.le)
      _ = (N : ℝ)⁻¹ := mul_one _
      _ ≤ (4 * ρ₁)⁻¹ := inv_anti₀ (by linarith) hN_ge
  have hq : ‖annulusChainPt x₀ r₁ ρ₁ N k x - annulusChainPt x₀ r₁ ρ₁ N (k + 1) x‖ ≤ 1 / 4 := by
    have hsub : annulusChainPt x₀ r₁ ρ₁ N k x - annulusChainPt x₀ r₁ ρ₁ N (k + 1) x =
        (annulusChainCoeff r₁ ρ₁ N k - annulusChainCoeff r₁ ρ₁ N (k + 1)) • (x - x₀) := by
      dsimp only [annulusChainPt]; rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hcdiff_nn]
    calc (annulusChainCoeff r₁ ρ₁ N k - annulusChainCoeff r₁ ρ₁ N (k + 1)) * ‖x - x₀‖
        ≤ (4 * ρ₁)⁻¹ * ρ₁ := mul_le_mul hcdiff_le hx_hi.le (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hρ₀.ne']
  rw [Metric.mem_ball, dist_eq_norm] at hu hw
  have htri : ‖u - w‖ ≤ ‖u - annulusChainPt x₀ r₁ ρ₁ N k x‖ +
      ‖annulusChainPt x₀ r₁ ρ₁ N k x - annulusChainPt x₀ r₁ ρ₁ N (k + 1) x‖ +
      ‖annulusChainPt x₀ r₁ ρ₁ N (k + 1) x - w‖ := by
    have h1 : u - w = (u - annulusChainPt x₀ r₁ ρ₁ N k x) +
        ((annulusChainPt x₀ r₁ ρ₁ N k x - annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) +
          (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x - w)) := by abel
    have h2 : ‖u - w‖ ≤ ‖u - annulusChainPt x₀ r₁ ρ₁ N k x‖ +
        (‖annulusChainPt x₀ r₁ ρ₁ N k x - annulusChainPt x₀ r₁ ρ₁ N (k + 1) x‖ +
          ‖annulusChainPt x₀ r₁ ρ₁ N (k + 1) x - w‖) := by
      rw [h1]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith
  rw [norm_sub_rev (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) w] at htri
  linarith

private lemma annulusChain_preimage_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r₁ ρ₁ : ℝ} {N k : ℕ} (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁)
    (hN : 0 < N) (hk : k ≤ N) (u : EuclideanSpace ℝ (Fin d)) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    volume {x : EuclideanSpace ℝ (Fin d) | dist u (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8} ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) := by
  intro V_sm
  have hc := annulusChainCoeff_bounds hρ₁ hr₁_lo hr₁ρ₁ hN hk
  have hc_pos : 0 < annulusChainCoeff r₁ ρ₁ N k := lt_of_lt_of_le (by norm_num) hc.1
  have hrewrite : ∀ x, annulusChainPt x₀ r₁ ρ₁ N k x =
      annulusChainCoeff r₁ ρ₁ N k • x + (1 - annulusChainCoeff r₁ ρ₁ N k) • x₀ := fun x ↦ by
    dsimp only [annulusChainPt]; rw [smul_sub, sub_smul, one_smul]; abel
  simp_rw [hrewrite]
  rw [measure_preimage_affine_ball _ hc_pos.ne' _ u (1 / 8), abs_of_pos hc_pos]
  have hrad_le : (1 / 8 : ℝ) / annulusChainCoeff r₁ ρ₁ N k ≤ 1 / 2 := by
    rw [div_le_iff₀ hc_pos]; linarith [hc.1]
  refine (measure_mono (Metric.ball_subset_ball hrad_le)).trans_eq ?_
  rw [← ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne, ← measureReal_def]
  congr 1
  rw [volume_real_ball_eq d 0 (by norm_num),
    show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private lemma measurable_annulusChain_avg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (r₁ ρ₁ : ℝ) (N k : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8), f z) := by
  intro V_sm
  refine measurable_const.mul ?_
  have hconv : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8), f z) =
      fun x ↦ ∫ z, (if dist z (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8 then f z else 0) := by
    ext x; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : dist z (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8
    · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
    · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
  rw [hconv]
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist q.2 (annulusChainPt x₀ r₁ ρ₁ N k q.1) < 1 / 8} :=
    (isOpen_lt (continuous_snd.dist
      ((continuous_annulusChainPt x₀ r₁ ρ₁ N k).comp continuous_fst))
      continuous_const).measurableSet
  exact (Measurable.ite hset (hf.comp measurable_snd)
    measurable_const).stronglyMeasurable.integral_prod_right.measurable

private lemma annulus_jump_pointwise_le {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r₁ ρ₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {u w : EuclideanSpace ℝ (Fin d)} {η_val : ℝ}
    (hnn : 0 ≤ η_val)
    (hmin : η_val ≤ min (jphRadialCut x₀ r₁ ρ₁ u ^ 2) (jphRadialCut x₀ r₁ ρ₁ w ^ 2))
    (hdist : ‖u - w‖ ≤ 1) :
    ENNReal.ofReal (η_val * (f u - f w) ^ 2) ≤
      ENNReal.ofReal L₃ * ENNReal.ofReal (min (jphRadialCut x₀ r₁ ρ₁ u ^ 2)
        (jphRadialCut x₀ r₁ ρ₁ w ^ 2) * (f u - f w) ^ 2 *
          stableLikeJumpKernel β α ψ κ u w) := by
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  rw [← ENNReal.ofReal_mul hL₃.le]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases huw : u = w
  · subst huw; simp
  · have hJ := stableLikeJumpKernel_ge_inv_of_dist_le_one hadm.alpha_pos
      hadm.hasTemperingProfile hκ (norm_pos_iff.mpr (sub_ne_zero.mpr huw)) hdist
    have h1_le : (1 : ℝ) ≤ L₃ * stableLikeJumpKernel β α ψ κ u w := by
      have := mul_le_mul_of_nonneg_left hJ hL₃.le
      rwa [mul_inv_cancel₀ hL₃.ne'] at this
    calc η_val * (f u - f w) ^ 2
        ≤ min (jphRadialCut x₀ r₁ ρ₁ u ^ 2) (jphRadialCut x₀ r₁ ρ₁ w ^ 2) *
            (f u - f w) ^ 2 * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ min (jphRadialCut x₀ r₁ ρ₁ u ^ 2) (jphRadialCut x₀ r₁ ρ₁ w ^ 2) *
            (f u - f w) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ u w) :=
          mul_le_mul_of_nonneg_left h1_le (mul_nonneg (hnn.trans hmin) (sq_nonneg _))
      _ = L₃ * (min (jphRadialCut x₀ r₁ ρ₁ u ^ 2) (jphRadialCut x₀ r₁ ρ₁ w ^ 2) *
            (f u - f w) ^ 2 * stableLikeJumpKernel β α ψ κ u w) := by ring

private lemma volume_real_ball_eighth_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)) := by
  rw [volume_real_ball_eq d 0 (by norm_num)]
  have := volume_real_unitBall_pos d; positivity

private lemma lintegral_annulus_step_zero {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ} {N : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN_pos : 0 < N)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
      ENNReal.ofReal (min (η u ^ 2) (η w ^ 2) * (f u - f w) ^ 2 *
        stableLikeJumpKernel β α ψ κ u w)
    ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
        (f x - V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N 0 x) (1 / 8), f z) ^ 2) ≤
      ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
        ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
  intro V_sm η A fE
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hV_sm : 0 < V_sm := volume_real_ball_eighth_pos d
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c (1 / 8)) = V_sm :=
    fun c ↦ by simp only [V_sm, measureReal_def, Measure.addHaar_ball_center]
  have hball_fin : ∀ c : EuclideanSpace ℝ (Fin d), volume (Metric.ball c (1 / 8)) ≠ ⊤ :=
    fun _ ↦ Metric.isBounded_ball.measure_lt_top.ne
  have hpt0 : ∀ x ∈ A, ENNReal.ofReal (η x ^ 2 *
        (f x - V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N 0 x) (1 / 8), f z) ^ 2) ≤
      ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ ρ₁, fE x u := fun x hx ↦ by
    have hx_hi : ‖x - x₀‖ < ρ₁ := by
      have := hx.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    have hx_lo : r₁ ≤ ‖x - x₀‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
    let B₀ := Metric.ball (annulusChainPt x₀ r₁ ρ₁ N 0 x) (1 / 8)
    have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
    have hB₀_sub : B₀ ⊆ Metric.ball x₀ ρ₁ := fun u hu ↦
      (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos (Nat.zero_le N)
        hx_lo hx_hi hu).1
    have hsq_le : (f x - V_sm⁻¹ * ∫ z in B₀, f z) ^ 2 ≤ V_sm⁻¹ * ∫ u in B₀, (f x - f u) ^ 2 := by
      have h := sq_sub_avg_le_avg_sq (hball_fin _)
        (by rw [hball_vol]; exact hV_sm) hf_meas (hf2.mono_set hB₀_sub) (f x)
      rwa [hball_vol] at h
    have hint_sub : IntegrableOn (fun u ↦ η x ^ 2 * (f x - f u) ^ 2) B₀ volume :=
      (integrableOn_sub_sq (hball_fin _) hf_meas (hf2.mono_set hB₀_sub) (f x)).const_mul _
    calc ENNReal.ofReal (η x ^ 2 * (f x - V_sm⁻¹ * ∫ z in B₀, f z) ^ 2)
        ≤ ENNReal.ofReal (V_sm⁻¹ * ∫ u in B₀, η x ^ 2 * (f x - f u) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc η x ^ 2 * (f x - V_sm⁻¹ * ∫ z in B₀, f z) ^ 2
              ≤ η x ^ 2 * (V_sm⁻¹ * ∫ u in B₀, (f x - f u) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
            _ = V_sm⁻¹ * ∫ u in B₀, η x ^ 2 * (f x - f u) ^ 2 := by
                rw [integral_const_mul]; ring
      _ = ENNReal.ofReal V_sm⁻¹ * ∫⁻ u in B₀, ENNReal.ofReal (η x ^ 2 * (f x - f u) ^ 2) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le),
            ofReal_integral_eq_lintegral_ofReal hint_sub
              (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      _ ≤ ENNReal.ofReal V_sm⁻¹ * ∫⁻ u in B₀, ENNReal.ofReal L₃ * fE x u := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hB₀_meas fun u hu ↦ ?_) zero_le
          have hcut := (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos
            (Nat.zero_le N) hx_lo hx_hi hu).2
          have hη_min : η x ^ 2 ≤ min (η x ^ 2) (η u ^ 2) :=
            le_min le_rfl (pow_le_pow_left₀ (radialCutoff_bounds x₀ r₁ ρ₁ x).1 hcut 2)
          exact annulus_jump_pointwise_le hadm hκ x₀ r₁ ρ₁ f (sq_nonneg _) hη_min
            (annulusChain_step0_dist_le_one hρ₁ hx_hi hu)
      _ ≤ ENNReal.ofReal V_sm⁻¹ * ∫⁻ u in Metric.ball x₀ ρ₁, ENNReal.ofReal L₃ * fE x u :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hB₀_sub) zero_le
      _ = ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ ρ₁, fE x u := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le), div_eq_inv_mul]
  have hpow_ge : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hc_le : ENNReal.ofReal (L₃ / V_sm) ≤ ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hL₃.le hpow_ge) hV_sm.le)
  calc ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
          (f x - V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N 0 x) (1 / 8), f z) ^ 2)
      ≤ ∫⁻ x in A, ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ ρ₁, fE x u :=
        setLIntegral_mono' hA_meas hpt0
    _ ≤ ∫⁻ x in Metric.ball x₀ ρ₁,
          ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ ρ₁, fE x u :=
        lintegral_mono_set sdiff_subset
    _ = ENNReal.ofReal (L₃ / V_sm) *
          ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
          ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w :=
        mul_le_mul_of_nonneg_right hc_le zero_le

private lemma lintegral_annulus_step_succ {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ} {N k : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN_ge : 4 * ρ₁ ≤ (N : ℝ))
    (hk_lt : k < N)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
      ENNReal.ofReal (min (η u ^ 2) (η w ^ 2) * (f u - f w) ^ 2 *
        stableLikeJumpKernel β α ψ κ u w)
    ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
        ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8), f z) -
          V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) (1 / 8), f z) ^ 2) ≤
      ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
        ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
  intro V_sm η A fE
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hN_pos : 0 < N := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁ρ₁).continuous.measurable
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hfE_meas : Measurable (Function.uncurry fE) :=
    ENNReal.measurable_ofReal.comp
      ((((((hη_meas.comp measurable_fst).pow_const 2).min
          ((hη_meas.comp measurable_snd).pow_const 2)).mul
        (((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2)).mul
        hJ_meas))
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c (1 / 8)) = V_sm :=
    fun c ↦ by simp only [V_sm, measureReal_def, Measure.addHaar_ball_center]
  have hball_fin : ∀ c : EuclideanSpace ℝ (Fin d), volume (Metric.ball c (1 / 8)) ≠ ⊤ :=
    fun _ ↦ Metric.isBounded_ball.measure_lt_top.ne
  let ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x u ↦
    if dist u (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8 then 1 else 0
  have hptk : ∀ x ∈ A, ENNReal.ofReal (η x ^ 2 *
        ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8), f z) -
          V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) (1 / 8), f z) ^ 2) ≤
      ENNReal.ofReal (L₃ / V_sm ^ 2) *
        ∫⁻ u in Metric.ball x₀ ρ₁, ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := fun x hx ↦ by
    have hx_hi : ‖x - x₀‖ < ρ₁ := by
      have := hx.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    have hx_lo : r₁ ≤ ‖x - x₀‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
    let B₁ := Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8)
    let B₂ := Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) (1 / 8)
    have hB₁_meas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
    have hB₂_meas : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
    have hB₁_sub : B₁ ⊆ Metric.ball x₀ ρ₁ := fun u hu ↦
      (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos hk_lt.le hx_lo hx_hi hu).1
    have hB₂_sub : B₂ ⊆ Metric.ball x₀ ρ₁ := fun w hw ↦
      (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos hk_lt hx_lo hx_hi hw).1
    have havg_le : ((V_sm⁻¹ * ∫ z in B₁, f z) - V_sm⁻¹ * ∫ z in B₂, f z) ^ 2 ≤
        (V_sm * V_sm)⁻¹ * ∫ u in B₁, ∫ w in B₂, (f u - f w) ^ 2 := by
      have h := sq_avg_sub_avg_le_double (hball_fin _) (hball_fin _)
        (by rw [hball_vol]; exact hV_sm) (by rw [hball_vol]; exact hV_sm)
        hf_meas (hf2.mono_set hB₁_sub) (hf2.mono_set hB₂_sub)
      rwa [hball_vol, hball_vol] at h
    have hinner_int : ∀ u, IntegrableOn (fun w ↦ η x ^ 2 * (f u - f w) ^ 2) B₂ volume :=
      fun u ↦ (integrableOn_sub_sq (hball_fin _) hf_meas (hf2.mono_set hB₂_sub) (f u)).const_mul _
    have houter_int : IntegrableOn (fun u ↦ ∫ w in B₂, η x ^ 2 * (f u - f w) ^ 2) B₁ volume := by
      have hinner_eq : ∀ u, ∫ w in B₂, η x ^ 2 * (f u - f w) ^ 2 =
          η x ^ 2 * (V_sm * f u ^ 2 - 2 * f u * (∫ w in B₂, f w) + ∫ w in B₂, f w ^ 2) :=
        fun u ↦ by
          rw [integral_const_mul, integral_sub_sq_eq (hball_fin _) hf_meas
            (hf2.mono_set hB₂_sub) (f u), hball_vol]
      simp_rw [hinner_eq]
      have hf1_B₁ : IntegrableOn f B₁ volume :=
        integrableOn_of_sq_integrableOn (hball_fin _) hf_meas (hf2.mono_set hB₁_sub)
      have h2f : IntegrableOn (fun u ↦ 2 * f u * ∫ w in B₂, f w) B₁ volume := by
        have : (fun u ↦ 2 * f u * ∫ w in B₂, f w) = fun u ↦ (2 * ∫ w in B₂, f w) * f u := by
          ext u; ring
        rw [this]; exact hf1_B₁.const_mul _
      exact ((((hf2.mono_set hB₁_sub).const_mul V_sm).sub h2f).add
        (integrableOn_const (hball_fin _))).const_mul _
    have hrewrite_ind : ∫⁻ u in B₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w =
        ∫⁻ u in Metric.ball x₀ ρ₁, ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
      have h1 : ∫⁻ u in B₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w =
          ∫⁻ u in Metric.ball x₀ ρ₁,
            B₁.indicator (fun u ↦ ∫⁻ w in Metric.ball x₀ ρ₁, fE u w) u := by
        rw [lintegral_indicator hB₁_meas, Measure.restrict_restrict hB₁_meas,
          inter_eq_left.mpr hB₁_sub]
      rw [h1]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [ind, B₁]
      by_cases hu : dist u (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8
      · simp only [Set.indicator, Metric.mem_ball, hu, ↓reduceIte, one_mul]
      · simp only [Set.indicator, Metric.mem_ball, hu, ↓reduceIte, zero_mul]
    have hsq_eq : (V_sm ^ 2)⁻¹ = (V_sm * V_sm)⁻¹ := by rw [sq]
    calc ENNReal.ofReal (η x ^ 2 * ((V_sm⁻¹ * ∫ z in B₁, f z) - V_sm⁻¹ * ∫ z in B₂, f z) ^ 2)
        ≤ ENNReal.ofReal ((V_sm ^ 2)⁻¹ * ∫ u in B₁, ∫ w in B₂, η x ^ 2 * (f u - f w) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp_rw [integral_const_mul]
          rw [← mul_assoc, mul_comm (V_sm ^ 2)⁻¹, mul_assoc, hsq_eq]
          exact mul_le_mul_of_nonneg_left havg_le (sq_nonneg _)
      _ = ENNReal.ofReal (V_sm ^ 2)⁻¹ *
            ∫⁻ u in B₁, ∫⁻ w in B₂, ENNReal.ofReal (η x ^ 2 * (f u - f w) ^ 2) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
            ofReal_integral_eq_lintegral_ofReal houter_int
              (ae_of_all _ fun _ ↦ setIntegral_nonneg hB₂_meas fun _ _ ↦ by positivity)]
          congr 1
          exact lintegral_congr fun u ↦ ofReal_integral_eq_lintegral_ofReal (hinner_int u)
            (ae_of_all _ fun _ ↦ by positivity)
      _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
            ∫⁻ u in B₁, ∫⁻ w in B₂, ENNReal.ofReal L₃ * fE u w := by
          refine mul_le_mul_of_nonneg_left
            (setLIntegral_mono' hB₁_meas fun u hu ↦
              setLIntegral_mono' hB₂_meas fun w hw ↦ ?_) zero_le
          have hcu := (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos hk_lt.le
            hx_lo hx_hi hu).2
          have hcw := (annulusChainBall_subset_and_cutoff hρ₁ hr₁_lo hr₁ρ₁ hN_pos hk_lt
            hx_lo hx_hi hw).2
          have hη_min : η x ^ 2 ≤ min (η u ^ 2) (η w ^ 2) :=
            le_min (pow_le_pow_left₀ (radialCutoff_bounds x₀ r₁ ρ₁ x).1 hcu 2)
              (pow_le_pow_left₀ (radialCutoff_bounds x₀ r₁ ρ₁ x).1 hcw 2)
          exact annulus_jump_pointwise_le hadm hκ x₀ r₁ ρ₁ f (sq_nonneg _) hη_min
            (annulusChain_step_dist_le_one hρ₁ hr₁_lo hr₁ρ₁ hN_ge hx_hi hu hw)
      _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
            ∫⁻ u in B₁, ∫⁻ w in Metric.ball x₀ ρ₁, ENNReal.ofReal L₃ * fE u w :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono fun _ ↦ lintegral_mono_set hB₂_sub) zero_le
      _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
            ∫⁻ u in Metric.ball x₀ ρ₁, ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
            div_eq_inv_mul, hrewrite_ind]
  have hind_meas : Measurable (Function.uncurry ind) :=
    Measurable.ite
      (isOpen_lt (continuous_snd.dist
        ((continuous_annulusChainPt x₀ r₁ ρ₁ N k).comp continuous_fst))
        continuous_const).measurableSet
      measurable_const measurable_const
  have hind_meas_x : ∀ u, Measurable (fun x ↦ ind x u) := fun u ↦
    Measurable.ite
      (isOpen_lt (continuous_const.dist (continuous_annulusChainPt x₀ r₁ ρ₁ N k))
        continuous_const).measurableSet
      measurable_const measurable_const
  have hg_meas : Measurable (fun u ↦ ∫⁻ w in Metric.ball x₀ ρ₁, fE u w) :=
    hfE_meas.lintegral_prod_right'
  have hprod_meas : Measurable (Function.uncurry fun x u ↦
      ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w) :=
    hind_meas.mul (hg_meas.comp measurable_snd)
  have hswap : ∫⁻ x in A, ∫⁻ u in Metric.ball x₀ ρ₁,
        ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w =
      ∫⁻ u in Metric.ball x₀ ρ₁, (∫⁻ x in A, ind x u) * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    exact lintegral_congr fun u ↦ lintegral_mul_const _ (hind_meas_x u)
  have hind_le : ∀ u, ∫⁻ x in A, ind x u ≤ ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) := fun u ↦ by
    have hset_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) |
        dist u (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8} :=
      (isOpen_lt (continuous_const.dist (continuous_annulusChainPt x₀ r₁ ρ₁ N k))
        continuous_const).measurableSet
    have heq : ∫⁻ x in A, ind x u ≤
        volume {x : EuclideanSpace ℝ (Fin d) |
          dist u (annulusChainPt x₀ r₁ ρ₁ N k x) < 1 / 8} := by
      rw [← lintegral_indicator_one hset_meas]
      refine (lintegral_mono_set (subset_univ A)).trans_eq ?_
      rw [Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [ind]; simp [Set.indicator]
    exact heq.trans (annulusChain_preimage_le x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_pos hk_lt.le u)
  have hcoeff_eq : ENNReal.ofReal (L₃ / V_sm ^ 2) * ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) =
      ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hV_sm.ne']
  calc ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
          ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N k x) (1 / 8), f z) -
            V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (k + 1) x) (1 / 8), f z) ^ 2)
      ≤ ∫⁻ x in A, ENNReal.ofReal (L₃ / V_sm ^ 2) *
          ∫⁻ u in Metric.ball x₀ ρ₁, ind x u * ∫⁻ w in Metric.ball x₀ ρ₁, fE u w :=
        setLIntegral_mono' hA_meas hptk
    _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
          ∫⁻ u in Metric.ball x₀ ρ₁, (∫⁻ x in A, ind x u) *
            ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal (L₃ / V_sm ^ 2) *
          ∫⁻ u in Metric.ball x₀ ρ₁, ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) *
            ∫⁻ w in Metric.ball x₀ ρ₁, fE u w :=
        mul_le_mul_of_nonneg_left
          (lintegral_mono fun u ↦ mul_le_mul_of_nonneg_right (hind_le u) zero_le) zero_le
    _ = ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
          ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hcoeff_eq]

private lemma lintegral_annulus_step {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ} {N : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN_ge : 4 * ρ₁ ≤ (N : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume)
    {j : ℕ} (hj : j < N + 1) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
    let seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
      if m = 0 then f x
      else V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (m - 1) x) (1 / 8), f z
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
      ENNReal.ofReal (min (η u ^ 2) (η w ^ 2) * (f u - f w) ^ 2 *
        stableLikeJumpKernel β α ψ κ u w)
    ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2) ≤
      ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
        ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w := by
  intro V_sm η A seq fE
  have hN_pos : 0 < N := Nat.cast_pos (α := ℝ).mp (by linarith)
  cases j with
  | zero =>
    have h0 := lintegral_annulus_step_zero hadm hκ x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_pos hf_meas hf2
    simpa only [seq, zero_add, ↓reduceIte, one_ne_zero, Nat.sub_self] using h0
  | succ k =>
    have hk_lt : k < N := Nat.lt_of_succ_lt_succ hj
    have hs := lintegral_annulus_step_succ hadm hκ x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_ge hk_lt hf_meas hf2
    simpa only [seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using hs

private lemma annulus_chain_tail_lintegral {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ} {N : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN_ge : 4 * ρ₁ ≤ (N : ℝ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume)
    (hE_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (jphRadialCut x₀ r₁ ρ₁ q.1 ^ 2) (jphRadialCut x₀ r₁ ρ₁ q.2 ^ 2) *
          (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume)) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
    let E_w := ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
      min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
    ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
        (f x - V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z) ^ 2) ≤
      ENNReal.ofReal (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) := by
  intro V_sm η A E_w
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hV_sm : 0 < V_sm := volume_real_ball_eighth_pos d
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁ρ₁).continuous.measurable
  let seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
    if m = 0 then f x
    else V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N (m - 1) x) (1 / 8), f z
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
    ENNReal.ofReal (min (η u ^ 2) (η w ^ 2) * (f u - f w) ^ 2 *
      stableLikeJumpKernel β α ψ κ u w)
  have hE_lint : ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w =
      ENNReal.ofReal E_w := weighted_energy_eq_lintegral hadm x₀ hr₁ρ₁ hf_meas hE_int
  have hseq_last : ∀ x, seq (N + 1) x =
      V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z := fun x ↦ by
    simp only [seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  simp_rw [← hseq_last]
  have hmeas_term : ∀ j, Measurable (fun x ↦
      ENNReal.ofReal (η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2)) := fun j ↦ by
    have hseq_meas : ∀ m, Measurable (seq m) := fun m ↦ by
      by_cases hm : m = 0
      · subst hm; exact hf_meas
      · simp only [seq, hm, ↓reduceIte]
        exact measurable_annulusChain_avg x₀ r₁ ρ₁ N (m - 1) hf_meas
    exact ENNReal.measurable_ofReal.comp
      ((hη_meas.pow_const 2).mul (((hseq_meas j).sub (hseq_meas (j + 1))).pow_const 2))
  have htelescope : ∀ x, ENNReal.ofReal (η x ^ 2 * (f x - seq (N + 1) x) ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) + 1) *
        ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal (η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2) :=
    fun x ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum : ∑ j ∈ Finset.range (N + 1), (seq j x - seq (j + 1) x) = f x - seq (N + 1) x := by
        have h := Finset.sum_range_sub' (fun j ↦ seq j x) (N + 1)
        have h0 : seq 0 x = f x := by simp [seq]
        rwa [h0] at h
      have hcs := sq_sum_le_card_mul_sum_sq (Finset.range (N + 1))
        (fun j ↦ seq j x - seq (j + 1) x)
      rw [hsum, Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
      calc η x ^ 2 * (f x - seq (N + 1) x) ^ 2
          ≤ η x ^ 2 * (((N : ℝ) + 1) * ∑ j ∈ Finset.range (N + 1),
              (seq j x - seq (j + 1) x) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((N : ℝ) + 1) * (η x ^ 2 * ∑ j ∈ Finset.range (N + 1),
              (seq j x - seq (j + 1) x) ^ 2) := by ring
        _ = ((N : ℝ) + 1) * ∑ j ∈ Finset.range (N + 1),
              η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2 := by rw [Finset.mul_sum]
  calc ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (f x - seq (N + 1) x) ^ 2)
      ≤ ∫⁻ x in A, ENNReal.ofReal ((N : ℝ) + 1) *
          ∑ j ∈ Finset.range (N + 1),
            ENNReal.ofReal (η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2) :=
        lintegral_mono htelescope
    _ = ENNReal.ofReal ((N : ℝ) + 1) *
          ∑ j ∈ Finset.range (N + 1),
            ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (seq j x - seq (j + 1) x) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finset_range_sum_meas (N + 1) fun j _ ↦ hmeas_term j]
    _ ≤ ENNReal.ofReal ((N : ℝ) + 1) *
          ∑ _j ∈ Finset.range (N + 1),
            (ENNReal.ofReal (L₃ * (4 : ℝ) ^ d / V_sm) *
              ∫⁻ u in Metric.ball x₀ ρ₁, ∫⁻ w in Metric.ball x₀ ρ₁, fE u w) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
          lintegral_annulus_step hadm hκ x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_ge hf_meas hf2
            (Finset.mem_range.mp hj)) zero_le
    _ = ENNReal.ofReal (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hE_lint,
          ← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma annulus_last_ball_lintegral {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r₁ ρ₁ : ℝ} {N : ℕ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁) (hN_pos : 0 < N)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume) (m₁ : ℝ) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
    ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
        ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z) - m₁) ^ 2) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2) := by
  intro V_sm η A
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦ by
    have hb := radialCutoff_bounds x₀ r₁ ρ₁ x
    exact ⟨sq_nonneg _, by nlinarith [hb.1, hb.2]⟩
  let indN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x z ↦
    if dist z (annulusChainPt x₀ r₁ ρ₁ N N x) < 1 / 8 then 1 else 0
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c (1 / 8)) = V_sm :=
    fun c ↦ by simp only [V_sm, measureReal_def, Measure.addHaar_ball_center]
  have hpt2 : ∀ x ∈ A, ENNReal.ofReal (η x ^ 2 *
        ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z) - m₁) ^ 2) ≤
      ENNReal.ofReal V_sm⁻¹ *
        ∫⁻ z in Metric.ball x₀ r₁, indN x z * ENNReal.ofReal ((f z - m₁) ^ 2) := fun x hx ↦ by
    have hx_hi : ‖x - x₀‖ < ρ₁ := by
      have := hx.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    let BN := Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8)
    have hBN_meas : MeasurableSet BN := Metric.isOpen_ball.measurableSet
    have hBN_sub : BN ⊆ Metric.ball x₀ r₁ := fun z hz ↦
      annulusChainBall_last_subset hρ₁ hr₁_lo hr₁ρ₁ hN_pos hx_hi hz
    have hsq : ((V_sm⁻¹ * ∫ z in BN, f z) - m₁) ^ 2 ≤ V_sm⁻¹ * ∫ z in BN, (f z - m₁) ^ 2 := by
      have h := sq_sub_avg_le_avg_sq Metric.isBounded_ball.measure_lt_top.ne
        (by rw [hball_vol]; exact hV_sm) hf_meas
        (hf2.mono_set (hBN_sub.trans (Metric.ball_subset_ball hr₁ρ₁.le))) m₁
      rw [hball_vol] at h
      have hrev1 : (m₁ - V_sm⁻¹ * ∫ z in BN, f z) ^ 2 =
          ((V_sm⁻¹ * ∫ z in BN, f z) - m₁) ^ 2 := by ring
      have hrev2 : (fun z ↦ (m₁ - f z) ^ 2) = fun z ↦ (f z - m₁) ^ 2 := by ext z; ring
      rwa [hrev1, hrev2] at h
    have hint_z : IntegrableOn (fun z ↦ (f z - m₁) ^ 2) BN volume := by
      have hrev : (fun z ↦ (f z - m₁) ^ 2) = fun z ↦ (m₁ - f z) ^ 2 := by ext z; ring
      rw [hrev]
      exact integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hf_meas
        (hf2.mono_set (hBN_sub.trans (Metric.ball_subset_ball hr₁ρ₁.le))) m₁
    have hrewrite : ∫⁻ z in BN, ENNReal.ofReal ((f z - m₁) ^ 2) =
        ∫⁻ z in Metric.ball x₀ r₁, indN x z * ENNReal.ofReal ((f z - m₁) ^ 2) := by
      have h1 : ∫⁻ z in BN, ENNReal.ofReal ((f z - m₁) ^ 2) =
          ∫⁻ z in Metric.ball x₀ r₁, BN.indicator (fun z ↦ ENNReal.ofReal ((f z - m₁) ^ 2)) z := by
        rw [lintegral_indicator hBN_meas, Measure.restrict_restrict hBN_meas,
          inter_eq_left.mpr hBN_sub]
      rw [h1]
      refine lintegral_congr fun z ↦ ?_
      dsimp only [indN, BN]
      by_cases hz : dist z (annulusChainPt x₀ r₁ ρ₁ N N x) < 1 / 8
      · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte, one_mul]
      · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte, zero_mul]
    calc ENNReal.ofReal (η x ^ 2 * ((V_sm⁻¹ * ∫ z in BN, f z) - m₁) ^ 2)
        ≤ ENNReal.ofReal (V_sm⁻¹ * ∫ z in BN, (f z - m₁) ^ 2) :=
          ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2).trans hsq)
      _ = ENNReal.ofReal V_sm⁻¹ * ∫⁻ z in BN, ENNReal.ofReal ((f z - m₁) ^ 2) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le),
            ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun _ ↦ sq_nonneg _)]
      _ = ENNReal.ofReal V_sm⁻¹ *
            ∫⁻ z in Metric.ball x₀ r₁, indN x z * ENNReal.ofReal ((f z - m₁) ^ 2) := by
          rw [hrewrite]
  have hind_meas : Measurable (Function.uncurry indN) :=
    Measurable.ite
      (isOpen_lt (continuous_snd.dist
        ((continuous_annulusChainPt x₀ r₁ ρ₁ N N).comp continuous_fst))
        continuous_const).measurableSet
      measurable_const measurable_const
  have hind_meas_x : ∀ z, Measurable (fun x ↦ indN x z) := fun z ↦
    Measurable.ite
      (isOpen_lt (continuous_const.dist (continuous_annulusChainPt x₀ r₁ ρ₁ N N))
        continuous_const).measurableSet
      measurable_const measurable_const
  have hfz_meas : Measurable (fun z ↦ ENNReal.ofReal ((f z - m₁) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hf_meas.sub measurable_const).pow_const 2)
  have hswap : ∫⁻ x in A, ∫⁻ z in Metric.ball x₀ r₁,
        indN x z * ENNReal.ofReal ((f z - m₁) ^ 2) =
      ∫⁻ z in Metric.ball x₀ r₁, (∫⁻ x in A, indN x z) * ENNReal.ofReal ((f z - m₁) ^ 2) := by
    rw [lintegral_lintegral_swap (hind_meas.mul (hfz_meas.comp measurable_snd)).aemeasurable]
    exact lintegral_congr fun z ↦ lintegral_mul_const _ (hind_meas_x z)
  have hind_le : ∀ z, ∫⁻ x in A, indN x z ≤ ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) := fun z ↦ by
    have hset_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) |
        dist z (annulusChainPt x₀ r₁ ρ₁ N N x) < 1 / 8} :=
      (isOpen_lt (continuous_const.dist (continuous_annulusChainPt x₀ r₁ ρ₁ N N))
        continuous_const).measurableSet
    have heq : ∫⁻ x in A, indN x z ≤
        volume {x : EuclideanSpace ℝ (Fin d) | dist z (annulusChainPt x₀ r₁ ρ₁ N N x) < 1 / 8} := by
      rw [← lintegral_indicator_one hset_meas]
      refine (lintegral_mono_set (subset_univ A)).trans_eq ?_
      rw [Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [indN]; simp [Set.indicator]
    exact heq.trans (annulusChain_preimage_le x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_pos le_rfl z)
  have hint_r1 : IntegrableOn (fun z ↦ (f z - m₁) ^ 2) (Metric.ball x₀ r₁) volume := by
    have hrev : (fun z ↦ (f z - m₁) ^ 2) = fun z ↦ (m₁ - f z) ^ 2 := by ext z; ring
    rw [hrev]
    exact integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hf_meas
      (hf2.mono_set (Metric.ball_subset_ball hr₁ρ₁.le)) m₁
  calc ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 *
          ((V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z) - m₁) ^ 2)
      ≤ ∫⁻ x in A, ENNReal.ofReal V_sm⁻¹ *
          ∫⁻ z in Metric.ball x₀ r₁, indN x z * ENNReal.ofReal ((f z - m₁) ^ 2) :=
        setLIntegral_mono' hA_meas hpt2
    _ = ENNReal.ofReal V_sm⁻¹ *
          ∫⁻ z in Metric.ball x₀ r₁, (∫⁻ x in A, indN x z) * ENNReal.ofReal ((f z - m₁) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal V_sm⁻¹ *
          ∫⁻ z in Metric.ball x₀ r₁, ENNReal.ofReal ((4 : ℝ) ^ d * V_sm) *
            ENNReal.ofReal ((f z - m₁) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right (hind_le z) zero_le) zero_le
    _ = ENNReal.ofReal ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le),
          show V_sm⁻¹ * ((4 : ℝ) ^ d * V_sm) = (4 : ℝ) ^ d by field_simp [hV_sm.ne'],
          ← ofReal_integral_eq_lintegral_ofReal hint_r1 (ae_of_all _ fun _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]

/-- Large-radius ($\beta \neq 0$, $\rho_1 > 1/2$) weighted radial-cutoff Poincaré inequality via
the inward radial chain from the annulus into $B(x_0, r_1)$ plus the ball Poincaré inequality on
$B(x_0, r_1)$. -/
private lemma weighted_poincare_large_radius {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h C_P : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (hβ0 : β ≠ 0) (hC_P : 0 < C_P)
    (hP : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
        v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r) →
        IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume →
        ∫ x in Metric.ball x₀ r,
          (v x - (volume.real (Metric.ball x₀ r))⁻¹ * ∫ y in Metric.ball x₀ r, v y) ^ 2 ≤
          C_P * stableLikeScale β α r *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ}
    (hρ₁ : 1 / 2 < ρ₁) (hr₁_lo : ρ₁ / 2 ≤ r₁) (hr₁ρ₁ : r₁ < ρ₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume)
    (hE_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (jphRadialCut x₀ r₁ ρ₁ q.1 ^ 2) (jphRadialCut x₀ r₁ ρ₁ q.2 ^ 2) *
          (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume)) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let η := jphRadialCut x₀ r₁ ρ₁
    let W_vol := ∫ x in Metric.ball x₀ ρ₁, η x ^ 2
    let W_η := W_vol⁻¹ * ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * f x
    ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - W_η) ^ 2 ≤
      ((1 + 2 * (4 : ℝ) ^ d) * C_P + 128 * L₃ * (4 : ℝ) ^ d / V_sm) *
        stableLikeScale β α ρ₁ *
        ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
  intro V_sm η W_vol W_η
  have hρ₀ : 0 < ρ₁ := by linarith
  have hr₁ : 0 < r₁ := by linarith
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hV_sm : 0 < V_sm := volume_real_ball_eighth_pos d
  have hB_fin : volume (Metric.ball x₀ ρ₁) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hη_meas : Measurable η := (lipschitzWith_radialCutoff x₀ hr₁ρ₁).continuous.measurable
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦ by
    have hb := radialCutoff_bounds x₀ r₁ ρ₁ x
    exact ⟨sq_nonneg _, by nlinarith [hb.1, hb.2]⟩
  have hf1 : IntegrableOn f (Metric.ball x₀ ρ₁) volume :=
    integrableOn_of_sq_integrableOn hB_fin hf_meas hf2
  have hη2_int : IntegrableOn (fun x ↦ η x ^ 2) (Metric.ball x₀ ρ₁) volume :=
    (integrableOn_const hB_fin (C := (1 : ℝ))).mono' (hη_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hη2_bd x).1]; exact (hη2_bd x).2)
  have hη2f_int : IntegrableOn (fun x ↦ η x ^ 2 * f x) (Metric.ball x₀ ρ₁) volume :=
    hf1.norm.mono' ((hη_meas.pow_const 2).mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hη2_bd x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη2_bd x).2)
  have hη2f2_int : IntegrableOn (fun x ↦ η x ^ 2 * f x ^ 2) (Metric.ball x₀ ρ₁) volume :=
    hf2.mono' ((hη_meas.pow_const 2).mul (hf_meas.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hη2_bd x).1 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2)
  have hW_pos : 0 < W_vol := by
    have hvol_pos : 0 < volume.real (Metric.ball x₀ r₁) := by
      rw [volume_real_ball_eq d x₀ hr₁]; have := volume_real_unitBall_pos d; positivity
    have h1 : volume.real (Metric.ball x₀ r₁) ≤ ∫ x in Metric.ball x₀ r₁, η x ^ 2 := by
      rw [show volume.real (Metric.ball x₀ r₁) = ∫ _ in Metric.ball x₀ r₁, (1 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, mul_one]]
      exact setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (hη2_int.mono_set (Metric.ball_subset_ball hr₁ρ₁.le))
        Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        dsimp only [η]
        rw [radialCutoff_eq_one hr₁ρ₁ hx.le, one_pow]
    have h2 : ∫ x in Metric.ball x₀ r₁, η x ^ 2 ≤ W_vol :=
      setIntegral_mono_set hη2_int (ae_of_all _ fun x ↦ (hη2_bd x).1)
        (Metric.ball_subset_ball hr₁ρ₁.le).eventuallySubset
    linarith
  let m₁ : ℝ := (volume.real (Metric.ball x₀ r₁))⁻¹ * ∫ y in Metric.ball x₀ r₁, f y
  let E_w : ℝ := ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
    min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
      stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
  have hE_nn : 0 ≤ E_w :=
    setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      fun q _ ↦ mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2)
  have hvar_le : ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - W_η) ^ 2 ≤
      ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - m₁) ^ 2 :=
    weighted_variance_le_center hη2_int hη2f_int hη2f2_int hW_pos m₁
  have hinner_dom : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r₁) := by
    refine ⟨hf_meas, ?_⟩
    have hsub := hE_int.mono_set
      (Set.prod_mono (Metric.ball_subset_ball hr₁ρ₁.le) (Metric.ball_subset_ball hr₁ρ₁.le))
    refine hsub.congr_fun (fun q hq ↦ ?_)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
    have h1 : jphRadialCut x₀ r₁ ρ₁ q.1 = 1 := radialCutoff_eq_one hr₁ρ₁
      (by have := hq.1; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le)
    have h2 : jphRadialCut x₀ r₁ ρ₁ q.2 = 1 := radialCutoff_eq_one hr₁ρ₁
      (by have := hq.2; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le)
    simp only [h1, h2, one_pow, min_self, one_mul]
  have hform_le : nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r₁) f f ≤ E_w := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hinner_dom hinner_dom]
    have hEq : ∫ q in Metric.ball x₀ r₁ ×ˢ Metric.ball x₀ r₁,
        (f q.1 - f q.2) * (f q.1 - f q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
          ∂(volume.prod volume) =
        ∫ q in Metric.ball x₀ r₁ ×ˢ Metric.ball x₀ r₁,
          min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_congr_fun
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q hq ↦ by
        have h1 : η q.1 = 1 := radialCutoff_eq_one hr₁ρ₁
          (by have := hq.1; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le)
        have h2 : η q.2 = 1 := radialCutoff_eq_one hr₁ρ₁
          (by have := hq.2; rw [Metric.mem_ball, dist_eq_norm] at this; exact this.le)
        simp only [h1, h2, min_self, one_mul, sq]
    rw [hEq]
    exact setIntegral_mono_set hE_int
      (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)) (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2))
      (Set.prod_mono (Metric.ball_subset_ball hr₁ρ₁.le)
        (Metric.ball_subset_ball hr₁ρ₁.le)).eventuallySubset
  have hinner_poinc : ∫ x in Metric.ball x₀ r₁, (f x - m₁) ^ 2 ≤
      C_P * stableLikeScale β α ρ₁ * E_w := by
    have h1 := hP x₀ hr₁ hinner_dom (hf2.mono_set (Metric.ball_subset_ball hr₁ρ₁.le))
    have hsc := stableLikeScale_mono β hadm.alpha_pos hr₁ρ₁.le
    have hE_r1_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff (Metric.ball x₀ r₁) f
    calc ∫ x in Metric.ball x₀ r₁, (f x - m₁) ^ 2
        ≤ C_P * stableLikeScale β α r₁ *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r₁) f f := h1
      _ ≤ C_P * stableLikeScale β α ρ₁ * E_w :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsc hC_P.le) hform_le hE_r1_nn
            (mul_nonneg hC_P.le (stableLikeScale_nonneg β α ρ₁))
  let A := Metric.ball x₀ ρ₁ \ Metric.ball x₀ r₁
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hsplit_int : IntegrableOn (fun x ↦ η x ^ 2 * (f x - m₁) ^ 2) (Metric.ball x₀ ρ₁) volume := by
    have hfn : (fun x ↦ η x ^ 2 * (f x - m₁) ^ 2) =
        fun x ↦ (η x ^ 2 * f x ^ 2 - (2 * m₁) * (η x ^ 2 * f x)) + m₁ ^ 2 * η x ^ 2 := by
      ext x; ring
    rw [hfn]
    exact (hη2f2_int.sub (hη2f_int.const_mul _)).add (hη2_int.const_mul _)
  have hsplit : ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - m₁) ^ 2 =
      (∫ x in Metric.ball x₀ r₁, (f x - m₁) ^ 2) +
        ∫ x in A, η x ^ 2 * (f x - m₁) ^ 2 := by
    have hunion : Metric.ball x₀ ρ₁ = Metric.ball x₀ r₁ ∪ A :=
      (union_sdiff_cancel (Metric.ball_subset_ball hr₁ρ₁.le)).symm
    have hdisj : Disjoint (Metric.ball x₀ r₁) A := disjoint_sdiff_self_right
    rw [hunion, setIntegral_union hdisj hA_meas
      (hsplit_int.mono_set (Metric.ball_subset_ball hr₁ρ₁.le)) (hsplit_int.mono_set sdiff_subset)]
    congr 1
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      dsimp only [η]
      rw [radialCutoff_eq_one hr₁ρ₁ hx.le, one_pow, one_mul]
  let N : ℕ := Nat.ceil (4 * ρ₁)
  have hN_ge : 4 * ρ₁ ≤ (N : ℝ) := Nat.le_ceil (4 * ρ₁)
  have hN_lt : (N : ℝ) < 4 * ρ₁ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_pos : 0 < N := Nat.cast_pos (α := ℝ).mp (by linarith)
  let avgN : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    V_sm⁻¹ * ∫ z in Metric.ball (annulusChainPt x₀ r₁ ρ₁ N N x) (1 / 8), f z
  have hterm1 := annulus_chain_tail_lintegral hadm hκ x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_ge hf_meas hf2 hE_int
  have hterm2 := annulus_last_ball_lintegral x₀ hρ₁ hr₁_lo hr₁ρ₁ hN_pos hf_meas hf2 m₁
  have hann_le : ∫ x in A, η x ^ 2 * (f x - m₁) ^ 2 ≤
      2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) +
        2 * ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2) := by
    have havg_meas : Measurable avgN := measurable_annulusChain_avg x₀ r₁ ρ₁ N N hf_meas
    have hlint : ENNReal.ofReal (∫ x in A, η x ^ 2 * (f x - m₁) ^ 2) ≤
        ENNReal.ofReal (2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) +
          2 * ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hsplit_int.mono_set sdiff_subset)
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hpt_add : ∀ x, ENNReal.ofReal (η x ^ 2 * (f x - m₁) ^ 2) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (η x ^ 2 * (f x - avgN x) ^ 2) +
            ENNReal.ofReal 2 * ENNReal.ofReal (η x ^ 2 * (avgN x - m₁) ^ 2) := fun x ↦ by
        rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq2 : (f x - m₁) ^ 2 ≤ 2 * (f x - avgN x) ^ 2 + 2 * (avgN x - m₁) ^ 2 := by
          nlinarith [sq_nonneg ((f x - avgN x) - (avgN x - m₁))]
        nlinarith [sq_nonneg (η x)]
      have hm1 : Measurable (fun x ↦ ENNReal.ofReal (η x ^ 2 * (f x - avgN x) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          ((hη_meas.pow_const 2).mul ((hf_meas.sub havg_meas).pow_const 2))
      calc ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (f x - m₁) ^ 2)
          ≤ ∫⁻ x in A,
              (ENNReal.ofReal 2 * ENNReal.ofReal (η x ^ 2 * (f x - avgN x) ^ 2) +
                ENNReal.ofReal 2 * ENNReal.ofReal (η x ^ 2 * (avgN x - m₁) ^ 2)) :=
            lintegral_mono hpt_add
        _ = (ENNReal.ofReal 2 * ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (f x - avgN x) ^ 2)) +
              ENNReal.ofReal 2 * ∫⁻ x in A, ENNReal.ofReal (η x ^ 2 * (avgN x - m₁) ^ 2) := by
            rw [lintegral_add_left (hm1.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal 2 *
              ENNReal.ofReal (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) +
              ENNReal.ofReal 2 *
                ENNReal.ofReal ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (a := ENNReal.ofReal 2) hterm1 zero_le)
              (mul_le_mul_of_nonneg_left (a := ENNReal.ofReal 2) hterm2 zero_le)
        _ = ENNReal.ofReal (2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) +
              2 * ((4 : ℝ) ^ d * ∫ z in Metric.ball x₀ r₁, (f z - m₁) ^ 2)) := by
            rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity)
                (mul_nonneg zero_le_two (mul_nonneg (by positivity)
                  (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)))]
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity)
      (mul_nonneg zero_le_two (mul_nonneg (by positivity)
        (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _))))).mp hlint
  have hN1_sq : 2 * ((N : ℝ) + 1) ^ 2 ≤ 128 * stableLikeScale β α ρ₁ := by
    have h1 : (N : ℝ) + 1 < 8 * ρ₁ := by linarith
    have h2 : ((N : ℝ) + 1) ^ 2 ≤ 64 * ρ₁ ^ 2 := by nlinarith
    have h3 := sq_le_stableLikeScale_of_ne_zero hβ0 hadm.alpha_lt_two hρ₀
    linarith
  have h128 : 2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) ≤
      (128 * L₃ * (4 : ℝ) ^ d / V_sm) * stableLikeScale β α ρ₁ * E_w := by
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    have h := mul_le_mul_of_nonneg_right hN1_sq
      (mul_nonneg (div_nonneg (mul_nonneg hL₃.le h4nn) hV_sm.le) hE_nn)
    linarith [show 2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) =
        2 * ((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm * E_w) by ring,
      show (128 * L₃ * (4 : ℝ) ^ d / V_sm) * stableLikeScale β α ρ₁ * E_w =
        128 * stableLikeScale β α ρ₁ * (L₃ * (4 : ℝ) ^ d / V_sm * E_w) by ring]
  calc ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - W_η) ^ 2
      ≤ (∫ x in Metric.ball x₀ r₁, (f x - m₁) ^ 2) +
          ∫ x in A, η x ^ 2 * (f x - m₁) ^ 2 := hvar_le.trans_eq hsplit
    _ ≤ (1 + 2 * (4 : ℝ) ^ d) * (∫ x in Metric.ball x₀ r₁, (f x - m₁) ^ 2) +
          2 * (((N : ℝ) + 1) ^ 2 * (L₃ * (4 : ℝ) ^ d / V_sm) * E_w) := by linarith [hann_le]
    _ ≤ (1 + 2 * (4 : ℝ) ^ d) * (C_P * stableLikeScale β α ρ₁ * E_w) +
          (128 * L₃ * (4 : ℝ) ^ d / V_sm) * stableLikeScale β α ρ₁ * E_w :=
        add_le_add (mul_le_mul_of_nonneg_left hinner_poinc (by positivity)) h128
    _ = ((1 + 2 * (4 : ℝ) ^ d) * C_P + 128 * L₃ * (4 : ℝ) ^ d / V_sm) *
          stableLikeScale β α ρ₁ * E_w := by ring

/-- **Scale-invariant weighted radial-cutoff Poincaré inequality**: there exists
$C_{\mathrm{WP}} > 0$ depending only on `hadm` such that for every ball $B(x_0, \rho_1)$ and inner
radius $r_1 \in [\rho_1/2, \rho_1)$, with $\eta = \mathrm{jphRadialCut}\,x_0\,r_1\,\rho_1$ and
weighted average $W_\eta = (\int_{B_{\rho_1}} \eta^2)^{-1} \int_{B_{\rho_1}} \eta^2 f$,
$$\int_{B_{\rho_1}} \eta^2 (f - W_\eta)^2\,dx \le C_{\mathrm{WP}}\,\Phi_{\beta, \alpha}(\rho_1)
  \iint_{B_{\rho_1}^2} \min(\eta(x)^2, \eta(y)^2)\,(f(x) - f(y))^2\,J(x, y).$$ -/
theorem exists_weighted_radialCutoff_poincare {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_WP > (0 : ℝ),
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ ρ₁ : ℝ},
        0 < ρ₁ → ρ₁ / 2 ≤ r₁ → r₁ < ρ₁ →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable f →
          IntegrableOn (fun x ↦ f x ^ 2) (Metric.ball x₀ ρ₁) volume →
          let η := jphRadialCut x₀ r₁ ρ₁
          IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ q.1 q.2)
            (Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁) (volume.prod volume) →
          let W_vol := ∫ x in Metric.ball x₀ ρ₁, η x ^ 2
          let W_η := W_vol⁻¹ * ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * f x
          ∫ x in Metric.ball x₀ ρ₁, η x ^ 2 * (f x - W_η) ^ 2 ≤
            C_WP * stableLikeScale β α ρ₁ *
              ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
                min (η q.1 ^ 2) (η q.2 ^ 2) * (f q.1 - f q.2) ^ 2 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  by_cases hβ0 : β = 0
  · subst hβ0
    obtain ⟨c₀, hc₀, hlow⟩ := exists_stableLikeJumpKernel_global_lower_zero hadm
    refine ⟨(2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α), by positivity,
      fun x₀ {r₁ ρ₁} hρ₁ hr₁_lo hr₁ρ₁ {f} hf_meas hf2 hE_int ↦ ?_⟩
    dsimp only
    have hsc : stableLikeScale 0 α ρ₁ = ρ₁ ^ α := by
      simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hρ₁]
    rw [hsc]
    exact weighted_poincare_direct hadm hc₀ x₀ hρ₁ hr₁_lo hr₁ρ₁
      (fun x _ y _ hxy ↦ hlow x y hxy) hf_meas hf2 hE_int
  · obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
    obtain ⟨C_P, hC_P, hP⟩ := exists_ball_poincare hadm
    have hL₃ : 0 < L₃ := hκ.L₃_pos
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    have hV_sm : 0 < V_sm := by
      rw [show V_sm = (1 / 8 : ℝ) ^ d * V₁ from volume_real_ball_eq d 0 (by norm_num)]; positivity
    let C_sm := (2 * L₃⁻¹ * V₁)⁻¹ * (2 : ℝ) ^ (2 * (d : ℝ) + α)
    let C_lg := (1 + 2 * (4 : ℝ) ^ d) * C_P + 128 * L₃ * (4 : ℝ) ^ d / V_sm
    refine ⟨max C_sm C_lg, lt_of_lt_of_le (by positivity) (le_max_left _ _),
      fun x₀ {r₁ ρ₁} hρ₁ hr₁_lo hr₁ρ₁ {f} hf_meas hf2 hE_int ↦ ?_⟩
    dsimp only
    have hE_nn : 0 ≤ ∫ q in Metric.ball x₀ ρ₁ ×ˢ Metric.ball x₀ ρ₁,
        min (jphRadialCut x₀ r₁ ρ₁ q.1 ^ 2) (jphRadialCut x₀ r₁ ρ₁ q.2 ^ 2) *
          (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
        fun q _ ↦ mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff q.1 q.2)
    have hsc_nn : 0 ≤ stableLikeScale β α ρ₁ := stableLikeScale_nonneg β α ρ₁
    by_cases hρ_half : ρ₁ ≤ 1 / 2
    · have hsc : stableLikeScale β α ρ₁ = ρ₁ ^ α := by
        simp [stableLikeScale_def, not_le.mpr hρ₁, (by linarith : ρ₁ ≤ 1)]
      have hlow : ∀ x ∈ Metric.ball x₀ ρ₁, ∀ y ∈ Metric.ball x₀ ρ₁, x ≠ y →
          L₃⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y := by
        intro x hx y hy hxy
        rw [Metric.mem_ball, dist_eq_norm] at hx hy
        have hle : ‖x - y‖ ≤ 1 := by
          have : x - y = (x - x₀) - (y - x₀) := by abel
          rw [this]; linarith [norm_sub_le (x - x₀) (y - x₀)]
        exact stableLikeJumpKernel_ge_of_dist_le_one hadm.hasTemperingProfile hκ
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hle
      have h1 := weighted_poincare_direct hadm (inv_pos.mpr hL₃) x₀ hρ₁ hr₁_lo hr₁ρ₁ hlow
        hf_meas hf2 hE_int
      rw [← hsc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsc_nn) hE_nn)
    · push Not at hρ_half
      have h1 := weighted_poincare_large_radius hadm hκ hβ0 hC_P hP x₀ hρ_half hr₁_lo hr₁ρ₁
        hf_meas hf2 hE_int
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hsc_nn) hE_nn)

end WeightedRadialPoincare

end ProbabilityTheory
