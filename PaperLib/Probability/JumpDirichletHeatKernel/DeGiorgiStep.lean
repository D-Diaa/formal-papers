module

public import PaperLib.Probability.JumpDirichletHeatKernel.DeGiorgiCaccioppoli
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashSobolev
public import PaperLib.Probability.JumpDirichletHeatKernel.ParabolicCylinder

/-!
# Parabolic Sobolev Energy Wrapper and Shifted De Giorgi Step

Provides two core analytical ingredients for parabolic De Giorgi–Moser iteration:
* `ProbabilityTheory.parabolic_sobolev_of_energy_bound`: converts a space-time energy estimate
  for $g = \eta f$ on $[t_1, t_2] \times B(x_0, r')$ directly into the normalized
  $L^{2(1+\gamma)}$ bound on $[t_1, t_2] \times B(x_0, r)$ via `exists_parabolic_sobolev`.
* `ProbabilityTheory.degiorgi_one_step`: executes one geometric truncation step
  $Y_{n+1} \le C_0 B^n Y_n^{1+\gamma}$ of the shifted De Giorgi iteration on
  `harnackCylinderMinus gp` using `caccioppoli_shifted_degiorgi` and
  `parabolic_sobolev_of_energy_bound`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Reusable Parabolic Sobolev Energy-to-$L^{2\theta}$ Wrapper -/

section SobolevEnergyWrapper

/-- Converts uniform $L^\infty_t L^2_x$ and $L^1_t \mathcal{E}$ energy bounds for
$g(t, x) = \eta(x) f(t, x)$ ($\eta = \mathrm{jphRadialCut}\,x_0\,r\,r'$) into the normalized
$L^{2(1+\gamma)}$ bound on $[t_1, t_2] \times B(x_0, r)$ for general radius bounds
$0 < R_{\mathrm{lo}} \le r' \le R_{\mathrm{hi}} \le R$ and time span $t_2 - t_1 \le L_t \tau$. -/
theorem parabolic_sobolev_of_energy_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψp κ)
    {C_PS : ℝ} (hC_PS : 0 < C_PS)
    (hPS : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r a b E_sup M : ℝ},
      0 < r → a < b → 0 ≤ E_sup → 0 ≤ M →
      ∀ {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Icc a b,
          w t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r))) →
        (∀ t ∈ Icc a b, ∀ x, |w t x| ≤ M) →
        (∀ t ∈ Icc a b, ∀ x, x ∉ Metric.ball x₀ r → w t x = 0) →
        (∀ t ∈ Icc a b,
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2 ≤ E_sup) →
        IntegrableOn (fun t ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))))
          (Icc a b) volume →
        IntegrableOn (fun t ↦
          stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2)
          (Icc a b) volume →
        ∫ t in Icc a b, (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))) ≤
          C_PS * E_sup ^ ((α / 2) / (d : ℝ)) *
            ∫ t in Icc a b,
              (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
                nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2))
    {x₀ : EuclideanSpace ℝ (Fin d)} {R r r' R_lo R_hi L_t t₁ t₂ RHS M : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrr' : r < r')
    (hRlo : 0 < R_lo) (hRlo_r' : R_lo ≤ r') (hr'_Rhi : r' ≤ R_hi) (hRhi_R : R_hi ≤ R)
    (ht₁₂ : t₁ < t₂) (hLt : 0 < L_t) (hlen : t₂ - t₁ ≤ L_t * stableLikeScale β α R)
    (hRHS : 0 ≤ RHS) (hM : 0 ≤ M)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Metric.ball x₀ r', 0 ≤ f t x)
    (hf_le : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Metric.ball x₀ r', f t x ≤ M)
    (hf_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.1 q.2)
      (Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r'))
    (hg_dom : ∀ t ∈ Icc t₁ t₂,
      (fun x ↦ jphRadialCut x₀ r r' x * f t x) ∈
        nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r')))
    (hE_int : IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
        (fun x ↦ jphRadialCut x₀ r r' x * f t x)
        (fun x ↦ jphRadialCut x₀ r r' x * f t x)) (Icc t₁ t₂) volume)
    (hL2_bd : ∀ t ∈ Icc t₁ t₂,
      ∫ x in Metric.ball x₀ r', (jphRadialCut x₀ r r' x * f t x) ^ 2 ≤ RHS)
    (hE_bd : ∫ t in Icc t₁ t₂,
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
        (fun x ↦ jphRadialCut x₀ r r' x * f t x)
        (fun x ↦ jphRadialCut x₀ r r' x * f t x) ≤ RHS) :
    let τ : ℝ := stableLikeScale β α R
    let γ : ℝ := (α / 2) / (d : ℝ)
    (τ * volume.real (Metric.ball x₀ R_hi))⁻¹ *
        ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r, f t x ^ (2 * (1 + γ)) ≤
      (1 + L_t) * C_PS *
        ((R_hi / R_lo) ^ d * ((volume.real (Metric.ball x₀ R_hi))⁻¹ * RHS)) ^ (1 + γ) := by
  intro τ γ
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    have := hadm.nontrivial_space; subst h0
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) (by linarith)
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hr'_pos : 0 < r' := hr.trans hrr'
  have hRhi_pos : 0 < R_hi := hr'_pos.trans_le hr'_Rhi
  have hvol_r'_pos : 0 < volume.real (Metric.ball x₀ r') := by
    rw [volume_real_ball_eq d x₀ hr'_pos]
    exact mul_pos (pow_pos hr'_pos d) (volume_real_unitBall_pos d)
  have hvol_Rhi_pos : 0 < volume.real (Metric.ball x₀ R_hi) := by
    rw [volume_real_ball_eq d x₀ hRhi_pos]
    exact mul_pos (pow_pos hRhi_pos d) (volume_real_unitBall_pos d)
  have hvol_r'_le : volume.real (Metric.ball x₀ r') ≤ volume.real (Metric.ball x₀ R_hi) :=
    measureReal_mono (Metric.ball_subset_ball hr'_Rhi) measure_ball_lt_top.ne
  have hvol_Rhi_le : volume.real (Metric.ball x₀ R_hi) ≤
      (R_hi / R_lo) ^ d * volume.real (Metric.ball x₀ r') := by
    rw [volume_real_ball_eq d x₀ hRhi_pos, volume_real_ball_eq d x₀ hr'_pos]
    have hrad : R_hi ≤ (R_hi / R_lo) * r' := by
      calc R_hi = (R_hi / R_lo) * R_lo := by field_simp [hRlo.ne']
        _ ≤ (R_hi / R_lo) * r' := mul_le_mul_of_nonneg_left hRlo_r' (div_nonneg hRhi_pos.le hRlo.le)
    have h1 : R_hi ^ d ≤ (R_hi / R_lo) ^ d * r' ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hRhi_pos.le hrad d
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (volume_real_unitBall_pos d).le
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * f t x
  have hη_lip := lipschitzWith_radialCutoff x₀ hrr'
  have hη_bd := radialCutoff_bounds x₀ r r'
  have hg_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2)
      (Icc t₁ t₂ ×ˢ Metric.closedBall x₀ r') :=
    ((hη_lip.continuous.comp continuous_snd).continuousOn).mul hf_cont
  have hg_pow_int := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ |g t x| ^ (2 * (1 + γ)))
    ((continuous_abs.comp_continuousOn hg_cont).rpow_const fun _ _ ↦ Or.inr (by positivity))
  have hg_sq_int := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ g t x ^ 2) (hg_cont.pow 2)
  have hf_r_pow_int := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ f t x ^ (2 * (1 + γ)))
    ((hf_cont.mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall hrr'.le))).rpow_const fun _ _ ↦ Or.inr (by positivity))
  have hg_zero : ∀ t ∈ Icc t₁ t₂, ∀ x, x ∉ Metric.ball x₀ r' → g t x = 0 := fun _ _ x hx ↦ by
    dsimp only [g, η]
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    rw [radialCutoff_eq_zero hrr' hx, zero_mul]
  have hg_bd_M : ∀ t ∈ Icc t₁ t₂, ∀ x, |g t x| ≤ M := fun t ht' x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r'
    · rw [abs_of_nonneg (mul_nonneg (hη_bd x).1 (hf_nn t ht' x hx))]
      exact (mul_le_of_le_one_left (hf_nn t ht' x hx) (hη_bd x).2).trans (hf_le t ht' x hx)
    · rw [hg_zero t ht' x hx, abs_zero]; exact hM
  have hEsup_bd : ∀ t ∈ Icc t₁ t₂,
      (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g t x ^ 2 ≤
        (volume.real (Metric.ball x₀ r'))⁻¹ * RHS := fun t ht' ↦
    mul_le_mul_of_nonneg_left (hL2_bd t ht') (inv_nonneg.mpr hvol_r'_pos.le)
  have hps := hPS x₀ hr'_pos ht₁₂ (mul_nonneg (inv_nonneg.mpr hvol_r'_pos.le) hRHS) hM
    (w := g) hg_dom hg_bd_M hg_zero hEsup_bd (hg_pow_int.2.1.const_mul _)
    ((hE_int.const_mul _).add (hg_sq_int.2.1.const_mul _))
  have hL2_tot : ∫ t in Icc t₁ t₂,
      (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g t x ^ 2 ≤
        L_t * τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) := by
    have hle := setIntegral_mono_on (hg_sq_int.2.1.const_mul _) (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Icc hEsup_bd
    have hvol_Icc : volume.real (Icc t₁ t₂) = t₂ - t₁ := by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁₂.le)]
    rw [setIntegral_const, smul_eq_mul, hvol_Icc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hlen
      (mul_nonneg (inv_nonneg.mpr hvol_r'_pos.le) hRHS))
  have hΦr'_le : stableLikeScale β α r' ≤ τ :=
    stableLikeScale_le_of_le β hα₀ hα₂ hr'_pos (hr'_Rhi.trans hRhi_R)
  have hps_rhs : ∫ t in Icc t₁ t₂,
      (stableLikeScale β α r' * (volume.real (Metric.ball x₀ r'))⁻¹ *
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) +
      (volume.real (Metric.ball x₀ r'))⁻¹ * ∫ x in Metric.ball x₀ r', g t x ^ 2) ≤
      (1 + L_t) * τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) := by
    rw [integral_add (hE_int.const_mul _) (hg_sq_int.2.1.const_mul _), integral_const_mul]
    have hE_nn : 0 ≤ ∫ t in Icc t₁ t₂,
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff _ _
    have hterm1 : stableLikeScale β α r' * (volume.real (Metric.ball x₀ r'))⁻¹ *
        (∫ t in Icc t₁ t₂, nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (g t) (g t)) ≤ τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) := by
      calc stableLikeScale β α r' * (volume.real (Metric.ball x₀ r'))⁻¹ *
            (∫ t in Icc t₁ t₂, nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
              (g t) (g t))
          ≤ τ * (volume.real (Metric.ball x₀ r'))⁻¹ * RHS :=
            mul_le_mul (mul_le_mul_of_nonneg_right hΦr'_le (inv_nonneg.mpr hvol_r'_pos.le))
              hE_bd hE_nn (mul_nonneg hτ_pos.le (inv_nonneg.mpr hvol_r'_pos.le))
        _ = τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) := by ring
    linarith [show (1 + L_t) * τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) =
      τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) +
        L_t * τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) by ring]
  have hlhs_le : (τ * volume.real (Metric.ball x₀ R_hi))⁻¹ *
      ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r, f t x ^ (2 * (1 + γ)) ≤
      τ⁻¹ * ∫ t in Icc t₁ t₂, (volume.real (Metric.ball x₀ r'))⁻¹ *
        ∫ x in Metric.ball x₀ r', |g t x| ^ (2 * (1 + γ)) := by
    rw [mul_inv, mul_assoc, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hτ_pos.le)
    refine setIntegral_mono_on (hf_r_pow_int.2.1.const_mul _) (hg_pow_int.2.1.const_mul _)
      measurableSet_Icc fun t ht' ↦ ?_
    refine mul_le_mul (inv_anti₀ hvol_r'_pos hvol_r'_le) ?_
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x hx ↦
        Real.rpow_nonneg (hf_nn t ht' x (Metric.ball_subset_ball hrr'.le hx)) _)
      (inv_nonneg.mpr hvol_r'_pos.le)
    have hsub := setIntegral_mono_set (hg_pow_int.2.2 t ht')
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Metric.ball_subset_ball hrr'.le).eventuallySubset
    refine le_trans (le_of_eq (setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun x hx ↦ ?_)) hsub
    have hη1 : η x = 1 := radialCutoff_eq_one hrr'
      (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le)
    dsimp only [g]
    rw [hη1, one_mul, abs_of_nonneg (hf_nn t ht' x (Metric.ball_subset_ball hrr'.le hx))]
  have hinv_vol : (volume.real (Metric.ball x₀ r'))⁻¹ ≤
      (R_hi / R_lo) ^ d * (volume.real (Metric.ball x₀ R_hi))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hvol_r'_pos]
    have h1 := mul_le_mul_of_nonneg_right hvol_Rhi_le (inv_nonneg.mpr hvol_Rhi_pos.le)
    rw [mul_inv_cancel₀ hvol_Rhi_pos.ne'] at h1
    linarith [show (R_hi / R_lo) ^ d * (volume.real (Metric.ball x₀ R_hi))⁻¹ *
      volume.real (Metric.ball x₀ r') =
      (R_hi / R_lo) ^ d * volume.real (Metric.ball x₀ r') *
        (volume.real (Metric.ball x₀ R_hi))⁻¹ by ring]
  have hE_rpow : ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) ^ γ *
      ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) =
      ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) ^ (1 + γ) := by
    rcases eq_or_lt_of_le (mul_nonneg (inv_nonneg.mpr hvol_r'_pos.le) hRHS) with h0 | hp
    · rw [← h0, Real.zero_rpow hγ_pos.ne', Real.zero_rpow (by linarith), zero_mul]
    · rw [Real.rpow_add hp, Real.rpow_one, mul_comm]
  calc (τ * volume.real (Metric.ball x₀ R_hi))⁻¹ *
        ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r, f t x ^ (2 * (1 + γ))
      ≤ τ⁻¹ * (C_PS * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) ^ γ *
          ((1 + L_t) * τ * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS))) :=
        hlhs_le.trans (mul_le_mul_of_nonneg_left
          (hps.trans (mul_le_mul_of_nonneg_left hps_rhs
            (mul_nonneg hC_PS.le (Real.rpow_nonneg (by positivity) _))))
          (inv_nonneg.mpr hτ_pos.le))
    _ = (1 + L_t) * C_PS * (((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) ^ γ *
          ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS)) := by
        field_simp [hτ_pos.ne']
    _ = (1 + L_t) * C_PS * ((volume.real (Metric.ball x₀ r'))⁻¹ * RHS) ^ (1 + γ) := by
        rw [hE_rpow]
    _ ≤ (1 + L_t) * C_PS *
          ((R_hi / R_lo) ^ d * ((volume.real (Metric.ball x₀ R_hi))⁻¹ * RHS)) ^ (1 + γ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hvol_r'_pos.le) hRHS) ?_ (by positivity)) (by positivity)
        calc (volume.real (Metric.ball x₀ r'))⁻¹ * RHS
            ≤ ((R_hi / R_lo) ^ d * (volume.real (Metric.ball x₀ R_hi))⁻¹) * RHS :=
              mul_le_mul_of_nonneg_right hinv_vol hRHS
          _ = (R_hi / R_lo) ^ d * ((volume.real (Metric.ball x₀ R_hi))⁻¹ * RHS) := by ring

end SobolevEnergyWrapper

/-! ### 2. Pointwise Truncation Inequalities and Shifted De Giorgi Step -/

section DeGiorgiOneStep

private lemma max_sub_sq_le_mid_rpow {Δ γ : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ) (u k : ℝ) :
    max (u - (k + Δ)) 0 ^ 2 ≤
      (2 / Δ) ^ (2 * γ) * max (u - (k + Δ / 2)) 0 ^ (2 * (1 + γ)) := by
  by_cases h : u ≤ k + Δ
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (le_max_right _ _) _)
  · push Not at h
    set a : ℝ := u - (k + Δ)
    set b : ℝ := u - (k + Δ / 2)
    have ha_pos : 0 < a := sub_pos.mpr h
    have hb_eq : b = a + Δ / 2 := by dsimp only [a, b]; ring
    have hb_pos : 0 < b := by linarith
    rw [max_eq_left ha_pos.le, max_eq_left hb_pos.le]
    have h1 : (1 : ℝ) ≤ (2 / Δ) * b := by
      have hΔ1 : (2 / Δ) * (Δ / 2) = 1 := by field_simp [hΔ.ne']
      calc (1 : ℝ) = (2 / Δ) * (Δ / 2) := hΔ1.symm
        _ ≤ (2 / Δ) * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpow : (1 : ℝ) ≤ ((2 / Δ) * b) ^ (2 * γ) := Real.one_le_rpow h1 (by positivity)
    rw [Real.mul_rpow (by positivity) hb_pos.le] at hpow
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_pos.le (by linarith) 2
    have hrpow_eq : b ^ (2 * (1 + γ)) = b ^ 2 * b ^ (2 * γ) := by
      rw [show (2 : ℝ) * (1 + γ) = (2 : ℝ) + 2 * γ by ring, Real.rpow_add hb_pos, Real.rpow_two]
    rw [hrpow_eq]
    calc a ^ 2 = 1 * a ^ 2 := (one_mul _).symm
      _ ≤ ((2 / Δ) ^ (2 * γ) * b ^ (2 * γ)) * b ^ 2 :=
          mul_le_mul hpow hsq (sq_nonneg a) (by positivity)
      _ = (2 / Δ) ^ (2 * γ) * (b ^ 2 * b ^ (2 * γ)) := by ring

private lemma max_sub_mid_le_sq {Δ : ℝ} (hΔ : 0 < Δ) (u k : ℝ) :
    max (u - (k + Δ / 2)) 0 ≤ (2 / Δ) * max (u - k) 0 ^ 2 := by
  by_cases h : u ≤ k + Δ / 2
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · push Not at h
    set a : ℝ := u - (k + Δ / 2)
    set b : ℝ := u - k
    have ha_pos : 0 < a := sub_pos.mpr h
    have hb_eq : b = a + Δ / 2 := by dsimp only [a, b]; ring
    have hb_pos : 0 < b := by linarith
    rw [max_eq_left ha_pos.le, max_eq_left hb_pos.le]
    have hmul : a * (Δ / 2) ≤ b * b :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hb_pos.le
    calc a = (2 / Δ) * (a * (Δ / 2)) := by field_simp [hΔ.ne']
      _ ≤ (2 / Δ) * (b * b) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 / Δ) * b ^ 2 := by ring

/-- Pure algebraic combination of the De Giorgi Caccioppoli RHS bound and Sobolev bound into
the geometric recurrence $Y_{n+1} \le C_0 B_{\mathrm{DG}}^n Y_n^{1+\gamma}$. -/
private lemma degiorgi_step_combine {C_DG C_PS γ δ M K Δ τ volR₀ dt_inv Φ_inv
    c_t c_x c_L c_V Y_next Y_curr RHS_n V_mid2 V_mid1 V_curr : ℝ} {n : ℕ}
    (hC_DG : 0 < C_DG) (hC_PS : 0 < C_PS) (hγ : 0 < γ)
    (hδ : 0 < δ) (hK : 0 < K) (hKM : K < M)
    (hτ : 0 < τ) (hvol : 0 < volR₀) (hdt_nn : 0 ≤ dt_inv) (hΦ_nn : 0 ≤ Φ_inv)
    (hct : 0 < c_t) (hcx : 0 < c_x) (hcL : 0 < c_L) (hcV : 0 < c_V)
    (hΔ_eq : Δ = K * (1 / 2 : ℝ) ^ (n + 1))
    (hRHS_nn : 0 ≤ RHS_n) (hV_nn : 0 ≤ V_curr) (hYn_nn : 0 ≤ Y_curr)
    (hRHS_eq : RHS_n = C_DG * ((dt_inv + Φ_inv) * V_mid2 + (M * Φ_inv) * V_mid1))
    (hYn_eq : Y_curr = (τ * volR₀)⁻¹ * V_curr)
    (hV2_le : V_mid2 ≤ V_curr) (hV1_le : V_mid1 ≤ (2 / Δ) * V_curr)
    (hdt_inv : dt_inv ≤ c_t * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹)
    (hΦ_inv : Φ_inv ≤ c_x * (4 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹)
    (hstep1 : Y_next ≤ (2 / Δ) ^ (2 * γ) *
      (c_L * C_PS * (c_V * (volR₀⁻¹ * RHS_n)) ^ (1 + γ))) :
    let C_R : ℝ := C_DG * (c_t + 5 * c_x)
    let C_base : ℝ := c_L * C_PS * 4 ^ (2 * γ) * (c_V * C_R) ^ (1 + γ)
    let B_DG : ℝ := 2 ^ (2 * γ) * 8 ^ (1 + γ)
    Y_next ≤ (C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ))) *
      B_DG ^ n * Y_curr ^ (1 + γ) := by
  intro C_R C_base B_DG
  have hM_pos : 0 < M := hK.trans hKM
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have h2Δ : 2 / Δ = 4 * (2 : ℝ) ^ n / K := by
    rw [hΔ_eq, one_div, inv_pow, pow_succ]; field_simp [hK.ne']; ring
  have hRHS_le_Yn : volR₀⁻¹ * RHS_n ≤ C_R * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * Y_curr := by
    have h48 : (4 : ℝ) ^ n ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h1MK : (1 : ℝ) ≤ M / K := (one_le_div hK).mpr hKM.le
    have hcoeff1 : dt_inv + Φ_inv ≤
        (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by
      have hΦ8 : Φ_inv ≤ c_x * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ := by
        refine hΦ_inv.trans ?_; gcongr
      have hsum : dt_inv + Φ_inv ≤ (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ := by
        linarith [show (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ =
          c_t * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ + c_x * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ by ring]
      calc dt_inv + Φ_inv
          ≤ (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ * 1 := by linarith
        _ ≤ (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ * (M / K) :=
            mul_le_mul_of_nonneg_left h1MK (by positivity)
        _ = (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by ring
    have hcoeff2 : (M * Φ_inv) * (2 / Δ) ≤
        4 * c_x * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by
      rw [h2Δ]
      have hpow8 : (4 : ℝ) ^ n * (2 : ℝ) ^ n = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      calc M * Φ_inv * (4 * (2 : ℝ) ^ n / K)
          ≤ M * (c_x * (4 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹) * (4 * (2 : ℝ) ^ n / K) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΦ_inv hM_pos.le) (by positivity)
        _ = 4 * c_x * ((4 : ℝ) ^ n * (2 : ℝ) ^ n) * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by ring
        _ = 4 * c_x * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by rw [hpow8]
    have hRHS_ub : RHS_n ≤ C_R * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ * V_curr := by
      rw [hRHS_eq]
      dsimp only [C_R]
      have h1 := mul_le_mul_of_nonneg_left hV2_le (add_nonneg hdt_nn hΦ_nn)
      have h2 := mul_le_mul_of_nonneg_left hV1_le (mul_nonneg hM_pos.le hΦ_nn)
      have h3 : (dt_inv + Φ_inv) * V_curr + (M * Φ_inv) * ((2 / Δ) * V_curr) =
          ((dt_inv + Φ_inv) + (M * Φ_inv) * (2 / Δ)) * V_curr := by ring
      have h4 : (dt_inv + Φ_inv) + (M * Φ_inv) * (2 / Δ) ≤
          (c_t + 5 * c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ := by
        linarith [show (c_t + 5 * c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ =
          (c_t + c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ +
            4 * c_x * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ by ring]
      calc C_DG * ((dt_inv + Φ_inv) * V_mid2 + (M * Φ_inv) * V_mid1)
          ≤ C_DG * (((dt_inv + Φ_inv) + (M * Φ_inv) * (2 / Δ)) * V_curr) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_DG.le; linarith
        _ ≤ C_DG * ((c_t + 5 * c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ * V_curr) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hV_nn) hC_DG.le
        _ = C_DG * (c_t + 5 * c_x) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ * V_curr := by ring
    calc volR₀⁻¹ * RHS_n
        ≤ volR₀⁻¹ * (C_R * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * τ⁻¹ * V_curr) :=
          mul_le_mul_of_nonneg_left hRHS_ub (inv_nonneg.mpr hvol.le)
      _ = C_R * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * Y_curr := by
          rw [hYn_eq, mul_inv]; ring
  have hstep2 : (c_V * (volR₀⁻¹ * RHS_n)) ^ (1 + γ) ≤
      (c_V * C_R) ^ (1 + γ) * (8 ^ (1 + γ)) ^ n * δ ^ (-2 * (1 + γ)) *
        M ^ (1 + γ) * K ^ (-(1 + γ)) * Y_curr ^ (1 + γ) := by
    have hle := Real.rpow_le_rpow
      (mul_nonneg hcV.le (mul_nonneg (inv_nonneg.mpr hvol.le) hRHS_nn))
      (mul_le_mul_of_nonneg_left hRHS_le_Yn hcV.le) (by positivity : 0 ≤ 1 + γ)
    have h8n : ((8 : ℝ) ^ n) ^ (1 + γ) = (8 ^ (1 + γ)) ^ n := by
      rw [← Real.rpow_natCast 8 n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hδp : (δ ^ (-2 : ℝ)) ^ (1 + γ) = δ ^ (-2 * (1 + γ)) := by rw [← Real.rpow_mul hδ.le]
    have hMKp : (M / K) ^ (1 + γ) = M ^ (1 + γ) * K ^ (-(1 + γ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (inv_nonneg.mpr hK.le),
        Real.inv_rpow hK.le, ← Real.rpow_neg hK.le]
    refine hle.trans_eq ?_
    calc (c_V * (C_R * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * (M / K) * Y_curr)) ^ (1 + γ)
        = (((c_V * C_R) * (8 : ℝ) ^ n) * (δ ^ (-2 : ℝ) * (M / K)) * Y_curr) ^ (1 + γ) := by
          congr 1; ring
      _ = (c_V * C_R) ^ (1 + γ) * ((8 : ℝ) ^ n) ^ (1 + γ) *
            ((δ ^ (-2 : ℝ)) ^ (1 + γ) * (M / K) ^ (1 + γ)) * Y_curr ^ (1 + γ) := by
          rw [Real.mul_rpow (by positivity) hYn_nn, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hδ.le (-2 : ℝ)) (div_nonneg hM_pos.le hK.le)]
      _ = (c_V * C_R) ^ (1 + γ) * (8 ^ (1 + γ)) ^ n * δ ^ (-2 * (1 + γ)) *
            M ^ (1 + γ) * K ^ (-(1 + γ)) * Y_curr ^ (1 + γ) := by
          rw [h8n, hδp, hMKp]; ring
  have hΔ_pow : (2 / Δ) ^ (2 * γ) = 4 ^ (2 * γ) * (2 ^ (2 * γ)) ^ n * K ^ (-2 * γ) := by
    have h2n : ((2 : ℝ) ^ n) ^ (2 * γ) = (2 ^ (2 * γ)) ^ n := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [h2Δ, div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hK.le),
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hK.le, ← Real.rpow_neg hK.le,
      h2n, neg_mul]
  have hK_comb : K ^ (-2 * γ) * K ^ (-(1 + γ)) = K ^ (-(1 + 3 * γ)) := by
    rw [← Real.rpow_add hK]; congr 1; ring
  have hB_pow : (2 ^ (2 * γ)) ^ n * (8 ^ (1 + γ)) ^ n = B_DG ^ n := by
    dsimp only [B_DG]; rw [← mul_pow]
  calc Y_next
      ≤ (2 / Δ) ^ (2 * γ) *
          (c_L * C_PS * ((c_V * C_R) ^ (1 + γ) * (8 ^ (1 + γ)) ^ n *
            δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + γ)) * Y_curr ^ (1 + γ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          (Real.rpow_nonneg (by positivity) _))
    _ = (c_L * C_PS * 4 ^ (2 * γ) * (c_V * C_R) ^ (1 + γ) *
          δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * (K ^ (-2 * γ) * K ^ (-(1 + γ)))) *
          ((2 ^ (2 * γ)) ^ n * (8 ^ (1 + γ)) ^ n) * Y_curr ^ (1 + γ) := by
        rw [hΔ_pow]; ring
    _ = (C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ))) *
          B_DG ^ n * Y_curr ^ (1 + γ) := by
        rw [hK_comb, hB_pow]

/-- One step of the shifted De Giorgi iteration on `harnackCylinderMinus gp` relating $Y_{n+1}$
to $Y_n^{1+\gamma}$. -/
theorem degiorgi_one_step {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams)
    {C_ujs C_DG C_PS : ℝ} (hC_ujs : 1 ≤ C_ujs) (hC_DG : 0 < C_DG) (hC_PS : 0 < C_PS)
    (hDG : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R_in R : ℝ},
        0 < r → r < ρ → ρ ≤ R_in → R_in < R → Metric.ball x₀ R ⊆ D →
        ∀ {s₀ h t₀ t₁ t₂ ε k M_R : ℝ},
          0 ≤ s₀ → 0 < h → 0 < t₀ → t₀ < t₁ → t₁ < t₂ → 0 < ε → 0 ≤ k → 0 ≤ M_R →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          (∀ t ∈ Icc t₀ t₂, ∀ y ∈ Metric.ball x₀ R,
            steklovHeatKernel pD D s₀ x_star h t y + ε ≤ M_R) →
          let R_mid : ℝ := (R_in + R) / 2
          let r' : ℝ := (r + ρ) / 2
          let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
          let T : ℝ → ℝ := fun τ ↦ C_ujs * (R / (R - R_in)) ^ d *
            ujsTail β α ψp κ x₀ R_mid R (fun x ↦ steklovHeatKernel pD D s₀ x_star h τ x + ε)
          let H : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, T τ
          let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
          let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v t x
          (∀ t ∈ Icc t₁ t₂,
            g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r'))) ∧
          IntegrableOn (fun t ↦
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
            (Icc t₁ t₂) volume ∧
          ∀ s ∈ Icc t₁ t₂,
            (∫ x in Metric.ball x₀ r', g s x ^ 2) +
              ∫ t in Icc t₁ s,
                nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
              C_DG * (((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
                  (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
                (M_R / stableLikeScale β α ((ρ - r) / 2)) *
                  (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x)))
    (hPS : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r a b E_sup M : ℝ},
      0 < r → a < b → 0 ≤ E_sup → 0 ≤ M →
      ∀ {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ t ∈ Icc a b,
          w t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r))) →
        (∀ t ∈ Icc a b, ∀ x, |w t x| ≤ M) →
        (∀ t ∈ Icc a b, ∀ x, x ∉ Metric.ball x₀ r → w t x = 0) →
        (∀ t ∈ Icc a b,
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2 ≤ E_sup) →
        IntegrableOn (fun t ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))))
          (Icc a b) volume →
        IntegrableOn (fun t ↦
          stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
          (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2)
          (Icc a b) volume →
        ∫ t in Icc a b, (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ x in Metric.ball x₀ r, |w t x| ^ (2 * (1 + (α / 2) / (d : ℝ))) ≤
          C_PS * E_sup ^ ((α / 2) / (d : ℝ)) *
            ∫ t in Icc a b,
              (stableLikeScale β α r * (volume.real (Metric.ball x₀ r))⁻¹ *
                nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r)) (w t) (w t) +
              (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, w t x ^ 2))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε u u' M K : ℝ}
    (hR : 0 < R) (hball : Metric.ball x₀ R ⊆ D)
    (hs₀ : 0 ≤ s₀) (hh : 0 < h) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hu : (1 / 2 : ℝ) ≤ u) (huu' : u < u') (hu' : u' ≤ 1)
    (hK : 0 < K) (hKM : K < M)
    (hw_le : ∀ z ∈ harnackCylinderMinus gp β α x₀ R u',
      steklovHeatKernel pD D s₀ x_star h z.1 z.2 + ε ≤ M)
    (n : ℕ) :
    let τ : ℝ := stableLikeScale β α R
    let R₀ : ℝ := gp.rHi * R
    let δ : ℝ := u' - u
    let u_mid : ℝ := (u + u') / 2
    let R_in : ℝ := gp.rad u_mid * R
    let R_tail : ℝ := gp.rad u' * R
    let R_mid : ℝ := (R_in + R_tail) / 2
    let a : ℝ → ℝ := fun s ↦ gp.aMinus s * τ
    let b : ℝ := gp.bMinus u * τ
    let T : ℝ → ℝ := fun t' ↦ C_ujs * (R_tail / (R_tail - R_in)) ^ d *
      ujsTail β α ψp κ x₀ R_mid R_tail (fun x ↦ steklovHeatKernel pD D s₀ x_star h t' x + ε)
    let H₀ : ℝ → ℝ := fun t ↦ ∫ t' in a u_mid..t, T t'
    let σ : ℕ → ℝ := fun m ↦ u + (δ / 2) * (1 / 2 : ℝ) ^ m
    let k_lvl : ℕ → ℝ := fun m ↦ K * (1 - (1 / 2 : ℝ) ^ m)
    let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      steklovHeatKernel pD D s₀ x_star h t x + ε - H₀ t
    let Y : ℕ → ℝ := fun m ↦ (τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
      ∫ t in Icc (a (σ m)) b, ∫ x in Metric.ball x₀ (gp.rad (σ m) * R), max (U t x - k_lvl m) 0 ^ 2
    let γ : ℝ := (α / 2) / (d : ℝ)
    let C_R : ℝ := C_DG * (2 / gp.γt + 5 * (8 / (1 - gp.δ)) ^ 2)
    let C_base : ℝ := (1 + gp.bPlus) * C_PS * 4 ^ (2 * γ) * ((gp.rHi / gp.δ) ^ d * C_R) ^ (1 + γ)
    let B_DG : ℝ := 2 ^ (2 * γ) * 8 ^ (1 + γ)
    Y (n + 1) ≤
      (C_base * δ ^ (-2 * (1 + γ)) * M ^ (1 + γ) * K ^ (-(1 + 3 * γ))) *
        B_DG ^ n * Y n ^ (1 + γ) := by
  intro τ R₀ δ u_mid R_in R_tail R_mid a b T H₀ σ k_lvl U Y γ C_R C_base B_DG
  have hadm := hsys.admissible
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    have := hadm.nontrivial_space; subst h0
    exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance)
  have hγ_pos : 0 < γ := div_pos (half_pos hα₀) (by linarith)
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hR₀_pos : 0 < R₀ := mul_pos gp.rHi_pos hR
  have hδ_pos : 0 < δ := sub_pos.mpr huu'
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have h1mδ : 0 < 1 - gp.δ := sub_pos.mpr gp.hδ₁
  have hM_pos : 0 < M := hK.trans hKM
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpow_le1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hσ_gt : u < σ (n + 1) := by
    dsimp only [σ]
    linarith [mul_pos (half_pos hδ_pos) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1))]
  have hσ_step : σ n - σ (n + 1) = (δ / 4) * (1 / 2 : ℝ) ^ n := by
    dsimp only [σ]; rw [pow_succ]; ring
  have hσ_lt : σ (n + 1) < σ n := by linarith [mul_pos (by linarith : 0 < δ / 4) hpow_pos]
  have hσ_le_mid : σ n ≤ u_mid := by
    dsimp only [σ, u_mid, δ]
    have : (u' - u) / 2 * (1 / 2 : ℝ) ^ n ≤ (u' - u) / 2 :=
      mul_le_of_le_one_right (by linarith) hpow_le1
    linarith
  have hmid_lt : u_mid < u' := by dsimp only [u_mid]; linarith
  have hσn_le1 : σ n ≤ 1 := hσ_le_mid.trans (hmid_lt.le.trans hu')
  have hσ1_le1 : σ (n + 1) ≤ 1 := hσ_lt.le.trans hσn_le1
  have hσ1_ge : (1 / 2 : ℝ) ≤ σ (n + 1) := hu.trans hσ_gt.le
  have hσn_ge : (1 / 2 : ℝ) ≤ σ n := hσ1_ge.trans hσ_lt.le
  let t₀ : ℝ := a (σ n)
  let t₁ : ℝ := a (σ (n + 1))
  let t₂ : ℝ := b
  let r : ℝ := gp.rad (σ (n + 1)) * R
  let ρ : ℝ := gp.rad (σ n) * R
  let r' : ℝ := (r + ρ) / 2
  have ha_mono : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → a s₂ ≤ a s₁ := fun s₁ s₂ hs12 ↦
    mul_le_mul_of_nonneg_right (gp.aMinus_antitone hs12) hτ_pos.le
  have ha1_pos : 0 < a 1 := mul_pos gp.aMinus_one_pos hτ_pos
  have ht₀_pos : 0 < t₀ := ha1_pos.trans_le (ha_mono (σ n) 1 hσn_le1)
  have ht₀₁_eq : t₁ - t₀ = (gp.γt / 2) * δ * (1 / 2 : ℝ) ^ n * τ := by
    dsimp only [t₁, t₀, a]
    have h1 : gp.aMinus (σ (n + 1)) * τ - gp.aMinus (σ n) * τ =
        (gp.aMinus (σ (n + 1)) - gp.aMinus (σ n)) * τ := by ring
    rw [h1, gp.aMinus_sub, hσ_step]; ring
  have ht₀₁ : t₀ < t₁ := by
    have : 0 < t₁ - t₀ := by
      rw [ht₀₁_eq]
      exact mul_pos (mul_pos (mul_pos (half_pos gp.γt_pos) hδ_pos) hpow_pos) hτ_pos
    linarith
  have ht₁₂ : t₁ < t₂ := by
    have hdiff_ge : 2 * gp.γt * τ ≤ t₂ - t₁ := by
      dsimp only [t₁, t₂, a, b]
      have h1 : gp.bMinus u - gp.aMinus u ≤ gp.bMinus u - gp.aMinus (σ (n + 1)) := by
        linarith [gp.aMinus_antitone hσ_gt.le]
      have h2 := mul_le_mul_of_nonneg_right ((gp.bMinus_sub_aMinus_ge hu).trans h1) hτ_pos.le
      linarith [show (gp.bMinus u - gp.aMinus (σ (n + 1))) * τ =
        gp.bMinus u * τ - gp.aMinus (σ (n + 1)) * τ by ring]
    linarith [mul_pos (mul_pos zero_lt_two gp.γt_pos) hτ_pos]
  have ht₁₂_len : t₂ - t₁ ≤ gp.bPlus * τ := by
    dsimp only [t₁, t₂, a, b]
    have h1 : gp.bMinus u - gp.aMinus (σ (n + 1)) ≤ gp.bMinus 1 - gp.aMinus 1 := by
      linarith [gp.bMinus_mono (huu'.le.trans hu'), gp.aMinus_antitone hσ1_le1]
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (gp.bMinus_sub_aMinus_le le_rfl)) hτ_pos.le
    linarith [show (gp.bMinus u - gp.aMinus (σ (n + 1))) * τ =
      gp.bMinus u * τ - gp.aMinus (σ (n + 1)) * τ by ring]
  have hr_pos : 0 < r := mul_pos (gp.rad_pos hσ1_ge) hR
  have hrρ : r < ρ := mul_lt_mul_of_pos_right (gp.rad_strictMono hσ_lt) hR
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ge : gp.δ * R ≤ r' := by
    have h1 : gp.δ * R ≤ r := mul_le_mul_of_nonneg_right (gp.rad_ge_δ hσ1_ge) hR.le
    linarith
  have hr'_le : r' ≤ R₀ := by
    have hρ_le : ρ ≤ R₀ := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hσn_le1) hR.le
    dsimp only [r']; linarith
  have hR₀_le : R₀ ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right gp.rHi_lt_one.le hR.le
  have hρRin : ρ ≤ R_in := mul_le_mul_of_nonneg_right (gp.rad_mono hσ_le_mid) hR.le
  have hRinR : R_in < R_tail := mul_lt_mul_of_pos_right (gp.rad_strictMono hmid_lt) hR
  have hRtail_le : R_tail ≤ R := by
    have h1 : R_tail ≤ R₀ := mul_le_mul_of_nonneg_right (gp.rad_le_rHi hu') hR.le
    exact h1.trans hR₀_le
  have hball_tail : Metric.ball x₀ R_tail ⊆ D :=
    (Metric.ball_subset_ball hRtail_le).trans hball
  have hstep_eq : (ρ - r) / 2 = ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ n * R := by
    dsimp only [ρ, r]
    rw [show gp.rad (σ n) * R - gp.rad (σ (n + 1)) * R =
      (gp.rad (σ n) - gp.rad (σ (n + 1))) * R by ring, gp.rad_sub, hσ_step]
    ring
  have hstep_pos : 0 < (ρ - r) / 2 := by rw [hstep_eq]; positivity
  have hstep_le_R : (ρ - r) / 2 ≤ R := by
    rw [hstep_eq]
    have h1 : ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ n ≤ 1 := by
      have h1d : (1 - gp.δ) / 8 ≤ 1 := by linarith [gp.hδ₀]
      calc ((1 - gp.δ) / 8) * δ * (1 / 2 : ℝ) ^ n ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hR.le
  have ha_mid_pos : 0 < a u_mid := ha1_pos.trans_le (ha_mono u_mid 1 (hmid_lt.le.trans hu'))
  have ha_mid_le : a u_mid ≤ t₀ := ha_mono (σ n) u_mid hσ_le_mid
  have hR_in_pos : 0 < R_in := mul_pos (gp.rad_pos (hσn_ge.trans hσ_le_mid)) hR
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt : R_mid < R_tail := by dsimp only [R_mid]; linarith
  have hT_reg := ujsTail_continuousOn_and_bounds (x₀ := x₀) hsys hD hR_mid_pos hR_mid_lt
    hs₀ hh (half_pos ha_mid_pos) hε.le hx_star
  have hT_cont : ContinuousOn T (Ici (a u_mid / 2)) := continuousOn_const.mul hT_reg.1
  have hT_nn : ∀ t ∈ Ici (a u_mid / 2), 0 ≤ T t := fun t ht' ↦
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (div_nonneg (hR_in_pos.trans hRinR).le
      (sub_pos.mpr hRinR).le) d)) (hT_reg.2 t ht')
  let c_n : ℝ := ∫ t' in a u_mid..t₀, T t'
  have hcn_nn : 0 ≤ c_n := by
    dsimp only [c_n]
    rw [intervalIntegral.integral_of_le ha_mid_le]
    exact setIntegral_nonneg measurableSet_Ioc fun t' ht' ↦
      hT_nn t' (Set.mem_Ici.mpr (by linarith [ht'.1]))
  have hH₀_split : ∀ t ∈ Icc t₀ t₂, H₀ t = c_n + ∫ t' in t₀..t, T t' := fun t ht' ↦ by
    dsimp only [H₀, c_n]
    have h1 : IntervalIntegrable T volume (a u_mid) t₀ :=
      (hT_cont.mono fun x hx ↦ Set.mem_Ici.mpr (by
        rw [uIcc_of_le ha_mid_le] at hx; linarith [hx.1])).intervalIntegrable
    have h2 : IntervalIntegrable T volume t₀ t :=
      (hT_cont.mono fun x hx ↦ Set.mem_Ici.mpr (by
        rw [uIcc_of_le ht'.1] at hx; linarith [hx.1])).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hH₀_nn : ∀ t ∈ Icc t₀ t₂, 0 ≤ H₀ t := fun t ht' ↦ by
    dsimp only [H₀]
    rw [intervalIntegral.integral_of_le (ha_mid_le.trans ht'.1)]
    exact setIntegral_nonneg measurableSet_Ioc fun t' ht'' ↦
      hT_nn t' (Set.mem_Ici.mpr (by linarith [ht''.1]))
  let Δ : ℝ := K * (1 / 2 : ℝ) ^ (n + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hk_next : k_lvl (n + 1) = k_lvl n + Δ := by
    dsimp only [k_lvl, Δ]; rw [pow_succ]; ring
  let k_mid : ℝ := k_lvl n + Δ / 2
  have hk_lvl_nn : 0 ≤ k_lvl n := mul_nonneg hK.le (sub_nonneg.mpr hpow_le1)
  have hk_mid_nn : 0 ≤ k_mid := by dsimp only [k_mid]; linarith
  have hw_le_box : ∀ t ∈ Icc t₀ t₂, ∀ y ∈ Metric.ball x₀ R_tail,
      steklovHeatKernel pD D s₀ x_star h t y + ε ≤ M := fun t ht' y hy ↦ by
    refine hw_le (t, y) ⟨⟨?_, ?_⟩, hy⟩
    · exact (ha_mono (σ n) u' (hσ_le_mid.trans hmid_lt.le)).trans ht'.1
    · exact ht'.2.trans (mul_le_mul_of_nonneg_right (gp.bMinus_mono huu'.le) hτ_pos.le)
  have hdg := hDG hD hr_pos hrρ hρRin hRinR hball_tail hs₀ hh ht₀_pos ht₀₁ ht₁₂ hε
    (add_nonneg hk_mid_nn hcn_nn) hM_pos.le hx_star hw_le_box
  dsimp only at hdg
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
  let v_mid : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ max (U t x - k_mid) 0
  let g_mid : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v_mid t x
  have hv_eq : ∀ t ∈ Icc t₀ t₂, ∀ x,
      max (steklovHeatKernel pD D s₀ x_star h t x + ε - (∫ τ' in t₀..t, T τ') - (k_mid + c_n)) 0 =
        v_mid t x := fun t ht' x ↦ by
    dsimp only [v_mid, U]; rw [hH₀_split t ht']; congr 1; ring
  have hg_eq : ∀ t ∈ Icc t₀ t₂, ∀ x,
      η x * max (steklovHeatKernel pD D s₀ x_star h t x + ε - (∫ τ' in t₀..t, T τ') -
          (k_mid + c_n)) 0 = g_mid t x := fun t ht' x ↦ by
    dsimp only [g_mid]; rw [hv_eq t ht' x]
  let RHS_n : ℝ := C_DG * (((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
      (∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid s x ^ 2) +
    (M / stableLikeScale β α ((ρ - r) / 2)) *
      (∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid s x))
  have hRHS_bound : ∀ t ∈ Icc t₁ t₂,
      (∫ x in Metric.ball x₀ r', g_mid t x ^ 2) +
        ∫ s in Icc t₁ t,
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g_mid s) (g_mid s) ≤
        RHS_n := fun t ht' ↦ by
    have hraw := hdg.2.2 t ht'
    have h1 : ∫ x in Metric.ball x₀ r',
        (η x * max (steklovHeatKernel pD D s₀ x_star h t x + ε - (∫ τ' in t₀..t, T τ') -
          (k_mid + c_n)) 0) ^ 2 = ∫ x in Metric.ball x₀ r', g_mid t x ^ 2 :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
        rw [hg_eq t ⟨ht₀₁.le.trans ht'.1, ht'.2⟩ x]
    have h2 : ∫ s in Icc t₁ t, nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (fun x ↦ η x * max (steklovHeatKernel pD D s₀ x_star h s x + ε -
            (∫ τ' in t₀..s, T τ') - (k_mid + c_n)) 0)
          (fun x ↦ η x * max (steklovHeatKernel pD D s₀ x_star h s x + ε -
            (∫ τ' in t₀..s, T τ') - (k_mid + c_n)) 0) =
        ∫ s in Icc t₁ t, nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (g_mid s) (g_mid s) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs' ↦ by
        have hfun : (fun x ↦ η x * max (steklovHeatKernel pD D s₀ x_star h s x + ε -
            (∫ τ' in t₀..s, T τ') - (k_mid + c_n)) 0) = g_mid s :=
          funext (hg_eq s ⟨ht₀₁.le.trans hs'.1, hs'.2.trans ht'.2⟩)
        rw [hfun]
    have h3 : ∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ,
          max (steklovHeatKernel pD D s₀ x_star h s x + ε - (∫ τ' in t₀..s, T τ') -
            (k_mid + c_n)) 0 ^ 2 =
        ∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid s x ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun s hs' ↦
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by rw [hv_eq s hs' x]
    have h4 : ∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ,
          max (steklovHeatKernel pD D s₀ x_star h s x + ε - (∫ τ' in t₀..s, T τ') -
            (k_mid + c_n)) 0 =
        ∫ s in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid s x :=
      setIntegral_congr_fun measurableSet_Icc fun s hs' ↦
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by rw [hv_eq s hs' x]
    rw [h1, h2, h3, h4] at hraw
    exact hraw
  have hRHS_nn : 0 ≤ RHS_n := by
    have h0 := hRHS_bound t₁ ⟨le_rfl, ht₁₂.le⟩
    have hL_nn : 0 ≤ (∫ x in Metric.ball x₀ r', g_mid t₁ x ^ 2) +
        ∫ s in Icc t₁ t₁,
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g_mid s) (g_mid s) :=
      add_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff _ _)
    exact hL_nn.trans h0
  have hH₀_cont : ContinuousOn H₀ (Icc t₀ t₂) :=
    continuousOn_intervalIntegral_of_continuousOn_Ici ha_mid_pos ha_mid_le hT_cont
  have hK_sub : Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ht₀_pos hq.1.1,
      hball_tail (Metric.closedBall_subset_ball (lt_of_le_of_lt hρRin hRinR) hq.2)⟩
  have hU_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ U q.1 q.2)
      (Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ) :=
    (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
      continuousOn_const).sub (hH₀_cont.comp continuousOn_fst fun _ hq ↦ hq.1)
  have hvmid_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v_mid q.1 q.2)
      (Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ) :=
    (continuous_id.max continuous_const).comp_continuousOn (hU_cont.sub continuousOn_const)
  have hvn_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      max (U q.1 q.2 - k_lvl n) 0) (Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ) :=
    (continuous_id.max continuous_const).comp_continuousOn (hU_cont.sub continuousOn_const)
  have hps_clean := parabolic_sobolev_of_energy_bound hadm hC_PS hPS hR hr_pos hr_r'
    (mul_pos gp.hδ₀ hR) hr'_ge hr'_le hR₀_le ht₁₂ gp.bPlus_pos ht₁₂_len hRHS_nn hM_pos.le
    (f := v_mid)
    (fun _ _ _ _ ↦ le_max_right _ _)
    (fun t ht' x hx ↦ max_le (by
      have ht_in : t ∈ Icc t₀ t₂ := ⟨ht₀₁.le.trans ht'.1, ht'.2⟩
      have hx_tail : x ∈ Metric.ball x₀ R_tail :=
        Metric.ball_subset_ball (by dsimp only [r']; linarith) hx
      dsimp only [U]; linarith [hw_le_box t ht_in x hx_tail, hH₀_nn t ht_in, hk_mid_nn]) hM_pos.le)
    (hvmid_cont.mono (Set.prod_mono (Icc_subset_Icc_left ht₀₁.le)
      (Metric.closedBall_subset_closedBall (by dsimp only [r']; linarith))))
    (fun t ht' ↦ by
      have hfun : (fun x ↦ η x * max (steklovHeatKernel pD D s₀ x_star h t x + ε -
          (∫ τ' in t₀..t, T τ') - (k_mid + c_n)) 0) = g_mid t :=
        funext (hg_eq t ⟨ht₀₁.le.trans ht'.1, ht'.2⟩)
      change g_mid t ∈ _
      rw [← hfun]; exact hdg.1 t ht')
    (hdg.2.1.congr_fun (fun t ht' ↦ by
      have hfun : (fun x ↦ η x * max (steklovHeatKernel pD D s₀ x_star h t x + ε -
          (∫ τ' in t₀..t, T τ') - (k_mid + c_n)) 0) = g_mid t :=
        funext (hg_eq t ⟨ht₀₁.le.trans ht'.1, ht'.2⟩)
      dsimp only; rw [hfun]) measurableSet_Icc)
    (fun t ht' ↦ by
      have hE_nn : 0 ≤ ∫ s in Icc t₁ t,
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g_mid s) (g_mid s) :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff _ _
      linarith [hRHS_bound t ht'])
    (by
      have hsq_nn : 0 ≤ ∫ x in Metric.ball x₀ r', g_mid t₂ x ^ 2 :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
      linarith [hRHS_bound t₂ ⟨ht₁₂.le, le_rfl⟩])
  have hR_ratio_eq : R₀ / (gp.δ * R) = gp.rHi / gp.δ := by
    dsimp only [R₀]; field_simp [hR.ne', gp.hδ₀.ne']
  rw [hR_ratio_eq] at hps_clean
  have hvol_R₀_pos : 0 < volume.real (Metric.ball x₀ R₀) := by
    rw [volume_real_ball_eq d x₀ hR₀_pos]
    exact mul_pos (pow_pos hR₀_pos d) (volume_real_unitBall_pos d)
  have hvn1_ints := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ max (U t x - k_lvl (n + 1)) 0 ^ 2)
    (((continuous_id.max continuous_const).comp_continuousOn
      ((hU_cont.mono (Set.prod_mono (Icc_subset_Icc_left ht₀₁.le)
        (Metric.closedBall_subset_closedBall hrρ.le))).sub continuousOn_const)).pow 2)
  have hvmid_pow_ints := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ v_mid t x ^ (2 * (1 + γ)))
    ((hvmid_cont.mono (Set.prod_mono (Icc_subset_Icc_left ht₀₁.le)
      (Metric.closedBall_subset_closedBall hrρ.le))).rpow_const fun _ _ ↦ Or.inr (by positivity))
  have hY_succ_le : Y (n + 1) ≤ (2 / Δ) ^ (2 * γ) *
      ((τ * volume.real (Metric.ball x₀ R₀))⁻¹ *
        ∫ t in Icc t₁ t₂, ∫ x in Metric.ball x₀ r, v_mid t x ^ (2 * (1 + γ))) := by
    dsimp only [Y]
    rw [mul_left_comm ((2 / Δ) ^ (2 * γ))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le)
    rw [← integral_const_mul]
    refine setIntegral_mono_on hvn1_ints.2.1 (hvmid_pow_ints.2.1.const_mul _)
      measurableSet_Icc fun t ht' ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hvn1_ints.2.2 t ht') ((hvmid_pow_ints.2.2 t ht').const_mul _)
      Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
    rw [hk_next]
    exact max_sub_sq_le_mid_rpow hΔ_pos hγ_pos (U t x) (k_lvl n)
  have hvmid_sq_ints := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ v_mid t x ^ 2) (hvmid_cont.pow 2)
  have hvmid_1_ints := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ v_mid t x) hvmid_cont
  have hvn_sq_ints := integrableOn_prod_and_iterated_of_continuousOn
    (f := fun t x ↦ max (U t x - k_lvl n) 0 ^ 2) (hvn_cont.pow 2)
  have hvmid2_le : ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid t x ^ 2 ≤
      ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, max (U t x - k_lvl n) 0 ^ 2 :=
    setIntegral_mono_on hvmid_sq_ints.2.1 hvn_sq_ints.2.1 measurableSet_Icc fun t ht' ↦
      setIntegral_mono_on (hvmid_sq_ints.2.2 t ht') (hvn_sq_ints.2.2 t ht')
        Metric.isOpen_ball.measurableSet fun x _ ↦
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max_right 0 (by dsimp only [k_mid]; linarith)) 2
  have hvmid1_le : ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v_mid t x ≤
      (2 / Δ) * ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, max (U t x - k_lvl n) 0 ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hvmid_1_ints.2.1 (hvn_sq_ints.2.1.const_mul _)
      measurableSet_Icc fun t ht' ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hvmid_1_ints.2.2 t ht') ((hvn_sq_ints.2.2 t ht').const_mul _)
      Metric.isOpen_ball.measurableSet fun x _ ↦ max_sub_mid_le_sq hΔ_pos (U t x) (k_lvl n)
  have hdt_inv : (t₁ - t₀)⁻¹ ≤ (2 / gp.γt) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ := by
    rw [ht₀₁_eq]
    have h1 : ((gp.γt / 2) * δ * (1 / 2 : ℝ) ^ n * τ)⁻¹ =
        (2 / gp.γt) * (2 : ℝ) ^ n * δ⁻¹ * τ⁻¹ := by
      rw [one_div, inv_pow]; field_simp [gp.γt_pos.ne', hδ_pos.ne', hτ_pos.ne']
    rw [h1]
    have h28 : (2 : ℝ) ^ n ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hδ_inv : δ⁻¹ ≤ δ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, inv_le_inv₀ hδ_pos (sq_pos_of_pos hδ_pos)]
      simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
    have hprod := mul_le_mul h28 hδ_inv (inv_nonneg.mpr hδ_pos.le) (by positivity)
    have h2g_nn : 0 ≤ 2 / gp.γt := div_nonneg zero_le_two gp.γt_pos.le
    calc (2 / gp.γt) * (2 : ℝ) ^ n * δ⁻¹ * τ⁻¹ = (2 / gp.γt) * ((2 : ℝ) ^ n * δ⁻¹) * τ⁻¹ := by ring
      _ ≤ (2 / gp.γt) * ((8 : ℝ) ^ n * δ ^ (-2 : ℝ)) * τ⁻¹ := by gcongr
      _ = (2 / gp.γt) * (8 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ := by ring
  have hΦ_inv : (stableLikeScale β α ((ρ - r) / 2))⁻¹ ≤
      (8 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ n * δ ^ (-2 : ℝ) * τ⁻¹ := by
    have h1 := inv_stableLikeScale_le_of_le β hα₀ hα₂ hstep_pos hstep_le_R
    have hratio : R / ((ρ - r) / 2) = (8 / (1 - gp.δ)) * (2 : ℝ) ^ n * δ⁻¹ := by
      rw [hstep_eq, one_div, inv_pow]; field_simp [hR.ne', hδ_pos.ne', h1mδ.ne']
    rw [hratio] at h1
    have hsq : ((8 / (1 - gp.δ)) * (2 : ℝ) ^ n * δ⁻¹) ^ 2 =
        (8 / (1 - gp.δ)) ^ 2 * (4 : ℝ) ^ n * δ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hδ_pos.le, Real.rpow_two, ← inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul, mul_comm 2 n, pow_mul]
      ring
    rwa [hsq] at h1
  have hV_nn : 0 ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, max (U t x - k_lvl n) 0 ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hYn_nn : 0 ≤ Y n :=
    mul_nonneg (inv_nonneg.mpr (mul_pos hτ_pos hvol_R₀_pos).le) hV_nn
  exact degiorgi_step_combine hC_DG hC_PS hγ_pos hδ_pos hK hKM hτ_pos hvol_R₀_pos
    (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
    (inv_nonneg.mpr (stableLikeScale_pos β α hstep_pos).le)
    (div_pos zero_lt_two gp.γt_pos) (sq_pos_of_pos (div_pos (by norm_num) h1mδ))
    (by linarith [gp.bPlus_pos]) (pow_pos (div_pos gp.rHi_pos gp.hδ₀) d)
    rfl hRHS_nn hV_nn hYn_nn (by dsimp only [RHS_n]; simp_rw [div_eq_mul_inv]) rfl
    hvmid2_le hvmid1_le hdt_inv hΦ_inv
    (hY_succ_le.trans (mul_le_mul_of_nonneg_left hps_clean (Real.rpow_nonneg (by positivity) _)))

end DeGiorgiOneStep

end ProbabilityTheory
