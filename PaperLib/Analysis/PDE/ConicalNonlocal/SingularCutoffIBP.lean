module

public import PaperLib.Analysis.PDE.ConicalNonlocal.BoundaryCutoff

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Global Fubini Integration by Parts Against Singular Boundary-Power Cutoffs

For a real inner product space `E`, unit inward normal `η : E`, fractional order `s ∈ (0, 1)`,
and admissible zero-homogeneous conical kernel `a : E → ℝ` (`IsAdmissibleConicalKernel`), this
module establishes the global Fubini integration-by-parts theorem against singular boundary-power
cutoffs `v_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α * ψ x` (`singularBoundaryCutoff η α ψ`) for
`α > max 0 (2 * s - 1)`:

1. Bivariate `L¹(E × E)` integrability of `u(x) * conicalOpIntegrand a s v x z` and
   `v(x) * conicalOpIntegrand a s u x z` for `u ∈ ℒ_s(E)` vanishing outside `halfSpace η`
   with `HasBoundedC2OnHalfSpace η u`.
2. Global `L¹(E)` pairing integrability of `u * conicalOp a s v` and `v * conicalOp a s u`.
3. Global symmetry `∫ x, u x * conicalOp a s v x = ∫ x, v x * conicalOp a s u x`.

## Main results

* `PaperLib.ConicalNonlocal.integrable_prod_conicalOpIntegrand_singularBoundaryCutoff`,
  `PaperLib.ConicalNonlocal.integrable_prod_singularBoundaryCutoff_conicalOpIntegrand`,
  `PaperLib.ConicalNonlocal.integrable_mul_conicalOp_singularBoundaryCutoff`,
  `PaperLib.ConicalNonlocal.integrable_singularBoundaryCutoff_mul_conicalOp`,
  `PaperLib.ConicalNonlocal.integral_mul_conicalOp_singularBoundaryCutoff`.

## References

* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Lecture Notes of the Unione
  Matematica Italiana **20**, Springer, Cham, 2016, `doi:10.1007/978-3-319-28739-3`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series **30**, Princeton University Press, 1971, `doi:10.1515/9781400883882`.
* X. Ros-Oton and J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up
  to the boundary*, J. Math. Pures Appl. **101** (2014), 275–302,
  `doi:10.1016/j.matpur.2013.06.003`.
* X. Ros-Oton and J. Serra, *Regularity theory for general stable operators*, J. Differential
  Equations **260** (2016), 8675–8715, `doi:10.1016/j.jde.2016.02.033`.
* K. Bogdan, K. Burdzy, and Z.-Q. Chen, *Censored stable processes*, Probab. Theory Related
  Fields **127** (2003), 89–152, `doi:10.1007/s00440-003-0275-1`.

## Tags

nonlocal operator, conical kernel, integration by parts, singular boundary cutoff, half-space
-/

public section

noncomputable section

open ConicalNonlocal

namespace PaperLib.ConicalNonlocal

open PaperLib.EuclideanGeometry Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Pointwise Real Topology

/-! ### Global Fubini Integration by Parts Against Singular Boundary-Power Cutoffs -/

section SingularCutoffIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_bound_singularBoundaryCutoff_far [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα₀ : 0 < α) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hR1 : 1 < R) (hψ_zero : ∀ y : E, R ≤ ‖y‖ → ψ y = 0) :
    ∃ C_far > 0, ∀ x : E, 2 * R ≤ ‖x‖ →
      Integrable (conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x) volume ∧
      ∫ z : E, |conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x z| ≤
        C_far / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  let v := singularBoundaryCutoff η α ψ; set γ : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hv_W : MemWeightedLs s v := (memGrowthLs_singularBoundaryCutoff (η := η) hs₀ hα₀.le hψ
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy ↦
      mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (hψ_zero y hgt.le)))).memWeightedLs
  have hγ : 0 < γ := by dsimp only [γ]; linarith [hs₀]
  obtain ⟨Mψ₀, hMψ₀⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hψ.continuousOn.abs
  set M₀ : ℝ := max Mψ₀ 0; have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hv_bd : ∀ y : E, |v y| ≤ R ^ α * M₀ := fun y ↦ by
    rcases le_or_gt R ‖y‖ with hy | hy
    · simp only [v, singularBoundaryCutoff_def, hψ_zero y hy, mul_zero, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) α) hM₀_nn
    · have hinner : max ⟪y, η⟫_ℝ 0 ≤ R :=
        max_le ((real_inner_le_norm y η).trans (by rw [hη, mul_one]; exact hy.le)) (by linarith)
      rw [show v y = (max ⟪y, η⟫_ℝ 0) ^ α * ψ y from singularBoundaryCutoff_def η α ψ y,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) α)]
      exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hinner hα₀.le)
        ((hMψ₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hy.le))).trans (le_max_left _ _))
        (abs_nonneg _) (Real.rpow_nonneg (by linarith) α)
  set V_R : ℝ := volume.real (ball (0 : E) R); have hV_R_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  set C_far : ℝ := 2 * (2 ^ γ * D * (R ^ α * M₀) * (2 * V_R)) + 1
  have hnum_nn : 0 ≤ 2 * (2 ^ γ * D * (R ^ α * M₀) * (2 * V_R)) := mul_nonneg zero_le_two
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two γ) ha.D_pos.le)
      (mul_nonneg (Real.rpow_nonneg (by linarith) α) hM₀_nn)) (mul_nonneg zero_le_two hV_R_nn))
  refine ⟨C_far, by dsimp only [C_far]; linarith, fun x hx_norm ↦ ?_⟩
  have hcont_at : ContDiffAt ℝ 2 v x := contDiffAt_const.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x R, isOpen_ball.mem_nhds (mem_ball_self
      (by linarith)), fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        simp [v, singularBoundaryCutoff_def,
          hψ_zero y (by linarith [norm_sub_norm_le x y, norm_sub_rev x y])]⟩ :
      v =ᶠ[𝓝 x] (0 : E → ℝ))
  have hint := integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hv_W hcont_at
  refine ⟨hint, ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hvx0 : v x = 0 := by simp [v, singularBoundaryCutoff_def, hψ_zero x (by linarith)]
  let S₁ : Set E := ball (-x) R; let S₂ : Set E := ball x R
  have hS₁ : Integrable (S₁.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hS₂ : Integrable (S₂.indicator (fun _ : E ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hpt_far : ∀ z : E, |conicalOpIntegrand a s v x z| ≤ (2 ^ γ * D * (R ^ α * M₀) / ‖x‖ ^ γ) *
      (S₁.indicator (fun _ : E ↦ (1 : ℝ)) z + S₂.indicator (fun _ : E ↦ (1 : ℝ)) z) := fun z ↦ by
    have hind_nn : 0 ≤ S₁.indicator (fun _ : E ↦ (1 : ℝ)) z +
        S₂.indicator (fun _ : E ↦ (1 : ℝ)) z :=
      add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    have hcoeff_nn : 0 ≤ 2 ^ γ * D * (R ^ α * M₀) / ‖x‖ ^ γ := div_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg zero_le_two γ) ha.D_pos.le)
      (mul_nonneg (Real.rpow_nonneg (by linarith) α) hM₀_nn)) (Real.rpow_nonneg (norm_nonneg x) γ)
    by_cases hmem : z ∈ S₁ ∨ z ∈ S₂
    · have hz_ge : ‖x‖ / 2 ≤ ‖z‖ := by
        rcases hmem with h1 | h2
        · rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
          have := norm_sub_le (z + x) z; rw [add_sub_cancel_left] at this; linarith
        · rw [mem_ball, dist_eq_norm] at h2
          have := norm_sub_le z (z - x); rw [sub_sub_cancel] at this; linarith
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hx_pos) hz_ge
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hinv : (‖z‖ ^ γ)⁻¹ ≤ 2 ^ γ / ‖x‖ ^ γ := by
        have hpow := Real.rpow_le_rpow (by positivity) hz_ge hγ.le
        rw [Real.div_rpow hx_pos.le zero_le_two] at hpow
        simpa [inv_div] using inv_anti₀ (by positivity) hpow
      have h1 : |v (x + z)| ≤ (R ^ α * M₀) * S₁.indicator (fun _ ↦ 1) z := by
        by_cases hz1 : z ∈ S₁
        · simp [hz1, hv_bd (x + z)]
        · rw [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt, add_comm] at hz1
          simp [S₁, mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm z x, not_lt.mpr hz1,
            v, singularBoundaryCutoff_def, hψ_zero (x + z) hz1]
      have h2 : |v (x - z)| ≤ (R ^ α * M₀) * S₂.indicator (fun _ ↦ 1) z := by
        by_cases hz2 : z ∈ S₂
        · simp [hz2, hv_bd (x - z)]
        · rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hz2
          simp [S₂, mem_ball, dist_eq_norm, norm_sub_rev z x, not_lt.mpr hz2,
            v, singularBoundaryCutoff_def, hψ_zero (x - z) hz2]
      have hnum : |v (x + z) + v (x - z) - 2 * v x| ≤
          (R ^ α * M₀) * (S₁.indicator (fun _ ↦ 1) z + S₂.indicator (fun _ ↦ 1) z) := by
        rw [hvx0, mul_zero, sub_zero]; linarith [abs_add_le (v (x + z)) (v (x - z))]
      rw [conicalOpIntegrand_def, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos γ),
        abs_of_nonneg (ha.nonneg_unit hz_ne), div_eq_mul_inv]
      have hrm : 0 ≤ R ^ α * M₀ := mul_nonneg (Real.rpow_nonneg (by linarith) α) hM₀_nn
      exact (mul_le_mul (mul_le_mul hnum hinv (by positivity) (mul_nonneg hrm hind_nn))
        (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne) (by positivity)).trans_eq (by ring)
    · push Not at hmem
      have h1 : v (x + z) = 0 := by
        have := hmem.1; rw [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt, add_comm] at this
        simp [v, singularBoundaryCutoff_def, hψ_zero (x + z) this]
      have h2 : v (x - z) = 0 := by
        have := hmem.2; rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at this
        simp [v, singularBoundaryCutoff_def, hψ_zero (x - z) this]
      rw [conicalOpIntegrand_def, h1, h2, hvx0]; simpa using mul_nonneg hcoeff_nn hind_nn
  have hint_le : ∫ z : E, |conicalOpIntegrand a s v x z| ≤
      (2 ^ γ * D * (R ^ α * M₀) / ‖x‖ ^ γ) * (2 * V_R) := by
    refine (integral_mono hint.abs ((hS₁.add hS₂).const_mul _) hpt_far).trans_eq ?_
    rw [integral_const_mul]; congr 1
    change (∫ z : E, S₁.indicator (fun _ ↦ (1 : ℝ)) z + S₂.indicator (fun _ ↦ 1) z) = 2 * V_R
    rw [integral_add hS₁ hS₂, integral_indicator_const _ isOpen_ball.measurableSet,
      integral_indicator_const _ isOpen_ball.measurableSet,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    simp only [V_R, Measure.real, Measure.addHaar_ball_center volume (-x) R,
      Measure.addHaar_ball_center volume x R, two_mul]
  have hden_le : 1 + ‖x‖ ^ γ ≤ 2 * ‖x‖ ^ γ := by
    linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ ‖x‖) hγ.le]
  calc ∫ z : E, |conicalOpIntegrand a s v x z|
      ≤ (2 * (2 ^ γ * D * (R ^ α * M₀) * (2 * V_R))) / (2 * ‖x‖ ^ γ) := hint_le.trans_eq (by ring)
    _ ≤ (2 * (2 ^ γ * D * (R ^ α * M₀) * (2 * V_R))) / (1 + ‖x‖ ^ γ) :=
        div_le_div_of_nonneg_left hnum_nn (pos_one_add_norm_rpow x γ) hden_le
    _ ≤ C_far / (1 + ‖x‖ ^ γ) :=
        div_le_div_of_nonneg_right (by dsimp only [C_far]; linarith) (pos_one_add_norm_rpow x γ).le

private lemma exists_bound_cutoff_shell1 [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α R : ℝ}
    (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hR : 0 < R) :
    ∃ C₁ ≥ (0 : ℝ), ∀ x ∈ halfSpace η ∩ ball (0 : E) (2 * R),
      Integrable (conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x) volume →
      ∫ z in ball (0 : E) (⟪x, η⟫_ℝ / 2),
          |conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x z| ≤
        C₁ * ⟪x, η⟫_ℝ ^ (α - 2 * s) := by
  let v := singularBoundaryCutoff η α ψ; set n : ℕ := Module.finrank ℝ E
  set γ : ℝ := (n : ℝ) + 2 * s
  obtain ⟨Mψ₀, hMψ₀⟩ := (isCompact_closedBall (0 : E) (3 * R)).bddAbove_image
    hψ.continuous.continuousOn.abs
  obtain ⟨Mψ₁, hMψ₁⟩ := (isCompact_closedBall (0 : E) (3 * R)).bddAbove_image
    (hψ.continuous_fderiv (by norm_num)).norm.continuousOn
  obtain ⟨Mψ₂, hMψ₂⟩ := (isCompact_closedBall (0 : E) (3 * R)).bddAbove_image
    (hψ.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  set M₀ : ℝ := max Mψ₀ 0; set M₁ : ℝ := max Mψ₁ 0; set M₂ : ℝ := max Mψ₂ 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _; have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  obtain ⟨⟨M_rpow, hM_rpow_nn, hM_rpow⟩, ⟨L_rpow, hL_rpow_nn, hL_rpow⟩⟩ :=
    exists_bound_rpow_half_neighborhood α
  set S_vol : ℝ := (n : ℝ) * volume.real (ball (0 : E) 1)
  set C_bc : ℝ := S_vol / (2 - 2 * s) * (1 / 2 : ℝ) ^ (2 - 2 * s)
  have h2s : 0 < 2 - 2 * s := by linarith
  have hC_bc_nn : 0 ≤ C_bc := mul_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg) h2s.le)
    (Real.rpow_nonneg (by norm_num) _)
  set A_c : ℝ := M_rpow * M₀ + 2 * M₂ * (2 * R) ^ 2 + 2 * L_rpow * M₁ * (2 * R)
  have hA_c_nn : 0 ≤ A_c := add_nonneg (add_nonneg (mul_nonneg hM_rpow_nn hM₀_nn)
    (mul_nonneg (mul_nonneg zero_le_two hM₂_nn) (pow_nonneg (by linarith) 2)))
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL_rpow_nn) hM₁_nn) (by linarith))
  set C₁ : ℝ := D * C_bc * A_c
  refine ⟨C₁, mul_nonneg (mul_nonneg ha.D_pos.le hC_bc_nn) hA_c_nn,
    fun x ⟨hx_hs, hx_ball⟩ hint ↦ ?_⟩
  have hx_norm : ‖x‖ < 2 * R := mem_ball_zero_iff.mp hx_ball
  set d₀ : ℝ := ⟪x, η⟫_ℝ; have hd₀_pos : 0 < d₀ := mem_halfSpace_iff.mp hx_hs
  have hd₀_le : d₀ ≤ 2 * R :=
    ((real_inner_le_norm x η).trans (by rw [hη, mul_one])).trans hx_norm.le
  have hsub3R : closedBall x (d₀ / 2) ⊆ closedBall (0 : E) (3 * R) := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy; rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' y x]
  have hM₀x : |ψ x| ≤ M₀ :=
    (hMψ₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by linarith)))).trans (le_max_left _ _)
  let B₁ : ℝ := D * A_c * d₀ ^ (α - 2)
  have hd_a : d₀ ^ α ≤ (2 * R) ^ 2 * d₀ ^ (α - 2) := by
    rw [show d₀ ^ α = d₀ ^ (2 : ℝ) * d₀ ^ (α - 2) by
      rw [← Real.rpow_add hd₀_pos]; congr 1; ring, Real.rpow_two]; gcongr
  have hd_a1 : d₀ ^ (α - 1) ≤ (2 * R) * d₀ ^ (α - 2) := by
    rw [show d₀ ^ (α - 1) = d₀ ^ (1 : ℝ) * d₀ ^ (α - 2) by
      rw [← Real.rpow_add hd₀_pos]; congr 1; ring, Real.rpow_one]; gcongr
  have hdom1 : IntegrableOn (fun z : E ↦ B₁ * ‖z‖ ^ (2 - γ)) (ball (0 : E) (d₀ / 2)) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (by dsimp only [γ, n]; linarith)).const_mul B₁
  have hmono1 : ∫ z in ball (0 : E) (d₀ / 2), |conicalOpIntegrand a s v x z| ≤
      ∫ z in ball (0 : E) (d₀ / 2), B₁ * ‖z‖ ^ (2 - γ) := by
    refine setIntegral_mono_ae_restrict hint.abs.integrableOn hdom1 ?_
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
      ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
    have hz_lt : ‖z‖ < d₀ / 2 := mem_ball_zero_iff.mp hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne; set t : ℝ := ⟪z, η⟫_ℝ / d₀
    have hcs_z : |⟪z, η⟫_ℝ| ≤ ‖z‖ := by simpa [hη] using abs_real_inner_le_norm z η
    have ht_abs : |t| ≤ 1 / 2 := by
      dsimp only [t]; rw [abs_div, abs_of_pos hd₀_pos, div_le_iff₀ hd₀_pos]; linarith
    have ht_icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_le.mp ht_abs).1], (abs_le.mp ht_abs).2⟩
    have hp1 : 0 ≤ 1 + t := by linarith [ht_icc.1]
    have hp2 : 0 ≤ 1 - t := by linarith [ht_icc.2]
    have h_ip : ⟪x + z, η⟫_ℝ = d₀ * (1 + t) := by
      dsimp only [t]; rw [inner_add_left]; change d₀ + ⟪z, η⟫_ℝ = _; field_simp [hd₀_pos.ne']
    have h_in : ⟪x - z, η⟫_ℝ = d₀ * (1 - t) := by
      dsimp only [t]; rw [inner_sub_left]; change d₀ - ⟪z, η⟫_ℝ = _; field_simp [hd₀_pos.ne']
    have hdecomp : v (x + z) + v (x - z) - 2 * v x = d₀ ^ α *
        (((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x + (ψ (x + z) + ψ (x - z) - 2 * ψ x) +
        ((1 + t) ^ α - 1) * (ψ (x + z) - ψ x) + ((1 - t) ^ α - 1) * (ψ (x - z) - ψ x)) := by
      simp only [v, singularBoundaryCutoff_def, h_ip, h_in]
      change (max (d₀ * (1 + t)) 0) ^ α * ψ (x + z) + (max (d₀ * (1 - t)) 0) ^ α * ψ (x - z) -
          2 * ((max d₀ 0) ^ α * ψ x) = _
      rw [max_eq_left (mul_nonneg hd₀_pos.le hp1), max_eq_left (mul_nonneg hd₀_pos.le hp2),
        max_eq_left hd₀_pos.le, Real.mul_rpow hd₀_pos.le hp1, Real.mul_rpow hd₀_pos.le hp2]; ring
    have hψ2 := abs_second_diff_le_of_contDiffOn isOpen_univ hψ.contDiffOn (M := M₂)
      (subset_univ _) fun y hy ↦ (hMψ₂ (mem_image_of_mem _
        (hsub3R (closedBall_subset_closedBall hz_lt.le hy)))).trans (le_max_left _ _)
    have hψ_lip : ∀ w : E, ‖w‖ ≤ d₀ / 2 → |ψ (x + w) - ψ x| ≤ M₁ * ‖w‖ := fun w hw ↦ by
      have hmv := (convex_closedBall x ‖w‖).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hψ.differentiable (by norm_num)).differentiableAt)
        (fun y hy ↦ (hMψ₁ (mem_image_of_mem _
          (hsub3R (closedBall_subset_closedBall hw hy)))).trans (le_max_left Mψ₁ 0))
        (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
      rwa [Real.norm_eq_abs, add_sub_cancel_left] at hmv
    have ht_sq : t ^ 2 ≤ d₀ ^ (-2 : ℝ) * ‖z‖ ^ 2 := by
      have hsq : ⟪z, η⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
        simpa using sq_le_sq' (by linarith [abs_nonneg ⟪z, η⟫_ℝ]) hcs_z
      dsimp only [t]
      rw [div_pow, Real.rpow_neg hd₀_pos.le, Real.rpow_two, div_eq_mul_inv, mul_comm]; gcongr
    have ht_le : |t| ≤ d₀ ^ (-1 : ℝ) * ‖z‖ := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hd₀_pos, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]; gcongr
    have hd_a2 : d₀ ^ (α - 2) = d₀ ^ α * d₀ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hd₀_pos, ← sub_eq_add_neg]
    have hd_a1 : d₀ ^ (α - 1) = d₀ ^ α * d₀ ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hd₀_pos, ← sub_eq_add_neg]
    have hterm1 : d₀ ^ α * |((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x| ≤
        M_rpow * M₀ * d₀ ^ (α - 2) * ‖z‖ ^ 2 := by
      rw [abs_mul, hd_a2]
      calc d₀ ^ α * (|(1 + t) ^ α + (1 - t) ^ α - 2| * |ψ x|)
          ≤ d₀ ^ α * (M_rpow * (d₀ ^ (-2 : ℝ) * ‖z‖ ^ 2) * M₀) := by
            gcongr; exact (hM_rpow t ht_icc).trans (by gcongr)
        _ = M_rpow * M₀ * (d₀ ^ α * d₀ ^ (-2 : ℝ)) * ‖z‖ ^ 2 := by ring
    have hterm2 : d₀ ^ α * |ψ (x + z) + ψ (x - z) - 2 * ψ x| ≤ 2 * M₂ * d₀ ^ α * ‖z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hψ2 (Real.rpow_nonneg hd₀_pos.le _)).trans_eq (by ring)
    have hterm3 : d₀ ^ α * |((1 + t) ^ α - 1) * (ψ (x + z) - ψ x)| ≤
        L_rpow * M₁ * d₀ ^ (α - 1) * ‖z‖ ^ 2 := by
      rw [abs_mul, hd_a1]
      calc d₀ ^ α * (|(1 + t) ^ α - 1| * |ψ (x + z) - ψ x|)
          ≤ d₀ ^ α * (L_rpow * (d₀ ^ (-1 : ℝ) * ‖z‖) * (M₁ * ‖z‖)) := by
            gcongr; · exact (hL_rpow t ht_icc).trans (by gcongr)
            exact hψ_lip z hz_lt.le
        _ = L_rpow * M₁ * (d₀ ^ α * d₀ ^ (-1 : ℝ)) * ‖z‖ ^ 2 := by ring
    have hterm4 : d₀ ^ α * |((1 - t) ^ α - 1) * (ψ (x - z) - ψ x)| ≤
        L_rpow * M₁ * d₀ ^ (α - 1) * ‖z‖ ^ 2 := by
      rw [abs_mul, hd_a1, show 1 - t = 1 + (-t) from sub_eq_add_neg 1 t,
        show x - z = x + (-z) from sub_eq_add_neg x z]
      have hnt : (-t) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩
      calc d₀ ^ α * (|(1 + (-t)) ^ α - 1| * |ψ (x + (-z)) - ψ x|)
          ≤ d₀ ^ α * (L_rpow * (d₀ ^ (-1 : ℝ) * ‖z‖) * (M₁ * ‖z‖)) := by
            gcongr; · exact (hL_rpow (-t) hnt).trans (by rw [abs_neg]; gcongr)
            simpa [norm_neg] using hψ_lip (-z) (by rw [norm_neg]; exact hz_lt.le)
        _ = L_rpow * M₁ * (d₀ ^ α * d₀ ^ (-1 : ℝ)) * ‖z‖ ^ 2 := by ring
    have hnum_bd : |v (x + z) + v (x - z) - 2 * v x| ≤ (B₁ / D) * ‖z‖ ^ 2 := by
      rw [hdecomp, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hd₀_pos α)]
      have ha_t := abs_add_le (((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x +
        (ψ (x + z) + ψ (x - z) - 2 * ψ x) + ((1 + t) ^ α - 1) * (ψ (x + z) - ψ x))
        (((1 - t) ^ α - 1) * (ψ (x - z) - ψ x))
      have hb_t := abs_add_le (((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x +
        (ψ (x + z) + ψ (x - z) - 2 * ψ x)) (((1 + t) ^ α - 1) * (ψ (x + z) - ψ x))
      have hc_t := abs_add_le (((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x)
        (ψ (x + z) + ψ (x - z) - 2 * ψ x)
      have htri := mul_le_mul_of_nonneg_left (by linarith :
        |((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x + (ψ (x + z) + ψ (x - z) - 2 * ψ x) +
          ((1 + t) ^ α - 1) * (ψ (x + z) - ψ x) + ((1 - t) ^ α - 1) * (ψ (x - z) - ψ x)| ≤
        |((1 + t) ^ α + (1 - t) ^ α - 2) * ψ x| + |ψ (x + z) + ψ (x - z) - 2 * ψ x| +
          |((1 + t) ^ α - 1) * (ψ (x + z) - ψ x)| + |((1 - t) ^ α - 1) * (ψ (x - z) - ψ x)|)
        (Real.rpow_pos_of_pos hd₀_pos α).le
      have hcoeff_le : M_rpow * M₀ * d₀ ^ (α - 2) + 2 * M₂ * d₀ ^ α +
          2 * L_rpow * M₁ * d₀ ^ (α - 1) ≤ A_c * d₀ ^ (α - 2) := by
        calc M_rpow * M₀ * d₀ ^ (α - 2) + 2 * M₂ * d₀ ^ α + 2 * L_rpow * M₁ * d₀ ^ (α - 1)
            ≤ M_rpow * M₀ * d₀ ^ (α - 2) + 2 * M₂ * ((2 * R) ^ 2 * d₀ ^ (α - 2)) +
                2 * L_rpow * M₁ * ((2 * R) * d₀ ^ (α - 2)) := by gcongr
          _ = A_c * d₀ ^ (α - 2) := by dsimp only [A_c]; ring
      have hdiv_eq : B₁ / D = A_c * d₀ ^ (α - 2) := by
        dsimp only [B₁]; field_simp [ha.D_pos.ne']
      rw [hdiv_eq]
      exact htri.trans (by linarith [mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖z‖)])
    rw [conicalOpIntegrand_def, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos γ),
      abs_of_nonneg (ha.nonneg_unit hz_ne)]
    calc |v (x + z) + v (x - z) - 2 * v x| / ‖z‖ ^ γ * a (‖z‖⁻¹ • z)
        ≤ ((B₁ / D) * ‖z‖ ^ 2) / ‖z‖ ^ γ * D :=
          mul_le_mul (div_le_div_of_nonneg_right hnum_bd (Real.rpow_nonneg (norm_nonneg z) γ))
            (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
            (div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.D_pos.le hA_c_nn)
              (Real.rpow_nonneg hd₀_pos.le _)) ha.D_pos.le) (sq_nonneg _))
              (Real.rpow_nonneg (norm_nonneg z) γ))
      _ = B₁ * (‖z‖ ^ (2 : ℝ) / ‖z‖ ^ γ) := by rw [Real.rpow_two]; field_simp [ha.D_pos.ne']
      _ = B₁ * ‖z‖ ^ (2 - γ) := by rw [← Real.rpow_sub hz_pos]
  have hrad := TauCeti.integral_norm_rpow_ball (E := E) (mu := volume)
    (s := 2 - γ) (by dsimp only [γ, n]; linarith) (half_pos hd₀_pos).le (R := d₀ / 2)
  rw [show (n : ℝ) + (2 - γ) = 2 - 2 * s by dsimp only [γ]; ring,
    Real.div_rpow hd₀_pos.le zero_le_two] at hrad
  rw [integral_const_mul, hrad] at hmono1; refine hmono1.trans_eq ?_
  have hp : d₀ ^ (α - 2) * d₀ ^ (2 - 2 * s) = d₀ ^ (α - 2 * s) := by
    rw [← Real.rpow_add hd₀_pos]; congr 1; ring
  have h2p : (2 ^ (2 - 2 * s))⁻¹ = (1 / 2 : ℝ) ^ (2 - 2 * s) := by
    rw [one_div, Real.inv_rpow zero_le_two]
  dsimp only [B₁, C₁, C_bc, S_vol]
  calc D * A_c * d₀ ^ (α - 2) * ((n : ℝ) * volume.real (ball (0 : E) 1) *
        (d₀ ^ (2 - 2 * s) / 2 ^ (2 - 2 * s) / (2 - 2 * s)))
      = D * ((n : ℝ) * volume.real (ball (0 : E) 1) / (2 - 2 * s) * (2 ^ (2 - 2 * s))⁻¹) *
          A_c * (d₀ ^ (α - 2) * d₀ ^ (2 - 2 * s)) := by ring
    _ = D * ((n : ℝ) * volume.real (ball (0 : E) 1) / (2 - 2 * s) * (1 / 2 : ℝ) ^ (2 - 2 * s)) *
          A_c * d₀ ^ (α - 2 * s) := by rw [h2p, hp]

private lemma exists_bound_cutoff_shell2 [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α R : ℝ}
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) (hα₀ : 0 < α)
    {ψ : E → ℝ} (hR : 0 < R) {M₀ : ℝ} (hM₀ : ∀ y, |ψ y| ≤ M₀) :
    ∃ C₂ ≥ (0 : ℝ), ∀ x ∈ halfSpace η ∩ ball (0 : E) (2 * R),
      Integrable (conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x) volume →
      ∫ z in closedBall (0 : E) (3 * R) \ ball (0 : E) (⟪x, η⟫_ℝ / 2),
          |conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x z| ≤
        C₂ * ⟪x, η⟫_ℝ ^ (-max (2 * s - α) (1 / 2)) := by
  let v := singularBoundaryCutoff η α ψ; set n : ℕ := Module.finrank ℝ E
  set γ : ℝ := (n : ℝ) + 2 * s; set γ₀ : ℝ := max (2 * s - α) (1 / 2); set q : ℝ := α - 2 * s + γ₀
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq_nn : 0 ≤ q := by dsimp only [q, γ₀]; linarith [le_max_left (2 * s - α) (1 / 2)]
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  set B₂ : ℝ := D * (2 * 3 ^ α + 2 * 2 ^ α) * M₀
  have hB₂_nn : 0 ≤ B₂ := mul_nonneg (mul_nonneg ha.D_pos.le (by positivity)) hM₀_nn
  set S_vol : ℝ := (n : ℝ) * volume.real (ball (0 : E) 1)
  have hS_vol_nn : 0 ≤ S_vol := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  refine ⟨B₂ * S_vol * (3 * R) ^ q * (2 ^ γ₀ / γ₀), mul_nonneg (mul_nonneg (mul_nonneg hB₂_nn
    hS_vol_nn) (Real.rpow_nonneg (by linarith) q)) (div_nonneg (by positivity) hγ₀_pos.le),
    fun x ⟨hx_hs, hx_ball⟩ hint ↦ ?_⟩
  set d₀ : ℝ := ⟪x, η⟫_ℝ; have hd₀_pos : 0 < d₀ := mem_halfSpace_iff.mp hx_hs
  have hd₀_le : d₀ ≤ 2 * R := ((real_inner_le_norm x η).trans (by rw [hη, mul_one])).trans
    (mem_ball_zero_iff.mp hx_ball).le
  have hd2_lt : d₀ / 2 < 3 * R := by linarith
  let S₂ := closedBall (0 : E) (3 * R) \ ball (0 : E) (d₀ / 2)
  have hS₂_meas : MeasurableSet S₂ :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hI2_int : IntegrableOn (fun z : E ↦ ‖z‖ ^ (α - γ)) S₂ volume :=
    (continuous_norm.continuousOn.rpow_const fun z hz ↦ Or.inl (by
      rw [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hz; linarith)).integrableOn_compact
      ((isCompact_closedBall 0 (3 * R)).diff isOpen_ball)
  have hmono2 : ∫ z in S₂, |conicalOpIntegrand a s v x z| ≤ B₂ * ∫ z in S₂, ‖z‖ ^ (α - γ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hint.abs.integrableOn (hI2_int.const_mul B₂) ?_
    filter_upwards [ae_restrict_mem hS₂_meas] with z hz
    have hz_ge : d₀ / 2 ≤ ‖z‖ := by rw [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hz; exact hz.2
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hcs_z : |⟪z, η⟫_ℝ| ≤ ‖z‖ := by simpa [hη] using abs_real_inner_le_norm z η
    have hv_bd : ∀ (y : E) (c : ℝ), 0 ≤ c → max ⟪y, η⟫_ℝ 0 ≤ c * ‖z‖ →
        |v y| ≤ c ^ α * M₀ * ‖z‖ ^ α := fun y c hc hmax ↦ by
      rw [show v y = (max ⟪y, η⟫_ℝ 0) ^ α * ψ y from singularBoundaryCutoff_def η α ψ y,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hmax hα₀.le) (hM₀ _)
        (abs_nonneg _) (Real.rpow_nonneg (mul_nonneg hc (norm_nonneg z)) _)).trans_eq
        (by rw [Real.mul_rpow hc (norm_nonneg z)]; ring)
    have h1 := hv_bd (x + z) 3 (by norm_num)
      (max_le (by rw [inner_add_left]; linarith [(abs_le.mp hcs_z).2]) (by positivity))
    have h2 := hv_bd (x - z) 3 (by norm_num)
      (max_le (by rw [inner_sub_left]; linarith [(abs_le.mp hcs_z).1]) (by positivity))
    have h3 : |v x| ≤ 2 ^ α * M₀ * ‖z‖ ^ α := by
      simpa only [v] using hv_bd x 2 zero_le_two (max_le (by linarith) (by positivity))
    have hv_sum_le : |v (x + z) + v (x - z) - 2 * v x| ≤
        (2 * 3 ^ α + 2 * 2 ^ α) * M₀ * ‖z‖ ^ α := by
      have ht1 := abs_sub (v (x + z) + v (x - z)) (2 * v x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1
      linarith [abs_add_le (v (x + z)) (v (x - z))]
    rw [conicalOpIntegrand_def, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos γ),
      abs_of_nonneg (ha.nonneg_unit hz_ne)]
    calc |v (x + z) + v (x - z) - 2 * v x| / ‖z‖ ^ γ * a (‖z‖⁻¹ • z)
        ≤ ((2 * 3 ^ α + 2 * 2 ^ α) * M₀ * ‖z‖ ^ α) / ‖z‖ ^ γ * D :=
          mul_le_mul (div_le_div_of_nonneg_right hv_sum_le (Real.rpow_nonneg (norm_nonneg z) γ))
            (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne)
            (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hM₀_nn)
              (Real.rpow_nonneg (norm_nonneg z) α)) (Real.rpow_nonneg (norm_nonneg z) γ))
      _ = D * (2 * 3 ^ α + 2 * 2 ^ α) * M₀ * (‖z‖ ^ α / ‖z‖ ^ γ) := by ring
      _ = B₂ * ‖z‖ ^ (α - γ) := by dsimp only [B₂]; rw [← Real.rpow_sub hz_pos]
  have hrad := integral_norm_rpow_closedBall_sdiff_ball (E := E) (p := α - γ)
    (half_pos hd₀_pos) hd2_lt.le
  rw [show (Module.finrank ℝ E : ℝ) - 1 + (α - γ) = α - 1 - 2 * s by dsimp only [γ, n]; ring]
    at hrad; rw [hrad] at hmono2
  have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ (α - 1 - 2 * s)) (Icc (d₀ / 2) (3 * R)) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (by change r ≠ 0; linarith [hr.1])
  have hc2 : ContinuousOn (fun r : ℝ ↦ (3 * R) ^ q * r ^ (-γ₀ - 1)) (Icc (d₀ / 2) (3 * R)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
      Or.inl (by change r ≠ 0; linarith [hr.1]))
  have hint_le : ∫ r in (d₀ / 2)..(3 * R), r ^ (α - 1 - 2 * s) ≤
      (3 * R) ^ q * ∫ r in (d₀ / 2)..(3 * R), r ^ (-γ₀ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hd2_lt.le
      (hc1.intervalIntegrable_of_Icc hd2_lt.le) (hc2.intervalIntegrable_of_Icc hd2_lt.le)
      fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hd₀_pos) hr.1
    rw [show α - 1 - 2 * s = q + (-γ₀ - 1) by dsimp only [q]; ring, Real.rpow_add hr_pos]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr_pos.le hr.2 hq_nn)
      (Real.rpow_nonneg hr_pos.le _)
  have hint_r := integral_rpow (r := -γ₀ - 1) (a := d₀ / 2) (b := 3 * R)
    (Or.inr ⟨by linarith, notMem_uIcc_of_lt (half_pos hd₀_pos) (by linarith)⟩)
  rw [show -γ₀ - 1 + 1 = -γ₀ by ring] at hint_r
  have hd_half : (d₀ / 2) ^ (-γ₀) = 2 ^ γ₀ * d₀ ^ (-γ₀) := by
    rw [Real.div_rpow hd₀_pos.le zero_le_two, div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  have hdiv_le : ((3 * R) ^ (-γ₀) - (d₀ / 2) ^ (-γ₀)) / (-γ₀) ≤ (2 ^ γ₀ / γ₀) * d₀ ^ (-γ₀) := by
    rw [← neg_div_neg_eq, neg_sub, neg_neg, hd_half]
    have hR_nn : 0 ≤ (3 * R) ^ (-γ₀) := Real.rpow_nonneg (by linarith) _
    calc (2 ^ γ₀ * d₀ ^ (-γ₀) - (3 * R) ^ (-γ₀)) / γ₀
        ≤ (2 ^ γ₀ * d₀ ^ (-γ₀)) / γ₀ := div_le_div_of_nonneg_right (by linarith) hγ₀_pos.le
      _ = (2 ^ γ₀ / γ₀) * d₀ ^ (-γ₀) := by ring
  calc ∫ z in S₂, |conicalOpIntegrand a s v x z|
      ≤ B₂ * (S_vol * ∫ r in (d₀ / 2)..(3 * R), r ^ (α - 1 - 2 * s)) := hmono2
    _ ≤ B₂ * (S_vol * ((3 * R) ^ q * ((2 ^ γ₀ / γ₀) * d₀ ^ (-γ₀)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hS_vol_nn) hB₂_nn
        exact hint_le.trans (mul_le_mul_of_nonneg_left (hint_r ▸ hdiv_le)
          (Real.rpow_nonneg (by linarith) q))
    _ = B₂ * S_vol * (3 * R) ^ q * (2 ^ γ₀ / γ₀) * d₀ ^ (-γ₀) := by dsimp only [γ₀]; ring

private lemma exists_bound_singularBoundaryCutoff_near [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hR1 : 1 < R)
    (hψ_zero : ∀ y : E, R ≤ ‖y‖ → ψ y = 0) :
    ∃ C_near > 0, ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ halfSpace η ∩ ball (0 : E) (2 * R),
      Integrable (conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x) volume ∧
      ∫ z : E, |conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x z| ≤
        C_near * (1 + ⟪x, η⟫_ℝ ^ (-γ₀)) := by
  let v := singularBoundaryCutoff η α ψ
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα
  have hα_sub : 2 * s - 1 < α := (le_max_right 0 (2 * s - 1)).trans_lt hα
  have hv_W : MemWeightedLs s v :=
    (memGrowthLs_singularBoundaryCutoff (η := η) hs₀ hα₀.le hψ.continuous
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy ↦
        mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt ↦ hy (hψ_zero y hgt.le)))).memWeightedLs
  set n : ℕ := Module.finrank ℝ E; set γ : ℝ := (n : ℝ) + 2 * s
  set γ₀ : ℝ := max (2 * s - α) (1 / 2); set q : ℝ := α - 2 * s + γ₀
  have hγ₀_mem : γ₀ ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp only [γ₀]
    exact ⟨le_trans (by norm_num) (le_max_right _ _), max_lt (by linarith) (by norm_num)⟩
  have hq_nn : 0 ≤ q := by dsimp only [q, γ₀]; linarith [le_max_left (2 * s - α) (1 / 2)]
  have hR_pos : 0 < R := by linarith
  obtain ⟨Mψ₀, hMψ₀⟩ := (isCompact_closedBall (0 : E) (3 * R)).bddAbove_image
    hψ.continuous.continuousOn.abs
  set M₀ : ℝ := max Mψ₀ 0; have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ y : E, |ψ y| ≤ M₀ := fun y ↦ by
    rcases le_or_gt R ‖y‖ with hy | hy
    · rw [hψ_zero y hy, abs_zero]; exact hM₀_nn
    · exact (hMψ₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by linarith)))).trans
        (le_max_left _ _)
  obtain ⟨C₁, hC₁_nn, hsh1_all⟩ := exists_bound_cutoff_shell1 hs₁ ha hη hψ hR_pos
  obtain ⟨C₂, hC₂_nn, hsh2_all⟩ := exists_bound_cutoff_shell2 ha hη hα₀ hR_pos hM₀
  have hI3_int : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-γ)) (ball (0 : E) (3 * R))ᶜ volume :=
    integrableOn_norm_rpow_compl_ball (E := E) (by dsimp only [γ, n]; linarith) (by linarith)
  set I3 : ℝ := ∫ z in (ball (0 : E) (3 * R))ᶜ, ‖z‖ ^ (-γ)
  have hI3_nn : 0 ≤ I3 :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity
  set C₁' : ℝ := C₁ * (2 * R) ^ q; set C₃ : ℝ := D * (2 * (2 * R) ^ α * M₀) * I3
  have hC₁'_nn : 0 ≤ C₁' := mul_nonneg hC₁_nn (Real.rpow_nonneg (by linarith) q)
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (mul_nonneg ha.D_pos.le (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg (by linarith) α)) hM₀_nn)) hI3_nn
  refine ⟨C₁' + C₂ + C₃ + 1, by linarith, γ₀, hγ₀_mem, fun x ⟨hx_hs, hx_ball⟩ ↦ ?_⟩
  have hx_norm : ‖x‖ < 2 * R := mem_ball_zero_iff.mp hx_ball
  have hint := integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hv_W
    ((contDiffOn_singularBoundaryCutoff hψ.contDiffOn).contDiffAt
      ((isOpen_halfSpace η).mem_nhds hx_hs))
  refine ⟨hint, ?_⟩
  set d₀ : ℝ := ⟪x, η⟫_ℝ; have hd₀_pos : 0 < d₀ := mem_halfSpace_iff.mp hx_hs
  have hd₀_le : d₀ ≤ 2 * R :=
    ((real_inner_le_norm x η).trans (by rw [hη, mul_one])).trans hx_norm.le
  let S₁ := ball (0 : E) (d₀ / 2); let S₂ := closedBall (0 : E) (3 * R) \ ball (0 : E) (d₀ / 2)
  let S₃ := (closedBall (0 : E) (3 * R))ᶜ
  have hS₃_meas : MeasurableSet S₃ := isClosed_closedBall.measurableSet.compl
  have hS₂_meas : MeasurableSet S₂ :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hsplit : ∫ z : E, |conicalOpIntegrand a s v x z| =
      (∫ z in S₁, |conicalOpIntegrand a s v x z|) +
      (∫ z in S₂, |conicalOpIntegrand a s v x z|) +
      ∫ z in S₃, |conicalOpIntegrand a s v x z| := by
    rw [← integral_add_compl hS₃_meas hint.abs, show S₃ᶜ = S₁ ∪ S₂ by
      ext z; simp only [mem_compl_iff, mem_union, S₁, S₂, S₃, Set.mem_sdiff,
        mem_closedBall_zero_iff, mem_ball_zero_iff, not_not]
      exact ⟨fun h ↦ (lt_or_ge ‖z‖ (d₀ / 2)).elim Or.inl fun h' ↦ Or.inr ⟨h, not_lt.mpr h'⟩,
        fun h ↦ h.elim (fun h' ↦ by linarith) And.left⟩,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        dsimp only [S₁, S₂] at h1 h2; exact h2.2 h1)
        hS₂_meas hint.abs.integrableOn hint.abs.integrableOn]; ring
  have h_sh1 : ∫ z in S₁, |conicalOpIntegrand a s v x z| ≤ C₁' * (1 + d₀ ^ (-γ₀)) := by
    have hd_pow : d₀ ^ (α - 2 * s) ≤ (2 * R) ^ q * d₀ ^ (-γ₀) := by
      rw [show α - 2 * s = q + -γ₀ by dsimp only [q]; ring, Real.rpow_add hd₀_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd₀_pos.le hd₀_le hq_nn) (by positivity)
    calc ∫ z in S₁, |conicalOpIntegrand a s v x z| ≤ C₁ * d₀ ^ (α - 2 * s) :=
          hsh1_all x ⟨hx_hs, hx_ball⟩ hint
      _ ≤ C₁ * ((2 * R) ^ q * d₀ ^ (-γ₀)) := mul_le_mul_of_nonneg_left hd_pow hC₁_nn
      _ ≤ C₁' * (1 + d₀ ^ (-γ₀)) := by dsimp only [C₁']; nlinarith
  have h_sh2 : ∫ z in S₂, |conicalOpIntegrand a s v x z| ≤ C₂ * (1 + d₀ ^ (-γ₀)) := by
    calc ∫ z in S₂, |conicalOpIntegrand a s v x z| ≤ C₂ * d₀ ^ (-γ₀) :=
          hsh2_all x ⟨hx_hs, hx_ball⟩ hint
      _ ≤ C₂ * (1 + d₀ ^ (-γ₀)) := by nlinarith
  have h_sh3 : ∫ z in S₃, |conicalOpIntegrand a s v x z| ≤ C₃ * (1 + d₀ ^ (-γ₀)) := by
    have hS₃_sub : S₃ ⊆ (ball (0 : E) (3 * R))ᶜ := fun z hz ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hz.le
    have hmono3 : ∫ z in S₃, |conicalOpIntegrand a s v x z| ≤
        ∫ z in S₃, D * (2 * (2 * R) ^ α * M₀) * ‖z‖ ^ (-γ) := by
      refine setIntegral_mono_ae_restrict hint.abs.integrableOn
        ((hI3_int.mono_set hS₃_sub).const_mul _) ?_
      filter_upwards [ae_restrict_mem hS₃_meas] with z hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      have hz_pos : 0 < ‖z‖ := by linarith
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hx1 : R ≤ ‖x + z‖ := by
        have := norm_sub_le (x + z) x; rw [add_sub_cancel_left] at this; linarith
      have hx2 : R ≤ ‖x - z‖ := by linarith [norm_sub_norm_le z x, norm_sub_rev x z]
      have hv1 : v (x + z) = 0 := by simp [v, singularBoundaryCutoff_def, hψ_zero _ hx1]
      have hv2 : v (x - z) = 0 := by simp [v, singularBoundaryCutoff_def, hψ_zero _ hx2]
      have hvx_bd : |v x| ≤ (2 * R) ^ α * M₀ := by
        dsimp only [v]; rw [singularBoundaryCutoff_of_mem_halfSpace α ψ hx_hs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hd₀_pos α)]
        exact mul_le_mul (Real.rpow_le_rpow hd₀_pos.le hd₀_le hα₀.le) (hM₀ x)
          (abs_nonneg _) (by positivity)
      rw [conicalOpIntegrand_def, hv1, hv2, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hz_pos γ), abs_of_nonneg (ha.nonneg_unit hz_ne),
        zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg hz_pos.le, div_eq_mul_inv]
      calc 2 * |v x| * (‖z‖ ^ γ)⁻¹ * a (‖z‖⁻¹ • z)
          ≤ 2 * ((2 * R) ^ α * M₀) * (‖z‖ ^ γ)⁻¹ * D :=
            mul_le_mul (by gcongr) (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne) (by positivity)
        _ = D * (2 * (2 * R) ^ α * M₀) * (‖z‖ ^ γ)⁻¹ := by ring
    have h1 : 1 ≤ 1 + d₀ ^ (-γ₀) := by linarith [Real.rpow_nonneg hd₀_pos.le (-γ₀)]
    calc ∫ z in S₃, |conicalOpIntegrand a s v x z|
        ≤ D * (2 * (2 * R) ^ α * M₀) * ∫ z in S₃, ‖z‖ ^ (-γ) :=
          hmono3.trans_eq (integral_const_mul _ _)
      _ ≤ C₃ := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hI3_int (ae_of_all _ fun _ ↦ by positivity)
              hS₃_sub.eventuallySubset)
            (mul_nonneg ha.D_pos.le (mul_nonneg (mul_nonneg zero_le_two
              (Real.rpow_nonneg (by linarith) α)) hM₀_nn))
      _ ≤ C₃ * (1 + d₀ ^ (-γ₀)) := by nlinarith
  have h1 : 0 ≤ 1 + d₀ ^ (-γ₀) := by linarith [Real.rpow_nonneg hd₀_pos.le (-γ₀)]
  rw [hsplit]
  calc (∫ z in S₁, |conicalOpIntegrand a s v x z|) + (∫ z in S₂, |conicalOpIntegrand a s v x z|) +
        ∫ z in S₃, |conicalOpIntegrand a s v x z|
      ≤ C₁' * (1 + d₀ ^ (-γ₀)) + C₂ * (1 + d₀ ^ (-γ₀)) + C₃ * (1 + d₀ ^ (-γ₀)) :=
        add_le_add (add_le_add h_sh1 h_sh2) h_sh3
    _ ≤ (C₁' + C₂ + C₃ + 1) * (1 + d₀ ^ (-γ₀)) := by nlinarith

private lemma exists_global_bound_u_of_hasBoundedC2
    {η : E} {s : ℝ} {u : E → ℝ}
    (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    ∃ δ ∈ Set.Ioc 0 (2 * s), ∃ β > 0, ∀ x : E, |u x| ≤ β * (1 + ‖x‖) ^ (2 * s - δ) := by
  refine hu_growth.exists_global_one_add_norm_bound fun R _ ↦ ?_
  let K : Set E := closedBall (0 : E) R ∩ closure (halfSpace η)
  have hK : IsCompact K := (isCompact_closedBall (0 : E) R).inter_right isClosed_closure
  obtain ⟨M, hM0, hM⟩ := hu_c2.exists_bound hK inter_subset_right
  refine ⟨M, fun x hx ↦ ?_⟩
  by_cases hx_hs : x ∈ halfSpace η
  · exact (hM x ⟨⟨hx, subset_closure hx_hs⟩, hx_hs⟩).1
  · rw [hu_zero x hx_hs, abs_zero]; exact hM0

private lemma exists_bound_integral_abs_conicalOpIntegrand_halfSpace_u
    [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hR : 0 < R)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    ∃ C > 0, ∀ x ∈ halfSpace η ∩ ball (0 : E) R,
      Integrable (conicalOpIntegrand a s u x) volume ∧
      ∫ z : E, |conicalOpIntegrand a s u x z| ≤ C * ⟪x, η⟫_ℝ ^ (-2 * s) := by
  obtain ⟨δ, hδ, β, hβ, hu_bd⟩ := exists_global_bound_u_of_hasBoundedC2 hu_growth hu_zero hu_c2
  obtain ⟨M₂, hM₂0, hM₂⟩ := hu_c2.exists_bound
    ((isCompact_closedBall (0 : E) (2 * R)).inter_right isClosed_closure) inter_subset_right
  set n := Module.finrank ℝ E; set γ : ℝ := (n : ℝ) + 2 * s
  set I_a := ∫ w in (ball (0 : E) 1)ᶜ, ‖w‖ ^ (-γ)
  set I_b := ∫ w in (ball (0 : E) 1)ᶜ, ‖w‖ ^ (-((n : ℝ) + δ))
  have hI_a_nn : 0 ≤ I_a :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity
  have hI_b_nn : 0 ≤ I_b :=
    setIntegral_nonneg isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity
  set p : ℝ := 2 * s - δ; have hp0 : 0 ≤ p := sub_nonneg.mpr hδ.2
  set A_const : ℝ := 2 * β * 2 ^ p * (1 + R) ^ p + 2 * M₂; set B_grow : ℝ := 2 * β * 2 ^ p
  have hD_nn : 0 ≤ D := ha.D_pos.le; have h2s : 0 < 2 - 2 * s := by linarith
  have hA_nn : 0 ≤ A_const := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.le)
    (Real.rpow_nonneg zero_le_two p)) (Real.rpow_nonneg (by linarith) p))
    (mul_nonneg zero_le_two hM₂0)
  have hB_nn : 0 ≤ B_grow :=
    mul_nonneg (mul_nonneg zero_le_two hβ.le) (Real.rpow_nonneg zero_le_two p)
  set C_near : ℝ := 2 * M₂ * D * ((n : ℝ) * volume.real (ball (0 : E) 1) / (2 - 2 * s)) * R ^ 2
  set C_far_a : ℝ := D * A_const * I_a; set C_far_b : ℝ := D * B_grow * I_b * R ^ p
  set C : ℝ := C_near + C_far_a + C_far_b + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_near := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM₂0) hD_nn)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg) h2s.le))
      (pow_nonneg hR.le 2)
    have h2 : 0 ≤ C_far_a := mul_nonneg (mul_nonneg hD_nn hA_nn) hI_a_nn
    have h3 : 0 ≤ C_far_b :=
      mul_nonneg (mul_nonneg (mul_nonneg hD_nn hB_nn) hI_b_nn) (Real.rpow_nonneg hR.le p)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun x ⟨hx_hs, hx_ball⟩ ↦ ?_⟩
  have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx_ball
  have hint := integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hu_growth.memWeightedLs
    (hu_c2.contDiffOn.contDiffAt ((isOpen_halfSpace η).mem_nhds hx_hs))
  refine ⟨hint, ?_⟩
  set d₀ : ℝ := ⟪x, η⟫_ℝ; have hd₀_pos : 0 < d₀ := mem_halfSpace_iff.mp hx_hs
  have hd₀_lt : d₀ < R := ((real_inner_le_norm x η).trans (by rw [hη, mul_one])).trans_lt hx_norm
  rw [← integral_add_compl isOpen_ball.measurableSet hint.abs (s := ball (0 : E) d₀)]
  have hnear_le :
      ∫ z in ball (0 : E) d₀, |conicalOpIntegrand a s u x z| ≤ C_near * d₀ ^ (-2 * s) := by
    have hdom : IntegrableOn (fun z : E ↦ 2 * M₂ * D * ‖z‖ ^ (2 - γ)) (ball (0 : E) d₀) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (by dsimp only [γ, n]; linarith)).const_mul _
    have hmono : ∫ z in ball (0 : E) d₀, |conicalOpIntegrand a s u x z| ≤
        ∫ z in ball (0 : E) d₀, 2 * M₂ * D * ‖z‖ ^ (2 - γ) := by
      refine setIntegral_mono_ae_restrict hint.abs.integrableOn hdom ?_
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun z hz ↦ hz),
        ae_restrict_of_ae (ae_ne_zero (E := E))] with z hz hz_ne
      have hz_lt : ‖z‖ < d₀ := mem_ball_zero_iff.mp hz
      have hball_sub : closedBall x ‖z‖ ⊆ halfSpace η := fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm] at hy; rw [mem_halfSpace_iff]
        have hcs : |⟪y - x, η⟫_ℝ| ≤ ‖y - x‖ := by simpa [hη] using abs_real_inner_le_norm (y - x) η
        linarith [(abs_le.mp (hcs.trans hy)).1, inner_sub_left (𝕜 := ℝ) y x η]
      have h2 := abs_second_diff_le_of_contDiffOn (isOpen_halfSpace η) hu_c2.contDiffOn hball_sub
        fun y hy ↦ (hM₂ y ⟨⟨mem_closedBall_zero_iff.mpr (by
          rw [mem_closedBall, dist_eq_norm] at hy; linarith [norm_le_insert' y x]),
          subset_closure (hball_sub hy)⟩, hball_sub hy⟩).2.2
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      rw [conicalOpIntegrand_def, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos γ),
        abs_of_nonneg (ha.nonneg_unit hz_ne)]
      calc |u (x + z) + u (x - z) - 2 * u x| / ‖z‖ ^ γ * a (‖z‖⁻¹ • z)
          ≤ (2 * M₂ * ‖z‖ ^ 2) / ‖z‖ ^ γ * D :=
            mul_le_mul (by gcongr) (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne) (by positivity)
        _ = 2 * M₂ * D * (‖z‖ ^ (2 : ℝ) / ‖z‖ ^ γ) := by rw [Real.rpow_two]; ring
        _ = 2 * M₂ * D * ‖z‖ ^ (2 - γ) := by rw [← Real.rpow_sub hz_pos]
    have hrad := TauCeti.integral_norm_rpow_ball (E := E) (mu := volume)
      (s := 2 - γ) (by dsimp only [γ, n]; linarith) hd₀_pos.le (R := d₀)
    rw [show (n : ℝ) + (2 - γ) = 2 - 2 * s by dsimp only [γ]; ring] at hrad
    have hpow_le : d₀ ^ (2 - 2 * s) ≤ R ^ 2 * d₀ ^ (-2 * s) := by
      rw [show d₀ ^ (2 - 2 * s) = d₀ ^ (2 : ℝ) * d₀ ^ (-2 * s) by
        rw [← Real.rpow_add hd₀_pos]; congr 1; ring, Real.rpow_two]; gcongr
    rw [integral_const_mul, hrad] at hmono
    calc ∫ z in ball (0 : E) d₀, |conicalOpIntegrand a s u x z|
        ≤ 2 * M₂ * D * ((n : ℝ) * volume.real (ball (0 : E) 1) / (2 - 2 * s)) *
            d₀ ^ (2 - 2 * s) := hmono.trans_eq (by ring)
      _ ≤ 2 * M₂ * D * ((n : ℝ) * volume.real (ball (0 : E) 1) / (2 - 2 * s)) *
            (R ^ 2 * d₀ ^ (-2 * s)) := by gcongr
      _ = C_near * d₀ ^ (-2 * s) := by dsimp only [C_near]; ring
  have hfar_le : ∫ z in (ball (0 : E) d₀)ᶜ, |conicalOpIntegrand a s u x z| ≤
      (C_far_a + C_far_b) * d₀ ^ (-2 * s) := by
    have hdom1 : IntegrableOn (fun z : E ↦ D * A_const * ‖z‖ ^ (-γ)) (ball (0 : E) d₀)ᶜ volume :=
      (integrableOn_norm_rpow_compl_ball (E := E) (by dsimp only [γ, n]; linarith)
        hd₀_pos).const_mul _
    have hdom2 : IntegrableOn (fun z : E ↦ D * B_grow * ‖z‖ ^ (-((n : ℝ) + δ)))
        (ball (0 : E) d₀)ᶜ volume :=
      (integrableOn_norm_rpow_compl_ball (E := E) (by linarith [hδ.1]) hd₀_pos).const_mul _
    have hmono : ∫ z in (ball (0 : E) d₀)ᶜ, |conicalOpIntegrand a s u x z| ≤
        ∫ z in (ball (0 : E) d₀)ᶜ,
          (D * A_const * ‖z‖ ^ (-γ) + D * B_grow * ‖z‖ ^ (-((n : ℝ) + δ))) := by
      refine setIntegral_mono_ae_restrict hint.abs.integrableOn (hdom1.add hdom2) ?_
      filter_upwards [ae_restrict_mem isOpen_ball.isClosed_compl.measurableSet] with z hz
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      have hz_pos : 0 < ‖z‖ := hd₀_pos.trans_le hz; have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hux : |u x| ≤ M₂ := (hM₂ x ⟨⟨mem_closedBall_zero_iff.mpr (by linarith),
        subset_closure hx_hs⟩, hx_hs⟩).1
      have hpm : ∀ y : E, ‖y‖ ≤ R + ‖z‖ → |u y| ≤ β * 2 ^ p * ((1 + R) ^ p + ‖z‖ ^ p) :=
        fun y hy ↦ (hu_bd y).trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
          (by linarith) hp0).trans (rpow_add_le_two_rpow (a := 1 + R) (b := ‖z‖) (p := p)
            (by positivity) (norm_nonneg z) hp0)) hβ.le).trans_eq (by ring))
      have hadd_bd := hpm (x + z) ((norm_add_le x z).trans (by linarith))
      have hsub_bd := hpm (x - z) ((norm_sub_le x z).trans (by linarith))
      have hnum : |u (x + z) + u (x - z) - 2 * u x| ≤ A_const + B_grow * ‖z‖ ^ p := by
        have h1 := abs_sub (u (x + z) + u (x - z)) (2 * u x)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        have := abs_add_le (u (x + z)) (u (x - z)); dsimp only [A_const, B_grow]; linarith
      have hpow_div : ‖z‖ ^ p / ‖z‖ ^ γ = ‖z‖ ^ (-((n : ℝ) + δ)) := by
        rw [← Real.rpow_sub hz_pos]; congr 1; dsimp only [p, γ]; ring
      rw [conicalOpIntegrand_def, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos γ),
        abs_of_nonneg (ha.nonneg_unit hz_ne)]
      calc |u (x + z) + u (x - z) - 2 * u x| / ‖z‖ ^ γ * a (‖z‖⁻¹ • z)
          ≤ (A_const + B_grow * ‖z‖ ^ p) / ‖z‖ ^ γ * D :=
            mul_le_mul (by gcongr) (ha.le_upper_unit hz_ne) (ha.nonneg_unit hz_ne) (by positivity)
        _ = D * A_const * ‖z‖ ^ (-γ) + D * B_grow * ‖z‖ ^ (-((n : ℝ) + δ)) := by
            rw [Real.rpow_neg hz_pos.le, ← hpow_div]; ring
    rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul,
      integral_norm_rpow_compl_ball (E := E) (p := -γ) hd₀_pos,
      integral_norm_rpow_compl_ball (E := E) (p := -((n : ℝ) + δ)) hd₀_pos,
      show (Module.finrank ℝ E : ℝ) + -γ = -2 * s by dsimp only [γ, n]; ring,
      show (Module.finrank ℝ E : ℝ) + -((n : ℝ) + δ) = -δ by dsimp only [n]; ring] at hmono
    have hd_rel : d₀ ^ (-δ) ≤ R ^ p * d₀ ^ (-2 * s) := by
      rw [show d₀ ^ (-δ) = d₀ ^ p * d₀ ^ (-2 * s) by
        rw [← Real.rpow_add hd₀_pos]; congr 1; dsimp only [p]; ring]; gcongr
    calc ∫ z in (ball (0 : E) d₀)ᶜ, |conicalOpIntegrand a s u x z|
        ≤ D * A_const * (d₀ ^ (-2 * s) * I_a) + D * B_grow * (d₀ ^ (-δ) * I_b) := hmono
      _ ≤ D * A_const * (d₀ ^ (-2 * s) * I_a) +
            D * B_grow * ((R ^ p * d₀ ^ (-2 * s)) * I_b) := by gcongr
      _ = (C_far_a + C_far_b) * d₀ ^ (-2 * s) := by dsimp only [C_far_a, C_far_b]; ring
  have h1 : 0 ≤ d₀ ^ (-2 * s) := Real.rpow_nonneg hd₀_pos.le _; dsimp only [C]; nlinarith

/-- Bivariate `L¹(E × E)` integrability of
`u(x) * conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) x z`
under the hypotheses of half-space singular-cutoff integration by parts. -/
theorem integrable_prod_conicalOpIntegrand_singularBoundaryCutoff [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcpt : HasCompactSupport ψ)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    Integrable
      (fun p : E × E ↦ u p.1 * conicalOpIntegrand a s (singularBoundaryCutoff η α ψ) p.1 p.2)
      (volume.prod volume) := by
  let v := singularBoundaryCutoff η α ψ
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα
  have hv_cont : Continuous v := continuous_singularBoundaryCutoff hα₀.le hψ.continuous
  obtain ⟨R₀, hR₀⟩ := hcpt.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 2; have hR1 : 1 < R := lt_of_lt_of_le one_lt_two (le_max_right R₀ 2)
  have hψ_zero : ∀ y : E, R ≤ ‖y‖ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport
    fun hmem ↦ by
      linarith [mem_ball_zero_iff.mp ((hR₀.trans (ball_subset_ball (le_max_left R₀ 2))) hmem)]
  obtain ⟨C_far, hC_far, hfar⟩ :=
    exists_bound_singularBoundaryCutoff_far hs₀ hs₁ ha hη hα₀ hψ.continuous hR1 hψ_zero
  obtain ⟨C_near, hC_near, γ₀, hγ₀, hnear⟩ :=
    exists_bound_singularBoundaryCutoff_near hs₀ hs₁ ha hη hα hψ hR1 hψ_zero
  obtain ⟨M_u, _, hM_u⟩ := hu_c2.exists_bound
    ((isCompact_closedBall (0 : E) (2 * R)).inter_right isClosed_closure) inter_subset_right
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  let F₁ : E × E → ℝ := fun p ↦ u p.1 * conicalOpIntegrand a s v p.1 p.2
  have hF₁_meas : AEStronglyMeasurable F₁ (volume.prod volume) :=
    aestronglyMeasurable_prod_mul_conicalOpIntegrand ha hu_growth.aestronglyMeasurable
      hv_cont.aestronglyMeasurable
  refine ⟨hF₁_meas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF₁_meas.eNorm]
  let g_far : E → ℝ := fun x ↦ C_far * (|u x| / (1 + ‖x‖ ^ γ))
  have hg_far_int : Integrable g_far volume :=
    (hu_growth.memWeightedLs.integrable_weighted.norm.const_mul C_far).congr (.of_forall fun x ↦ by
      dsimp only [g_far, γ]; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x γ)])
  let g_near : E → ℝ :=
    (halfSpace η ∩ ball (0 : E) (2 * R)).indicator fun x ↦ M_u * C_near * (1 + ⟪x, η⟫_ℝ ^ (-γ₀))
  have hg_near_int : Integrable g_near volume := by
    rw [integrable_indicator_iff
      ((isOpen_halfSpace η).measurableSet.inter isOpen_ball.measurableSet)]
    exact (((integrableOn_const (hs := measure_ball_lt_top.ne)).mono_set inter_subset_right).add
      (integrableOn_inner_rpow_halfSpace_inter_ball hη (by linarith [hγ₀.2])
        (by positivity))).const_mul (M_u * C_near)
  have hle : ∀ x : E, (∫⁻ z : E, ‖F₁ (x, z)‖ₑ) ≤ ENNReal.ofReal (g_far x + g_near x) := fun x ↦ by
    by_cases hx_hs : x ∈ halfSpace η
    · by_cases hx_ball : x ∈ ball (0 : E) (2 * R)
      · obtain ⟨hint_x, hbd_x⟩ := hnear x ⟨hx_hs, hx_ball⟩
        have hux_bd : |u x| ≤ M_u := (hM_u x ⟨⟨mem_closedBall_zero_iff.mpr
          (mem_ball_zero_iff.mp hx_ball).le, subset_closure hx_hs⟩, hx_hs⟩).1
        rw [lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul],
          ← ofReal_integral_eq_lintegral_ofReal (hint_x.abs.const_mul |u x|)
            (.of_forall fun _ ↦ by positivity), integral_const_mul]
        have hx_mem : x ∈ halfSpace η ∩ ball (0 : E) (2 * R) := ⟨hx_hs, hx_ball⟩
        have hg_near_eq : g_near x = M_u * C_near * (1 + ⟪x, η⟫_ℝ ^ (-γ₀)) := by
          dsimp only [g_near]; rw [indicator_of_mem hx_mem]
        have h_far_nn : 0 ≤ g_far x := mul_nonneg hC_far.le
          (div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow x γ).le)
        refine ENNReal.ofReal_le_ofReal ?_
        calc |u x| * ∫ z : E, |conicalOpIntegrand a s v x z|
            ≤ M_u * (C_near * (1 + ⟪x, η⟫_ℝ ^ (-γ₀))) := by gcongr
          _ = g_near x := by rw [hg_near_eq]; ring
          _ ≤ g_far x + g_near x := by linarith
      · have hx_ge : 2 * R ≤ ‖x‖ := by rwa [mem_ball_zero_iff, not_lt] at hx_ball
        obtain ⟨hint_x, hbd_x⟩ := hfar x hx_ge
        rw [lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul],
          ← ofReal_integral_eq_lintegral_ofReal (hint_x.abs.const_mul |u x|)
            (.of_forall fun _ ↦ by positivity), integral_const_mul]
        have hx_nmem : x ∉ halfSpace η ∩ ball (0 : E) (2 * R) := fun h ↦ hx_ball h.2
        have hg_near_eq : g_near x = 0 := by dsimp only [g_near]; rw [indicator_of_notMem hx_nmem]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |u x| * ∫ z : E, |conicalOpIntegrand a s v x z|
            ≤ |u x| * (C_far / (1 + ‖x‖ ^ γ)) := by gcongr
          _ = g_far x + g_near x := by rw [hg_near_eq, add_zero]; dsimp only [g_far]; ring
    · simp [F₁, hu_zero x hx_hs]
  calc (∫⁻ x : E, ∫⁻ z : E, ‖F₁ (x, z)‖ₑ)
      ≤ ∫⁻ x : E, ENNReal.ofReal (g_far x + g_near x) := lintegral_mono hle
    _ = ENNReal.ofReal (∫ x : E, g_far x + g_near x) :=
        (ofReal_integral_eq_lintegral_ofReal (hg_far_int.add hg_near_int)
          (.of_forall fun x ↦ add_nonneg
            (mul_nonneg hC_far.le (div_nonneg (abs_nonneg _) (pos_one_add_norm_rpow x γ).le))
            (indicator_nonneg (fun y hy ↦ by
              have : 0 ≤ ⟪y, η⟫_ℝ ^ (-γ₀) := Real.rpow_nonneg (mem_halfSpace_iff.mp hy.1).le _
              positivity) x))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Bivariate `L¹(E × E)` integrability of
`singularBoundaryCutoff η α ψ x * conicalOpIntegrand a s u x z`
under the hypotheses of half-space singular-cutoff integration by parts. -/
theorem integrable_prod_singularBoundaryCutoff_conicalOpIntegrand [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcpt : HasCompactSupport ψ)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    Integrable
      (fun p : E × E ↦ singularBoundaryCutoff η α ψ p.1 * conicalOpIntegrand a s u p.1 p.2)
      (volume.prod volume) := by
  let v := singularBoundaryCutoff η α ψ
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα
  have hα_sub : 2 * s - 1 < α := (le_max_right 0 (2 * s - 1)).trans_lt hα
  have hv_cont : Continuous v := continuous_singularBoundaryCutoff hα₀.le hψ.continuous
  obtain ⟨R₀, hR₀⟩ := hcpt.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 2; have hR_pos : 0 < R := by positivity
  have hψ_zero : ∀ y : E, R ≤ ‖y‖ → ψ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport
    fun hmem ↦ by
      linarith [mem_ball_zero_iff.mp ((hR₀.trans (ball_subset_ball (le_max_left R₀ 2))) hmem)]
  obtain ⟨Mψ₀, hMψ₀⟩ := hcpt.exists_bound_of_continuous hψ.continuous
  set M₀ : ℝ := max Mψ₀ 0; have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hψ_bd : ∀ y : E, |ψ y| ≤ M₀ :=
    fun y ↦ (Real.norm_eq_abs (ψ y) ▸ hMψ₀ y).trans (le_max_left _ _)
  obtain ⟨C, hC_pos, hbd_u⟩ := exists_bound_integral_abs_conicalOpIntegrand_halfSpace_u
    hs₀ hs₁ ha hη hR_pos hu_growth hu_zero hu_c2
  let F₂ : E × E → ℝ := fun p ↦ v p.1 * conicalOpIntegrand a s u p.1 p.2
  have hF₂_meas : AEStronglyMeasurable F₂ (volume.prod volume) :=
    aestronglyMeasurable_prod_mul_conicalOpIntegrand ha hv_cont.aestronglyMeasurable
      hu_growth.aestronglyMeasurable
  refine ⟨hF₂_meas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF₂_meas.eNorm]
  let g_bd : E → ℝ :=
    (halfSpace η ∩ ball (0 : E) R).indicator fun x ↦ M₀ * C * ⟪x, η⟫_ℝ ^ (α - 2 * s)
  have hg_int : Integrable g_bd volume := by
    rw [integrable_indicator_iff
      ((isOpen_halfSpace η).measurableSet.inter isOpen_ball.measurableSet)]
    exact (integrableOn_inner_rpow_halfSpace_inter_ball hη (by linarith) hR_pos).const_mul (M₀ * C)
  have hle : ∀ x : E, (∫⁻ z : E, ‖F₂ (x, z)‖ₑ) ≤ ENNReal.ofReal (g_bd x) := fun x ↦ by
    by_cases hx : x ∈ halfSpace η ∩ ball (0 : E) R
    · obtain ⟨hint_x, hbd_x⟩ := hbd_u x hx
      rw [lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul],
        ← ofReal_integral_eq_lintegral_ofReal (hint_x.abs.const_mul |v x|)
          (.of_forall fun _ ↦ by positivity), integral_const_mul]
      have hd₀_pos : 0 < ⟪x, η⟫_ℝ := mem_halfSpace_iff.mp hx.1
      have hvx_le : |v x| ≤ M₀ * ⟪x, η⟫_ℝ ^ α := by
        dsimp only [v]; rw [singularBoundaryCutoff_of_mem_halfSpace α ψ hx.1, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hd₀_pos α), mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_bd x) (Real.rpow_nonneg hd₀_pos.le α)
      have hpow : ⟪x, η⟫_ℝ ^ α * ⟪x, η⟫_ℝ ^ (-2 * s) = ⟪x, η⟫_ℝ ^ (α - 2 * s) := by
        rw [← Real.rpow_add hd₀_pos, show α + -2 * s = α - 2 * s by ring]
      dsimp only [g_bd]; rw [indicator_of_mem hx]; refine ENNReal.ofReal_le_ofReal ?_
      calc |v x| * ∫ z : E, |conicalOpIntegrand a s u x z|
          ≤ (M₀ * ⟪x, η⟫_ℝ ^ α) * (C * ⟪x, η⟫_ℝ ^ (-2 * s)) :=
            mul_le_mul hvx_le hbd_x (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
        _ = M₀ * C * ⟪x, η⟫_ℝ ^ (α - 2 * s) := by rw [← hpow]; ring
    · have hvx0 : v x = 0 := by
        by_cases hx_hs : x ∈ halfSpace η
        · have hx_ge : R ≤ ‖x‖ := by by_contra! hlt; exact hx ⟨hx_hs, mem_ball_zero_iff.mpr hlt⟩
          simp [v, singularBoundaryCutoff_def, hψ_zero x hx_ge]
        · exact singularBoundaryCutoff_of_notMem_halfSpace hα₀ ψ hx_hs
      simp [F₂, hvx0]
  calc (∫⁻ x : E, ∫⁻ z : E, ‖F₂ (x, z)‖ₑ)
      ≤ ∫⁻ x : E, ENNReal.ofReal (g_bd x) := lintegral_mono hle
    _ = ENNReal.ofReal (∫ x : E, g_bd x) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun x ↦
          indicator_nonneg (fun (y : E) (hy : y ∈ halfSpace η ∩ ball (0 : E) R) ↦
            mul_nonneg (mul_nonneg hM₀_nn hC_pos.le)
              (Real.rpow_nonneg (mem_halfSpace_iff.mp hy.1).le _)) x)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Global `L¹(E)` integrability of `x ↦ u x * conicalOp a s (singularBoundaryCutoff η α ψ) x`. -/
theorem integrable_mul_conicalOp_singularBoundaryCutoff [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcpt : HasCompactSupport ψ)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    Integrable (fun x : E ↦ u x * conicalOp a s (singularBoundaryCutoff η α ψ) x) volume :=
  ((integrable_prod_conicalOpIntegrand_singularBoundaryCutoff hs₀ hs₁ ha hη hα hψ hcpt hu_growth
    hu_zero hu_c2).integral_prod_left.const_mul (1 / 2 : ℝ)).congr (.of_forall fun x ↦ by
      dsimp only; rw [conicalOp_def, integral_const_mul]; ring)

/-- Global `L¹(E)` integrability of `x ↦ singularBoundaryCutoff η α ψ x * conicalOp a s u x`. -/
theorem integrable_singularBoundaryCutoff_mul_conicalOp [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcpt : HasCompactSupport ψ)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    Integrable (fun x : E ↦ singularBoundaryCutoff η α ψ x * conicalOp a s u x) volume :=
  ((integrable_prod_singularBoundaryCutoff_conicalOpIntegrand hs₀ hs₁ ha hη hα hψ hcpt hu_growth
    hu_zero hu_c2).integral_prod_left.const_mul (1 / 2 : ℝ)).congr (.of_forall fun x ↦ by
      dsimp only; rw [conicalOp_def, integral_const_mul]; ring)

/-- Global Fubini integration by parts against singular boundary-power cutoffs:
for `α > max 0 (2 * s - 1)`, `ψ ∈ C_c²(E)`, and `u ∈ ℒ_s(E)` vanishing outside `halfSpace η` with
`HasBoundedC2OnHalfSpace η u`,
`∫ x, u x * conicalOp a s (singularBoundaryCutoff η α ψ) x =
  ∫ x, singularBoundaryCutoff η α ψ x * conicalOp a s u x`. -/
theorem integral_mul_conicalOp_singularBoundaryCutoff [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) (hα : max 0 (2 * s - 1) < α)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcpt : HasCompactSupport ψ)
    {u : E → ℝ} (hu_growth : MemGrowthLs s u) (hu_zero : ∀ x ∉ halfSpace η, u x = 0)
    (hu_c2 : HasBoundedC2OnHalfSpace η u) :
    ∫ x : E, u x * conicalOp a s (singularBoundaryCutoff η α ψ) x =
      ∫ x : E, singularBoundaryCutoff η α ψ x * conicalOp a s u x := by
  let v := singularBoundaryCutoff η α ψ
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα
  have hF₁ := integrable_prod_conicalOpIntegrand_singularBoundaryCutoff hs₀ hs₁ ha hη hα hψ hcpt
    hu_growth hu_zero hu_c2
  have hF₂ := integrable_prod_singularBoundaryCutoff_conicalOpIntegrand hs₀ hs₁ ha hη hα hψ hcpt
    hu_growth hu_zero hu_c2
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  rw [show ∫ x : E, u x * conicalOp a s v x =
      (1 / 2 : ℝ) * ∫ z : E, ∫ x : E, u x * conicalOpIntegrand a s v x z by
      rw [← integral_integral_swap hF₁, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [conicalOp_def, integral_const_mul]; ring),
    show ∫ x : E, v x * conicalOp a s u x =
      (1 / 2 : ℝ) * ∫ z : E, ∫ x : E, v x * conicalOpIntegrand a s u x z by
      rw [← integral_integral_swap hF₂, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [conicalOp_def, integral_const_mul]; ring)]
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp_rw [show ∀ x : E, u x * conicalOpIntegrand a s v x z =
      (u x * (v (x + z) + v (x - z) - 2 * v x)) * ((‖z‖ ^ γ)⁻¹ * a (‖z‖⁻¹ • z)) from fun x ↦ by
        rw [conicalOpIntegrand_def, div_eq_mul_inv]; dsimp only [γ]; ring,
    show ∀ x : E, v x * conicalOpIntegrand a s u x z =
      (v x * (u (x + z) + u (x - z) - 2 * u x)) * ((‖z‖ ^ γ)⁻¹ * a (‖z‖⁻¹ • z)) from fun x ↦ by
        rw [conicalOpIntegrand_def, div_eq_mul_inv]; dsimp only [γ]; ring, integral_mul_const]
  exact congrArg (· * ((‖z‖ ^ γ)⁻¹ * a (‖z‖⁻¹ • z)))
    (integral_symm_second_diff_of_hasCompactSupport hu_growth.locallyIntegrable
      (continuous_singularBoundaryCutoff hα₀.le hψ.continuous)
      (hasCompactSupport_singularBoundaryCutoff hcpt) z)

end SingularCutoffIBP

end PaperLib.ConicalNonlocal
