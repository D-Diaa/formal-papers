module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelRealize
import PaperLib.Probability.JumpDirichletHeatKernel.BallSurvival
import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormIdentity
import PaperLib.Probability.JumpDirichletHeatKernel.JumpUltraBound
import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator

/-!
# Conservativity and Dirichlet-Form Convergence of the Canonical Jump Heat Kernel

Proves Clauses 2 and 3 of `IsJumpHuntHeatKernel` for `(pCan hadm, pDCan hadm)`:

1. `ProbabilityTheory.survivalProb_pCan_eq_one`: whole-space conservativity via uniform
   nonlocal generator bounds on large-radius quintic bumps.
2. `ProbabilityTheory.isConservativeKilledHeatKernelFamily_pCan`: Clause 2.
3. `ProbabilityTheory.tendsto_dirichletForm_pDCan`: Clause 3.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section KernelConservativity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma exists_nonlocalGenerator_unitQuinticBump_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_g ≥ 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 1 ≤ R →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x| ≤
          C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have h1ρ : α < 1 + ρ := by linarith [hadm.alpha_lt_two, hκ.half_lt_rho]
  obtain ⟨C₂, hC₂, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cρ, hCρ, hballρ⟩ := radialProfile_ball_rpow_bound hadm h1ρ
  obtain ⟨Ctail, hCtail, hcompl⟩ := radialProfile_compl_ball_bound hadm
  set C_g : ℝ := (1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) +
    (16 * L₄ * Cρ + 32 * L₃ * Ctail + 4 * L₃ * Ctail)
  have hCg_nn : 0 ≤ C_g := by
    have := hκ.L₃_pos.le; have := hκ.L₄_pos.le; positivity
  refine ⟨C_g, hCg_nn, fun x₀ {R} hR x ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let δ : ℝ := R ^ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hR_pos _
  have hδ_ge1 : 1 ≤ δ := Real.one_le_rpow hR (by norm_num)
  have hu_meas : Measurable (unitQuinticBump x₀ R) :=
    (lipschitzWith_unitQuinticBump x₀ hR_pos).continuous.measurable
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖
  obtain ⟨_, _, _, _, _, _, hgen_loc⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
  obtain ⟨hF₂_int, hF₁_int, _⟩ := hgen_loc hu_meas zero_le_one
    (by positivity : 0 ≤ 16 / R) (by positivity : 0 ≤ 1952 / R ^ 2)
    zero_lt_one le_rfl (x := x)
    (fun y ↦ abs_unitQuinticBump_le_one x₀ R y)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hR_pos x h).1)
    (fun h _ ↦ (unitQuinticBump_diff_bounds x₀ hR_pos x h).2)
  let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (unitQuinticBump x₀ R (x + h) + unitQuinticBump x₀ R (x - h) -
      2 * unitQuinticBump x₀ R x) * stableLikeRadialProfile β d α ψ ‖h‖
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x) *
      (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖
  obtain ⟨hb2_int, hb2_le⟩ := hball2 hδ_pos
  obtain ⟨hcδ_int, hcδ_le⟩ := hcompl hδ_pos
  obtain ⟨hbρ_int, hbρ_le⟩ := hballρ zero_lt_one
  obtain ⟨hc1_int, hc1_le⟩ := hcompl zero_lt_one
  have hF₂_bd : |∫ h, F₂ h| ≤ 1952 * C₂ * R ^ (-α / 2) + 4 * Ctail * R ^ (-α / 2) := by
    have hsplit : ∫ h, F₂ h =
        (∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h) +
          ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hF₂_int.integrableOn hF₂_int.integrableOn, union_compl_self, setIntegral_univ]
    have h1 : |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h| ≤
        1952 * C₂ * R ^ (-α / 2) := by
      calc |∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, F₂ h|
          ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖F₂ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              (1952 / R ^ 2) * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            refine setIntegral_mono_on hF₂_int.integrableOn.norm (hb2_int.const_mul _)
              Metric.isOpen_ball.measurableSet fun h _ ↦ ?_
            dsimp only [F₂]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h), Real.rpow_two]
            exact (mul_le_mul_of_nonneg_right (unitQuinticBump_diff_bounds x₀ hR_pos x h).2
              (hj_nn h)).trans_eq (by ring)
        _ = (1952 / R ^ 2) * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ (1952 / R ^ 2) * (C₂ * δ ^ (2 - α)) :=
            mul_le_mul_of_nonneg_left hb2_le (by positivity)
        _ ≤ 1952 * C₂ * R ^ (-α / 2) := by
            have hδ2 : δ ^ (2 - α) = R ^ (1 - α / 2) := by
              dsimp only [δ]
              rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
            rw [hδ2, show (1952 / R ^ 2) * (C₂ * R ^ (1 - α / 2)) =
                1952 * C₂ * (R ^ (-(1 : ℝ)) * R ^ (-α / 2)) by
              have hsp : R ^ (1 - α / 2) = R * R ^ (-α / 2) := by
                rw [show (1 : ℝ) - α / 2 = 1 + (-α / 2) by ring, Real.rpow_add hR_pos,
                  Real.rpow_one]
              rw [hsp, Real.rpow_neg_one]; field_simp [hR_pos.ne']]
            have hRinv : R ^ (-(1 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg_one]
              exact inv_le_one_of_one_le₀ hR
            calc 1952 * C₂ * (R ^ (-(1 : ℝ)) * R ^ (-α / 2))
                ≤ 1952 * C₂ * (1 * R ^ (-α / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hRinv (Real.rpow_nonneg hR_pos.le _))
                    (by positivity)
              _ = 1952 * C₂ * R ^ (-α / 2) := by rw [one_mul]
    have h2 : |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h| ≤
        4 * Ctail * R ^ (-α / 2) := by
      calc |∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, F₂ h|
          ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, ‖F₂ h‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              4 * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine setIntegral_mono_on hF₂_int.integrableOn.norm (hcδ_int.const_mul 4)
              Metric.isOpen_ball.measurableSet.compl fun h _ ↦ ?_
            dsimp only [F₂]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
            have htri : |unitQuinticBump x₀ R (x + h) + unitQuinticBump x₀ R (x - h) -
                2 * unitQuinticBump x₀ R x| ≤ 4 := by
              have hb1 := abs_unitQuinticBump_le_one x₀ R (x + h)
              have hb2 := abs_unitQuinticBump_le_one x₀ R (x - h)
              have hb3 := abs_unitQuinticBump_le_one x₀ R x
              rw [abs_le] at hb1 hb2 hb3 ⊢; constructor <;> linarith
            exact mul_le_mul_of_nonneg_right htri (hj_nn h)
        _ = 4 * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              stableLikeRadialProfile β d α ψ ‖h‖ := integral_const_mul _ _
        _ ≤ 4 * (Ctail * δ ^ (-α)) := mul_le_mul_of_nonneg_left hcδ_le (by norm_num)
        _ = 4 * Ctail * R ^ (-α / 2) := by
            have hδα : δ ^ (-α) = R ^ (-α / 2) := by
              dsimp only [δ]; rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
            rw [hδα]; ring
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hF₁_bd : |∫ h, F₁ h| ≤
      16 * L₄ * Cρ * R⁻¹ + 32 * L₃ * Ctail * R ^ (-(1 / 2 : ℝ)) +
        4 * L₃ * Ctail * R ^ (-α / 2) := by
    let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let S₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 δ \ Metric.ball 0 1
    let S₃ : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball 0 δ)ᶜ
    have hS₁m : MeasurableSet S₁ := Metric.isOpen_ball.measurableSet
    have hS₂m : MeasurableSet S₂ :=
      Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hS₃m : MeasurableSet S₃ := Metric.isOpen_ball.measurableSet.compl
    have hS₁₂_disj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    have hS₁₂_union : S₁ ∪ S₂ = Metric.ball 0 δ := by
      ext h
      simp only [S₁, S₂, Set.mem_union, Set.mem_sdiff, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro (h1 | ⟨h1, _⟩)
        · exact h1.trans_le hδ_ge1
        · exact h1
      · intro hd
        by_cases h1 : ‖h‖ < 1
        · exact Or.inl h1
        · exact Or.inr ⟨hd, h1⟩
    have hS₁₂₃_disj : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [hS₁₂_union]; exact disjoint_compl_right
    have hsplit : ∫ h, F₁ h = ((∫ h in S₁, F₁ h) + ∫ h in S₂, F₁ h) + ∫ h in S₃, F₁ h := by
      rw [← setIntegral_union hS₁₂_disj hS₂m hF₁_int.integrableOn hF₁_int.integrableOn,
        ← setIntegral_union hS₁₂₃_disj hS₃m hF₁_int.integrableOn hF₁_int.integrableOn,
        hS₁₂_union, union_compl_self, setIntegral_univ]
    have hI₁ : |∫ h in S₁, F₁ h| ≤ 16 * L₄ * Cρ * R⁻¹ := by
      calc |∫ h in S₁, F₁ h|
          ≤ ∫ h in S₁, ‖F₁ h‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in S₁, ((16 / R) * L₄) *
              (‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            refine setIntegral_mono_on hF₁_int.integrableOn.norm
              (hbρ_int.const_mul ((16 / R) * L₄)) hS₁m fun h hh ↦ ?_
            dsimp only [F₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
            have h1 := (unitQuinticBump_diff_bounds x₀ hR_pos x h).1
            have hh_lt : ‖x - (x + h)‖ < 1 := by
              have hhh : ‖h‖ < 1 := by simpa [S₁, Metric.mem_ball, dist_zero_right] using hh
              rwa [sub_add_cancel_left, norm_neg]
            have h2 := hκ.2.2.2.2.2.2 x (x + h) hh_lt
            have hnorm_sub : ‖x - (x + h)‖ = ‖h‖ := by rw [sub_add_cancel_left, norm_neg]
            rw [hnorm_sub] at h2
            have hpow : ‖h‖ * ‖h‖ ^ ρ = ‖h‖ ^ (1 + ρ) := by
              by_cases hz : ‖h‖ = 0
              · have h1ρ_pos : 0 < 1 + ρ := by linarith [hadm.alpha_pos, hκ.half_lt_rho]
                rw [hz, zero_mul, Real.zero_rpow h1ρ_pos.ne']
              · have hp : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
                rw [Real.rpow_add hp, Real.rpow_one]
            calc |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x| *
                  |κ x (x + h) - κ x x| * stableLikeRadialProfile β d α ψ ‖h‖
                ≤ ((16 / R) * ‖h‖) * (L₄ * ‖h‖ ^ ρ) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (hj_nn h)
              _ = ((16 / R) * L₄) * ((‖h‖ * ‖h‖ ^ ρ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
                  ring
              _ = ((16 / R) * L₄) * (‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
                  rw [hpow]
        _ = (16 / R) * L₄ * ∫ h in S₁, ‖h‖ ^ (1 + ρ) * stableLikeRadialProfile β d α ψ ‖h‖ :=
            integral_const_mul _ _
        _ ≤ (16 / R) * L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ - α)) :=
            mul_le_mul_of_nonneg_left hbρ_le (mul_nonneg (by positivity) hκ.L₄_pos.le)
        _ = 16 * L₄ * Cρ * R⁻¹ := by rw [Real.one_rpow, mul_one]; ring
    have hI₂ : |∫ h in S₂, F₁ h| ≤ 32 * L₃ * Ctail * R ^ (-(1 / 2 : ℝ)) := by
      have hS₂_sub : S₂ ⊆ (Metric.ball 0 1)ᶜ := fun h hh ↦ hh.2
      calc |∫ h in S₂, F₁ h|
          ≤ ∫ h in S₂, ‖F₁ h‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in S₂, ((32 * L₃) / δ) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine setIntegral_mono_on hF₁_int.integrableOn.norm
              ((hc1_int.mono_set hS₂_sub).const_mul _) hS₂m fun h hh ↦ ?_
            dsimp only [F₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
            have hnorm_le : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh.1
            have h1 : |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x| ≤ 16 * δ / R :=
              (unitQuinticBump_diff_bounds x₀ hR_pos x h).1.trans (by
                rw [mul_div_right_comm]
                exact mul_le_mul_of_nonneg_left hnorm_le.le (by positivity))
            have h2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
              have ha := hκ.le_upper x (x + h); have hb := hκ.nonneg x (x + h)
              have hc := hκ.le_upper x x; have hd := hκ.nonneg x x
              rw [abs_le]; constructor <;> linarith
            have hδR : δ / R = δ⁻¹ := by
              have hsq : δ * δ = R := by
                dsimp only [δ]; rw [← Real.rpow_add hR_pos]; norm_num
              field_simp [hδ_pos.ne', hR_pos.ne']; linarith [hsq]
            calc |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x| *
                  |κ x (x + h) - κ x x| * stableLikeRadialProfile β d α ψ ‖h‖
                ≤ (16 * δ / R) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (hj_nn h)
              _ = ((32 * L₃) * (δ / R)) * stableLikeRadialProfile β d α ψ ‖h‖ := by ring
              _ = ((32 * L₃) / δ) * stableLikeRadialProfile β d α ψ ‖h‖ := by
                  rw [hδR, div_eq_mul_inv]
        _ = ((32 * L₃) / δ) * ∫ h in S₂, stableLikeRadialProfile β d α ψ ‖h‖ :=
            integral_const_mul _ _
        _ ≤ ((32 * L₃) / δ) * ∫ h in (Metric.ball 0 1)ᶜ, stableLikeRadialProfile β d α ψ ‖h‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hc1_int (ae_of_all _ hj_nn) hS₂_sub.eventuallySubset)
              (div_nonneg (mul_nonneg (by norm_num) hκ.L₃_pos.le) hδ_pos.le)
        _ ≤ ((32 * L₃) / δ) * (Ctail * (1 : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hc1_le
              (div_nonneg (mul_nonneg (by norm_num) hκ.L₃_pos.le) hδ_pos.le)
        _ = 32 * L₃ * Ctail * R ^ (-(1 / 2 : ℝ)) := by
            rw [Real.one_rpow, mul_one]
            dsimp only [δ]; rw [Real.rpow_neg hR_pos.le]; ring
    have hI₃ : |∫ h in S₃, F₁ h| ≤ 4 * L₃ * Ctail * R ^ (-α / 2) := by
      calc |∫ h in S₃, F₁ h|
          ≤ ∫ h in S₃, ‖F₁ h‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h in S₃, (4 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine setIntegral_mono_on hF₁_int.integrableOn.norm (hcδ_int.const_mul _)
              hS₃m fun h _ ↦ ?_
            dsimp only [F₁]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
            have hdu : |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x| ≤ 2 := by
              have h1 := abs_unitQuinticBump_le_one x₀ R (x + h)
              have h2 := abs_unitQuinticBump_le_one x₀ R x
              rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
            have hκ2 : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
              have h1 := hκ.le_upper x (x + h); have h2 := hκ.nonneg x (x + h)
              have h3 := hκ.le_upper x x; have h4 := hκ.nonneg x x
              rw [abs_le]; constructor <;> linarith
            calc |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x| *
                  |κ x (x + h) - κ x x| * stableLikeRadialProfile β d α ψ ‖h‖
                ≤ (2 * (2 * L₃)) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hdu hκ2 (abs_nonneg _) (by norm_num)) (hj_nn h)
              _ = (4 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ := by ring
        _ = (4 * L₃) * ∫ h in S₃, stableLikeRadialProfile β d α ψ ‖h‖ :=
            integral_const_mul _ _
        _ ≤ (4 * L₃) * (Ctail * δ ^ (-α)) :=
            mul_le_mul_of_nonneg_left hcδ_le (mul_nonneg (by norm_num) hκ.L₃_pos.le)
        _ = 4 * L₃ * Ctail * R ^ (-α / 2) := by
            have hδα : δ ^ (-α) = R ^ (-α / 2) := by
              dsimp only [δ]; rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
            rw [hδα]; ring
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hI₁ hI₂) hI₃)
  rw [nonlocalGenerator_def]
  have hL₂ : |(1 / 2 : ℝ) * κ x x * ∫ h, F₂ h| ≤
      (1 / 2 : ℝ) * L₃ * (1952 * C₂ * R ^ (-α / 2) + 4 * Ctail * R ^ (-α / 2)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hκ.nonneg x x))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hκ.le_upper x x) (by norm_num))
      hF₂_bd (abs_nonneg _) (mul_nonneg (by norm_num) hκ.L₃_pos.le)
  have h1_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have h2_nn : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR_pos.le _
  have h3_nn : 0 ≤ R ^ (-α / 2) := Real.rpow_nonneg hR_pos.le _
  have htot := (abs_add_le _ _).trans (add_le_add hL₂ hF₁_bd)
  refine htot.trans ?_
  calc (1 / 2 : ℝ) * L₃ * (1952 * C₂ * R ^ (-α / 2) + 4 * Ctail * R ^ (-α / 2)) +
        (16 * L₄ * Cρ * R⁻¹ + 32 * L₃ * Ctail * R ^ (-(1 / 2 : ℝ)) +
          4 * L₃ * Ctail * R ^ (-α / 2))
      = 16 * L₄ * Cρ * R⁻¹ + 32 * L₃ * Ctail * R ^ (-(1 / 2 : ℝ)) +
          ((1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) + 4 * L₃ * Ctail) * R ^ (-α / 2) := by
        ring
    _ ≤ 16 * L₄ * Cρ * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) +
          32 * L₃ * Ctail * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) +
          ((1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) + 4 * L₃ * Ctail) *
            (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
        have hc1 : 0 ≤ 16 * L₄ * Cρ := mul_nonneg (mul_nonneg (by norm_num) hκ.L₄_pos.le) hCρ
        have hc2 : 0 ≤ 32 * L₃ * Ctail := mul_nonneg (mul_nonneg (by norm_num) hκ.L₃_pos.le) hCtail
        have hc3 : 0 ≤ (1 / 2 : ℝ) * L₃ * (1952 * C₂ + 4 * Ctail) + 4 * L₃ * Ctail := by
          have := hκ.L₃_pos.le; positivity
        refine add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) hc1)
          (mul_le_mul_of_nonneg_left (by linarith) hc2))
          (mul_le_mul_of_nonneg_left (by linarith) hc3)
    _ = C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
        dsimp only [C_g]; ring

private lemma linearPMap_congr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : H →ₗ.[ℝ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB
  rfl

lemma dirichletGenerator_inner_dirichletFormFst
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (u : (dirichletGenerator hadm hD).domain)
    (v : ↥(dirichletFormSpace hadm D)) :
    ∃ z : ↥(dirichletFormSpace hadm D),
      dirichletFormFst hadm D z = u.1 ∧
      ⟪dirichletGenerator hadm hD u, dirichletFormFst hadm D v⟫ =
        -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ
          ((dirichletFormFst hadm D z : ↥(dirichletL2Submodule d D)) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          ((dirichletFormFst hadm D v : ↥(dirichletL2Submodule d D)) :
            EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨z, hz_fst, hvar⟩ := dirichletGenerator_variational hadm hD u
  refine ⟨z, hz_fst, ?_⟩
  have e1 : ⟪dirichletGenerator hadm hD u, dirichletFormFst hadm D v⟫ =
      ⟪dirichletFormFst hadm D v, dirichletGenerator hadm hD u⟫ := real_inner_comm _ _
  have e2 : ⟪dirichletFormFst hadm D v, dirichletGenerator hadm hD u⟫ =
      -⟪dirichletFormFst hadm D v, -dirichletGenerator hadm hD u⟫ := by
    rw [inner_neg_right, neg_neg]
  have e3 : ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z.1).snd⟫ =
      ⟪(WithLp.ofLp z.1).snd, (WithLp.ofLp v.1).snd⟫ := real_inner_comm _ _
  have e4 := congrArg Neg.neg
    ((hvar v).symm.trans (e3.trans (dirichletFormSpace_inner_snd_eq hadm z v)))
  exact (e1.trans (e2.trans e4)).trans (neg_mul _ _).symm

private lemma measurable_nonlocalGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u) :
    Measurable (nonlocalGenerator β α ψ κ u) := by
  have hrad_m : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
      continuous_norm.measurable
  obtain ⟨_, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hκ_m : Measurable (Function.uncurry κ) := hκ.2.2.2.1
  have hκ_diag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
    hκ_m.comp (measurable_id.prodMk measurable_id)
  have hf2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (p.1 + p.2) + u (p.1 - p.2) - 2 * u p.1) *
        stableLikeRadialProfile β d α ψ ‖p.2‖) := by
    have ha : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 + p.2)) := hu.comp (measurable_fst.add measurable_snd)
    have hb : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 - p.2)) := hu.comp (measurable_fst.sub measurable_snd)
    have hc : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * u p.1) := measurable_const.mul (hu.comp measurable_fst)
    exact ((ha.add hb).sub hc).mul (hrad_m.comp measurable_snd)
  have hf1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (p.1 + p.2) - u p.1) * (κ p.1 (p.1 + p.2) - κ p.1 p.1) *
        stableLikeRadialProfile β d α ψ ‖p.2‖) := by
    have hdu : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 + p.2) - u p.1) :=
      (hu.comp (measurable_fst.add measurable_snd)).sub (hu.comp measurable_fst)
    have hdκ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        κ p.1 (p.1 + p.2) - κ p.1 p.1) :=
      (hκ_m.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).sub
        (hκ_diag.comp measurable_fst)
    exact (hdu.mul hdκ).mul (hrad_m.comp measurable_snd)
  have hi2 : Measurable (fun x ↦ ∫ h,
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) :=
    hf2.stronglyMeasurable.integral_prod_right.measurable
  have hi1 : Measurable (fun x ↦ ∫ h,
      (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) :=
    hf1.stronglyMeasurable.integral_prod_right.measurable
  change Measurable (fun x ↦ (1 / 2 : ℝ) * κ x x *
      (∫ h, (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
      ∫ h, (u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖)
  exact ((measurable_const.mul hκ_diag).mul hi2).add hi1

lemma nonlocalDirichletForm_congr_right_ae
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hw : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hvw : v =ᵐ[volume] w) :
    nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v =
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u w := by
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu hv,
    nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu hw]
  have h1 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.1) =ᵐ[
      volume.prod volume] fun q ↦ w q.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hvw
  have h2 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v q.2) =ᵐ[
      volume.prod volume] fun q ↦ w q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hvw
  refine setIntegral_congr_ae (MeasurableSet.univ.prod MeasurableSet.univ) ?_
  filter_upwards [h1, h2] with q hq1 hq2 _
  rw [hq1, hq2]

private lemma semigroup_hasDerivAt_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.toStronglyContinuousSemigroup.generator = A)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (v : H)
    (hmem_ε : T.op ε v ∈ A.domain)
    (hmem_s : T.op (t + ε) v ∈ A.domain) :
    HasDerivAt (fun x : ℝ ↦ T.op (x + ε) v) (A ⟨T.op (t + ε) v, hmem_s⟩) t := by
  have huS : T.op ε v ∈ S.domain := by
    rw [← S.generator_domain, hgen]
    exact hmem_ε
  have hd_ici := S.realOperator_hasDerivWithinAt_Ici ⟨T.op ε v, huS⟩ ht.le
  have hd_at := hd_ici.hasDerivAt (Ici_mem_nhds ht)
  have hderiv_eq : S.generator ⟨S.realOperator t (T.op ε v),
      S.generator_domain.symm ▸ S.realOperator_mem_domain huS⟩ =
      A ⟨T.op (t + ε) v, hmem_s⟩ := by
    have hs_op : S.realOperator t (T.op ε v) = T.op (t + ε) v := by
      rw [hSop, ← T.op_add_apply ht.le hε.le v]
    have hmem_t : T.op (t + ε) v ∈ S.toStronglyContinuousSemigroup.generator.domain := by
      rw [hgen]; exact hmem_s
    have h1 : S.generator ⟨S.realOperator t (T.op ε v),
          S.generator_domain.symm ▸ S.realOperator_mem_domain huS⟩ =
        S.toStronglyContinuousSemigroup.generator ⟨T.op (t + ε) v, hmem_t⟩ := by
      congr 1; exact Subtype.ext hs_op
    exact h1.trans (linearPMap_congr_eq hgen hmem_t hmem_s)
  rw [hderiv_eq] at hd_at
  have hnhds : (fun x : ℝ ↦ S.realOperator x (T.op ε v)) =ᶠ[nhds t]
      (fun x : ℝ ↦ T.op (x + ε) v) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [hSop, ← T.op_add_apply hx.le hε.le v]
  exact hd_at.congr_of_eventuallyEq hnhds.symm

lemma dirichletSemigroup_hasDerivAt_add
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (v : ↥(dirichletL2Submodule d D))
    (hmem_s : (dirichletSemigroup hadm hD).op (t + ε) v ∈ (dirichletGenerator hadm hD).domain) :
    HasDerivAt (fun x : ℝ ↦ (dirichletSemigroup hadm hD).op (x + ε) v)
      (dirichletGenerator hadm hD ⟨(dirichletSemigroup hadm hD).op (t + ε) v, hmem_s⟩) t :=
  semigroup_hasDerivAt_add (dirichletSemigroup hadm hD)
    (dirichletContractionSemigroup hadm hD) (fun _ _ ↦ rfl)
    (dirichletGenerator hadm hD) (dirichletGenerator_eq_generator hadm hD)
    ht hε v (dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm hD hε v).1 hmem_s

private lemma inner_dirichletSemigroup_unitQuinticBump_sub_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R C_g : ℝ} (hR1 : 1 ≤ R)
    (hgen_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x| ≤
        C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)))
    (zφ : ↥(dirichletFormSpace hadm Set.univ))
    (hfu_ae : ((dirichletFormFst hadm Set.univ zφ :
      ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        unitQuinticBump x₀ R)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (v : ↥(dirichletL2Submodule d Set.univ))
    (hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_int : Integrable (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hv_int_eq : ∫ x, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, dirichletFormFst hadm Set.univ zφ⟫ -
        t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) ≤
      ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, dirichletFormFst hadm Set.univ zφ⟫ := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hφ_lip := lipschitzWith_unitQuinticBump x₀ hR_pos
  have hφ_supp := hasCompactSupport_unitQuinticBump x₀ hR_pos
  have hφ_dom : unitQuinticBump x₀ R ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  have hfu_dom : ((dirichletFormFst hadm Set.univ zφ :
      ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (dirichletFormSpace_mem_nonlocalDomain hadm zφ).1
  let F : ℝ → ℝ := fun s ↦
    ⟪(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, dirichletFormFst hadm Set.univ zφ⟫
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    have hadd : Continuous (fun s : ℝ ↦ s + ε) := continuous_id.add continuous_const
    have horb : ContinuousOn (fun s : ℝ ↦
        (dirichletSemigroup hadm isOpen_univ).op (s + ε) v) (Icc 0 t) :=
      ((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit v).comp hadd.continuousOn
        fun s hs ↦ by change 0 ≤ s + ε; linarith [hs.1]
    exact horb.inner continuousOn_const
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, ∃ dF : ℝ,
      HasDerivAt F dF s ∧ |dF| ≤ C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
    intro s hs
    have hsε : 0 < s + ε := add_pos hs.1 hε
    have hmem_s : (dirichletSemigroup hadm isOpen_univ).op (s + ε) v ∈
        (dirichletGenerator hadm isOpen_univ).domain :=
      (dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm isOpen_univ hsε v).1
    obtain ⟨zw, hzw_eq, hgen_inner⟩ :=
      dirichletGenerator_inner_dirichletFormFst hadm isOpen_univ ⟨_, hmem_s⟩ zφ
    have hd_op := dirichletSemigroup_hasDerivAt_add hadm isOpen_univ hs.1 hε v hmem_s
    have hderiv_F : HasDerivAt F
        ⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫ s := by
      simpa only [inner_zero_right, zero_add] using
        hd_op.inner ℝ (hasDerivAt_const s (dirichletFormFst hadm Set.univ zφ))
    let w_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
      ((dirichletSemigroup hadm isOpen_univ).op (s + ε) v).1
    have hw_eq_zw : w_fn = ((dirichletFormFst hadm Set.univ zw :
        ↥(dirichletL2Submodule d Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
      dsimp only [w_fn]; rw [hzw_eq]
    have hw_dom : w_fn ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      rw [hw_eq_zw]; exact (dirichletFormSpace_mem_nonlocalDomain hadm zw).1
    have hL1 := dirichletSemigroup_l1_integral_le hadm isOpen_univ hsε.le hv_nn hv_int
    have hw_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] w_fn :=
      dirichletSemigroup_nonneg hadm isOpen_univ hsε.le hv_nn
    have hw_int : Integrable w_fn volume := hL1.1
    have hw_int_le : ∫ x, |w_fn x| ≤ 1 := by
      have hae : (fun x ↦ |w_fn x|) =ᵐ[volume] w_fn := by
        filter_upwards [hw_nn] with x hx; exact abs_of_nonneg hx
      rw [integral_congr_ae hae]
      exact hL1.2.trans_eq hv_int_eq
    have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hadm
      hφ_dom hw_dom hw_int (S := Set.univ) (fun _ hx ↦ absurd (mem_univ _) hx)
      zero_le_one (by positivity : 0 ≤ 16 / R) (by positivity : 0 ≤ 1952 / R ^ 2)
      hR_pos (fun y ↦ abs_unitQuinticBump_le_one x₀ R y)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hR_pos x h).1)
      (fun x _ h _ ↦ (unitQuinticBump_diff_bounds x₀ hR_pos x h).2)
    have hform_eq : ⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫ =
        ∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x := by
      rw [hgen_inner, ← hw_eq_zw,
        nonlocalDirichletForm_congr_right_ae hadm hw_dom hfu_dom hφ_dom hfu_ae,
        nonlocalEuclideanDirichletForm_symm, neg_mul, hgreen, neg_neg]
    have hint_prod : Integrable
        (fun x ↦ w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x) volume := by
      refine (hw_int.norm.const_mul
        (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)))).mono' ?_ ?_
      · have hm1 := (Lp.stronglyMeasurable
          ((dirichletSemigroup hadm isOpen_univ).op (s + ε) v).1).measurable
        have hm2 := measurable_nonlocalGenerator hadm hφ_lip.continuous.measurable
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, mul_comm |w_fn x|, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
    have hderiv_bd : |⟪dirichletGenerator hadm isOpen_univ
          ⟨(dirichletSemigroup hadm isOpen_univ).op (s + ε) v, hmem_s⟩,
          dirichletFormFst hadm Set.univ zφ⟫| ≤
        C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
      rw [hform_eq]
      calc |∫ x, w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x|
          ≤ ∫ x, |w_fn x * nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) x| :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ x, (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) * |w_fn x| := by
            refine integral_mono hint_prod.abs (hw_int.abs.const_mul _) fun x ↦ ?_
            rw [abs_mul, mul_comm |w_fn x|]
            exact mul_le_mul_of_nonneg_right (hgen_bd x) (abs_nonneg _)
        _ = (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) * ∫ x, |w_fn x| :=
            integral_const_mul _ _
        _ ≤ C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
            have hc_nn : 0 ≤ C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := by
              have hle : |nonlocalGenerator β α ψ κ (unitQuinticBump x₀ R) 0| ≤
                  C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := hgen_bd 0
              exact (abs_nonneg _).trans hle
            exact (mul_le_mul_of_nonneg_left hw_int_le hc_nn).trans_eq (mul_one _)
    exact ⟨_, hderiv_F, hderiv_bd⟩
  choose dF hdF_at hdF_bd using fun s (hs : s ∈ Ioo 0 t) ↦ hF_deriv s hs
  let dF' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo 0 t then dF s hs else 0
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F dF' ht hF_cont
    (fun s hs ↦ by
      have heq : dF' s = dF s hs := by simp only [dF', hs, ↓reduceDIte]
      rw [heq]; exact hdF_at s hs)
  have hdFc : dF' c = dF c hc := by simp only [dF', hc, ↓reduceDIte]
  rw [hdFc] at hslope
  have hF_diff : F t - F 0 = dF c hc * t := by
    rw [hslope, sub_zero, div_mul_cancel₀ _ ht.ne']
  have hc_bd : |dF c hc| ≤ C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) := hdF_bd c hc
  have hneg : -(C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) ≤ dF c hc :=
    (abs_le.mp hc_bd).1
  have hF0 : F 0 =
      ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, dirichletFormFst hadm Set.univ zφ⟫ := by
    dsimp only [F]; rw [zero_add]
  have hFt_ge : F 0 - t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) ≤ F t := by
    nlinarith
  rwa [hF0] at hFt_ge

/-- Whole-space conservativity: $\int_{\mathbb{R}^d} p_{\mathrm{can}}(t, x_0, y)\,dy = 1$
for all $t > 0$ and $x_0 \in \mathbb{R}^d$. -/
theorem survivalProb_pCan_eq_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) (x₀ : EuclideanSpace ℝ (Fin d)) :
    survivalProb (pCan hadm) Set.univ t x₀ volume = 1 := by
  refine le_antisymm
    (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ ht x₀).2 ?_
  obtain ⟨C_g, hCg_nn, hgen_bd⟩ := exists_nonlocalGenerator_unitQuinticBump_bound hadm
  have hbound_R : ∀ {R : ℝ}, 1 ≤ R →
      1 - t * C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)) ≤
        survivalProb (pCan hadm) Set.univ t x₀ volume := by
    intro R hR1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let φR : EuclideanSpace ℝ (Fin d) → ℝ := unitQuinticBump x₀ R
    have hφ_lip := lipschitzWith_unitQuinticBump x₀ hR_pos
    have hφ_supp := hasCompactSupport_unitQuinticBump x₀ hR_pos
    have hφ_mem : MemLp φR 2 volume := hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp
    have hφ_dom : φR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
    let zφ : ↥(dirichletFormSpace hadm Set.univ) :=
      ⟨toJumpEnergySpace hadm hφ_mem hφ_dom,
        Submodule.le_topologicalClosure _ ⟨_, φR, hφ_supp, hφ_lip, subset_univ _, rfl⟩⟩
    let fu : ↥(dirichletL2Submodule d Set.univ) := dirichletFormFst hadm Set.univ zφ
    have hfu_ae : (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] φR :=
      MemLp.coeFn_toLp hφ_mem
    have hbound_r : ∀ {r : ℝ}, 0 < r →
        ⟪ballAvgSubmodule isOpen_univ x₀ r, fu⟫ -
            t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) ≤
          ⟪ballAvgSubmodule isOpen_univ x₀ r,
            (dirichletSemigroup hadm isOpen_univ).op t fu⟫ := by
      intro r hr
      let v : ↥(dirichletL2Submodule d Set.univ) := ballAvgSubmodule isOpen_univ x₀ r
      have hv_ae : (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹) := by
        filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r] with x hx
        simpa [inter_univ] using hx
      have hv_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
          (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [hv_ae] with x hx
        dsimp only [Pi.zero_apply]
        rw [hx]
        exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) x
      have hv_int : Integrable (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
        have hind : Integrable
            ((Metric.ball x₀ r).indicator (fun _ ↦ (volume.real (Metric.ball x₀ r))⁻¹))
            volume :=
          (integrableOn_const measure_ball_lt_top.ne).integrable_indicator
            Metric.isOpen_ball.measurableSet
        exact hind.congr hv_ae.symm
      have hv_int_eq : ∫ x, (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := by
        rw [integral_congr_ae hv_ae, integral_indicator Metric.isOpen_ball.measurableSet,
          setIntegral_const, smul_eq_mul]
        have hpos : 0 < volume.real (Metric.ball x₀ r) :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
        exact mul_inv_cancel₀ hpos.ne'
      have hbound_eps : ∀ {ε : ℝ}, 0 < ε →
          ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ -
              t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))) ≤
            ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, fu⟫ := fun hε ↦
        inner_dirichletSemigroup_unitQuinticBump_sub_le hadm x₀ hR1 (hgen_bd x₀ hR1)
          zφ hfu_ae ht hε v hv_nn hv_int hv_int_eq
      have h0_lim : Tendsto (fun ε : ℝ ↦
            ⟪(dirichletSemigroup hadm isOpen_univ).op ε v, fu⟫ -
              t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))))
          (nhdsWithin 0 (Ioi 0))
          (nhds (⟪v, fu⟫ - t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))))) := by
        have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op ε v)
            (nhdsWithin 0 (Ioi 0)) (nhds v) := by
          have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
            v).continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto
          rw [(dirichletSemigroup hadm isOpen_univ).op_zero_apply] at ho
          exact ho.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.le)
        exact (h1.inner tendsto_const_nhds).sub tendsto_const_nhds
      have ht_lim : Tendsto (fun ε : ℝ ↦
            ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, fu⟫)
          (nhdsWithin 0 (Ioi 0))
          (nhds ⟪v, (dirichletSemigroup hadm isOpen_univ).op t fu⟫) := by
        have h1 : Tendsto (fun ε : ℝ ↦ (dirichletSemigroup hadm isOpen_univ).op (t + ε) v)
            (nhdsWithin 0 (Ioi 0))
            (nhds ((dirichletSemigroup hadm isOpen_univ).op t v)) := by
          have ho := (((dirichletSemigroup hadm isOpen_univ).continuousOn_orbit
            v).continuousWithinAt (mem_Ici.mpr ht.le)).tendsto
          have hadd : Tendsto (fun ε : ℝ ↦ t + ε) (nhdsWithin 0 (Ioi 0))
              (nhdsWithin t (Ici 0)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have hcont : Continuous (fun ε : ℝ ↦ t + ε) := continuous_const.add continuous_id
              simpa only [add_zero] using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with ε hε
              change 0 ≤ t + ε; linarith [ht.le, hε.out]
          exact ho.comp hadd
        have h2 : Tendsto (fun ε : ℝ ↦
              ⟪(dirichletSemigroup hadm isOpen_univ).op (t + ε) v, fu⟫)
            (nhdsWithin 0 (Ioi 0))
            (nhds ⟪(dirichletSemigroup hadm isOpen_univ).op t v, fu⟫) :=
          h1.inner tendsto_const_nhds
        rwa [(dirichletSemigroup hadm isOpen_univ).symm ht.le v fu] at h2
      exact le_of_tendsto_of_tendsto h0_lim ht_lim
        (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound_eps hε)
    have hL_lim : Tendsto (fun r : ℝ ↦
          ⟪ballAvgSubmodule isOpen_univ x₀ r, fu⟫ -
            t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))))
        (nhdsWithin 0 (Ioi 0))
        (nhds (1 - t * (C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2))))) := by
      have hφ_x0 : unitQuinticBump x₀ R x₀ = 1 := unitQuinticBump_self x₀ R
      have h1 : Tendsto (fun r : ℝ ↦ ⟪ballAvgSubmodule isOpen_univ x₀ r, fu⟫)
          (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        have hloc_φ : ∀ r > 0, IntegrableOn (unitQuinticBump x₀ R)
            (Metric.ball x₀ r) volume := fun r _ ↦
          (hφ_lip.continuous.continuousOn.integrableOn_compact
            (isCompact_closedBall x₀ r)).mono_set Metric.ball_subset_closedBall
        have havg := tendsto_setAverage_ball_of_continuousWithinAt hadm isOpen_univ
          (mem_univ x₀) hφ_lip.continuous.continuousWithinAt hloc_φ
        rw [hφ_x0] at havg
        refine havg.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
        symm
        change ⟪(ballAvgSubmodule isOpen_univ x₀ r).1, fu.1⟫ = _
        rw [dirichletL2_inner_eq]
        have hae : (fun z ↦ ((ballAvgSubmodule isOpen_univ x₀ r).1 :
            EuclideanSpace ℝ (Fin d) → ℝ) z * (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[
            volume] (Metric.ball x₀ r).indicator
              (fun z ↦ (volume.real (Metric.ball x₀ r))⁻¹ * φR z) := by
          filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r, hfu_ae] with z hz1 hz2
          rw [hz1, hz2, univ_inter]
          by_cases hzb : z ∈ Metric.ball x₀ r <;> simp [hzb]
        rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
          integral_const_mul, setAverage_eq, smul_eq_mul]
      exact h1.sub tendsto_const_nhds
    have hR_lim : Tendsto (fun r : ℝ ↦
          ⟪ballAvgSubmodule isOpen_univ x₀ r,
            (dirichletSemigroup hadm isOpen_univ).op t fu⟫)
        (nhdsWithin 0 (Ioi 0))
        (nhds (dirichletSemigroupRep hadm isOpen_univ t fu x₀)) := by
      have hcont : ContinuousWithinAt (dirichletSemigroupRep hadm isOpen_univ t fu)
          Set.univ x₀ :=
        continuousOn_dirichletSemigroupRep hadm isOpen_univ ht fu x₀ (mem_univ x₀)
      have hloc : ∀ r > 0, IntegrableOn (dirichletSemigroupRep hadm isOpen_univ t fu)
          (Metric.ball x₀ r) volume := fun r _ ↦
        (((Lp.memLp ((dirichletSemigroup hadm isOpen_univ).op t fu).1).ae_eq
          (dirichletSemigroupRep_ae_eq hadm isOpen_univ ht fu).symm).locallyIntegrable
          one_le_two).integrableOn_isCompact (isCompact_closedBall x₀ r)
          |>.mono_set Metric.ball_subset_closedBall
      have havg := tendsto_setAverage_ball_of_continuousWithinAt hadm isOpen_univ
        (mem_univ x₀) hcont hloc
      refine havg.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
      symm
      change ⟪(ballAvgSubmodule isOpen_univ x₀ r).1,
        ((dirichletSemigroup hadm isOpen_univ).op t fu).1⟫ = _
      rw [dirichletL2_inner_eq]
      have hae : (fun z ↦ ((ballAvgSubmodule isOpen_univ x₀ r).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) z *
            (((dirichletSemigroup hadm isOpen_univ).op t fu).1 :
              EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
          (Metric.ball x₀ r).indicator (fun z ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
            dirichletSemigroupRep hadm isOpen_univ t fu z) := by
        filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r,
          dirichletSemigroupRep_ae_eq hadm isOpen_univ ht fu] with z hz1 hz2
        rw [hz1, ← hz2, univ_inter]
        by_cases hzb : z ∈ Metric.ball x₀ r <;> simp [hzb]
      rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
        integral_const_mul, setAverage_eq, smul_eq_mul]
    have hrep_le : dirichletSemigroupRep hadm isOpen_univ t fu x₀ ≤
        survivalProb (pCan hadm) Set.univ t x₀ volume := by
      rw [← integral_pDCan_mul_eq_rep hadm isOpen_univ ht x₀ fu]
      have hint_p := (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ ht x₀).1
      have hint_pu : Integrable (fun y ↦ pCan hadm t x₀ y) volume := by
        change Integrable (fun y ↦ pDCan hadm Set.univ t x₀ y) volume
        simpa only [IntegrableOn, Measure.restrict_univ] using hint_p
      have hae_mul : (fun y ↦ pDCan hadm Set.univ t x₀ y *
          (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
          fun y ↦ pCan hadm t x₀ y * φR y := by
        filter_upwards [hfu_ae] with y hy
        rw [hy]; rfl
      rw [setIntegral_univ, integral_congr_ae hae_mul, survivalProb_apply, setIntegral_univ]
      have hp_nn : ∀ y, 0 ≤ pCan hadm t x₀ y := fun y ↦
        pDCan_nonneg hadm Set.univ t x₀ y
      have hint_l : Integrable (fun y ↦ pCan hadm t x₀ y * φR y) volume := by
        refine hint_pu.mono' ((pDCan_memLp_two hadm isOpen_univ ht x₀).aestronglyMeasurable.mul
          hφ_lip.continuous.measurable.aestronglyMeasurable) ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn y)]
        exact (mul_le_mul_of_nonneg_left (abs_unitQuinticBump_le_one x₀ R y)
          (hp_nn y)).trans_eq (mul_one _)
      refine integral_mono hint_l hint_pu fun y ↦ ?_
      have h1 : φR y ≤ 1 := (abs_le.mp (abs_unitQuinticBump_le_one x₀ R y)).2
      exact (mul_le_mul_of_nonneg_left h1 (hp_nn y)).trans_eq (mul_one _)
    have hstep := (le_of_tendsto_of_tendsto hL_lim hR_lim
      (eventually_nhdsWithin_of_forall fun r hr ↦ hbound_r hr)).trans hrep_le
    simpa only [mul_assoc] using hstep
  have hlim_err : Tendsto (fun R : ℝ ↦
        1 - t * C_g * (R⁻¹ + R ^ (-(1 / 2 : ℝ)) + R ^ (-α / 2)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    have h3 : Tendsto (fun R : ℝ ↦ R ^ (-α / 2)) atTop (nhds 0) := by
      have hneg : 0 < α / 2 := half_pos hadm.alpha_pos
      simpa only [neg_div] using tendsto_rpow_neg_atTop hneg
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.mul ((h1.add h2).add h3))
  exact le_of_tendsto hlim_err (eventually_atTop.mpr ⟨1, fun _ hR ↦ hbound_R hR⟩)

/-- Clause 2 of `IsJumpHuntHeatKernel`: `(pCan hadm, pDCan hadm)` is a conservative
open-domain killed heat-kernel family on $\mathbb{R}^d$. -/
theorem isConservativeKilledHeatKernelFamily_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    IsConservativeKilledHeatKernelFamily (pCan hadm) (pDCan hadm) := by
  refine ⟨hadm.one_le_dim, ⟨fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ hsub t ht x y ↦ ?_⟩,
    rfl, fun D hD ↦ ?_, fun D t ht x y ↦ ?_, fun t ht x ↦ ?_, fun D hD ↦ ?_⟩
  · have hDo : IsOpen D := hD
    refine ⟨hDo.measurableSet, fun t ht x y ↦ pDCan_symm hadm D t x y,
      fun t ht x y ↦ pDCan_nonneg hadm D t x y, measurable_pDCan hadm D,
      fun t ht x ↦ (pDCan_integrableOn_and_survivalProb_le_one hadm hDo ht x).1,
      fun s hs t ht x y ↦ pDCan_chapman_integrable hadm hDo hs ht x y,
      fun s hs t ht x y ↦ pDCan_chapman hadm hDo hs ht x y,
      fun t ht x ↦ (pDCan_integrableOn_and_survivalProb_le_one hadm hDo ht x).2,
      fun t ht x y hxy ↦ pDCan_eq_zero_of_not_mem hadm hDo ht hxy⟩
  · exact pDCan_mono_domain hadm hD₁ hD₂ hsub ht x y
  · exact pDCan_eq_of_not_isOpen hadm hD
  · exact pDCan_eq_zero_of_nonpos hadm D ht x y
  · exact survivalProb_pCan_eq_one hadm ht x
  · exact continuousOn_pDCan hadm hD

/-- Clause 3 of `IsJumpHuntHeatKernel`: small-time Dirichlet-form convergence of `pDCan hadm`
on every open set $D \subseteq \mathbb{R}^d$ for compactly supported Lipschitz functions. -/
theorem tendsto_dirichletForm_pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pDCan hadm D t x y * v y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v)) := by
  have hlim := tendsto_dirichletForm_of_lipschitz hadm hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D
  dsimp only at hlim
  let fu_mem : MemLp u 2 volume := hu_lip.continuous.memLp_of_hasCompactSupport hu_supp
  let fv_mem : MemLp v 2 volume := hv_lip.continuous.memLp_of_hasCompactSupport hv_supp
  let fu : ↥(dirichletL2Submodule d D) := ⟨fu_mem.toLp u, by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp fu_mem] with x hx hnot
    rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hu_D hm)⟩
  let fv : ↥(dirichletL2Submodule d D) := ⟨fv_mem.toLp v, by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp fv_mem] with x hx hnot
    rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hv_D hm)⟩
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  congr 1
  change ⟪fu.1, (fv - (dirichletSemigroup hadm hD).op t fv).1⟫ = _
  rw [dirichletL2_inner_eq]
  have hT_ae : ((fv - (dirichletSemigroup hadm hD).op t fv).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ v x - ∫ y in D, pDCan hadm D t x y * v y := by
    filter_upwards [Lp.coeFn_sub fv.1 ((dirichletSemigroup hadm hD).op t fv).1,
      MemLp.coeFn_toLp fv_mem,
      dirichletSemigroupRep_ae_eq hadm hD ht fv] with x hx1 hx2 hx3
    have hrep : dirichletSemigroupRep hadm hD t fv x =
        ∫ y in D, pDCan hadm D t x y * v y := by
      rw [← integral_pDCan_mul_eq_rep hadm hD ht x fv]
      refine setIntegral_congr_ae hD.measurableSet ?_
      filter_upwards [MemLp.coeFn_toLp fv_mem] with y hy _
      change pDCan hadm D t x y * (fv_mem.toLp v) y = pDCan hadm D t x y * v y
      rw [hy]
    rw [← hrep]
    change (fv.1 - ((dirichletSemigroup hadm hD).op t fv).1) x = _
    rw [hx1, Pi.sub_apply]
    change (fv_mem.toLp v) x - _ = _
    rw [hx2, hx3]
  have hae_prod : (fun x ↦ (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      ((fv - (dirichletSemigroup hadm hD).op t fv).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[
      volume] fun x ↦ u x * (v x - ∫ y in D, pDCan hadm D t x y * v y) := by
    filter_upwards [MemLp.coeFn_toLp fu_mem, hT_ae] with x hx1 hx2
    change (fu_mem.toLp u) x * _ = _
    rw [hx1, hx2]
  calc ∫ x, (fu.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ((fv - (dirichletSemigroup hadm hD).op t fv).1 : EuclideanSpace ℝ (Fin d) → ℝ) x
      = ∫ x, u x * (v x - ∫ y in D, pDCan hadm D t x y * v y) :=
        integral_congr_ae hae_prod
    _ = ∫ x, D.indicator (fun x ↦ u x * (v x - ∫ y in D, pDCan hadm D t x y * v y)) x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ D
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_D hm)
          simp [hu0]
    _ = ∫ x in D, u x * (v x - ∫ y in D, pDCan hadm D t x y * v y) :=
        integral_indicator hD.measurableSet

end KernelConservativity

end ProbabilityTheory
