module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszSlabJump

/-!
# Slab Monotonicity, Strict Jump Drop, and Tilt Oscillation

This file proves the convexity-based zero-error monotonicity, strict jump drop away from the jump
hyperplane, non-flatness to off-hyperplane drop ball, and tilt-oscillation lower bound building on
`RieszSlabJump`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

variable {n : ℕ}

private lemma slab_nonflat_off_hyperplane {A ε ε_nf : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (hμ_supp : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} {c_neg : ℝ}
    (hν : ‖ν‖ = 1) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hz₀_null : μ (Metric.ball ((50 : ℝ) • ν) 20) = 0)
    (hVpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80, 10 * ε < ⟪x, ν⟫ →
      rieszDiff n μ x ((50 : ℝ) • ν) = 0)
    (hVneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80, ⟪x, ν⟫ < -(10 * ε) →
      rieszDiff n μ x ((50 : ℝ) • ν) = v_neg)
    (hw_pos : 0 < ‖-v_neg‖)
    (halign : ‖‖-v_neg‖⁻¹ • (-v_neg) - ν‖ ≤ (4 / 5) * ε)
    (hoffset : |c_neg / ‖-v_neg‖| ≤ 12 * ε)
    (hε_nf : 0 < ε_nf) (hnot : ¬ IsBilateralFlatWith E 0 10 ε_nf) :
    let w : EuclideanSpace ℝ (Fin (n + 1)) := -v_neg
    let νstar : EuclideanSpace ℝ (Fin (n + 1)) := ‖w‖⁻¹ • w
    let p_H : EuclideanSpace ℝ (Fin (n + 1)) := (c_neg / ‖w‖) • νstar
    ∃ x_bad ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 12,
      5 * ε_nf < |⟪x_bad - p_H, νstar⟫| := by
  intro w νstar p_H
  set z₀ : EuclideanSpace ℝ (Fin (n + 1)) := (50 : ℝ) • ν
  have hνstar : ‖νstar‖ = 1 := by
    dsimp only [νstar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hinner_ge : (71 / 72 : ℝ) < ⟪νstar, ν⟫ := by
    have hsq : ‖νstar - ν‖ ^ 2 = 2 - 2 * ⟪νstar, ν⟫ := by
      rw [norm_sub_sq_real, hνstar, hν]; ring
    have hle : ‖νstar - ν‖ ^ 2 ≤ ((4 / 5) * ε) ^ 2 := by nlinarith [norm_nonneg (νstar - ν)]
    nlinarith
  by_contra hno
  push Not at hno
  have hflat1 : ∀ y ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 10,
      |⟪y - p_H, νstar⟫| ≤ ε_nf * 10 := fun y ⟨hyE, hy10⟩ ↦ by
    have h1 := hno y ⟨hyE, Metric.closedBall_subset_closedBall (by norm_num) hy10⟩
    linarith
  have hpH_dist : dist p_H 0 ≤ (10 : ℝ) / 2 := by
    rw [dist_zero_right]; dsimp only [p_H]
    rw [norm_smul, hνstar, mul_one, Real.norm_eq_abs]; linarith
  have hex_z : ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 10,
      ⟪z - p_H, νstar⟫ = 0 ∧ ∀ y ∈ E, ε_nf * 10 < dist y z := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hε_nf.le, p_H, νstar, hνstar, hpH_dist, hflat1, hall⟩
  obtain ⟨z, hz10, hzH, hz_far⟩ := hex_z
  have hzn : ‖z‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz10
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ z + t • νstar
  have hz_nu_le : |⟪z, ν⟫| ≤ 20 * ε := by
    have hz_ns : |⟪z, νstar⟫| ≤ 12 * ε := by
      have h1 : ⟪z, νstar⟫ = ⟪p_H, νstar⟫ := by rw [inner_sub_left] at hzH; linarith
      rw [h1]; dsimp only [p_H]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hνstar, one_pow, mul_one]; exact hoffset
    have hz_diff : |⟪z, ν - νstar⟫| ≤ 8 * ε := by
      calc |⟪z, ν - νstar⟫| ≤ ‖z‖ * ‖ν - νstar‖ := abs_real_inner_le_norm _ _
        _ ≤ 10 * ((4 / 5) * ε) := by
            rw [norm_sub_rev]; exact mul_le_mul hzn halign (norm_nonneg _) (by norm_num)
        _ = 8 * ε := by ring
    have hdecomp : ⟪z, ν⟫ = ⟪z, νstar⟫ + ⟪z, ν - νstar⟫ := by rw [inner_sub_right]; ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith)
  have hγ_Ec : ∀ t ∈ Set.Icc (-(35 * ε)) (35 * ε), γ t ∈ Eᶜ := fun t ⟨ht1, ht2⟩ hE ↦ by
    by_cases hsmall : |t| < ε_nf * 10
    · have hd : dist (γ t) z = |t| := by
        dsimp only [γ]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hνstar, mul_one,
          Real.norm_eq_abs]
      linarith [hz_far (γ t) hE]
    · push Not at hsmall
      have h12 : γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 12 := by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [γ]
        calc ‖z + t • νstar‖ ≤ ‖z‖ + ‖t • νstar‖ := norm_add_le _ _
          _ = ‖z‖ + |t| := by rw [norm_smul, hνstar, mul_one, Real.norm_eq_abs]
          _ ≤ 12 := by linarith [abs_le.mpr ⟨ht1, ht2⟩]
      have hdistH : |⟪γ t - p_H, νstar⟫| = |t| := by
        dsimp only [γ]
        have h1 : z + t • νstar - p_H = (z - p_H) + t • νstar := by abel
        rw [h1, inner_add_left, hzH, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hνstar, one_pow, mul_one]
      have hbad := hno (γ t) ⟨hE, h12⟩
      linarith
  have hderiv0 : ∀ t ∈ Set.Icc (-(35 * ε)) (35 * ε),
      HasDerivAt (fun s : ℝ ↦ rieszDiff n μ (γ s) z₀) 0 t := fun t ht ↦ by
    obtain ⟨δt, hδt, ht_null⟩ := hμ_supp (γ t) (hγ_Ec t ht)
    have hfd := hasFDerivAt_rieszDiff hμ (lt_min hδt (by norm_num : (0 : ℝ) < 20))
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) ht_null)
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀_null)
    have hγ_d : HasDerivAt γ νstar t := by
      have h := ((hasDerivAt_id t).smul_const νstar).const_add z
      simpa [γ] using h
    have hc := hfd.comp_hasDerivAt t hγ_d
    rw [hH_zero (γ t) (hγ_Ec t ht), zero_apply] at hc
    exact hc
  have hconst := Convex.is_const_of_fderivWithin_eq_zero
    (convex_Icc (-(35 * ε)) (35 * ε))
    (fun t ht ↦ (hderiv0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hderiv0 t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc (by linarith : -(35 * ε) < 35 * ε) t ht)]
      ext s; simp)
    (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  have hγpos_B : γ (35 * ε) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∧
      10 * ε < ⟪γ (35 * ε), ν⟫ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; dsimp only [γ]
      calc ‖z + (35 * ε) • νstar‖ ≤ ‖z‖ + ‖(35 * ε) • νstar‖ := norm_add_le _ _
        _ = ‖z‖ + 35 * ε := by rw [norm_smul, hνstar, Real.norm_of_nonneg (by positivity)]; ring
        _ < 80 := by linarith
    · dsimp only [γ]; rw [inner_add_left, real_inner_smul_left]
      nlinarith [neg_abs_le ⟪z, ν⟫]
  have hγneg_B : γ (-(35 * ε)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∧
      ⟪γ (-(35 * ε)), ν⟫ < -(10 * ε) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; dsimp only [γ]
      calc ‖z + (-(35 * ε)) • νstar‖ ≤ ‖z‖ + ‖(-(35 * ε)) • νstar‖ := norm_add_le _ _
        _ = ‖z‖ + 35 * ε := by
            rw [norm_smul, hνstar, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by positivity)]; ring
        _ < 80 := by linarith
    · dsimp only [γ]; rw [inner_add_left, real_inner_smul_left]
      nlinarith [le_abs_self ⟪z, ν⟫]
  have h1 := hVpos (γ (35 * ε)) hγpos_B.1 hγpos_B.2
  have h2 := hVneg (γ (-(35 * ε))) hγneg_B.1 hγneg_B.2
  have hv0 : v_neg = 0 := by rw [← h2, ← hconst, h1]
  rw [hv0, neg_zero, norm_zero] at hw_pos
  exact lt_irrefl 0 hw_pos

/-- **Exact zero-error monotonicity, strict drop away from `H`, and non-flatness ⇒ off-`H` point**:
given the slab rigidity data from `slab_constancy_and_jump_bounds` (with `w = -v_neg`,
`ν* = ‖w‖⁻¹ • w`, `p_H = (c_neg / ‖w‖) • ν*`), we obtain:
1. For ALL `p₁, p₂ ∈ Eᶜ ∩ ball 0 20`, `‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖` (zero error!).
2. For any `d > 0` and `p₁, p₂ ∈ Eᶜ ∩ ball 0 20` on the same side of `H` at signed distance `≥ d`,
   `‖rieszDiff n μ p₁ p₂‖ ≤ (1 - (1 / 2) * min 1 (d / (72 * ε))) * ‖w‖`.
3. For any `ε_nf > 0`, if `¬ IsBilateralFlatWith E 0 10 ε_nf`, then
   `∃ x_bad ∈ E ∩ closedBall 0 12, 5 * ε_nf < |⟪x_bad - p_H, ν*⟫|`. -/
theorem slab_monotonicity_and_drop {C ε : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {ν v_neg : EuclideanSpace ℝ (Fin (n + 1))} {c_neg : ℝ}
    (hν : ‖ν‖ = 1) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall 0 80, |⟪y, ν⟫| ≤ 10 * ε)
    (hVpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80, 10 * ε < ⟪x, ν⟫ →
      rieszDiff n μ x ((50 : ℝ) • ν) = 0)
    (hΨpos : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
      {y | 10 * ε < ⟪y, ν⟫}), rieszPotential n μ ((50 : ℝ) • ν) x = 0)
    (hVneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80, ⟪x, ν⟫ < -(10 * ε) →
      rieszDiff n μ x ((50 : ℝ) • ν) = v_neg)
    (hΨneg : ∀ x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
      {y | ⟪y, ν⟫ < -(10 * ε)}), rieszPotential n μ ((50 : ℝ) • ν) x = c_neg + ⟪v_neg, x⟫)
    (hw_pos : 0 < ‖-v_neg‖)
    (halign : ‖‖-v_neg‖⁻¹ • (-v_neg) - ν‖ ≤ (4 / 5) * ε)
    (hoffset : |c_neg / ‖-v_neg‖| ≤ 12 * ε) :
    let w : EuclideanSpace ℝ (Fin (n + 1)) := -v_neg
    let νstar : EuclideanSpace ℝ (Fin (n + 1)) := ‖w‖⁻¹ • w
    let p_H : EuclideanSpace ℝ (Fin (n + 1)) := (c_neg / ‖w‖) • νstar
    (∀ p₁ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
      ∀ p₂ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
        ‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖) ∧
    (∀ {d : ℝ}, 0 < d →
      ∀ p₁ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
      ∀ p₂ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
        ((d ≤ ⟪p₁ - p_H, νstar⟫ ∧ d ≤ ⟪p₂ - p_H, νstar⟫) ∨
         (⟪p₁ - p_H, νstar⟫ ≤ -d ∧ ⟪p₂ - p_H, νstar⟫ ≤ -d)) →
        ‖rieszDiff n μ p₁ p₂‖ ≤ (1 - (1 / 2) * min 1 (d / (72 * ε))) * ‖w‖) ∧
    (∀ {ε_nf : ℝ}, 0 < ε_nf → ¬ IsBilateralFlatWith E 0 10 ε_nf →
      ∃ x_bad ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 12,
        5 * ε_nf < |⟪x_bad - p_H, νstar⟫|) := by
  intro w νstar p_H
  have hsf : SigmaFinite μ := hADR.sigmaFinite
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * C) μ := hADR.hasUpperGrowth
  have hE_closed : IsClosed E := hADR.isClosed
  have hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤ := fun r hr ↦
    (measure_mono (Set.inter_subset_inter_right E
      (Metric.closedBall_subset_ball (by linarith : r < r + 1)))).trans_lt
      ((hADR.hausdorffMeasure_inter_ball_le 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top)
  have hμ_supp : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0 := fun x hx ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl x hx
    exact ⟨δ, hδ, measure_mono_null hsub hADR.measure_compl⟩
  set z₀ : EuclideanSpace ℝ (Fin (n + 1)) := (50 : ℝ) • ν
  have hz₀_ball : Metric.ball z₀ 20 ⊆ Eᶜ := fun y hy hyE ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    by_cases hy80 : ‖y‖ ≤ 80
    · have hfl := hflat y ⟨hyE, by simpa [Metric.mem_closedBall, dist_zero_right] using hy80⟩
      have hcs : |⟪y - z₀, ν⟫| ≤ ‖y - z₀‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      rw [hν, mul_one, inner_sub_left] at hcs
      have hz0_in : ⟪z₀, ν⟫ = 50 := by
        dsimp only [z₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
      rw [hz0_in] at hcs
      linarith [neg_abs_le (⟪y, ν⟫ - 50), le_abs_self ⟪y, ν⟫]
    · push Not at hy80
      have hz0_n : ‖z₀‖ = 50 := by
        dsimp only [z₀]; rw [norm_smul, hν, Real.norm_of_nonneg (by norm_num)]; ring
      have htri : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - z₀) z₀
      linarith
  have hz₀_null : μ (Metric.ball z₀ 20) = 0 := measure_mono_null hz₀_ball hADR.measure_compl
  have hΨ_conv : ConvexOn ℝ Set.univ (rieszPotential n μ z₀) :=
    convexOn_rieszPotential hn hμ hE_closed hE_haus hμ_supp (by norm_num : (0 : ℝ) < 20)
      hz₀_null hH_zero
  have hνstar : ‖νstar‖ = 1 := by
    dsimp only [νstar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hinner_ge : (71 / 72 : ℝ) < ⟪νstar, ν⟫ := by
    have hsq : ‖νstar - ν‖ ^ 2 = 2 - 2 * ⟪νstar, ν⟫ := by
      rw [norm_sub_sq_real, hνstar, hν]; ring
    have hle : ‖νstar - ν‖ ^ 2 ≤ ((4 / 5) * ε) ^ 2 := by nlinarith [norm_nonneg (νstar - ν)]
    nlinarith
  have hvneg_eq : v_neg = -(‖w‖ • νstar) := by
    dsimp only [νstar, w]
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul, neg_neg]
  -- Global lower bounds `0 ≤ Ψ(y)` and `c_neg + ⟪v_neg, y⟫ ≤ Ψ(y)`
  have hLpos_le : ∀ y, (0 : ℝ) ≤ rieszPotential n μ z₀ y := fun y ↦ by
    have hsup := rieszPotential_supporting_hyperplane hn hμ
      (by norm_num : (0 : ℝ) < 20) (by norm_num : (0 : ℝ) < 20) hz₀_null hz₀_null hΨ_conv y
    rw [rieszPotential_self, rieszDiff_self, inner_zero_left, add_zero] at hsup
    exact hsup
  have hneg_ν_Bneg : (-ν) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
      {y | ⟪y, ν⟫ < -(10 * ε)} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_neg, hν]; norm_num
    · change ⟪-ν, ν⟫ < -(10 * ε)
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hν]; linarith
  have hneg_ν_Ec : (-ν) ∈ Eᶜ := fun hE ↦ by
    have hfl := hflat (-ν) ⟨hE, Metric.ball_subset_closedBall hneg_ν_Bneg.1⟩
    have hlt : ⟪-ν, ν⟫ < -(10 * ε) := hneg_ν_Bneg.2
    linarith [neg_abs_le ⟪-ν, ν⟫]
  have hLneg_le : ∀ y, c_neg + ⟪v_neg, y⟫ ≤ rieszPotential n μ z₀ y := fun y ↦ by
    obtain ⟨δ1, hδ1, h1_null⟩ := hμ_supp (-ν) hneg_ν_Ec
    have hsup := rieszPotential_supporting_hyperplane hn hμ
      (by norm_num : (0 : ℝ) < 20) hδ1 hz₀_null h1_null hΨ_conv y
    rw [hVneg (-ν) hneg_ν_Bneg.1 hneg_ν_Bneg.2,
      hΨneg (-ν) (subset_closure hneg_ν_Bneg)] at hsup
    have hadd : c_neg + ⟪v_neg, -ν⟫ + ⟪v_neg, y - -ν⟫ = c_neg + ⟪v_neg, y⟫ := by
      rw [sub_neg_eq_add, inner_add_right, inner_neg_right]; ring
    linarith
  -- Key per-point bounds on `Eᶜ ∩ ball 0 20`
  let δpos : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦ -⟪rieszDiff n μ p z₀, νstar⟫
  let δneg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦ ‖w‖ + ⟪rieszDiff n μ p z₀, νstar⟫
  let Vperp : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ rieszDiff n μ p z₀ - ⟪rieszDiff n μ p z₀, νstar⟫ • νstar
  have hpt_props : ∀ p ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
      0 ≤ δpos p ∧ 0 ≤ δneg p ∧
      ‖Vperp p‖ ≤ (36 / 25) * ε * δpos p ∧
      ‖Vperp p‖ ≤ (36 / 25) * ε * δneg p ∧
      (∀ d > 0, d ≤ ⟪p - p_H, νstar⟫ → min ‖w‖ ((d / (72 * ε)) * ‖w‖) ≤ δneg p) ∧
      (∀ d > 0, ⟪p - p_H, νstar⟫ ≤ -d → min ‖w‖ ((d / (72 * ε)) * ‖w‖) ≤ δpos p) := by
    intro p ⟨hpE, hpB⟩
    have hp20 : ‖p‖ < 20 := by simpa [Metric.mem_ball, dist_zero_right] using hpB
    have hLdiff : ‖w‖ * ⟪p - p_H, νstar⟫ = -(c_neg + ⟪v_neg, p⟫) := by
      have hpH_in : ⟪p_H, νstar⟫ = c_neg / ‖w‖ := by
        dsimp only [p_H]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hνstar]; ring
      rw [inner_sub_left, hpH_in, hvneg_eq, inner_neg_left, real_inner_smul_left,
        real_inner_comm p νstar, mul_sub, mul_div_cancel₀ c_neg hw_pos.ne']
      ring
    by_cases hhi : 10 * ε < ⟪p, ν⟫
    · have hp80 : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 :=
        Metric.ball_subset_ball (by norm_num) hpB
      have hVp : rieszDiff n μ p z₀ = 0 := hVpos p hp80 hhi
      have hΨp : rieszPotential n μ z₀ p = 0 := hΨpos p (subset_closure ⟨hp80, hhi⟩)
      have hdp : δpos p = 0 := by simp [δpos, hVp]
      have hdn : δneg p = ‖w‖ := by simp [δneg, hVp]
      have hvp : Vperp p = 0 := by simp [Vperp, hVp]
      refine ⟨by linarith, by linarith, by rw [hvp, hdp, norm_zero]; positivity,
        by rw [hvp, hdn, norm_zero]; positivity, fun d _ _ ↦ by rw [hdn]; exact min_le_left _ _,
        fun d hd hneg ↦ ?_⟩
      -- Impossible since `0 = Ψ(p) ≥ c_neg + ⟪v_neg, p⟫ = -‖w‖ * ⟪p - p_H, νstar⟫ ≥ d * ‖w‖ > 0`
      have h1 := hLneg_le p
      rw [hΨp] at h1
      nlinarith
    · by_cases hlo : ⟪p, ν⟫ < -(10 * ε)
      · have hp80 : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 :=
          Metric.ball_subset_ball (by norm_num) hpB
        have hVp : rieszDiff n μ p z₀ = v_neg := hVneg p hp80 hlo
        have hΨp : rieszPotential n μ z₀ p = c_neg + ⟪v_neg, p⟫ :=
          hΨneg p (subset_closure ⟨hp80, hlo⟩)
        have hin : ⟪v_neg, νstar⟫ = -‖w‖ := by
          rw [hvneg_eq, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνstar]
          ring
        have hdp : δpos p = ‖w‖ := by simp [δpos, hVp, hin]
        have hdn : δneg p = 0 := by simp [δneg, hVp, hin]
        have hvp : Vperp p = 0 := by
          simp only [Vperp, hVp, hin]
          rw [hvneg_eq]; module
        refine ⟨by linarith, by linarith, by rw [hvp, hdp, norm_zero]; positivity,
          by rw [hvp, hdn, norm_zero]; positivity, fun d hd hpos ↦ ?_,
          fun d _ _ ↦ by rw [hdp]; exact min_le_left _ _⟩
        have h1 := hLpos_le p
        rw [hΨp] at h1
        nlinarith
      · -- Slab case: `|⟪p, ν⟫| ≤ 10 * ε`
        push Not at hhi hlo
        obtain ⟨δp, hδp, hp_null⟩ := hμ_supp p hpE
        have hsup_gen : ∀ (u : EuclideanSpace ℝ (Fin (n + 1))),
            ‖u‖ ≤ 1 → ⟪u, νstar⟫ = 0 →
            (rieszPotential n μ z₀ p + 50 * ⟪rieszDiff n μ p z₀, u⟫ ≤ (72 * ε) * δpos p) ∧
            ((rieszPotential n μ z₀ p - (c_neg + ⟪v_neg, p⟫)) + 50 * ⟪rieszDiff n μ p z₀, u⟫ ≤
              (72 * ε) * δneg p) := fun u hu huν ↦ by
          set z_pos : EuclideanSpace ℝ (Fin (n + 1)) := p + (50 : ℝ) • u + (72 * ε) • νstar
          set z_neg : EuclideanSpace ℝ (Fin (n + 1)) := p + (50 : ℝ) • u - (72 * ε) • νstar
          have hu_ν : |⟪u, ν⟫| ≤ (4 / 5) * ε := by
            have h1 : ⟪u, ν⟫ = ⟪u, ν - νstar⟫ := by rw [inner_sub_right, huν, sub_zero]
            rw [h1]
            calc |⟪u, ν - νstar⟫| ≤ ‖u‖ * ‖ν - νstar‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * ((4 / 5) * ε) := by
                  rw [norm_sub_rev]; exact mul_le_mul hu halign (norm_nonneg _) zero_le_one
              _ = (4 / 5) * ε := one_mul _
          have hzpos_B : z_pos ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
              {y | 10 * ε < ⟪y, ν⟫} := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right]; dsimp only [z_pos]
              calc ‖p + (50 : ℝ) • u + (72 * ε) • νstar‖
                  ≤ ‖p + (50 : ℝ) • u‖ + ‖(72 * ε) • νstar‖ := norm_add_le _ _
                _ ≤ ‖p‖ + ‖(50 : ℝ) • u‖ + ‖(72 * ε) • νstar‖ := by
                    linarith [norm_add_le p ((50 : ℝ) • u)]
                _ ≤ 20 + 50 * 1 + 72 * ε := by
                    rw [norm_smul, norm_smul, hνstar, Real.norm_of_nonneg (by norm_num),
                      Real.norm_of_nonneg (by positivity)]; nlinarith
                _ < 80 := by linarith
            · change 10 * ε < ⟪z_pos, ν⟫
              dsimp only [z_pos]
              rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              nlinarith [neg_abs_le ⟪u, ν⟫, hinner_ge]
          have hzneg_B : z_neg ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
              {y | ⟪y, ν⟫ < -(10 * ε)} := by
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right]; dsimp only [z_neg]
              calc ‖p + (50 : ℝ) • u - (72 * ε) • νstar‖
                  ≤ ‖p + (50 : ℝ) • u‖ + ‖(72 * ε) • νstar‖ := norm_sub_le _ _
                _ ≤ ‖p‖ + ‖(50 : ℝ) • u‖ + ‖(72 * ε) • νstar‖ := by
                    linarith [norm_add_le p ((50 : ℝ) • u)]
                _ ≤ 20 + 50 * 1 + 72 * ε := by
                    rw [norm_smul, norm_smul, hνstar, Real.norm_of_nonneg (by norm_num),
                      Real.norm_of_nonneg (by positivity)]; nlinarith
                _ < 80 := by linarith
            · change ⟪z_neg, ν⟫ < -(10 * ε)
              dsimp only [z_neg]
              rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              nlinarith [le_abs_self ⟪u, ν⟫, hinner_ge]
          have hs1 := rieszPotential_supporting_hyperplane hn hμ
            (by norm_num : (0 : ℝ) < 20) hδp hz₀_null hp_null hΨ_conv z_pos
          rw [hΨpos z_pos (subset_closure hzpos_B)] at hs1
          have hsub1 : z_pos - p = (50 : ℝ) • u + (72 * ε) • νstar := by dsimp only [z_pos]; abel
          have hstep1 : ⟪rieszDiff n μ p z₀, z_pos - p⟫ =
              50 * ⟪rieszDiff n μ p z₀, u⟫ + (72 * ε) * ⟪rieszDiff n μ p z₀, νstar⟫ := by
            rw [hsub1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          rw [hstep1] at hs1
          have hs2 := rieszPotential_supporting_hyperplane hn hμ
            (by norm_num : (0 : ℝ) < 20) hδp hz₀_null hp_null hΨ_conv z_neg
          rw [hΨneg z_neg (subset_closure hzneg_B)] at hs2
          have hsub2 : z_neg - p = (50 : ℝ) • u - (72 * ε) • νstar := by dsimp only [z_neg]; abel
          have hLneg_z : c_neg + ⟪v_neg, z_neg⟫ = (c_neg + ⟪v_neg, p⟫) + ⟪v_neg, z_neg - p⟫ := by
            rw [inner_sub_right v_neg z_neg p]; ring
          have hstep2a : ⟪v_neg, z_neg - p⟫ =
              50 * ⟪v_neg, u⟫ - (72 * ε) * ⟪v_neg, νstar⟫ := by
            rw [hsub2, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
          have hstep2b : ⟪rieszDiff n μ p z₀, z_neg - p⟫ =
              50 * ⟪rieszDiff n μ p z₀, u⟫ - (72 * ε) * ⟪rieszDiff n μ p z₀, νstar⟫ := by
            rw [hsub2, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
          rw [hLneg_z, hstep2a, hstep2b] at hs2
          have hv_u : ⟪v_neg, u⟫ = 0 := by
            rw [hvneg_eq, inner_neg_left, real_inner_smul_left, real_inner_comm u νstar, huν]
            ring
          have hv_n : ⟪v_neg, νstar⟫ = -‖w‖ := by
            rw [hvneg_eq, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hνstar]
            ring
          rw [hv_u, hv_n] at hs2
          dsimp only [δpos, δneg]
          constructor <;> linarith
        -- Evaluate at `u = 0`
        have h0 := hsup_gen 0 (by simp) (by simp)
        simp only [inner_zero_right, mul_zero, add_zero] at h0
        have hΨ_nn : 0 ≤ rieszPotential n μ z₀ p := hLpos_le p
        have hΨ_ge_L : 0 ≤ rieszPotential n μ z₀ p - (c_neg + ⟪v_neg, p⟫) := by
          linarith [hLneg_le p]
        have hdp_nn : 0 ≤ δpos p := by nlinarith [h0.1]
        have hdn_nn : 0 ≤ δneg p := by nlinarith [h0.2]
        -- Evaluate at `u = Vperp p / ‖Vperp p‖`
        have hvp_bds : ‖Vperp p‖ ≤ (36 / 25) * ε * δpos p ∧
            ‖Vperp p‖ ≤ (36 / 25) * ε * δneg p := by
          by_cases hvp0 : Vperp p = 0
          · rw [hvp0, norm_zero]; exact ⟨by positivity, by positivity⟩
          have hvp_pos : 0 < ‖Vperp p‖ := norm_pos_iff.mpr hvp0
          set u := ‖Vperp p‖⁻¹ • Vperp p
          have hu1 : ‖u‖ ≤ 1 := by
            dsimp only [u]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp_pos.le),
              inv_mul_cancel₀ hvp_pos.ne']
          have hu_orth : ⟪u, νstar⟫ = 0 := by
            dsimp only [u, Vperp]
            rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, hνstar]; ring
          have hu_in : ⟪rieszDiff n μ p z₀, u⟫ = ‖Vperp p‖ := by
            have hdec : rieszDiff n μ p z₀ = Vperp p + ⟪rieszDiff n μ p z₀, νstar⟫ • νstar := by
              dsimp only [Vperp]; abel
            conv_lhs => rw [hdec]
            rw [inner_add_left, real_inner_smul_left, real_inner_comm u νstar, hu_orth, mul_zero,
              add_zero]
            dsimp only [u]
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hvp_pos.ne']
          have hsu := hsup_gen u hu1 hu_orth
          rw [hu_in] at hsu
          exact ⟨by linarith, by linarith⟩
        refine ⟨hdp_nn, hdn_nn, hvp_bds.1, hvp_bds.2, fun d hd hge ↦ ?_, fun d hd hle ↦ ?_⟩
        · refine (min_le_right _ _).trans ?_
          have h1 : d * ‖w‖ ≤ rieszPotential n μ z₀ p - (c_neg + ⟪v_neg, p⟫) := by nlinarith
          have h2 : d * ‖w‖ ≤ (72 * ε) * δneg p := h1.trans h0.2
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        · refine (min_le_right _ _).trans ?_
          have h1 : d * ‖w‖ ≤ rieszPotential n μ z₀ p := by
            have := hLneg_le p; nlinarith
          have h2 : d * ‖w‖ ≤ (72 * ε) * δpos p := h1.trans h0.1
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  -- Helper combining two points `p₁, p₂ ∈ Eᶜ ∩ ball 0 20`
  have hpair_bound : ∀ p₁ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
      ∀ p₂ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
      ∀ s₀ : ℝ, 0 ≤ s₀ → s₀ ≤ ‖w‖ →
      (s₀ ≤ min (δneg p₁) (δneg p₂) ∨ s₀ ≤ min (δpos p₁) (δpos p₂)) →
      ‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖ - (1 / 2) * s₀ := by
    intro p₁ hp₁ p₂ hp₂ s₀ hs₀_nn hs₀_le hs₀_side
    obtain ⟨δ₁, hδ₁, hp₁_null⟩ := hμ_supp p₁ hp₁.1
    obtain ⟨δ₂, hδ₂, hp₂_null⟩ := hμ_supp p₂ hp₂.1
    have hdiff_eq : rieszDiff n μ p₁ p₂ = rieszDiff n μ p₁ z₀ - rieszDiff n μ p₂ z₀ := by
      set δm := min (min δ₁ δ₂) 20
      have hδm : 0 < δm := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
      have h1 := rieszDiff_add_rieszDiff hμ hδm
        (measure_mono_null (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
          hp₁_null)
        (measure_mono_null (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
          hp₂_null)
        (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀_null)
      exact eq_sub_of_add_eq h1
    -- WLOG `δneg p₂ ≤ δneg p₁` (otherwise swap `p₁` and `p₂`)
    suffices hord : ∀ q₁ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
        ∀ q₂ ∈ Eᶜ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20,
        δneg q₂ ≤ δneg q₁ →
        (s₀ ≤ min (δneg q₁) (δneg q₂) ∨ s₀ ≤ min (δpos q₁) (δpos q₂)) →
        ‖rieszDiff n μ q₁ z₀ - rieszDiff n μ q₂ z₀‖ ≤ ‖w‖ - (1 / 2) * s₀ by
      rw [hdiff_eq]
      rcases le_total (δneg p₂) (δneg p₁) with hle | hle
      · exact hord p₁ hp₁ p₂ hp₂ hle hs₀_side
      · rw [norm_sub_rev]
        refine hord p₂ hp₂ p₁ hp₁ hle ?_
        rcases hs₀_side with h | h
        · left; rwa [min_comm]
        · right; rwa [min_comm]
    intro q₁ hq₁ q₂ hq₂ hle hside
    obtain ⟨hdp1, hdn1, hvp1_p, _, _, _⟩ := hpt_props q₁ hq₁
    obtain ⟨hdp2, hdn2, _, hvp2_n, _, _⟩ := hpt_props q₂ hq₂
    set s : ℝ := δpos q₁ + δneg q₂
    have hs_ge : s₀ ≤ s := by
      rcases hside with h | h
      · have h2 : s₀ ≤ δneg q₂ := h.trans (min_le_right _ _)
        linarith
      · have h1 : s₀ ≤ δpos q₁ := h.trans (min_le_left _ _)
        linarith
    have hs_le : s ≤ ‖w‖ := by dsimp only [s, δpos, δneg] at hle ⊢; linarith
    have hpar : ⟪rieszDiff n μ q₁ z₀ - rieszDiff n μ q₂ z₀, νstar⟫ = ‖w‖ - s := by
      rw [inner_sub_left]; dsimp only [s, δpos, δneg]; ring
    have hdec : rieszDiff n μ q₁ z₀ - rieszDiff n μ q₂ z₀ =
        (‖w‖ - s) • νstar + (Vperp q₁ - Vperp q₂) := by
      dsimp only [Vperp]
      rw [← hpar, inner_sub_left, sub_smul]; abel
    have hperp_le : ‖Vperp q₁ - Vperp q₂‖ ≤ (36 / 25) * ε * s := by
      calc ‖Vperp q₁ - Vperp q₂‖ ≤ ‖Vperp q₁‖ + ‖Vperp q₂‖ := norm_sub_le _ _
        _ ≤ (36 / 25) * ε * δpos q₁ + (36 / 25) * ε * δneg q₂ := add_le_add hvp1_p hvp2_n
        _ = (36 / 25) * ε * s := by dsimp only [s]; ring
    calc ‖rieszDiff n μ q₁ z₀ - rieszDiff n μ q₂ z₀‖
        = ‖(‖w‖ - s) • νstar + (Vperp q₁ - Vperp q₂)‖ := by rw [hdec]
      _ ≤ ‖(‖w‖ - s) • νstar‖ + ‖Vperp q₁ - Vperp q₂‖ := norm_add_le _ _
      _ ≤ (‖w‖ - s) + (36 / 25) * ε * s := by
          rw [norm_smul, hνstar, Real.norm_of_nonneg (by linarith), mul_one]; linarith
      _ ≤ ‖w‖ - (1 / 2) * s := by nlinarith
      _ ≤ ‖w‖ - (1 / 2) * s₀ := by linarith
  -- Part 1 & Part 2 & Part 3
  refine ⟨fun p₁ hp₁ p₂ hp₂ ↦ ?_, fun {d} hd p₁ hp₁ p₂ hp₂ hside ↦ ?_, fun {ε_nf} hε_nf hnot ↦ ?_⟩
  · have h := hpair_bound p₁ hp₁ p₂ hp₂ 0 le_rfl hw_pos.le
      (Or.inl (le_min (hpt_props p₁ hp₁).2.1 (hpt_props p₂ hp₂).2.1))
    linarith
  · set s₀ : ℝ := min 1 (d / (72 * ε)) * ‖w‖
    have hs₀_eq : s₀ = min ‖w‖ ((d / (72 * ε)) * ‖w‖) := by
      dsimp only [s₀]; rw [min_mul_of_nonneg _ _ hw_pos.le, one_mul]
    have hs₀_nn : 0 ≤ s₀ := by
      rw [hs₀_eq]; exact le_min hw_pos.le (by positivity)
    have hs₀_le : s₀ ≤ ‖w‖ := by rw [hs₀_eq]; exact min_le_left _ _
    have hs₀_side : s₀ ≤ min (δneg p₁) (δneg p₂) ∨ s₀ ≤ min (δpos p₁) (δpos p₂) := by
      rw [hs₀_eq]
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact le_min ((hpt_props p₁ hp₁).2.2.2.2.1 d hd h1)
          ((hpt_props p₂ hp₂).2.2.2.2.1 d hd h2)
      · right; exact le_min ((hpt_props p₁ hp₁).2.2.2.2.2 d hd h1)
          ((hpt_props p₂ hp₂).2.2.2.2.2 d hd h2)
    have h := hpair_bound p₁ hp₁ p₂ hp₂ s₀ hs₀_nn hs₀_le hs₀_side
    dsimp only [s₀] at h
    linarith
  · exact slab_nonflat_off_hyperplane hμ hμ_supp hH_zero hν hε_pos hε_le hz₀_null hVpos hVneg
      hw_pos halign hoffset hε_nf hnot

/-- **Combined strict jump drop on a ball around `x_bad`**: if an `(n, C)`-ADR measure `μ` on `E`
with `0 ∈ E` and `rieszFieldGrad n μ = 0` on `Eᶜ` is `10 * ε`-flat on `closedBall 0 80`
(`0 < ε ≤ min (1 / 100) (slabHalfWidthBound n C 20 50 1 / 10)`) yet NOT `ε_nf`-bilaterally flat on
`closedBall 0 10` (`0 < ε_nf ≤ 1`), then there exists `x_bad ∈ E ∩ closedBall 0 12` such that for
ALL `p₁, p₂ ∈ Eᶜ ∩ ball x_bad (2 * ε_nf)`,
`‖rieszDiff n μ p₁ p₂‖ ≤
  (1 - (1 / 2) * min 1 (ε_nf / (24 * ε))) * ‖rieszDiff n μ (50 • ν) ((-50) • ν)‖`. -/
theorem slab_nonflat_exists_drop_ball {C ε ε_nf : ℝ} (hn : 1 ≤ n) (hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsADRMeasureWith n C μ E)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ min (1 / 100) (slabHalfWidthBound n C 20 50 1 / 10))
    (hflat : ∀ y ∈ E ∩ Metric.closedBall 0 80, |⟪y, ν⟫| ≤ 10 * ε)
    (hε_nf_pos : 0 < ε_nf) (hε_nf_le : ε_nf ≤ 1)
    (hnot_flat : ¬ IsBilateralFlatWith E 0 10 ε_nf) :
    ∃ x_bad ∈ E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 12,
      ∀ p₁ ∈ Eᶜ ∩ Metric.ball x_bad (2 * ε_nf),
      ∀ p₂ ∈ Eᶜ ∩ Metric.ball x_bad (2 * ε_nf),
        ‖rieszDiff n μ p₁ p₂‖ ≤
          (1 - (1 / 2) * min 1 (ε_nf / (24 * ε))) *
            ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ := by
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hh_le : 10 * ε ≤ slabHalfWidthBound n C 20 50 1 := by
    linarith [hε_le.trans (min_le_right _ _)]
  obtain ⟨v_neg, c_neg, hVpos, hΨpos, hVneg, hΨneg, hlo, _, halign', hoffset'⟩ :=
    slab_constancy_and_jump_bounds hn hC hADR h0 hH_zero hν (by norm_num : (0 : ℝ) < 20)
      one_pos (by norm_num : 2 * (1 : ℝ) ≤ 80) (by linarith : 10 * ε + 20 ≤ 50)
      (by norm_num : (50 : ℝ) + 20 ≤ 80) (by positivity) hh_le hflat
  have halign : ‖‖-v_neg‖⁻¹ • (-v_neg) - ν‖ ≤ (4 / 5) * ε :=
    halign'.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hα_nn : 0 ≤ 2 * (10 * ε) / (80 - 10 * ε) := by
    refine div_nonneg (by positivity) (by linarith)
  have hα_le : 2 * (10 * ε) / (80 - 10 * ε) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hden_ge : (5 / 6 : ℝ) ≤ 1 - (2 * (10 * ε) / (80 - 10 * ε)) ^ 2 / 2 := by nlinarith
  have hoffset : |c_neg / ‖-v_neg‖| ≤ 12 * ε :=
    hoffset'.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hw_pos : 0 < ‖-v_neg‖ := by
    have h1 := slabJumpLowerBound_pos (n := n) hC
    have hcs := real_inner_le_norm (-v_neg) ν
    rw [hν, mul_one] at hcs; linarith
  obtain ⟨_, hdrop, hbad⟩ := slab_monotonicity_and_drop hn hADR hH_zero hν hε_pos hε_100 hflat
    (fun x hxB hxgt ↦ hVpos x ⟨hxB, hxgt⟩) hΨpos
    (fun x hxB hxlt ↦ hVneg x ⟨hxB, hxlt⟩) hΨneg hw_pos halign hoffset
  obtain ⟨x_bad, hx_bad, hfar⟩ := hbad hε_nf_pos hnot_flat
  -- Identify `‖rieszDiff n μ (50 • ν) ((-50) • ν)‖ = ‖-v_neg‖`
  have hjump_eq : ‖rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν)‖ = ‖-v_neg‖ := by
    have h50neg : (-(50 : ℝ)) • ν ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 80 ∩
        {y | ⟪y, ν⟫ < -(10 * ε)} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, hν, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by norm_num)]; norm_num
      · change ⟪(-(50 : ℝ)) • ν, ν⟫ < -(10 * ε)
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
    have h1 := hVneg ((-(50 : ℝ)) • ν) h50neg
    have h50pos_Ec : ((50 : ℝ) • ν) ∈ Eᶜ := fun hE ↦ by
      have hfl := hflat _ ⟨hE, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hν,
          Real.norm_of_nonneg (by norm_num)]; norm_num⟩
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at hfl
      rw [abs_of_nonneg (by norm_num)] at hfl; linarith
    have h50neg_Ec : ((-(50 : ℝ)) • ν) ∈ Eᶜ := fun hE ↦ by
      have hfl := hflat _ ⟨hE, Metric.ball_subset_closedBall h50neg.1⟩
      have hlt : ⟪(-(50 : ℝ)) • ν, ν⟫ < -(10 * ε) := h50neg.2
      linarith [neg_abs_le ⟪(-(50 : ℝ)) • ν, ν⟫]
    obtain ⟨δ1, hδ1, h1_null⟩ := Metric.isOpen_iff.mp hADR.isClosed.isOpen_compl _ h50pos_Ec
    obtain ⟨δ2, hδ2, h2_null⟩ := Metric.isOpen_iff.mp hADR.isClosed.isOpen_compl _ h50neg_Ec
    set δm := min δ1 δ2
    have hδm : 0 < δm := lt_min hδ1 hδ2
    have hsum := rieszDiff_add_rieszDiff hADR.hasUpperGrowth hδm
      (measure_mono_null ((Metric.ball_subset_ball (min_le_left _ _)).trans h1_null)
        hADR.measure_compl)
      (measure_mono_null ((Metric.ball_subset_ball (min_le_right _ _)).trans h2_null)
        hADR.measure_compl)
      (measure_mono_null ((Metric.ball_subset_ball (min_le_left _ _)).trans h1_null)
        hADR.measure_compl)
    rw [rieszDiff_self, h1] at hsum
    have heq : rieszDiff n μ ((50 : ℝ) • ν) ((-(50 : ℝ)) • ν) = -v_neg :=
      eq_neg_of_add_eq_zero_left hsum
    rw [heq]
  set w := -v_neg
  set νstar := ‖w‖⁻¹ • w
  set p_H := (c_neg / ‖w‖) • νstar
  have hνstar : ‖νstar‖ = 1 := by
    dsimp only [νstar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  refine ⟨x_bad, hx_bad, fun p₁ ⟨hp₁E, hp₁B⟩ p₂ ⟨hp₂E, hp₂B⟩ ↦ ?_⟩
  rw [hjump_eq]
  have hp_20 : ∀ p ∈ Metric.ball x_bad (2 * ε_nf),
      p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 20 := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    rw [Metric.mem_ball, dist_zero_right]
    have hx12 : ‖x_bad‖ ≤ 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_bad.2
    calc ‖p‖ ≤ ‖p - x_bad‖ + ‖x_bad‖ := by
          simpa [sub_add_cancel] using norm_add_le (p - x_bad) x_bad
      _ < 20 := by linarith
  have hside : (3 * ε_nf ≤ ⟪p₁ - p_H, νstar⟫ ∧ 3 * ε_nf ≤ ⟪p₂ - p_H, νstar⟫) ∨
      (⟪p₁ - p_H, νstar⟫ ≤ -(3 * ε_nf) ∧ ⟪p₂ - p_H, νstar⟫ ≤ -(3 * ε_nf)) := by
    have hshift : ∀ p ∈ Metric.ball x_bad (2 * ε_nf),
        |⟪p - p_H, νstar⟫ - ⟪x_bad - p_H, νstar⟫| < 2 * ε_nf := fun p hp ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hsub : ⟪p - p_H, νstar⟫ - ⟪x_bad - p_H, νstar⟫ = ⟪p - x_bad, νstar⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [hsub]
      calc |⟪p - x_bad, νstar⟫| ≤ ‖p - x_bad‖ * ‖νstar‖ := abs_real_inner_le_norm _ _
        _ = ‖p - x_bad‖ := by rw [hνstar, mul_one]
        _ < 2 * ε_nf := hp
    have hs1 := hshift p₁ hp₁B
    have hs2 := hshift p₂ hp₂B
    rcases lt_or_gt_of_ne (show ⟪x_bad - p_H, νstar⟫ ≠ 0 by
        intro h0; rw [h0, abs_zero] at hfar; linarith) with hneg | hpos
    · rw [abs_of_neg hneg] at hfar
      right; exact ⟨by linarith [(abs_lt.mp hs1).2], by linarith [(abs_lt.mp hs2).2]⟩
    · rw [abs_of_pos hpos] at hfar
      left; exact ⟨by linarith [(abs_lt.mp hs1).1], by linarith [(abs_lt.mp hs2).1]⟩
  have hres := hdrop (by positivity : 0 < 3 * ε_nf)
    p₁ ⟨hp₁E, hp_20 p₁ hp₁B⟩ p₂ ⟨hp₂E, hp_20 p₂ hp₂B⟩ hside
  have hrat : 3 * ε_nf / (72 * ε) = ε_nf / (24 * ε) := by ring
  rwa [hrat] at hres

/-- **Tilt ⇒ `V`-oscillation lower bound**: if two jump vectors `w₀ = V(y₀⁺) - V(y₀⁻)` and
`w₁ = V(y₁⁺) - V(y₁⁻)` have norms `≥ L > 0` and align within `(4 / 5) * ε` to unit normals `ν₀, ν₁`
satisfying `‖ν₁ - ν₀‖ ≥ α` and `‖ν₁ + ν₀‖ ≥ α` (with `ε ≤ α / 4`), then both `‖w₁ - w₀‖` and
`‖w₁ + w₀‖` are at least `(α / 2) * L`, forcing
`max ‖V(y₁⁺) - V(y₀⁺)‖ ‖V(y₁⁻) - V(y₀⁻)‖ ≥ (α / 4) * L` and
`max ‖V(y₁⁺) - V(y₀⁻)‖ ‖V(y₁⁻) - V(y₀⁺)‖ ≥ (α / 4) * L`. -/
theorem slab_tilt_oscillation_lower_bound {L α ε : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hε_le : ε ≤ α / 4)
    {ν₀ ν₁ w₀ w₁ : EuclideanSpace ℝ (Fin (n + 1))}
    (hw₀_ge : L ≤ ‖w₀‖) (hw₁_ge : L ≤ ‖w₁‖)
    (hal₀ : ‖‖w₀‖⁻¹ • w₀ - ν₀‖ ≤ (4 / 5) * ε)
    (hal₁ : ‖‖w₁‖⁻¹ • w₁ - ν₁‖ ≤ (4 / 5) * ε)
    (htilt_sub : α ≤ ‖ν₁ - ν₀‖) (htilt_add : α ≤ ‖ν₁ + ν₀‖) :
    (α / 2) * L ≤ ‖w₁ - w₀‖ ∧ (α / 2) * L ≤ ‖w₁ + w₀‖ := by
  have hw₀_pos : 0 < ‖w₀‖ := hL.trans_le hw₀_ge
  have hw₁_pos : 0 < ‖w₁‖ := hL.trans_le hw₁_ge
  set u₀ := ‖w₀‖⁻¹ • w₀
  set u₁ := ‖w₁‖⁻¹ • w₁
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₁_pos.le), inv_mul_cancel₀ hw₁_pos.ne']
  have hkey : ∀ a b : ℝ, L ≤ a → L ≤ b → ∀ x y : EuclideanSpace ℝ (Fin (n + 1)),
      ‖x‖ = 1 → ‖y‖ = 1 → L * ‖x - y‖ ≤ ‖a • x - b • y‖ := fun a b ha hb x y hx hy ↦ by
    have hsq : ‖a • x - b • y‖ ^ 2 = (a - b) ^ 2 + a * b * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, hx, hy,
        Real.norm_of_nonneg (hL.le.trans ha), Real.norm_of_nonneg (hL.le.trans hb),
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hge : (L * ‖x - y‖) ^ 2 ≤ ‖a • x - b • y‖ ^ 2 := by
      rw [hsq]
      have hab : L ^ 2 ≤ a * b := by nlinarith
      nlinarith [sq_nonneg (a - b), sq_nonneg ‖x - y‖]
    nlinarith [norm_nonneg (a • x - b • y), norm_nonneg (x - y)]
  have hu_sub : α / 2 ≤ ‖u₁ - u₀‖ := by
    have htri : ‖ν₁ - ν₀‖ ≤ ‖u₁ - ν₁‖ + ‖u₁ - u₀‖ + ‖u₀ - ν₀‖ := by
      have h1 : ν₁ - ν₀ = -(u₁ - ν₁) + (u₁ - u₀) + (u₀ - ν₀) := by abel
      calc ‖ν₁ - ν₀‖ = ‖-(u₁ - ν₁) + (u₁ - u₀) + (u₀ - ν₀)‖ := by rw [h1]
        _ ≤ ‖-(u₁ - ν₁) + (u₁ - u₀)‖ + ‖u₀ - ν₀‖ := norm_add_le _ _
        _ ≤ ‖-(u₁ - ν₁)‖ + ‖u₁ - u₀‖ + ‖u₀ - ν₀‖ := by
            linarith [norm_add_le (-(u₁ - ν₁)) (u₁ - u₀)]
        _ = ‖u₁ - ν₁‖ + ‖u₁ - u₀‖ + ‖u₀ - ν₀‖ := by rw [norm_neg]
    linarith
  have hu_add : α / 2 ≤ ‖u₁ - (-u₀)‖ := by
    rw [sub_neg_eq_add]
    have htri : ‖ν₁ + ν₀‖ ≤ ‖u₁ - ν₁‖ + ‖u₁ + u₀‖ + ‖u₀ - ν₀‖ := by
      have h1 : ν₁ + ν₀ = -(u₁ - ν₁) + (u₁ + u₀) - (u₀ - ν₀) := by abel
      calc ‖ν₁ + ν₀‖ = ‖-(u₁ - ν₁) + (u₁ + u₀) - (u₀ - ν₀)‖ := by rw [h1]
        _ ≤ ‖-(u₁ - ν₁) + (u₁ + u₀)‖ + ‖u₀ - ν₀‖ := norm_sub_le _ _
        _ ≤ ‖-(u₁ - ν₁)‖ + ‖u₁ + u₀‖ + ‖u₀ - ν₀‖ := by
            linarith [norm_add_le (-(u₁ - ν₁)) (u₁ + u₀)]
        _ = ‖u₁ - ν₁‖ + ‖u₁ + u₀‖ + ‖u₀ - ν₀‖ := by rw [norm_neg]
    linarith
  have hw₀_eq : ‖w₀‖ • u₀ = w₀ := by
    dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hw₀_pos.ne', one_smul]
  have hw₁_eq : ‖w₁‖ • u₁ = w₁ := by
    dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hw₁_pos.ne', one_smul]
  constructor
  · have h1 := hkey ‖w₁‖ ‖w₀‖ hw₁_ge hw₀_ge u₁ u₀ hu₁ hu₀
    rw [hw₁_eq, hw₀_eq] at h1
    nlinarith
  · have h1 := hkey ‖w₁‖ ‖w₀‖ hw₁_ge hw₀_ge u₁ (-u₀) hu₁ (by rwa [norm_neg])
    simp only [smul_neg, sub_neg_eq_add, hw₁_eq, hw₀_eq] at h1 hu_add
    nlinarith

end PaperLib.MeasureTheory
