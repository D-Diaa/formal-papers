module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpOffDiag
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTruncDuhamel

/-!
# Master Davies Off-Diagonal and Small-Time Upper Bounds for `pCan`

Transfers the Davies–Carlen–Kusuoka–Stroock off-diagonal heat-kernel upper bound from
`exists_tilted_truncSemigroup_l1_to_l2` and `duhamel_dirichlet_le_trunc` directly to the
canonical whole-space transition density `pCan hadm`, deriving:
1. `exists_pCan_master_davies_bound`: the master Davies bound for `pCan hadm`;
2. `exists_pCan_master_annulus_bound`: the unified 3-shell annulus reduction for `pCan hadm`;
3. `pCan_offDiag_smallTime_le`: for every $r > 0$, there exists $C \ge 0$ such that
   `pCan hadm t x y ≤ C * t` for all $t \in (0, 1]$ and $r \le \mathrm{dist}(x, y)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Ball-Average Test Functions and Pointwise Transfer for `pCan` -/

section BallAverageTransfer

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma ballAvgSub_nonneg (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((ballAvgSubmodule isOpen_univ x r).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [ballAvgSubmodule_ae isOpen_univ x r] with z hz
  change (0 : ℝ) ≤ ((ballAvgSubmodule isOpen_univ x r).1 : EuclideanSpace ℝ (Fin d) → ℝ) z
  rw [hz]
  exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) z

private lemma ballAvgSub_integrable (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable
      ((ballAvgSubmodule isOpen_univ x r).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
  have hint : Integrable
      ((Set.univ ∩ Metric.ball x r).indicator
        (fun _ ↦ (volume.real (Set.univ ∩ Metric.ball x r))⁻¹)) volume := by
    rw [univ_inter, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact integrableOn_const measure_ball_lt_top.ne
  exact hint.congr (ballAvgSubmodule_ae isOpen_univ x r).symm

private lemma integral_ballAvgSub {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) :
    ∫ z, ((ballAvgSubmodule isOpen_univ x r).1 : EuclideanSpace ℝ (Fin d) → ℝ) z = 1 := by
  have hreal_pos : 0 < volume.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hae :
      ((ballAvgSubmodule isOpen_univ x r).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (Metric.ball x r).indicator (fun _ ↦ (volume.real (Metric.ball x r))⁻¹) := by
    filter_upwards [ballAvgSubmodule_ae isOpen_univ x r] with z hz
    rwa [univ_inter] at hz
  rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
    setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hreal_pos.ne']

private lemma integral_exp_neg_daviesBumpTest_ballAvg {x₀ : EuclideanSpace ℝ (Fin d)}
    {R lam r : ℝ} (hR : 0 < R) (hr0 : 0 < r) (hr : r < R / 4) :
    ∫ x, Real.exp (-daviesBumpTest x₀ R lam x) *
        ((ballAvgSubmodule isOpen_univ x₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      Real.exp (-(lam * R / 16)) := by
  have hreal_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr0).ne' measure_ball_lt_top.ne
  have h1 : ∫ x, Real.exp (-daviesBumpTest x₀ R lam x) *
        ((ballAvgSubmodule isOpen_univ x₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ _x in Metric.ball x₀ r,
        Real.exp (-(lam * R / 16)) * (volume.real (Metric.ball x₀ r))⁻¹ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r] with x hx
    rw [hx, univ_inter]
    by_cases hxB : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      have hdist : ‖x - x₀‖ ≤ R / 2 := by
        have := Metric.mem_ball.mp hxB; rw [dist_eq_norm] at this; linarith
      rw [daviesBumpTest_def, unitQuinticBump_eq_one_of_norm_le hR hdist, mul_one]
    · simp [hxB]
  rw [h1, setIntegral_const, smul_eq_mul, mul_comm (volume.real (Metric.ball x₀ r)),
    mul_assoc, inv_mul_cancel₀ hreal_pos.ne', mul_one]

private lemma integral_exp_daviesBumpTest_ballAvg_far {x₀ y₀ : EuclideanSpace ℝ (Fin d)}
    {lam r : ℝ} (hne : x₀ ≠ y₀) (hr0 : 0 < r) (hr : r < ‖x₀ - y₀‖ / 4) :
    ∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        ((ballAvgSubmodule isOpen_univ y₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := by
  have hR : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hreal_pos : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr0).ne' measure_ball_lt_top.ne
  have h1 : ∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        ((ballAvgSubmodule isOpen_univ y₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ _x in Metric.ball y₀ r, (volume.real (Metric.ball y₀ r))⁻¹ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [ballAvgSubmodule_ae isOpen_univ y₀ r] with x hx
    rw [hx, univ_inter]
    by_cases hxB : x ∈ Metric.ball y₀ r
    · rw [Set.indicator_of_mem hxB]
      have hdist : (3 / 4 : ℝ) * ‖x₀ - y₀‖ ≤ ‖x - x₀‖ := by
        have hy : ‖x - y₀‖ < ‖x₀ - y₀‖ / 4 := by
          have := Metric.mem_ball.mp hxB; rw [dist_eq_norm] at this; linarith
        have htri := norm_add_le (x - x₀) (y₀ - x)
        rw [show (x - x₀) + (y₀ - x) = -(x₀ - y₀) by abel, norm_neg,
          show y₀ - x = -(x - y₀) by abel, norm_neg] at htri
        linarith
      rw [daviesBumpTest_def, unitQuinticBump_eq_zero_of_le_norm hR hdist, mul_zero,
        Real.exp_zero, one_mul]
    · simp [hxB]
  rw [h1, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hreal_pos.ne']

private lemma inner_ballAvgSub_dirichletSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t r : ℝ} (ht : 0 < t) (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op t (ballAvgSubmodule isOpen_univ x₀ r),
        ballAvgSubmodule isOpen_univ y₀ r⟫ =
      (volume.real (Metric.ball y₀ r))⁻¹ * ∫ y in Metric.ball y₀ r,
        (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, pCan hadm t x y := by
  change ⟪((dirichletSemigroup hadm isOpen_univ).op t
      (ballAvgSubmodule isOpen_univ x₀ r)).1, (ballAvgSubmodule isOpen_univ y₀ r).1⟫ = _
  rw [dirichletL2_inner_eq]
  have hae : (fun y ↦ (((dirichletSemigroup hadm isOpen_univ).op t
        (ballAvgSubmodule isOpen_univ x₀ r)).1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
      ((ballAvgSubmodule isOpen_univ y₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
      (Metric.ball y₀ r).indicator (fun y ↦ (volume.real (Metric.ball y₀ r))⁻¹ *
        dirichletSemigroupRep hadm isOpen_univ t (ballAvgSubmodule isOpen_univ x₀ r) y) := by
    filter_upwards [dirichletSemigroupRep_ae_eq hadm isOpen_univ ht
        (ballAvgSubmodule isOpen_univ x₀ r),
      ballAvgSubmodule_ae isOpen_univ y₀ r] with y hy1 hy2
    rw [← hy1, hy2, univ_inter]
    by_cases hyB : y ∈ Metric.ball y₀ r <;> simp [hyB, mul_comm]
  rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
    integral_const_mul]
  congr 1
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
  rw [← integral_pDCan_mul_eq_rep hadm isOpen_univ ht y (ballAvgSubmodule isOpen_univ x₀ r)]
  have hae_x : (fun x ↦ pCan hadm t y x *
      ((ballAvgSubmodule isOpen_univ x₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
      (Metric.ball x₀ r).indicator
        (fun x ↦ (volume.real (Metric.ball x₀ r))⁻¹ * pCan hadm t x y) := by
    filter_upwards [ballAvgSubmodule_ae isOpen_univ x₀ r] with x hx
    rw [hx, univ_inter]
    by_cases hxB : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, pCan_def,
        pDCan_symm hadm Set.univ t y x, mul_comm]
    · simp [hxB]
  rw [setIntegral_univ]
  simp_rw [← pCan_def hadm]
  rw [integral_congr_ae hae_x, integral_indicator Metric.isOpen_ball.measurableSet,
    integral_const_mul]

private lemma pointwise_le_of_bilinear_ball_bound_pCan
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t B R₀ : ℝ} (ht : 0 < t) (hR₀ : 0 < R₀) (x₀ y₀ : EuclideanSpace ℝ (Fin d))
    (hbd : ∀ r ∈ Ioo 0 R₀,
      ⟪(dirichletSemigroup hadm isOpen_univ).op t (ballAvgSubmodule isOpen_univ x₀ r),
        ballAvgSubmodule isOpen_univ y₀ r⟫ ≤ B) :
    pCan hadm t x₀ y₀ ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pDCan hadm Set.univ q.1 q.2.1 q.2.2) (t, x₀, y₀) :=
    (continuousOn_pDCan hadm isOpen_univ).continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht, mem_univ _, mem_univ _⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let r : ℝ := min (R₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hR₀) (half_pos hδ_pos)
  have hr_lt_R₀ : r < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hr_lt_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hB_r := hbd r ⟨hr_pos, hr_lt_R₀⟩
  rw [inner_ballAvgSub_dirichletSemigroup hadm ht x₀ y₀] at hB_r
  have hvol_x : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne' measure_ball_lt_top.ne
  have hvol_y : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hcont_xy : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm t q.1 q.2) := by
    have h1 := (continuousOn_pDCan hadm isOpen_univ).comp
      (f := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (t, q.1, q.2))
      (Continuous.continuousOn (s := Set.univ) (by fun_prop))
      (fun q _ ↦ ⟨ht, mem_univ _, mem_univ _⟩)
    rw [continuousOn_univ] at h1
    exact h1
  have hlow : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball y₀ r,
      pCan hadm t x₀ y₀ - ε ≤ pCan hadm t x y := fun x hx y hy ↦ by
    have hdist : dist (t, x, y) (t, x₀, y₀) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right (le_max_of_le_left dist_nonneg)]
      exact max_lt ((Metric.mem_ball.mp hx).trans hr_lt_δ)
        ((Metric.mem_ball.mp hy).trans hr_lt_δ)
    have habs : |pCan hadm t x y - pCan hadm t x₀ y₀| < ε := by
      simpa only [Real.dist_eq, pCan_def] using hδ hdist
    linarith [(abs_lt.mp habs).1]
  have hinner_low : ∀ y ∈ Metric.ball y₀ r, pCan hadm t x₀ y₀ - ε ≤
      (volume.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, pCan hadm t x y := by
    intro y hy
    have hint_x : IntegrableOn (fun x ↦ pCan hadm t x y) (Metric.ball x₀ r) volume :=
      ((hcont_xy.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r)).mono_set Metric.ball_subset_closedBall
    have h1 : ∫ _x in Metric.ball x₀ r, (pCan hadm t x₀ y₀ - ε) ≤
        ∫ x in Metric.ball x₀ r, pCan hadm t x y :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_x
        Metric.isOpen_ball.measurableSet (fun x hx ↦ hlow x hx y hy)
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hvol_x.le)
    rw [← mul_assoc, inv_mul_cancel₀ hvol_x.ne', one_mul] at h2
    exact h2
  have hint_y : IntegrableOn (fun y ↦ (volume.real (Metric.ball x₀ r))⁻¹ *
      ∫ x in Metric.ball x₀ r, pCan hadm t x y) (Metric.ball y₀ r) volume := by
    have hcont_y : Continuous (fun y ↦ ∫ x in Metric.ball x₀ r, pCan hadm t x y) := by
      refine continuous_iff_continuousAt.mpr fun y₁ ↦ ?_
      have hK_prod : IsCompact (Metric.closedBall x₀ r ×ˢ Metric.closedBall y₁ 1) :=
        (isCompact_closedBall x₀ r).prod (isCompact_closedBall y₁ 1)
      obtain ⟨⟨xm, ym⟩, _, hmax⟩ := hK_prod.exists_isMaxOn
        ⟨(x₀, y₁), Metric.mem_closedBall_self hr_pos.le,
          Metric.mem_closedBall_self zero_le_one⟩
        hcont_xy.abs.continuousOn
      refine continuousAt_of_dominated
        (F := fun y x ↦ pCan hadm t x y)
        (bound := fun _ ↦ |pCan hadm t xm ym|)
        (x₀ := y₁) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun y ↦
          (hcont_xy.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds y₁ zero_lt_one] with y hy
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact (isMaxOn_iff.mp hmax) (x, y)
          ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hy⟩
      · exact integrableOn_const measure_ball_lt_top.ne
      · exact ae_of_all _ fun x ↦
          (hcont_xy.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (hcont_y.const_mul _).continuousOn.integrableOn_compact
      (isCompact_closedBall y₀ r) |>.mono_set Metric.ball_subset_closedBall
  have houter : ∫ _y in Metric.ball y₀ r, (pCan hadm t x₀ y₀ - ε) ≤
      ∫ y in Metric.ball y₀ r, (volume.real (Metric.ball x₀ r))⁻¹ *
        ∫ x in Metric.ball x₀ r, pCan hadm t x y :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_y
      Metric.isOpen_ball.measurableSet hinner_low
  rw [setIntegral_const, smul_eq_mul] at houter
  have hfinal := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hvol_y.le)
  rw [← mul_assoc, inv_mul_cancel₀ hvol_y.ne', one_mul] at hfinal
  linarith

end BallAverageTransfer

/-! ### 2. Master Whole-Space Davies Bound for `pCan` -/

section MasterDaviesBoundPCan

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lipschitzWith_of_diff_bound_local {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hφ : ∀ x h, |φ (x + h) - φ x| ≤ L * ‖h‖) :
    LipschitzWith L.toNNReal φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm]
  have h := hφ y (x - y)
  rwa [show y + (x - y) = x by abel] at h

private lemma inner_le_sqrt_mul_sqrt_weighted_sub
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ : ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (u v : ↥(dirichletL2Submodule d (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪u, v⟫ ≤
      Real.sqrt (∫ x, (Real.exp (-φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
      Real.sqrt (∫ x, (Real.exp (φ x) * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) := by
  have hpos_cont : Continuous (fun x ↦ Real.exp (φ x)) := Real.continuous_exp.comp hφ_cont
  have hneg_cont : Continuous (fun x ↦ Real.exp (-φ x)) := Real.continuous_exp.comp hφ_cont.neg
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hφ_bdd 0)
  have he_pos_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have he_neg_bdd : ∀ x, |Real.exp (-φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hφ_bdd x))
  let Wp := mulWeightSub hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd
  let Wn := mulWeightSub hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd
  have hcancel : ⟪u, v⟫ = ⟪Wn u, Wp v⟫ := by
    change ⟪u.1, v.1⟫ = ⟪(Wn u).1, (Wp v).1⟫
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightSub hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd u,
      coeFn_mulWeightSub hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd v] with x h1 h2
    rw [h1, h2]
    have hexp1 : Real.exp (φ x) * Real.exp (-φ x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
        = (Real.exp (φ x) * Real.exp (-φ x)) *
            ((u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
              (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
          rw [hexp1, one_mul]
      _ = (Real.exp (-φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
            (Real.exp (φ x) * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by ring
  have hWn_sq : ‖Wn u‖ ^ 2 =
      ∫ x, (Real.exp (-φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(Wn u).1, (Wn u).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightSub hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd u]
      with x hx
    rw [hx, sq]
  have hWp_sq : ‖Wp v‖ ^ 2 =
      ∫ x, (Real.exp (φ x) * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(Wp v).1, (Wp v).1⟫ = _
    rw [dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightSub hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd v]
      with x hx
    rw [hx, sq]
  calc ⟪u, v⟫ = ⟪Wn u, Wp v⟫ := hcancel
    _ ≤ ‖Wn u‖ * ‖Wp v‖ := real_inner_le_norm (Wn u) (Wp v)
    _ = Real.sqrt (‖Wn u‖ ^ 2) * Real.sqrt (‖Wp v‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (∫ x, (Real.exp (-φ x) * (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
        Real.sqrt
          (∫ x, (Real.exp (φ x) * (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) := by
        rw [hWn_sq, hWp_sq]

private lemma davies_gauge_bound_of_lip_local (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam M_Γ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ lam * ‖h‖)
    (hM_Γ_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) *
        stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  obtain ⟨_, _, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  have hb2_int := (hball2 (show 0 < ρ + 1 by linarith)).1.mono_set
    (Metric.closedBall_subset_ball (by linarith : ρ < ρ + 1))
  have hmeas_J : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ x (x + h)) := by
    have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦ stableLikeJumpKernel β α ψ κ x (x + h)) =
        fun h ↦ κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖ := by
      ext h; rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
    rw [heq]
    exact (hκ.measurable_uncurry.comp (measurable_const.prodMk
      (measurable_const.add measurable_id))).mul
      ((measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable)
  have hint_lam : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h))
      (Metric.closedBall 0 ρ) volume := by
    have hmeas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h)) :=
      (continuous_daviesJumpGauge.measurable.comp
        (measurable_const.mul continuous_norm.measurable)).mul hmeas_J
    refine (hb2_int.const_mul (L₃ * (Real.exp (lam * ρ) * lam) ^ 2)).mono'
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
      (ae_of_all _ fun h hh ↦ ?_)
    have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
    rw [Real.norm_of_nonneg (mul_nonneg (daviesJumpGauge_nonneg _)
      (stableLikeJumpKernel_nonneg hψ hκ_has x (x + h))), Real.rpow_two,
      daviesJumpGauge_apply, abs_of_nonneg (mul_nonneg hlam (norm_nonneg h))]
    have hexp_le : Real.exp (lam * ‖h‖) - 1 ≤ Real.exp (lam * ρ) * (lam * ‖h‖) := by
      let u := lam * ‖h‖
      have hu0 : 0 ≤ u := mul_nonneg hlam (norm_nonneg h)
      have huρ : u ≤ lam * ρ := mul_le_mul_of_nonneg_left hhρ hlam
      rcases eq_or_lt_of_le hu0 with h0 | hu_pos
      · dsimp only [u] at h0; rw [← h0]; simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu_pos
          Real.continuous_exp.continuousOn (fun r _ ↦ Real.hasDerivAt_exp r)
        rw [Real.exp_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
        have hce : Real.exp c ≤ Real.exp (lam * ρ) := Real.exp_le_exp.mpr (hc.2.le.trans huρ)
        dsimp only [u] at hslope hu0 huρ
        nlinarith
    have hsq := pow_le_pow_left₀
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam (norm_nonneg h)))) hexp_le 2
    have hJ_le : stableLikeJumpKernel β α ψ κ x (x + h) ≤
        L₃ * stableLikeRadialProfile β d α ψ ‖h‖ := by
      rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
      exact mul_le_mul_of_nonneg_right (hκ.le_upper _ _)
        (stableLikeRadialProfile_nonneg d α hψ ‖h‖)
    calc (Real.exp (lam * ‖h‖) - 1) ^ 2 * stableLikeJumpKernel β α ψ κ x (x + h)
        ≤ (Real.exp (lam * ρ) * (lam * ‖h‖)) ^ 2 *
            (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
          mul_le_mul hsq hJ_le (stableLikeJumpKernel_nonneg hψ hκ_has _ _) (by positivity)
      _ = L₃ * (Real.exp (lam * ρ) * lam) ^ 2 *
            (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_φ : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h))
      (Metric.closedBall 0 ρ) volume := by
    have hmeas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
        daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h)) :=
      (continuous_daviesJumpGauge.measurable.comp
        (((lipschitzWith_of_diff_bound_local hlam hφ_lip).continuous.measurable.comp
          (measurable_const.add measurable_id)).sub measurable_const)).mul hmeas_J
    refine hint_lam.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (daviesJumpGauge_nonneg _)
      (stableLikeJumpKernel_nonneg hψ hκ_has _ _))]
    exact mul_le_mul_of_nonneg_right
      (daviesJumpGauge_mono_abs (by
        rw [abs_of_nonneg (mul_nonneg hlam (norm_nonneg h))]; exact hφ_lip x h))
      (stableLikeJumpKernel_nonneg hψ hκ_has _ _)
  refine (setIntegral_mono_on hint_φ hint_lam Metric.isClosed_closedBall.measurableSet
    fun h _ ↦ ?_).trans (hM_Γ_bd x)
  exact mul_le_mul_of_nonneg_right
    (daviesJumpGauge_mono_abs (by
      rw [abs_of_nonneg (mul_nonneg hlam (norm_nonneg h))]; exact hφ_lip x h))
    (stableLikeJumpKernel_nonneg hψ hκ_has _ _)

private lemma davies_bilinear_ball_step_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t ρ lam M_Γ M_L1 M_tail C₀ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hlam : 0 ≤ lam) (hM_tail : 0 ≤ M_tail)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hne : x₀ ≠ y₀)
    (htail : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ‖x₀ - y₀‖ / 4)
    (hneg_l2 : ∫ x, (Real.exp (-daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator (t / 2)
          (ballAvgSubmodule isOpen_univ x₀ r)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
      C₀ * (t / 2) ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) *
        (∫ x, Real.exp (-daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
          ((ballAvgSubmodule isOpen_univ x₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
    (hpos_l2 : ∫ x, (Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        (((truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup.realOperator (t / 2)
          (ballAvgSubmodule isOpen_univ y₀ r)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
      C₀ * (t / 2) ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) *
        (∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
          ((ballAvgSubmodule isOpen_univ y₀ r).1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) :
    ⟪(dirichletSemigroup hadm isOpen_univ).op t (ballAvgSubmodule isOpen_univ x₀ r),
        ballAvgSubmodule isOpen_univ y₀ r⟫ ≤
      C₀ * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) *
        Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t -
          lam * ‖x₀ - y₀‖ / 16) + t * M_tail := by
  have hα_pos : 0 < α := hadm.alpha_pos
  have hR_pos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let R : ℝ := ‖x₀ - y₀‖
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  let Mφ : ℝ := lam * R / 16
  let C : ℝ := C₀ * (2 : ℝ) ^ ((d : ℝ) / α)
  let f := ballAvgSubmodule isOpen_univ x₀ r
  let g := ballAvgSubmodule isOpen_univ y₀ r
  let Tρ := (truncCanSemigroup hadm hρ).toStronglyContinuousSemigroup
  have hduh := duhamel_dirichlet_le_trunc hadm hρ hM_tail htail ht.le
    (ballAvgSub_nonneg x₀ r) (ballAvgSub_nonneg y₀ r)
    (ballAvgSub_integrable x₀ r) (ballAvgSub_integrable y₀ r)
  rw [integral_ballAvgSub hr0, integral_ballAvgSub hr0, mul_one, mul_one] at hduh
  have hhalf : 0 < t / 2 := half_pos ht
  have hsplit : ⟪Tρ.realOperator t f, g⟫ =
      ⟪Tρ.realOperator (t / 2) f, Tρ.realOperator (t / 2) g⟫ := by
    have hadd : t = t / 2 + t / 2 := by ring
    conv_lhs =>
      rw [hadd, Tρ.realOperator_add (t / 2) (t / 2) hhalf.le hhalf.le,
        ContinuousLinearMap.comp_apply]
    exact truncSemigroup_inner_comm hadm hρ hhalf.le (Tρ.realOperator (t / 2) f) g
  have hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ lam * ‖h‖ :=
    fun x h ↦ (daviesBumpTest_diff_bounds hR_pos hlam x h).1
  have hcs := inner_le_sqrt_mul_sqrt_weighted_sub
    (lipschitzWith_of_diff_bound_local hlam hφ_lip).continuous
    (abs_daviesBumpTest_le hR_pos hlam) (Tρ.realOperator (t / 2) f) (Tρ.realOperator (t / 2) g)
  let K_fac : ℝ := C * t ^ (-(d : ℝ) / α) *
    Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t)
  have hK_eq : C₀ * (t / 2) ^ (-(d : ℝ) / α) *
      Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) = K_fac := by
    have hdiv : (t / 2) ^ (-(d : ℝ) / α) =
        t ^ (-(d : ℝ) / α) * (2 : ℝ) ^ ((d : ℝ) / α) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(-(d : ℝ) / α) = (d : ℝ) / α by ring]
    rw [hdiv, show (2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2) =
      ((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t by ring]
    dsimp only [K_fac, C]; ring
  have hf_int_eq :=
    integral_exp_neg_daviesBumpTest_ballAvg (x₀ := x₀) (lam := lam) hR_pos hr0 hr
  have hg_int_eq :=
    integral_exp_daviesBumpTest_ballAvg_far (x₀ := x₀) (y₀ := y₀) (lam := lam) hne hr0 hr
  have hneg_l2' : ∫ x, (Real.exp (-φ x) * ((Tρ.realOperator (t / 2) f).1 : _) x) ^ 2 ≤
      K_fac * (Real.exp (-Mφ)) ^ 2 :=
    hneg_l2.trans_eq (by rw [hK_eq, hf_int_eq])
  have hpos_l2' : ∫ x, (Real.exp (φ x) * ((Tρ.realOperator (t / 2) g).1 : _) x) ^ 2 ≤
      K_fac :=
    hpos_l2.trans_eq (by rw [hK_eq, hg_int_eq, one_pow, mul_one])
  have hK_nn : 0 ≤ K_fac := (integral_nonneg fun _ ↦ sq_nonneg _).trans hpos_l2'
  have hsf : Real.sqrt (∫ x, (Real.exp (-φ x) * ((Tρ.realOperator (t / 2) f).1 : _) x) ^ 2) ≤
      Real.sqrt K_fac * Real.exp (-Mφ) := by
    refine (Real.sqrt_le_sqrt hneg_l2').trans_eq ?_
    rw [Real.sqrt_mul hK_nn, Real.sqrt_sq (Real.exp_nonneg _)]
  have hsg : Real.sqrt (∫ x, (Real.exp (φ x) * ((Tρ.realOperator (t / 2) g).1 : _) x) ^ 2) ≤
      Real.sqrt K_fac :=
    Real.sqrt_le_sqrt hpos_l2'
  have hT_bound : ⟪Tρ.realOperator t f, g⟫ ≤ K_fac * Real.exp (-Mφ) := by
    rw [hsplit]
    calc ⟪Tρ.realOperator (t / 2) f, Tρ.realOperator (t / 2) g⟫
        ≤ (Real.sqrt K_fac * Real.exp (-Mφ)) * Real.sqrt K_fac :=
          hcs.trans (mul_le_mul hsf hsg (Real.sqrt_nonneg _) (by positivity))
      _ = (Real.sqrt K_fac * Real.sqrt K_fac) * Real.exp (-Mφ) := by ring
      _ = K_fac * Real.exp (-Mφ) := by rw [Real.mul_self_sqrt hK_nn]
  have hcomb : K_fac * Real.exp (-Mφ) =
      C * t ^ (-(d : ℝ) / α) *
        Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t - lam * R / 16) := by
    dsimp only [K_fac, Mφ]
    rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  calc ⟪(dirichletSemigroup hadm isOpen_univ).op t f, g⟫
      ≤ ⟪Tρ.realOperator t f, g⟫ + t * M_tail := hduh
    _ ≤ K_fac * Real.exp (-Mφ) + t * M_tail := add_le_add hT_bound le_rfl
    _ = C * t ^ (-(d : ℝ) / α) *
          Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t - lam * R / 16) +
          t * M_tail := by rw [hcomb]

/-- **Master Whole-Space Davies Off-Diagonal Upper Bound for `pCan`**:
there exists $C > 0$ depending only on $(d, \alpha, \kappa)$ such that for all $t > 0$,
$\rho > 0$, $\lambda \ge 0$, distinct $x_0 \ne y_0$, tail kernel bound $M_{\mathrm{tail}}$,
gauge bound $M_\Gamma$, and signed truncated-generator bound $M_{L1}$,
$$p_{\mathrm{can}}(t, x_0, y_0) \le C\, t^{-d/\alpha}\,
  \exp\!\Bigl(\bigl((\min(1, \rho))^{-\alpha} + \tfrac{1}{2} M_\Gamma + M_{L1}\bigr) t
    - \frac{\lambda \|x_0 - y_0\|}{16}\Bigr) + t\, M_{\mathrm{tail}}.$$ -/
theorem exists_pCan_master_davies_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {t ρ lam M_Γ M_L1 M_tail : ℝ},
      0 < t → 0 < ρ → 0 ≤ lam → 0 ≤ M_Γ → 0 ≤ M_L1 → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
        stableLikeJumpKernel β α ψ κ x y ≤ M_tail) →
      (∀ x : EuclideanSpace ℝ (Fin d),
        ∫ h in Metric.closedBall 0 ρ,
          daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ) →
      (∀ s : ℝ, |s| = 1 → ∀ x : EuclideanSpace ℝ (Fin d),
        truncatedNonlocalGenerator β α ψ κ ρ
          (fun y ↦ Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam y)) x ≤
          M_L1 * Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam x)) →
      pCan hadm t x₀ y₀ ≤
        C * t ^ (-(d : ℝ) / α) *
          Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t -
            lam * ‖x₀ - y₀‖ / 16) + t * M_tail := by
  obtain ⟨C₀, hC₀_pos, hl2⟩ := exists_tilted_truncSemigroup_l1_to_l2 hadm
  have hα_pos : 0 < α := hadm.alpha_pos
  refine ⟨C₀ * (2 : ℝ) ^ ((d : ℝ) / α), by positivity, fun {t ρ lam M_Γ M_L1 M_tail}
    ht hρ hlam hM_Γ hM_L1 hM_tail {x₀ y₀} hne htail hM_Γ_bd hM_L1_bd ↦ ?_⟩
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  let Mφ : ℝ := lam * R / 16
  have hMφ_nn : 0 ≤ Mφ := by positivity
  let K₀ : ℝ := ‖x₀‖ + R
  have hK₀_pos : 0 < K₀ := by linarith only [norm_nonneg x₀, hR_pos]
  have hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0 := fun x hx ↦ by
    dsimp only [φ]; rw [daviesBumpTest_def]
    have hdist : (3 / 4 : ℝ) * R ≤ ‖x - x₀‖ := by
      have htri := norm_add_le (x - x₀) x₀
      rw [sub_add_cancel] at htri; dsimp only [K₀] at hx; linarith only [htri, hx, hR_pos]
    rw [unitQuinticBump_eq_zero_of_le_norm hR_pos hdist, mul_zero]
  have hφ_bdd : ∀ x, |φ x| ≤ Mφ := abs_daviesBumpTest_le hR_pos hlam
  have hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ lam * ‖h‖ :=
    fun x h ↦ (daviesBumpTest_diff_bounds hR_pos hlam x h).1
  have hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ (122 * lam / R) * ‖h‖ ^ 2 :=
    fun x h ↦ (daviesBumpTest_diff_bounds hR_pos hlam x h).2
  have hM₂_nn : 0 ≤ 122 * lam / R := by positivity
  have hgauge_pos : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ :=
    davies_gauge_bound_of_lip_local hadm hρ hlam hφ_lip hM_Γ_bd
  have hgauge_neg : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (-φ (x + h) - -φ x) *
        stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ := by
    intro x
    have hcongr : ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (-φ (x + h) - -φ x) * stableLikeJumpKernel β α ψ κ x (x + h) =
        ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) := by
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h _ ↦ ?_
      rw [← daviesJumpGauge_neg (φ (x + h) - φ x)]
      congr 1; congr 1; ring
    rw [hcongr]; exact hgauge_pos x
  have hhalf : 0 < t / 2 := half_pos ht
  have hneg_gen : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ
      (fun y ↦ Real.exp (-φ y)) x ≤ M_L1 * Real.exp (-φ x) := fun x ↦ by
    have h := hM_L1_bd (-1) (by norm_num) x
    simpa only [neg_one_mul] using h
  have hpos_gen : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ
      (fun y ↦ Real.exp (φ y)) x ≤ M_L1 * Real.exp (φ x) := fun x ↦ by
    have h := hM_L1_bd 1 (by norm_num) x
    simpa only [one_mul] using h
  refine pointwise_le_of_bilinear_ball_bound_pCan hadm ht (show 0 < R / 4 by positivity)
    x₀ y₀ fun r hr ↦ ?_
  have hneg_l2 := hl2 (φ := fun x ↦ -φ x) hρ hMφ_nn hK₀_pos hlam hM₂_nn hM_Γ hM_L1
    (fun x ↦ by rw [abs_neg]; exact hφ_bdd x)
    (fun x hx ↦ by rw [hφ_supp x hx, neg_zero])
    (fun x h ↦ by
      have : -φ (x + h) - -φ x = -(φ (x + h) - φ x) := by ring
      rw [this, abs_neg]; exact hφ_lip x h)
    (fun x h ↦ by
      have hid : -φ (x + h) + -φ (x - h) - 2 * -φ x =
          -(φ (x + h) + φ (x - h) - 2 * φ x) := by ring
      rw [hid, abs_neg]; exact hφ_c2 x h)
    hgauge_neg hneg_gen hhalf (ballAvgSub_nonneg x₀ r) (ballAvgSub_integrable x₀ r)
  have hpos_l2 := hl2 (φ := φ) hρ hMφ_nn hK₀_pos hlam hM₂_nn hM_Γ hM_L1
    hφ_bdd hφ_supp hφ_lip hφ_c2 hgauge_pos hpos_gen
    hhalf (ballAvgSub_nonneg y₀ r) (ballAvgSub_integrable y₀ r)
  exact davies_bilinear_ball_step_pCan hadm ht hρ hlam hM_tail hne htail hr.1 hr.2
    hneg_l2 hpos_l2

end MasterDaviesBoundPCan

/-! ### 3. Unified Master Annulus Reduction for `pCan` -/

section MasterAnnulusPCan

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma radialProfile_norm_meas_nn {β : ℝ≥0∞} {d : ℕ} {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : HasTemperingProfile β ψ) :
    Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖h‖) ∧
      ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
  ⟨(measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable,
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖⟩

private lemma davies_gauge_shell_bound_local
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρκ C₂ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ)
    (hC₂_nn : 0 ≤ C₂)
    (hball2 : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖)
        (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C₂ * r ^ (2 - α))
    {ρ lam r₀ M_out : ℝ} (hlam : 0 < lam) (hr₀ : 0 < r₀) (hlam_r₀ : lam * r₀ ≤ 1)
    (hM_out_bd : ∫ h in
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤
      L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hSin_m : MeasurableSet S_in :=
    Metric.isClosed_closedBall.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d),
      0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hball2_bd := hball2 hr₀
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h)
  have hJ_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ x (x + h)) :=
    (measurable_uncurry_stableLikeJumpKernel hψ hκ_has).comp
      (measurable_const.prodMk (measurable_const.add measurable_id))
  have hg_meas : Measurable g :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm).abs).sub
      continuous_const).pow 2).measurable).mul hJ_meas
  have hg_nn : ∀ h, 0 ≤ g h := fun h ↦
    mul_nonneg (daviesJumpGauge_nonneg _) (stableLikeJumpKernel_nonneg hψ hκ_has _ _)
  have hJ_le : ∀ h, stableLikeJumpKernel β α ψ κ x (x + h) ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖h‖ := fun h ↦ by
    have h1 := (stableLikeJumpKernel_bounds hψ hκ x (x + h)).2
    rwa [show x - (x + h) = -h by abel, norm_neg] at h1
  have hg_in_dom : ∀ h ∈ S_in, g h ≤ (L₃ * Real.exp 2 * lam ^ 2) *
      (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hgauge :
        daviesJumpGauge (lam * ‖h‖) ≤ Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ) := by
      rw [daviesJumpGauge_apply, abs_of_nonneg (by positivity)]
      have h1 := exp_sub_one_le_e_mul (by positivity : 0 ≤ lam * ‖h‖) hlamh1
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity))) h1 2
      calc (Real.exp (lam * ‖h‖) - 1) ^ 2
          ≤ (Real.exp 1 * (lam * ‖h‖)) ^ 2 := h2
        _ = (Real.exp 1 * Real.exp 1) * lam ^ 2 * ‖h‖ ^ (2 : ℕ) := by ring
        _ = Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ) := by
            rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num,
              ← Real.rpow_natCast ‖h‖ 2]; norm_num
    calc g h ≤ (Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ)) *
            (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
          mul_le_mul hgauge (hJ_le h) (stableLikeJumpKernel_nonneg hψ hκ_has _ _) (by positivity)
      _ = (L₃ * Real.exp 2 * lam ^ 2) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hg_out_dom : ∀ h ∈ S_out, g h ≤ L₃ *
      (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have hgauge : daviesJumpGauge (lam * ‖h‖) ≤ Real.exp (2 * lam * ‖h‖) := by
      rw [daviesJumpGauge_apply, abs_of_nonneg (by positivity)]
      have h1 : Real.exp (lam * ‖h‖) - 1 ≤ Real.exp (lam * ‖h‖) := by linarith
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity))) h1 2
      calc (Real.exp (lam * ‖h‖) - 1) ^ 2
          ≤ Real.exp (lam * ‖h‖) ^ 2 := h2
        _ = Real.exp (2 * lam * ‖h‖) := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc g h ≤ Real.exp (2 * lam * ‖h‖) *
            (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
          mul_le_mul hgauge (hJ_le h) (stableLikeJumpKernel_nonneg hψ hκ_has _ _) (by positivity)
      _ = L₃ *
            (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_in : IntegrableOn g S_in volume := by
    refine ((hball2_bd.1.mono_set inter_subset_right).const_mul
        (L₃ * Real.exp 2 * lam ^ 2)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn h)]; exact hg_in_dom h hh
  have hint_out : IntegrableOn g S_out volume := by
    refine (hint_out_exp.const_mul L₃).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn h)]; exact hg_out_dom h hh
  have hIin : ∫ h in S_in, g h ≤ L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) := by
    have h1 := setIntegral_mono_on hint_in
      ((hball2_bd.1.mono_set inter_subset_right).const_mul _) hSin_m hg_in_dom
    rw [integral_const_mul] at h1
    have h2 := setIntegral_mono_set hball2_bd.1 (ae_of_all _ fun h ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
      (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
    have hr₀_2α : (lam * r₀) ^ 2 * r₀ ^ (-α) = lam ^ 2 * r₀ ^ (2 - α) := by
      rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
        Real.rpow_add hr₀, Real.rpow_natCast]; ring
    have hL₃_nn : 0 ≤ L₃ := hκ.L₃_pos.le
    calc ∫ h in S_in, g h
        ≤ L₃ * Real.exp 2 * lam ^ 2 * (C₂ * r₀ ^ (2 - α)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans hball2_bd.2) (by positivity))
      _ = L₃ * Real.exp 2 * C₂ * (lam ^ 2 * r₀ ^ (2 - α)) := by ring
      _ = L₃ * Real.exp 2 * C₂ * ((lam * r₀) ^ 2 * r₀ ^ (-α)) := by rw [← hr₀_2α]
      _ ≤ L₃ * Real.exp 2 * C₂ * (1 ^ 2 * r₀ ^ (-α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlam_r₀ 2)
              (Real.rpow_nonneg hr₀.le _)) (by positivity)
      _ = L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) := by ring
  have hIout : ∫ h in S_out, g h ≤ L₃ * M_out := by
    have h1 := setIntegral_mono_on hint_out (hint_out_exp.const_mul L₃) hSout_m hg_out_dom
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd hκ.L₃_pos.le)
  change ∫ h in Bρ, g h ≤ L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out
  rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_in hint_out]
  exact add_le_add hIin hIout

private lemma davies_generator_symm_shell_bound_local
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hball2 : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖)
        (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C₂ * r ^ (2 - α))
    {ρ lam R r₀ M_out s : ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hR : 0 < R) (hr₀ : 0 < r₀) (hlam_r₀ : lam * r₀ ≤ 1)
    (hr₀_R : r₀ ≤ R) (hs : |s| = 1)
    (hM_out_bd : ∫ h in
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) :
    ∫ h in Metric.closedBall 0 ρ,
        (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) +
          Real.exp (s * daviesBumpTest x₀ R lam (x - h)) -
          2 * Real.exp (s * daviesBumpTest x₀ R lam x)) *
          stableLikeRadialProfile β d α ψ ‖h‖ ≤
      (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) *
        Real.exp (s * daviesBumpTest x₀ R lam x) := by
  have hψ := hadm.hasTemperingProfile
  obtain ⟨_, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hBρ_m : MeasurableSet Bρ := Metric.isClosed_closedBall.measurableSet
  have hSin_m : MeasurableSet S_in := hBρ_m.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out := hBρ_m.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  obtain ⟨hj_meas, hj_nn⟩ := radialProfile_norm_meas_nn (d := d) (α := α) hψ
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hball2_bd := hball2 hr₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  have hφ_cont : Continuous φ := by
    have heq : φ = fun y ↦ (lam * R / 16) * unitQuinticBump x₀ R y :=
      funext fun y ↦ daviesBumpTest_def x₀ R lam y
    rw [heq]; exact continuous_const.mul (lipschitzWith_unitQuinticBump x₀ hR).continuous
  have hφ_lip : ∀ h, |s * φ (x + h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    rw [← mul_sub, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).1
  have hφ_lip_neg : ∀ h, |s * φ (x - h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    have h1 := hφ_lip (-h); simpa only [norm_neg, sub_eq_add_neg] using h1
  have hφ_c2 : ∀ h, |(s * φ (x + h) - s * φ x) + (s * φ (x - h) - s * φ x)| ≤
      (122 * lam / R) * ‖h‖ ^ 2 := fun h ↦ by
    have hid : (s * φ (x + h) - s * φ x) + (s * φ (x - h) - s * φ x) =
        s * (φ (x + h) + φ (x - h) - 2 * φ x) := by ring
    rw [hid, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).2
  let e₀ : ℝ := Real.exp (s * φ x)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (Real.exp (s * φ (x + h) - s * φ x) + Real.exp (s * φ (x - h) - s * φ x) - 2) *
      stableLikeRadialProfile β d α ψ ‖h‖
  have hg₁_meas : Measurable g₁ := by
    have h1 : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ s * φ (x + h) - s * φ x) :=
      (measurable_const.mul (hφ_cont.measurable.comp (measurable_const.add measurable_id))).sub
        measurable_const
    have h2 : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ s * φ (x - h) - s * φ x) :=
      (measurable_const.mul (hφ_cont.measurable.comp (measurable_const.sub measurable_id))).sub
        measurable_const
    exact (((Real.measurable_exp.comp h1).add (Real.measurable_exp.comp h2)).sub
      measurable_const).mul hj_meas
  have hfactor : ∫ h in Bρ, (Real.exp (s * φ (x + h)) + Real.exp (s * φ (x - h)) - 2 * e₀) *
      stableLikeRadialProfile β d α ψ ‖h‖ = e₀ * ∫ h in Bρ, g₁ h := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hBρ_m fun h _ ↦ ?_
    dsimp only [e₀, g₁]
    have ha : Real.exp (s * φ x) * Real.exp (s * φ (x + h) - s * φ x) =
        Real.exp (s * φ (x + h)) := by rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (s * φ x) * Real.exp (s * φ (x - h) - s * φ x) =
        Real.exp (s * φ (x - h)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -(stableLikeRadialProfile β d α ψ ‖h‖) * ha -
      (stableLikeRadialProfile β d α ψ ‖h‖) * hb
  have hg₁_in_dom : ∀ h ∈ S_in, |g₁ h| ≤
      (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
        (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hdiff := abs_exp_add_exp_sub_two_le hlamh1 (hφ_lip h) (hφ_lip_neg h) (hφ_c2 h)
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) + Real.exp (s * φ (x - h) - s * φ x) - 2| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (Real.exp 3 * (lam * ‖h‖) ^ 2 + Real.exp 1 * (122 * lam / R * ‖h‖ ^ 2)) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right hdiff (hj_nn h)
      _ = (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℕ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
      _ = (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
          rw [← Real.rpow_natCast ‖h‖ 2]; norm_num
  have hg₁_out_dom : ∀ h ∈ S_out, |g₁ h| ≤
      (2 * Real.exp (2 * lam * ρ) + 2) * stableLikeRadialProfile β d α ψ ‖h‖ := by
    intro h hh
    have hle : ‖h‖ ≤ ρ := by simpa [Bρ, Metric.mem_closedBall, dist_zero_right] using hh.1
    have h1 : Real.exp (s * φ (x + h) - s * φ x) ≤ Real.exp (2 * lam * ρ) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((hφ_lip h).trans (by nlinarith [hlam, norm_nonneg h, hle])))
    have h2 : Real.exp (s * φ (x - h) - s * φ x) ≤ Real.exp (2 * lam * ρ) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((hφ_lip_neg h).trans (by nlinarith [hlam, norm_nonneg h, hle])))
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (hj_nn h)]
    refine mul_le_mul_of_nonneg_right ?_ (hj_nn h)
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (s * φ (x + h) - s * φ x),
      Real.exp_pos (s * φ (x - h) - s * φ x), Real.exp_pos (2 * lam * ρ)]
  have hg₁_out_le : ∀ h ∈ S_out, g₁ h ≤ 2 *
      (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have h1 := exp_add_exp_sub_two_le_two_mul_exp_sub_one (hφ_lip h) (hφ_lip_neg h)
    have h2 : Real.exp (lam * ‖h‖) - 1 ≤ Real.exp (2 * lam * ‖h‖) := by
      have he := Real.exp_le_exp.mpr
        (by nlinarith [hlam, norm_nonneg h] : lam * ‖h‖ ≤ 2 * lam * ‖h‖)
      linarith
    calc g₁ h ≤ (2 * Real.exp (2 * lam * ‖h‖)) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (hj_nn h)
      _ = 2 * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_g₁_in : IntegrableOn g₁ S_in volume := by
    refine ((hball2_bd.1.mono_set inter_subset_right).const_mul
        (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R))).mono'
      hg₁_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₁_in_dom h hh
  have hint_g₁_out : IntegrableOn g₁ S_out volume := by
    have hsub : S_out ⊆ (Metric.ball 0 r₀)ᶜ := fun _ hh ↦ hh.2
    refine (((hcompl hr₀).1.mono_set hsub).const_mul (2 * Real.exp (2 * lam * ρ) + 2)).mono'
      hg₁_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₁_out_dom h hh
  have hI₁_le : ∫ h in Bρ, g₁ h ≤
      ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out := by
    rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_g₁_in hint_g₁_out]
    have hIn : ∫ h in S_in, g₁ h ≤
        ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) := by
      have h1 : ∫ h in S_in, g₁ h ≤ ∫ h in S_in,
          (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₁_in
          ((hball2_bd.1.mono_set inter_subset_right).const_mul _) hSin_m
          (fun h hh ↦ (le_abs_self _).trans (hg₁_in_dom h hh))
      rw [integral_const_mul] at h1
      have h2 := setIntegral_mono_set hball2_bd.1 (ae_of_all _ fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
        (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
      have hlamR_r₀ : (lam / R) * r₀ ^ (2 - α) ≤ r₀ ^ (-α) := by
        have hid : (lam / R) * r₀ ^ (2 - α) = (lam * r₀) * (r₀ / R) * r₀ ^ (-α) := by
          rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
            Real.rpow_add hr₀, Real.rpow_natCast]; ring
        rw [hid]
        have hratio : r₀ / R ≤ 1 := (div_le_one hR).mpr hr₀_R
        have hprod : (lam * r₀) * (r₀ / R) ≤ 1 := by
          nlinarith [hlam_r₀, hratio, show 0 ≤ lam * r₀ by positivity,
            show 0 ≤ r₀ / R by positivity]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) hprod
      have hlam2_r₀ : lam ^ 2 * r₀ ^ (2 - α) ≤ r₀ ^ (-α) := by
        have hid : lam ^ 2 * r₀ ^ (2 - α) = (lam * r₀) ^ 2 * r₀ ^ (-α) := by
          rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
            Real.rpow_add hr₀, Real.rpow_natCast]; ring
        rw [hid]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _)
          (by nlinarith [hlam_r₀, show 0 ≤ lam * r₀ by positivity])
      calc ∫ h in S_in, g₁ h
          ≤ (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) * (C₂ * r₀ ^ (2 - α)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans hball2_bd.2) (by positivity))
        _ = C₂ * (Real.exp 3 * (lam ^ 2 * r₀ ^ (2 - α)) +
              122 * Real.exp 1 * ((lam / R) * r₀ ^ (2 - α))) := by ring
        _ ≤ C₂ * (Real.exp 3 * r₀ ^ (-α) + 122 * Real.exp 1 * r₀ ^ (-α)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hlam2_r₀ (Real.exp_nonneg 3))
                (mul_le_mul_of_nonneg_left hlamR_r₀ (by positivity))) hC₂_nn
        _ = ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) := by ring
    have hOut : ∫ h in S_out, g₁ h ≤ 2 * M_out := by
      have h1 := setIntegral_mono_on hint_g₁_out (hint_out_exp.const_mul 2) hSout_m hg₁_out_le
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd zero_le_two)
    exact add_le_add hIn hOut
  change ∫ h in Bρ, (Real.exp (s * φ (x + h)) + Real.exp (s * φ (x - h)) - 2 * e₀) *
      stableLikeRadialProfile β d α ψ ‖h‖ ≤ _
  rw [hfactor, mul_comm e₀]
  exact mul_le_mul_of_nonneg_right hI₁_le (Real.exp_nonneg _)

private lemma davies_generator_holder_shell_bound_local
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρκ Cκ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ)
    (hCκ_nn : 0 ≤ Cκ)
    (hballκ : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖z‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖z‖)
        (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          ‖z‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤
        Cκ * r ^ (1 + ρκ - α))
    {ρ lam R r₀ M_out s : ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hR : 0 < R) (hr₀ : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (hlam_r₀ : lam * r₀ ≤ 1) (hs : |s| = 1)
    (hM_out_bd : ∫ h in
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) :
    ∫ h in Metric.closedBall 0 ρ,
        (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) -
          Real.exp (s * daviesBumpTest x₀ R lam x)) *
          (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
      (Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out) *
        Real.exp (s * daviesBumpTest x₀ R lam x) := by
  have hψ := hadm.hasTemperingProfile
  have hρκ_pos : 0 < ρκ := lt_trans (half_pos hadm.alpha_pos) hκ.half_lt_rho
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hBρ_m : MeasurableSet Bρ := Metric.isClosed_closedBall.measurableSet
  have hSin_m : MeasurableSet S_in := hBρ_m.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out := hBρ_m.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  obtain ⟨hj_meas, hj_nn⟩ := radialProfile_norm_meas_nn (d := d) (α := α) hψ
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hballκ_bd := hballκ hr₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  have hφ_cont : Continuous φ := by
    have heq : φ = fun y ↦ (lam * R / 16) * unitQuinticBump x₀ R y :=
      funext fun y ↦ daviesBumpTest_def x₀ R lam y
    rw [heq]; exact continuous_const.mul (lipschitzWith_unitQuinticBump x₀ hR).continuous
  have hφ_lip : ∀ h, |s * φ (x + h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    rw [← mul_sub, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).1
  let e₀ : ℝ := Real.exp (s * φ x)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (Real.exp (s * φ (x + h) - s * φ x) - 1) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖
  have hκx_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h) - κ x x) :=
    (hκ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.add measurable_id))).sub
      measurable_const
  have hg₂_meas : Measurable g₂ :=
    (((Real.measurable_exp.comp
      ((measurable_const.mul (hφ_cont.measurable.comp
        (measurable_const.add measurable_id))).sub measurable_const)).sub
      measurable_const).mul hκx_meas).mul hj_meas
  have hfactor : ∫ h in Bρ, (Real.exp (s * φ (x + h)) - e₀) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖ = e₀ * ∫ h in Bρ, g₂ h := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hBρ_m fun h _ ↦ ?_
    dsimp only [e₀, g₂]
    have ha : Real.exp (s * φ x) * Real.exp (s * φ (x + h) - s * φ x) =
        Real.exp (s * φ (x + h)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -((κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) * ha
  have hg₂_in_dom : ∀ h ∈ S_in, |g₂ h| ≤
      (Real.exp 1 * L₄ * lam) *
        (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlt1 : ‖x - (x + h)‖ < 1 := by
      rw [show x - (x + h) = -h by abel, norm_neg]; exact hlt.trans_le hr₀_le1
    have hκ_bd : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρκ := by
      have h1 := hκ.holder_bound hlt1
      rwa [show x - (x + h) = -h by abel, norm_neg] at h1
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hexp_bd : |Real.exp (s * φ (x + h) - s * φ x) - 1| ≤ Real.exp 1 * lam * ‖h‖ := by
      calc |Real.exp (s * φ (x + h) - s * φ x) - 1|
          ≤ Real.exp |s * φ (x + h) - s * φ x| - 1 := abs_exp_sub_one_le _
        _ ≤ Real.exp (lam * ‖h‖) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr (hφ_lip h)) 1
        _ ≤ Real.exp 1 * (lam * ‖h‖) := exp_sub_one_le_e_mul (by positivity) hlamh1
        _ = Real.exp 1 * lam * ‖h‖ := by ring
    dsimp only [g₂]
    rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) - 1| * |κ x (x + h) - κ x x| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (Real.exp 1 * lam * ‖h‖) * (L₄ * ‖h‖ ^ ρκ) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_bd hκ_bd (abs_nonneg _) (by positivity)) (hj_nn h)
      _ = (Real.exp 1 * L₄ * lam) *
            ((‖h‖ * ‖h‖ ^ ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
      _ = (Real.exp 1 * L₄ * lam) *
            (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
          by_cases hh0 : ‖h‖ = 0
          · rw [hh0, zero_mul, Real.zero_rpow (by positivity), zero_mul]
          · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)), Real.rpow_one]
  have hg₂_out_dom : ∀ h ∈ S_out, |g₂ h| ≤ 2 * L₃ *
      (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have hκ_bd : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
      rw [abs_le]
      constructor <;> linarith [hκ.le_upper x (x + h), hκ.le_upper x x,
        hκ.nonneg x (x + h), hκ.nonneg x x]
    have hexp_bd : |Real.exp (s * φ (x + h) - s * φ x) - 1| ≤ Real.exp (2 * lam * ‖h‖) := by
      calc |Real.exp (s * φ (x + h) - s * φ x) - 1|
          ≤ Real.exp |s * φ (x + h) - s * φ x| - 1 := abs_exp_sub_one_le _
        _ ≤ Real.exp (lam * ‖h‖) := by have := Real.exp_le_exp.mpr (hφ_lip h); linarith
        _ ≤ Real.exp (2 * lam * ‖h‖) :=
            Real.exp_le_exp.mpr (by nlinarith [hlam, norm_nonneg h])
    dsimp only [g₂]
    rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) - 1| * |κ x (x + h) - κ x x| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ Real.exp (2 * lam * ‖h‖) * (2 * L₃) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_bd hκ_bd (abs_nonneg _) (Real.exp_nonneg _)) (hj_nn h)
      _ = 2 * L₃ *
            (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_g₂_in : IntegrableOn g₂ S_in volume := by
    refine ((hballκ_bd.1.mono_set inter_subset_right).const_mul
        (Real.exp 1 * L₄ * lam)).mono'
      hg₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₂_in_dom h hh
  have hint_g₂_out : IntegrableOn g₂ S_out volume := by
    refine (hint_out_exp.const_mul (2 * L₃)).mono' hg₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₂_out_dom h hh
  have hI₂_le : ∫ h in Bρ, g₂ h ≤
      Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out := by
    rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_g₂_in hint_g₂_out]
    have hL₄_nn : 0 ≤ L₄ := hκ.L₄_pos.le
    have hL₃_nn : 0 ≤ L₃ := hκ.L₃_pos.le
    have hIn : ∫ h in S_in, g₂ h ≤ Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) := by
      have h1 : ∫ h in S_in, g₂ h ≤ ∫ h in S_in,
          (Real.exp 1 * L₄ * lam) *
            (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₂_in
          ((hballκ_bd.1.mono_set inter_subset_right).const_mul _) hSin_m
          (fun h hh ↦ (le_abs_self _).trans (hg₂_in_dom h hh))
      rw [integral_const_mul] at h1
      have h2 := setIntegral_mono_set hballκ_bd.1 (ae_of_all _ fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
        (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
      have hpow_le : lam * r₀ ^ (1 + ρκ - α) ≤ r₀ ^ (-α) := by
        have hid : lam * r₀ ^ (1 + ρκ - α) = (lam * r₀) * r₀ ^ ρκ * r₀ ^ (-α) := by
          rw [show (1 + ρκ - α : ℝ) = (1 + ρκ) + (-α) by ring, Real.rpow_add hr₀,
            Real.rpow_add hr₀, Real.rpow_one]; ring
        rw [hid]
        have hrκ_le : r₀ ^ ρκ ≤ 1 := Real.rpow_le_one hr₀.le hr₀_le1 hρκ_pos.le
        have hprod : (lam * r₀) * r₀ ^ ρκ ≤ 1 := by
          nlinarith [hlam_r₀, hrκ_le, show 0 ≤ lam * r₀ by positivity,
            Real.rpow_nonneg hr₀.le ρκ]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) hprod
      calc ∫ h in S_in, g₂ h
          ≤ Real.exp 1 * L₄ * lam * (Cκ * r₀ ^ (1 + ρκ - α)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans hballκ_bd.2) (by positivity))
        _ = Real.exp 1 * L₄ * Cκ * (lam * r₀ ^ (1 + ρκ - α)) := by ring
        _ ≤ Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hOut : ∫ h in S_out, g₂ h ≤ 2 * L₃ * M_out := by
      have h1 : ∫ h in S_out, g₂ h ≤ ∫ h in S_out,
          2 * L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₂_out (hint_out_exp.const_mul (2 * L₃)) hSout_m
          (fun h hh ↦ (le_abs_self _).trans (hg₂_out_dom h hh))
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd (by positivity))
    exact add_le_add hIn hOut
  change ∫ h in Bρ, (Real.exp (s * φ (x + h)) - e₀) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖ ≤ _
  rw [hfactor, mul_comm e₀]
  exact mul_le_mul_of_nonneg_right hI₂_le (Real.exp_nonneg _)

/-- **Unified Master Annulus Davies Bound for `pCan`**: reduces `exists_pCan_master_davies_bound`
directly to a single outer-shell integral bound `M_out` and tail kernel bound `M_tail`. -/
theorem exists_pCan_master_annulus_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_m > 0, ∃ C_exp > 0, ∀ {t ρ lam M_out M_tail : ℝ},
      0 < t → 0 < ρ → 0 < lam → 0 ≤ M_out → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
        stableLikeJumpKernel β α ψ κ x y ≤ M_tail) →
      (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
            Metric.ball 0 (min 1 (min lam⁻¹ ‖x₀ - y₀‖)),
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) →
      pCan hadm t x₀ y₀ ≤
        C_m * t ^ (-(d : ℝ) / α) *
          Real.exp (C_exp * ((min 1 ρ) ^ (-α) +
            (min 1 (min lam⁻¹ ‖x₀ - y₀‖)) ^ (-α) + M_out) * t -
            lam * ‖x₀ - y₀‖ / 16) + t * M_tail := by
  obtain ⟨C_m, hCm_pos, hmaster⟩ := exists_pCan_master_davies_bound hadm
  obtain ⟨L₃, L₄, ρκ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hL₄ : 0 < L₄ := hκ.L₄_pos
  have hqκ : α < 1 + ρκ := by linarith [hκ.half_lt_rho, hadm.alpha_lt_two]
  obtain ⟨C₂, hC₂_nn, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cκ, hCκ_nn, hballκ⟩ := radialProfile_ball_rpow_bound hadm hqκ
  let C_loc : ℝ := max (L₃ * Real.exp 2 * C₂ + L₃)
    ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
      Real.exp 1 * L₄ * Cκ + 2 * L₃) + 1
  have hCloc_pos : 0 < C_loc := by positivity
  refine ⟨C_m, hCm_pos, max 1 ((3 / 2 : ℝ) * C_loc), by positivity,
    fun {t ρ lam M_out M_tail} ht hρ hlam hM_out hM_tail {x₀ y₀} hne htail hout ↦ ?_⟩
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r₀ : ℝ := min 1 (min lam⁻¹ R)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (inv_pos.mpr hlam) hR_pos)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_le_inv : r₀ ≤ lam⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_R : r₀ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have hlam_r₀ : lam * r₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr₀_le_inv hlam.le).trans_eq (mul_inv_cancel₀ hlam.ne')
  have hminρ_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
  let M : ℝ := C_loc * (r₀ ^ (-α) + M_out)
  have hrp_nn : 0 ≤ r₀ ^ (-α) := Real.rpow_nonneg hr₀_pos.le _
  have hM_nn : 0 ≤ M := mul_nonneg hCloc_pos.le (add_nonneg hrp_nn hM_out)
  have hΓ : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M := by
    intro x
    have h1 := davies_gauge_shell_bound_local hadm hκ hC₂_nn hball2 hlam hr₀_pos hlam_r₀
      hout x
    have hCloc_ge : L₃ * Real.exp 2 * C₂ + L₃ ≤ C_loc := by
      dsimp only [C_loc]; linarith [le_max_left (L₃ * Real.exp 2 * C₂ + L₃)
        ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
          Real.exp 1 * L₄ * Cκ + 2 * L₃)]
    have hle : L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out ≤
        C_loc * (r₀ ^ (-α) + M_out) := by
      have ha1 : L₃ * Real.exp 2 * C₂ ≤ C_loc := by linarith
      have ha2 : L₃ ≤ C_loc := by
        have : 0 ≤ L₃ * Real.exp 2 * C₂ := by positivity
        linarith
      nlinarith
    exact h1.trans hle
  have hL1 : ∀ s : ℝ, |s| = 1 → ∀ x : EuclideanSpace ℝ (Fin d),
      truncatedNonlocalGenerator β α ψ κ ρ
        (fun y ↦ Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam y)) x ≤
        M * Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) := by
    intro s hs x
    rw [truncatedNonlocalGenerator_def]
    have h1 := davies_generator_symm_shell_bound_local hadm hC₂_nn hball2 hlam hR_pos hr₀_pos
      hlam_r₀ hr₀_le_R hs hout (x₀ := x₀) (x := x)
    have h2 := davies_generator_holder_shell_bound_local hadm hκ hCκ_nn hballκ hlam hR_pos
      hr₀_pos hr₀_le1 hlam_r₀ hs hout (x₀ := x₀) (x := x)
    let e₀ : ℝ := Real.exp (s * daviesBumpTest x₀ R lam x)
    have he₀_nn : 0 ≤ e₀ := Real.exp_nonneg _
    have hRHS1 : 0 ≤ ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out := by
      positivity
    have hterm1 : (1 / 2 : ℝ) * κ x x *
        (∫ h in Metric.closedBall 0 ρ,
          (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) +
            Real.exp (s * daviesBumpTest x₀ R lam (x - h)) -
            2 * Real.exp (s * daviesBumpTest x₀ R lam x)) *
            stableLikeRadialProfile β d α ψ ‖h‖) ≤
        ((1 / 2 : ℝ) * L₃ *
          (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out)) * e₀ := by
      have hκ_nn : 0 ≤ (1 / 2 : ℝ) * κ x x := by linarith [hκ.nonneg x x]
      calc (1 / 2 : ℝ) * κ x x * _
          ≤ (1 / 2 : ℝ) * κ x x *
              ((((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) * e₀) :=
            mul_le_mul_of_nonneg_left h1 hκ_nn
        _ ≤ (1 / 2 : ℝ) * L₃ *
              ((((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) * e₀) :=
            mul_le_mul_of_nonneg_right (by linarith [hκ.le_upper x x]) (mul_nonneg hRHS1 he₀_nn)
        _ = ((1 / 2 : ℝ) * L₃ * (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) +
              2 * M_out)) * e₀ := by ring
    have hCloc_ge : (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
        Real.exp 1 * L₄ * Cκ + 2 * L₃ ≤ C_loc := by
      dsimp only [C_loc]; linarith [le_max_right (L₃ * Real.exp 2 * C₂ + L₃)
        ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
          Real.exp 1 * L₄ * Cκ + 2 * L₃)]
    have hcoeff :
        (1 / 2 : ℝ) * L₃ * (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out)
          + (Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out) ≤ M := by
      have ha1 : (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂) +
          Real.exp 1 * L₄ * Cκ ≤ C_loc := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * L₃ * 2 := by positivity
        have hpos2 : 0 ≤ 2 * L₃ := by positivity
        linarith
      have ha2 : (1 / 2 : ℝ) * L₃ * 2 + 2 * L₃ ≤ C_loc := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂) := by
          positivity
        have hpos2 : 0 ≤ Real.exp 1 * L₄ * Cκ := by positivity
        linarith
      dsimp only [M]; nlinarith
    exact ((add_le_add hterm1 h2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoeff he₀_nn)
  have hbd := hmaster ht hρ hlam.le hM_nn hM_nn hM_tail hne htail hΓ hL1
  refine hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) le_rfl)
  have hexp_le : (min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M + M ≤
      max 1 ((3 / 2 : ℝ) * C_loc) * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) := by
    have h1 : (1 : ℝ) ≤ max 1 ((3 / 2 : ℝ) * C_loc) := le_max_left _ _
    have h2 : (3 / 2 : ℝ) * C_loc ≤ max 1 ((3 / 2 : ℝ) * C_loc) := le_max_right _ _
    have hρp : 0 ≤ (min 1 ρ) ^ (-α) := Real.rpow_nonneg hminρ_pos.le _
    dsimp only [M]; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le ht.le
  linarith

end MasterAnnulusPCan

/-! ### 4. Small-Time Off-Diagonal $O(t)$ Bound for `pCan` -/

section SmallTimeOffDiag

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma log_inv_add_one_le_mul_rpow {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hθ : 0 < θ) :
    Real.log (1 / t) + 1 ≤ (θ⁻¹ + 1) * t ^ (-θ) := by
  have h1t : 1 ≤ 1 / t := (one_le_div ht0).mpr ht1
  have h1t_pow : 1 ≤ t ^ (-θ) := by
    rw [Real.rpow_neg ht0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos ht0 θ)).mpr (Real.rpow_le_one ht0.le ht1 hθ.le)
  have hlog_pow : Real.log (1 / t) ≤ θ⁻¹ * t ^ (-θ) := by
    have hpow_eq : (1 / t) ^ θ = t ^ (-θ) := by
      rw [one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
    have hle : θ * Real.log (1 / t) ≤ (1 / t) ^ θ := by
      rw [← Real.log_rpow (by positivity)]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) θ)).trans (by
        linarith)
    have hle2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hθ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul, hpow_eq] at hle2
    exact hle2
  linarith

/-- **Small-Time Off-Diagonal $O(t)$ Bound for `pCan`**: for every admissible jump kernel and
every spatial separation threshold $r > 0$, there exists $C \ge 0$ such that
`pCan hadm t x y ≤ C * t` for all $t \in (0, 1]$ and $r \le \mathrm{dist}(x, y)$. -/
theorem pCan_offDiag_smallTime_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {r : ℝ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ {t : ℝ}, t ∈ Ioc 0 1 → ∀ x y : EuclideanSpace ℝ (Fin d),
      r ≤ dist x y → pCan hadm t x y ≤ C * t := by
  have hα_pos : 0 < α := hadm.alpha_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hadm.one_le_dim
  obtain ⟨C_m, hCm_pos, C_exp, hCexp_pos, hann⟩ := exists_pCan_master_annulus_bound hadm
  obtain ⟨L₃, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  obtain ⟨C_out, hCout_nn, hcompl⟩ := radialProfile_compl_ball_bound hadm
  let k_exp : ℝ := 1 + (d : ℝ) / α
  have hk_pos : 0 < k_exp := by positivity
  let ρ : ℝ := r / (64 * k_exp)
  have hρ_pos : 0 < ρ := by positivity
  let M_tail : ℝ := L₃ * ρ ^ (-(d : ℝ) - α)
  have hMtail_nn : 0 ≤ M_tail := by positivity
  let θ : ℝ := (4 * α)⁻¹
  have hθ_pos : 0 < θ := by positivity
  let A_r : ℝ := (1 + r⁻¹ + 16 * k_exp / r) * (θ⁻¹ + 1)
  have hAr_pos : 0 < A_r := by positivity
  let B_r : ℝ := (min 1 ρ) ^ (-α) + A_r ^ α + Real.exp (1 / 2) * C_out * A_r ^ α
  refine ⟨C_m * Real.exp (C_exp * B_r - k_exp) + M_tail, by positivity,
    fun {t} ht x₀ y₀ hdist ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  rw [dist_eq_norm] at hdist
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := hr.trans_le hdist
  have hne : x₀ ≠ y₀ := sub_ne_zero.mp (norm_pos_iff.mp hR_pos)
  have hlog_nn : 0 ≤ Real.log (1 / t) :=
    Real.log_nonneg ((one_le_div ht0).mpr ht1)
  let lam : ℝ := (16 * k_exp / R) * (Real.log (1 / t) + 1)
  have hlam_pos : 0 < lam := mul_pos (by positivity) (by linarith)
  let r₀ : ℝ := min 1 (min lam⁻¹ R)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (inv_pos.mpr hlam_pos) hR_pos)
  have htail_bd : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail := fun x y hxy ↦ by
    have hxy_pos : 0 < ‖x - y‖ := hρ_pos.trans hxy
    have h1 := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2
    have h2 := stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile hxy_pos
    have h3 : ‖x - y‖ ^ (-(d : ℝ) - α) ≤ ρ ^ (-(d : ℝ) - α) :=
      Real.rpow_le_rpow_of_nonpos hρ_pos hxy.le (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hL₃.le)
  have h2lamρ : 2 * lam * ρ ≤ (1 / 2 : ℝ) * Real.log (1 / t) + 1 / 2 := by
    have h1 : 2 * lam * ρ = (1 / 2 : ℝ) * (r / R) * (Real.log (1 / t) + 1) := by
      dsimp only [lam, ρ]
      field_simp [hk_pos.ne', hR_pos.ne']
      ring
    have hrR : r / R ≤ 1 := (div_le_one hR_pos).mpr hdist
    rw [h1]
    have h2 : (1 / 2 : ℝ) * (r / R) * (Real.log (1 / t) + 1) ≤
        (1 / 2 : ℝ) * 1 * (Real.log (1 / t) + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR (by positivity)) (by linarith)
    linarith
  have hexp_bd :
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
      Real.exp (2 * lam * ‖h‖) ≤ Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ)) := fun h hh ↦ by
    have hle : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
    have hmul : 2 * lam * ‖h‖ ≤ 1 / 2 + (1 / 2 : ℝ) * Real.log (1 / t) := by
      nlinarith [hlam_pos, h2lamρ]
    have hpow : Real.exp ((1 / 2 : ℝ) * Real.log (1 / t)) = t ^ (-(1 / 2 : ℝ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos zero_lt_one ht0), one_div,
        Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
    exact (Real.exp_le_exp.mpr hmul).trans_eq (by rw [Real.exp_add, hpow])
  let M_out : ℝ := Real.exp (1 / 2) * C_out * A_r ^ α * t ^ (-(3 / 4 : ℝ))
  have hMout_nn : 0 ≤ M_out :=
    mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _)
  have hlog_pow := log_inv_add_one_le_mul_rpow ht0 ht1 hθ_pos
  have htθ_ge1 : 1 ≤ t ^ (-θ) := by
    rw [Real.rpow_neg ht0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos ht0 θ)).mpr (Real.rpow_le_one ht0.le ht1 hθ_pos.le)
  have hθ1_ge1 : 1 ≤ θ⁻¹ + 1 := by linarith [inv_pos.mpr hθ_pos]
  have hlog_ge1 : 1 ≤ Real.log (1 / t) + 1 := by linarith
  have hr₀_inv_le : r₀⁻¹ ≤ A_r * t ^ (-θ) := by
    have hlam_le : lam ≤ (16 * k_exp / r) * (Real.log (1 / t) + 1) := by
      dsimp only [lam]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hr hdist) (by linarith)
    have hinv_le : r₀⁻¹ ≤ 1 + R⁻¹ + lam := by
      rcases le_total lam⁻¹ R with h1 | h1
      · have hm : min lam⁻¹ R = lam⁻¹ := min_eq_left h1
        rcases le_total 1 lam⁻¹ with h2 | h2
        · have hm2 : r₀ = 1 := by dsimp only [r₀]; rw [hm, min_eq_left h2]
          rw [hm2, inv_one]; linarith [inv_pos.mpr hR_pos, hlam_pos]
        · have hm2 : r₀ = lam⁻¹ := by dsimp only [r₀]; rw [hm, min_eq_right h2]
          rw [hm2, inv_inv]; linarith [inv_pos.mpr hR_pos]
      · have hm : min lam⁻¹ R = R := min_eq_right h1
        rcases le_total 1 R with h2 | h2
        · have hm2 : r₀ = 1 := by dsimp only [r₀]; rw [hm, min_eq_left h2]
          rw [hm2, inv_one]; linarith [inv_pos.mpr hR_pos, hlam_pos]
        · have hm2 : r₀ = R := by dsimp only [r₀]; rw [hm, min_eq_right h2]
          rw [hm2]; linarith [hlam_pos]
    have hRinv : R⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hR_pos hr).mpr hdist
    calc r₀⁻¹ ≤ 1 + r⁻¹ + (16 * k_exp / r) * (Real.log (1 / t) + 1) := by linarith
      _ ≤ (1 + r⁻¹) * (θ⁻¹ + 1) * t ^ (-θ) +
            (16 * k_exp / r) * ((θ⁻¹ + 1) * t ^ (-θ)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlog_pow (by positivity))
          have hmul : 1 ≤ (θ⁻¹ + 1) * t ^ (-θ) := by nlinarith
          nlinarith [inv_pos.mpr hr]
      _ = A_r * t ^ (-θ) := by dsimp only [A_r]; ring
  have hr₀_rpow : r₀ ^ (-α) ≤ A_r ^ α * t ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr₀_pos.le, ← Real.inv_rpow hr₀_pos.le]
    refine (Real.rpow_le_rpow (by positivity) hr₀_inv_le hα_pos.le).trans_eq ?_
    rw [Real.mul_rpow hAr_pos.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
    have hprod : -θ * α = -(1 / 4 : ℝ) := by
      dsimp only [θ]; field_simp [hα_pos.ne']
    rw [hprod]
  have hout_bd :
      ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
      Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out := by
    have hSm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
        Metric.ball 0 r₀) :=
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀) ⊆
        (Metric.ball 0 r₀)ᶜ := fun _ hh ↦ hh.2
    have hcompl_bd := hcompl hr₀_pos
    have hint_L := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam_pos hr₀_pos
    have hint_R :=
      (hcompl_bd.1.mono_set hsub).const_mul (Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ)))
    have h1 : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
        ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          (Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ))) * stableLikeRadialProfile β d α ψ ‖h‖ :=
      setIntegral_mono_on hint_L hint_R hSm fun h hh ↦
        mul_le_mul_of_nonneg_right (hexp_bd h hh)
          (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖)
    rw [integral_const_mul] at h1
    have h2 : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          stableLikeRadialProfile β d α ψ ‖h‖ ≤
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ,
          stableLikeRadialProfile β d α ψ ‖h‖ :=
      setIntegral_mono_set hcompl_bd.1
        (ae_of_all _ fun h ↦ stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖)
        (Eventually.of_forall hsub)
    have hpre1 : 0 ≤ Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg ht0.le _)
    calc ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ))) * (C_out * r₀ ^ (-α)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans hcompl_bd.2) hpre1)
      _ ≤ (Real.exp (1 / 2) * t ^ (-(1 / 2 : ℝ))) *
            (C_out * (A_r ^ α * t ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀_rpow hCout_nn) hpre1
      _ = Real.exp (1 / 2) * C_out * A_r ^ α * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by
          ring
      _ = M_out := by
          rw [← Real.rpow_add ht0,
            show -(1 / 2 : ℝ) + -(1 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num]
  have hAnn := hann ht0 hρ_pos hlam_pos hMout_nn hMtail_nn hne htail_bd hout_bd
  have hB_bd : ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t ≤ B_r := by
    have ht14 : t ^ (-(1 / 4 : ℝ)) * t ≤ 1 := by
      have h1 : t ^ (-(1 / 4 : ℝ)) * t = t ^ (3 / 4 : ℝ) := by
        calc t ^ (-(1 / 4 : ℝ)) * t
            = t ^ (-(1 / 4 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (3 / 4 : ℝ) := by norm_num
      rw [h1]; exact Real.rpow_le_one ht0.le ht1 (by norm_num)
    have ht34 : t ^ (-(3 / 4 : ℝ)) * t ≤ 1 := by
      have h1 : t ^ (-(3 / 4 : ℝ)) * t = t ^ (1 / 4 : ℝ) := by
        calc t ^ (-(3 / 4 : ℝ)) * t
            = t ^ (-(3 / 4 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (-(3 / 4 : ℝ) + 1) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (1 / 4 : ℝ) := by norm_num
      rw [h1]; exact Real.rpow_le_one ht0.le ht1 (by norm_num)
    have hminρ_nn : 0 ≤ (min 1 ρ) ^ (-α) := Real.rpow_nonneg (lt_min zero_lt_one hρ_pos).le _
    calc ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t
        ≤ ((min 1 ρ) ^ (-α) + A_r ^ α * t ^ (-(1 / 4 : ℝ)) +
            Real.exp (1 / 2) * C_out * A_r ^ α * t ^ (-(3 / 4 : ℝ))) * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht0.le
          exact add_le_add (add_le_add le_rfl hr₀_rpow) le_rfl
      _ = (min 1 ρ) ^ (-α) * t + A_r ^ α * (t ^ (-(1 / 4 : ℝ)) * t) +
            Real.exp (1 / 2) * C_out * A_r ^ α * (t ^ (-(3 / 4 : ℝ)) * t) := by ring
      _ ≤ (min 1 ρ) ^ (-α) * 1 + A_r ^ α * 1 + Real.exp (1 / 2) * C_out * A_r ^ α * 1 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht1 hminρ_nn)
            (mul_le_mul_of_nonneg_left ht14 (by positivity)))
            (mul_le_mul_of_nonneg_left ht34 (by positivity))
      _ = B_r := by dsimp only [B_r]; ring
  have hexp_t : t ^ (-(d : ℝ) / α) * Real.exp (-(lam * R / 16)) =
      Real.exp (-k_exp) * t := by
    have hlamR : lam * R / 16 = k_exp * (Real.log (1 / t) + 1) := by
      dsimp only [lam]; field_simp [hR_pos.ne']
    rw [hlamR, show -(k_exp * (Real.log (1 / t) + 1)) =
        -k_exp + -(k_exp * Real.log (1 / t)) by ring, Real.exp_add]
    have h2 : Real.exp (-(k_exp * Real.log (1 / t))) = t ^ k_exp := by
      rw [show -(k_exp * Real.log (1 / t)) = (-k_exp) * Real.log (1 / t) by ring,
        mul_comm, Real.exp_mul, Real.exp_log (div_pos zero_lt_one ht0), one_div,
        Real.rpow_neg (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, inv_inv]
    rw [h2]
    calc t ^ (-(d : ℝ) / α) * (Real.exp (-k_exp) * t ^ k_exp)
        = Real.exp (-k_exp) * (t ^ (-(d : ℝ) / α) * t ^ (1 + (d : ℝ) / α)) := by ring
      _ = Real.exp (-k_exp) * t ^ (-(d : ℝ) / α + (1 + (d : ℝ) / α)) := by
          rw [← Real.rpow_add ht0]
      _ = Real.exp (-k_exp) * t := by
          rw [show -(d : ℝ) / α + (1 + (d : ℝ) / α) = 1 by ring, Real.rpow_one]
  have hpre2 : 0 ≤ C_m * (Real.exp (-k_exp) * t) :=
    mul_nonneg hCm_pos.le (mul_nonneg (Real.exp_nonneg _) ht0.le)
  calc pCan hadm t x₀ y₀
      ≤ C_m * t ^ (-(d : ℝ) / α) *
          Real.exp (C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t - lam * R / 16) +
          t * M_tail := hAnn
    _ = C_m * (t ^ (-(d : ℝ) / α) * Real.exp (-(lam * R / 16))) *
          Real.exp (C_exp * (((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t)) + t * M_tail := by
        rw [sub_eq_add_neg, Real.exp_add,
          show C_exp * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t =
          C_exp * (((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t) by ring]; ring
    _ = C_m * (Real.exp (-k_exp) * t) *
          Real.exp (C_exp * (((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) * t)) + t * M_tail := by
        rw [hexp_t]
    _ ≤ C_m * (Real.exp (-k_exp) * t) * Real.exp (C_exp * B_r) + t * M_tail := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB_bd hCexp_pos.le)) hpre2) le_rfl
    _ = (C_m * Real.exp (C_exp * B_r - k_exp) + M_tail) * t := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

end SmallTimeOffDiag

end ProbabilityTheory
