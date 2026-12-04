module

public import PaperLib.Probability.JumpDirichletHeatKernel.DaviesTilting

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Whole-Space Davies Method for the Truncated Jump Semigroup

This module establishes exponentially tilted $L^1 \to L^2$ ultracontractivity for the truncated
jump semigroup $P_t^{(\rho)}$ and combines it with Meyer's Duhamel comparison
(`duhamel_wholeSpace_le_truncated`) to derive the master whole-space off-diagonal upper bound:
1. Exponentially tilted $L^1 \to L^2$ ultracontractivity
   (`exists_tilted_truncatedSemigroup_l1_to_l2`) via the Carlen–Kusuoka–Stroock dissipation bound
   (`neg_cks_tilt_le_neg_sub_sq_add`), the truncated Nash inequality
   (`exists_nashConst_truncatedJumpForm`), and `power_ode_decay_le`;
2. The master whole-space off-diagonal inequality (`exists_wholeSpace_master_davies_bound`)
   pairing opposite tilts $+\varphi$ and $-\varphi$ for the explicit bump
   $\varphi(x) = \frac{\lambda \|x_0 - y_0\|}{16} b_{x_0, \|x_0 - y_0\|}(x)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

private lemma lipschitzWith_of_diff_bound {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hφ : ∀ x h, |φ (x + h) - φ x| ≤ L * ‖h‖) :
    LipschitzWith L.toNNReal φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm]
  have h := hφ y (x - y)
  rwa [show y + (x - y) = x by abel] at h

private lemma lipschitzWith_exp_comp {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ Lφ : ℝ}
    (hLφ : 0 ≤ Lφ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖) :
    LipschitzWith (Lφ * Real.exp Mφ).toNNReal (fun x ↦ Real.exp (φ x)) := by
  have hL_nn : 0 ≤ Lφ * Real.exp Mφ := mul_nonneg hLφ (Real.exp_nonneg Mφ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hL_nn, dist_eq_norm]
  have hdiff : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
    have h := hφ_lip y (x - y)
    rwa [show y + (x - y) = x by abel] at h
  rcases eq_or_ne (φ x) (φ y) with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  · have hstep : ∀ u v : ℝ, u < v → |u| ≤ Mφ → |v| ≤ Mφ →
        |Real.exp v - Real.exp u| ≤ Real.exp Mφ * (v - u) := by
      intro u v huv hu hv
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv
        Real.continuous_exp.continuousOn (fun r _ ↦ Real.hasDerivAt_exp r)
      rw [eq_div_iff (sub_pos.mpr huv).ne'] at hslope
      rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr huv)), ← hslope]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hc.2.le.trans ((le_abs_self v).trans hv))) (sub_nonneg.mpr huv.le)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm]
      have h1 := hstep (φ x) (φ y) hlt (hφ_bdd x) (hφ_bdd y)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdiff
      calc |Real.exp (φ y) - Real.exp (φ x)| ≤ Real.exp Mφ * (φ y - φ x) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) := mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring
    · have h1 := hstep (φ y) (φ x) hgt (hφ_bdd y) (hφ_bdd x)
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
      calc |Real.exp (φ x) - Real.exp (φ y)| ≤ Real.exp Mφ * (φ x - φ y) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) := mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring

private lemma linearPMap_apply_eq_of_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} (h : ∀ᵐ x ∂(μ.restrict Set.univ), P x) : ∀ᵐ x ∂μ, P x := by
  rwa [Measure.restrict_univ] at h

private lemma integrable_inner_L2 {d : ℕ}
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (u : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (v : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
  have hu : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp u
  have hv : MemLp (v : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp v
  exact hu.integrable_mul hv

/-! ### 1. Tilted $L^1 \to L^2$ Davies Ultracontractivity -/

section TiltedL1ToL2

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma semigroup_clm_l1_to_l2_ode_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H) (W : H →L[ℝ] H)
    {a θ κ_ode t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ_ode) (ht : 0 < t)
    (h : Ts.domain)
    (hdiff : ∀ s ∈ Ioo 0 t,
      Real.exp (-a * s) *
          (2 * ⟪W (Ts.generator ⟨Ts.realOperator s h.1, by
              rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩),
            W (Ts.realOperator s h.1)⟫_ℝ -
          a * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫_ℝ) ≤
        -κ_ode * (Real.exp (-a * s) *
          ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫_ℝ) ^ (1 + θ)) :
    ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫_ℝ ≤
      Real.exp (a * t) * (θ * κ_ode * t) ^ (-1 / θ) := by
  let ψh : ℝ → ℝ := fun s ↦
    Real.exp (-a * s) * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫_ℝ
  have hcont : ContinuousOn ψh (Icc 0 t) := by
    have hS_cont : ContinuousOn (fun s ↦ W (Ts.realOperator s h.1)) (Icc 0 t) :=
      W.continuous.comp_continuousOn
        ((Ts.realOperator_continuousOn_Ici h.1).mono Icc_subset_Ici_self)
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-a * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hexp_cont.continuousOn.mul (hS_cont.inner hS_cont)
  have hnn : ∀ s ∈ Icc 0 t, 0 ≤ ψh s := fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) real_inner_self_nonneg
  have hderiv : ∀ s ∈ Ioo 0 t, ∃ dv, HasDerivAt ψh dv s ∧ dv ≤ -κ_ode * ψh s ^ (1 + θ) := by
    intro s hs
    have hd_u : HasDerivAt (fun r ↦ Ts.realOperator r h.1)
        (Ts.generator ⟨Ts.realOperator s h.1, by
          rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩) s :=
      (Ts.realOperator_hasDerivWithinAt_Ici h hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hd_Wu : HasDerivAt (fun r ↦ W (Ts.realOperator r h.1))
        (W (Ts.generator ⟨Ts.realOperator s h.1, by
          rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩)) s :=
      W.hasFDerivAt.comp_hasDerivAt s hd_u
    have hd_sq := hd_Wu.inner ℝ hd_Wu
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      simpa [mul_comm] using h1.exp
    have hd_all : HasDerivAt ψh
        (Real.exp (-a * s) *
          (2 * ⟪W (Ts.generator ⟨Ts.realOperator s h.1, by
              rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩),
            W (Ts.realOperator s h.1)⟫_ℝ -
          a * ⟪W (Ts.realOperator s h.1), W (Ts.realOperator s h.1)⟫_ℝ)) s := by
      refine (hd_exp.mul hd_sq).congr_deriv ?_
      have hcomm : ⟪W (Ts.realOperator s h.1), W (Ts.generator ⟨Ts.realOperator s h.1, by
            rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩)⟫_ℝ =
          ⟪W (Ts.generator ⟨Ts.realOperator s h.1, by
            rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩),
          W (Ts.realOperator s h.1)⟫_ℝ := real_inner_comm _ _
      rw [hcomm]; ring
    exact ⟨_, hd_all, hdiff s hs⟩
  have hdecay := power_ode_decay_le hθ hκ hcont hnn (fun s hs _ ↦ hderiv s hs) ht le_rfl
  have hψt : ⟪W (Ts.realOperator t h.1), W (Ts.realOperator t h.1)⟫_ℝ =
      Real.exp (a * t) * ψh t := by
    dsimp only [ψh]
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hψt]
  exact mul_le_mul_of_nonneg_left hdecay (Real.exp_nonneg _)

private lemma neg_truncatedJumpForm_davies_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {φ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ Lφ M_Γ : ℝ} (hLφ : 0 ≤ Lφ)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hM_Γ_bd : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (hv₀_mem2 : MemLp v₀ 2 volume)
    (hv₀_dom : v₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    -truncatedJumpForm β α ψ κ ρ v₀ (fun x ↦ Real.exp (φ x) * (Real.exp (φ x) * v₀ x)) ≤
      -truncatedJumpForm β α ψ κ ρ (fun x ↦ Real.exp (φ x) * v₀ x)
        (fun x ↦ Real.exp (φ x) * v₀ x) +
      M_Γ * ∫ x, (Real.exp (φ x) * v₀ x) ^ 2 := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hexp_lip := lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v₀ x
  obtain ⟨hu₀_mem2, hu₀_dom⟩ := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hv₀_mem2 hv₀_dom
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * u₀ x
  obtain ⟨_, hw₀_dom⟩ := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hu₀_mem2 hu₀_dom
  have hJ_nn : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 ≤ truncatedJumpKernel β α ψ κ ρ q.1 q.2 := fun q ↦
    truncatedJumpKernel_nonneg hψ hκ_has ρ q.1 q.2
  have hint_vw : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have hfull := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
      hψ hκ_has hv₀_dom hw₀_dom
    rw [Set.univ_prod_univ, integrableOn_univ] at hfull
    refine hfull.norm.mono'
      ((((hv₀_dom.1.comp measurable_fst).sub (hv₀_dom.1.comp measurable_snd)).mul
        ((hw₀_dom.1.comp measurable_fst).sub (hw₀_dom.1.comp measurable_snd))).mul
        (measurable_truncatedJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [w₀, u₀]
    simp_rw [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hJ_nn q),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
    exact mul_le_mul_of_nonneg_left
      (truncatedJumpKernel_le_full hψ hκ_has ρ q.1 q.2) (by positivity)
  have hint_uu : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have hfull := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
      hψ hκ_has hu₀_dom hu₀_dom
    rw [Set.univ_prod_univ, integrableOn_univ] at hfull
    refine hfull.norm.mono'
      ((((hu₀_dom.1.comp measurable_fst).sub (hu₀_dom.1.comp measurable_snd)).mul
        ((hu₀_dom.1.comp measurable_fst).sub (hu₀_dom.1.comp measurable_snd))).mul
        (measurable_truncatedJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [u₀]
    simp_rw [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hJ_nn q),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2)]
    exact mul_le_mul_of_nonneg_left
      (truncatedJumpKernel_le_full hψ hκ_has ρ q.1 q.2) (by positivity)
  have hgauge_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
      daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2) :=
    (continuous_daviesJumpGauge.measurable.comp
      (((lipschitzWith_of_diff_bound hLφ hφ_lip).continuous.measurable.comp
          measurable_fst).sub
        ((lipschitzWith_of_diff_bound hLφ hφ_lip).continuous.measurable.comp
          measurable_snd))).mul (measurable_truncatedJumpKernel hψ hκ_has ρ)
  have hslice_le : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ daviesJumpGauge (φ x - φ y) *
        truncatedJumpKernel β α ψ κ ρ x y) volume ∧
      ∫ y, daviesJumpGauge (φ x - φ y) * truncatedJumpKernel β α ψ κ ρ x y ≤ M_Γ := by
    intro x
    have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' {y | ‖x - y‖ ≤ ρ} =
        Metric.closedBall 0 ρ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_ofPred, Metric.mem_closedBall, dist_zero_right]
      rw [show x - (x + h) = -h by abel, norm_neg]
    have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ‖x - y‖ ≤ ρ} :=
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
    obtain ⟨L₃, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
    obtain ⟨_, _, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
    have hρ1 : 0 < ρ + 1 := by linarith
    have hb2_int := (hball2 hρ1).1.mono_set
      (Metric.closedBall_subset_ball (by linarith : ρ < ρ + 1))
    let Cg : ℝ := L₃ * (Real.exp (Lφ * ρ) * Lφ) ^ 2
    have hint_B : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h))
        (Metric.closedBall 0 ρ) volume := by
      have hmeas_J : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
          stableLikeJumpKernel β α ψ κ x (x + h)) := by
        have heq : (fun h ↦ stableLikeJumpKernel β α ψ κ x (x + h)) =
            fun h ↦ κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖ := by
          ext h; rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
        rw [heq]
        exact (hκ.measurable_uncurry.comp (measurable_const.prodMk
          (measurable_const.add measurable_id))).mul
          ((measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable)
      have hmeas_h : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
          daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h)) :=
        (continuous_daviesJumpGauge.measurable.comp
          (((lipschitzWith_of_diff_bound hLφ hφ_lip).continuous.measurable.comp
            (measurable_const.add measurable_id)).sub measurable_const)).mul hmeas_J
      refine (hb2_int.const_mul Cg).mono' hmeas_h.aestronglyMeasurable ?_
      refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (ae_of_all _ fun h hh ↦ ?_)
      have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
      have hJ_le : stableLikeJumpKernel β α ψ κ x (x + h) ≤
          L₃ * stableLikeRadialProfile β d α ψ ‖h‖ := by
        rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
        exact mul_le_mul_of_nonneg_right (hκ.le_upper _ _)
          (stableLikeRadialProfile_nonneg d α hψ ‖h‖)
      have hg_le : daviesJumpGauge (φ (x + h) - φ x) ≤
          (Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2 := by
        have h1 : daviesJumpGauge (φ (x + h) - φ x) ≤ (Real.exp (Lφ * ‖h‖) - 1) ^ 2 := by
          calc daviesJumpGauge (φ (x + h) - φ x)
              ≤ daviesJumpGauge (Lφ * ‖h‖) := daviesJumpGauge_mono_abs (by
                rw [abs_of_nonneg (mul_nonneg hLφ (norm_nonneg h))]; exact hφ_lip x h)
            _ = (Real.exp (Lφ * ‖h‖) - 1) ^ 2 := by
                rw [daviesJumpGauge_apply, abs_of_nonneg (mul_nonneg hLφ (norm_nonneg h))]
        have hexp_le : Real.exp (Lφ * ‖h‖) - 1 ≤ Real.exp (Lφ * ρ) * (Lφ * ‖h‖) := by
          let u := Lφ * ‖h‖
          have hu0 : 0 ≤ u := mul_nonneg hLφ (norm_nonneg h)
          have huρ : u ≤ Lφ * ρ := mul_le_mul_of_nonneg_left hhρ hLφ
          rcases eq_or_lt_of_le hu0 with h0 | hu_pos
          · dsimp only [u] at h0; rw [← h0]; simp
          · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu_pos
              Real.continuous_exp.continuousOn (fun r _ ↦ Real.hasDerivAt_exp r)
            rw [Real.exp_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
            have hce : Real.exp c ≤ Real.exp (Lφ * ρ) :=
              Real.exp_le_exp.mpr (hc.2.le.trans huρ)
            dsimp only [u] at hslope hu0 huρ
            nlinarith
        refine h1.trans ?_
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hLφ (norm_nonneg h)))) hexp_le 2
        linarith [show (Real.exp (Lφ * ρ) * (Lφ * ‖h‖)) ^ 2 =
          (Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2 by ring]
      rw [Real.norm_of_nonneg (mul_nonneg (daviesJumpGauge_nonneg _)
        (stableLikeJumpKernel_nonneg hψ hκ_has x (x + h))), Real.rpow_two]
      calc daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h)
          ≤ ((Real.exp (Lφ * ρ) * Lφ) ^ 2 * ‖h‖ ^ 2) *
              (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
            mul_le_mul hg_le hJ_le (stableLikeJumpKernel_nonneg hψ hκ_has _ _)
              (by positivity)
        _ = Cg * (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by
            dsimp only [Cg]; ring
    have hint_y_on : IntegrableOn (fun y ↦ daviesJumpGauge (φ x - φ y) *
        stableLikeJumpKernel β α ψ κ x y) {y | ‖x - y‖ ≤ ρ} volume := by
      rw [← hpre] at hint_B
      exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x)).mp
        (hint_B.congr_fun (fun h _ ↦ by
          dsimp only; rw [← daviesJumpGauge_neg (φ (x + h) - φ x)]
          congr 1; congr 1; ring)
        (by rw [hpre]; exact Metric.isClosed_closedBall.measurableSet))
    have hrew_y : (fun y ↦ daviesJumpGauge (φ x - φ y) *
        truncatedJumpKernel β α ψ κ ρ x y) =
        {y | ‖x - y‖ ≤ ρ}.indicator (fun y ↦ daviesJumpGauge (φ x - φ y) *
          stableLikeJumpKernel β α ψ κ x y) := by
      ext y; rw [truncatedJumpKernel_def]
      by_cases hy : ‖x - y‖ ≤ ρ <;> simp [hy]
    refine ⟨?_, ?_⟩
    · rw [hrew_y]; exact hint_y_on.integrable_indicator hmeas_set
    · rw [hrew_y, integral_indicator hmeas_set,
        ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x), hpre]
      have hcongr : ∫ h in Metric.closedBall 0 ρ,
          daviesJumpGauge (φ x - φ (x + h)) * stableLikeJumpKernel β α ψ κ x (x + h) =
          ∫ h in Metric.closedBall 0 ρ,
          daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) := by
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h _ ↦ ?_
        rw [← daviesJumpGauge_neg (φ (x + h) - φ x)]
        congr 1; congr 1; ring
      rw [hcongr]; exact hM_Γ_bd x
  have hint_G1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2)) (volume.prod volume) := by
    refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
    · exact ((hu₀_dom.1.comp measurable_fst).pow_const 2).mul hgauge_meas
        |>.aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ (hslice_le x).1.const_mul (u₀ x ^ 2)
    · have hu₀_sq : Integrable (fun x ↦ u₀ x ^ 2) volume := hu₀_mem2.integrable_sq
      refine (hu₀_sq.const_mul M_Γ).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((((hu₀_dom.1.comp measurable_fst).pow_const 2).mul
          hgauge_meas).norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      · have hnn_y : ∀ y, 0 ≤ u₀ x ^ 2 * (daviesJumpGauge (φ x - φ y) *
            truncatedJumpKernel β α ψ κ ρ x y) := fun y ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (daviesJumpGauge_nonneg _)
            (truncatedJumpKernel_nonneg hψ hκ_has ρ x y))
        have hnorm_eq : ∫ y, ‖u₀ x ^ 2 * (daviesJumpGauge (φ x - φ y) *
            truncatedJumpKernel β α ψ κ ρ x y)‖ =
            u₀ x ^ 2 * ∫ y, daviesJumpGauge (φ x - φ y) *
              truncatedJumpKernel β α ψ κ ρ x y := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hnn_y y))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          mul_comm M_Γ]
        exact mul_le_mul_of_nonneg_left (hslice_le x).2 (sq_nonneg _)
  have hint_G2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2)) (volume.prod volume) := by
    have hswap := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have h1 := hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2))
    have h2 := h1.mpr hint_G1
    exact h2.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_def, Prod.swap]
      rw [truncatedJumpKernel_symm hκ_has ρ q.2 q.1, ← daviesJumpGauge_neg (φ q.2 - φ q.1)]
      congr 2; congr 1; ring)
  have hG_bound : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
        (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)
        ∂(volume.prod volume) ≤ M_Γ * ∫ x, u₀ x ^ 2 := by
    have hG1_le : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) ≤
        M_Γ * ∫ x, u₀ x ^ 2 := by
      rw [integral_prod _ hint_G1, ← integral_const_mul]
      refine integral_mono_ae
        (hint_G1.integral_prod_left) (hu₀_mem2.integrable_sq.const_mul M_Γ)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul, mul_comm M_Γ]
      exact mul_le_mul_of_nonneg_left (hslice_le x).2 (sq_nonneg _)
    have hG2_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) =
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2) ∂(volume.prod volume) := by
      have hswap := Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only [Prod.swap]
      rw [truncatedJumpKernel_symm hκ_has ρ q.2 q.1, ← daviesJumpGauge_neg (φ q.2 - φ q.1)]
      congr 2; congr 1; ring
    have havg : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)) =
        fun q ↦ (1 / 2 : ℝ) * (u₀ q.1 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
            truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
          u₀ q.2 ^ 2 * (daviesJumpGauge (φ q.1 - φ q.2) *
            truncatedJumpKernel β α ψ κ ρ q.1 q.2)) := by
      ext q; ring
    rw [havg, integral_const_mul, integral_add hint_G1 hint_G2, hG2_eq]
    linarith
  have hint_Gavg : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
        (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) :=
    ((hint_G1.add hint_G2).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply]; ring)
  rw [truncatedJumpForm_def, truncatedJumpForm_def, ← integral_neg, ← integral_neg]
  have hint_vw_neg : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) := hint_vw.neg
  have hint_uu_neg : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      -((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      (volume.prod volume) := hint_uu.neg
  have hmono : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2)
      ∂(volume.prod volume) ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (-((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2))
      ∂(volume.prod volume) := by
    refine integral_mono_ae hint_vw_neg (hint_uu_neg.add hint_Gavg) (ae_of_all _ fun q ↦ ?_)
    have hv_eq : ∀ z, v₀ z = Real.exp (-φ z) * u₀ z := fun z ↦ by
      dsimp only [u₀]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hw_eq : ∀ z, w₀ z = Real.exp (φ z) * u₀ z := fun _ ↦ rfl
    have hpt := neg_cks_tilt_le_neg_sub_sq_add (u₀ q.1) (u₀ q.2) (φ q.1) (φ q.2)
    have hmul := mul_le_mul_of_nonneg_right hpt (hJ_nn q)
    have hL : -((v₀ q.1 - v₀ q.2) * (w₀ q.1 - w₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) =
        (-(Real.exp (-φ q.1) * u₀ q.1 - Real.exp (-φ q.2) * u₀ q.2) *
          (Real.exp (φ q.1) * u₀ q.1 - Real.exp (φ q.2) * u₀ q.2)) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by
      rw [hv_eq q.1, hv_eq q.2, hw_eq q.1, hw_eq q.2]; ring
    have hR : -((u₀ q.1 - u₀ q.2) * (u₀ q.1 - u₀ q.2) *
        truncatedJumpKernel β α ψ κ ρ q.1 q.2) +
        (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 *
          (daviesJumpGauge (φ q.1 - φ q.2) * truncatedJumpKernel β α ψ κ ρ q.1 q.2) =
        (-(u₀ q.1 - u₀ q.2) ^ 2 +
          (u₀ q.1 ^ 2 + u₀ q.2 ^ 2) / 2 * daviesJumpGauge (φ q.1 - φ q.2)) *
          truncatedJumpKernel β α ψ κ ρ q.1 q.2 := by ring
    linarith
  rw [integral_add hint_uu_neg hint_Gavg] at hmono
  linarith

private lemma tilted_truncated_ode_step (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {C_N : ℝ} (hCN_pos : 0 < C_N)
    (hNash : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      MemLp u 2 volume → Integrable u volume →
      (∫ x, u x ^ 2) ^ (1 + α / (d : ℝ)) ≤
        C_N * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u u +
          (min 1 ρ) ^ (-α) * ∫ x, u x ^ 2) * (∫ x, |u x|) ^ (2 * α / (d : ℝ)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ K₀ Lφ M₂ M_Γ M_L1 : ℝ}
    (hMφ : 0 ≤ Mφ) (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ) (hM₂ : 0 ≤ M₂)
    (hM_Γ : 0 ≤ M_Γ) (hM_L1 : 0 ≤ M_L1)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ) (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_Γ_bd : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    (hexp_cont : Continuous (fun x ↦ Real.exp (φ x)))
    (hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ)
    {t : ℝ} {h : (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.domain}
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    (hI₀_pos : 0 < ∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
    let W := mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd
    let a_ode : ℝ := 2 * (min 1 ρ) ^ (-α) + M_Γ
    let I_max : ℝ := Real.exp (M_L1 * t) *
      ∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
    let κ_ode : ℝ := 2 * C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ)))
    Real.exp (-a_ode * s) *
        (2 * ⟪W (Tρ.generator ⟨Tρ.realOperator s h.1, by
            rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩),
          W (Tρ.realOperator s h.1)⟫_ℝ -
        a_ode * ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫_ℝ) ≤
      -κ_ode * (Real.exp (-a_ode * s) *
        ⟪W (Tρ.realOperator s h.1), W (Tρ.realOperator s h.1)⟫_ℝ) ^ (1 + α / (d : ℝ)) := by
  intro Tρ W a_ode I_max κ_ode
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hθ_pos : 0 < α / (d : ℝ) := div_pos hα_pos hd_pos
  have hImax_pos : 0 < I_max := mul_pos (Real.exp_pos _) hI₀_pos
  have hκ_pos : 0 < κ_ode := by positivity
  have hexp_lip := lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  have hW_symm : ∀ u v : Lp ℝ 2 (volume.restrict Set.univ), ⟪W u, v⟫_ℝ = ⟪u, W v⟫_ℝ := by
    intro u v
    rw [L2.inner_def, L2.inner_def, setIntegral_univ, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd u,
      coeFn_mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd v] with x h1 h2
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2]; ring
  let v := Tρ.realOperator s h.1
  let u := W v
  have hv_mem : v ∈ (truncatedGenerator hsys hρ).domain := by
    rw [← truncatedSemigroup_generator hsys hρ, Tρ.generator_domain]
    exact Tρ.realOperator_mem_domain h.2
  have hv_memS :
      v ∈ (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator.domain :=
    by simpa only [truncatedGenerator_domain] using hv_mem
  have hv_dom : v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) :=
    (mem_semigroupFormDom_of_mem_generator (killedSemigroup_inner_comm hsys isOpen_univ)
      ⟨v, hv_memS⟩).1
  have hv_mem2 : MemLp (v : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp v
  let v₀ := hv_mem2.aestronglyMeasurable.mk (v : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv₀_meas : Measurable v₀ :=
    hv_mem2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hv_mem2.aestronglyMeasurable.ae_eq_mk.symm
  have hv₀_mem2 : MemLp v₀ 2 volume := hv_mem2.ae_eq hv₀_ae.symm
  have hv₀_dom := (semigroupFormDom_ambient_iff hsys hv₀_meas hv₀_ae).mp hv_dom
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * v₀ x
  have hu₀_pair := mem_nonlocalEuclideanDirichletDomain_mul_lip hsys.admissible
    (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hv₀_mem2 hv₀_dom
  have hu₀_mem2 : MemLp u₀ 2 volume := hu₀_pair.1
  have hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := hu₀_pair.2
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (φ x) * u₀ x
  have hw₀_dom : w₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    (mem_nonlocalEuclideanDirichletDomain_mul_lip hsys.admissible
      (Real.exp_nonneg Mφ) hexp_lip hexp_bdd hu₀_mem2 hu₀_dom).2
  have hu₀_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hv₀_ae,
      coeFn_mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd v] with x h1 h2
    dsimp only [u₀]; rw [h2, h1]
  have hw₀_ae : w₀ =ᵐ[volume] (W u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hu₀_ae,
      coeFn_mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd u] with x h1 h2
    dsimp only [w₀]; rw [h2, h1]
  have hWu_dom : W u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) :=
    (semigroupFormDom_ambient_iff hsys hw₀_dom.1 hw₀_ae).mpr hw₀_dom
  have hgen_eq : 2 * ⟪W (Tρ.generator ⟨v, by
      rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩), u⟫_ℝ =
      -truncatedJumpForm β α ψ κ ρ v₀ w₀ := by
    rw [hW_symm, linearPMap_apply_eq_of_eq (truncatedSemigroup_generator hsys hρ)
      (by rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2) hv_mem]
    have hform := inner_truncatedGenerator_eq_neg_half_truncatedJumpForm hsys hρ
      ⟨v, hv_mem⟩ hWu_dom hv₀_meas hw₀_dom.1 hv₀_ae hw₀_ae
    rw [hform]; ring
  have hsq_eq : ⟪u, u⟫_ℝ = ∫ x, u₀ x ^ 2 := by
    rw [L2.inner_def, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hu₀_ae] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have hcks : -truncatedJumpForm β α ψ κ ρ v₀ w₀ ≤
      -truncatedJumpForm β α ψ κ ρ u₀ u₀ + M_Γ * ⟪u, u⟫_ℝ := by
    rw [hsq_eq]
    exact neg_truncatedJumpForm_davies_le hsys.admissible hρ hLφ hφ_bdd hφ_lip hM_Γ_bd
      hv₀_mem2 hv₀_dom
  have hTs_exp := tilted_truncatedSemigroup_l1_growth hsys hρ hMφ hK₀
    hLφ hM₂ hM_L1 hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd hs.1.le hh_nn hh_int
  have hTs_exp_int := hTs_exp.1
  have hTs_exp_le := hTs_exp.2
  have hTs_nn := truncatedSemigroup_nonneg hsys hρ hs.1.le hh_nn
  have hu₀_int : Integrable u₀ volume :=
    hTs_exp_int.congr (hv₀_ae.symm.mono fun x hx ↦ by dsimp only [u₀]; rw [hx])
  have hu₀_abs_le : ∫ x, |u₀ x| ≤ I_max := by
    have h1 : ∫ x, |u₀ x| = ∫ x, Real.exp (φ x) * (v : _) x := by
      refine integral_congr_ae ?_
      filter_upwards [hv₀_ae, hTs_nn] with x h1 h2
      dsimp only [u₀]; rw [h1, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h2)]
    rw [h1]
    calc ∫ x, Real.exp (φ x) * (v : _) x
        ≤ Real.exp (M_L1 * s) *
            ∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := hTs_exp_le
      _ ≤ I_max :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hM_L1)) hI₀_pos.le
  have hNash_u := hNash u₀ hu₀_dom hu₀_mem2 hu₀_int
  have hI1_pow : (∫ x, |u₀ x|) ^ (2 * α / (d : ℝ)) ≤ I_max ^ (2 * α / (d : ℝ)) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hu₀_abs_le (by positivity)
  have hEs_nn : 0 ≤ (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
      (min 1 ρ) ^ (-α) * ∫ x, u₀ x ^ 2 := by
    have hE_nn := truncatedJumpForm_self_nonneg hψ hκ_has ρ u₀
    have hmin_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
    exact add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hmin_pos.le _)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hNash_I : ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)) ≤
      C_N * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
        (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ) * I_max ^ (2 * α / (d : ℝ)) := by
    rw [hsq_eq]
    exact hNash_u.trans (mul_le_mul_of_nonneg_left hI1_pow (mul_nonneg hCN_pos.le hEs_nn))
  have hEs_ge : C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)) ≤
      (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ + (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ := by
    have hprod_pos : 0 < C_N * I_max ^ (2 * α / (d : ℝ)) := by positivity
    have h1 : ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)) ≤
        (C_N * I_max ^ (2 * α / (d : ℝ))) *
          ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
            (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ) := hNash_I.trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hprod_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul] at h2
    refine le_trans ?_ h2
    rw [mul_inv, ← Real.rpow_neg hImax_pos.le]
  have ha_nn : 0 ≤ a_ode := by
    have hmin_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
    dsimp only [a_ode]
    exact add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hmin_pos.le _)) hM_Γ
  have hexp_ge : (Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ) ^ (1 + α / (d : ℝ)) ≤
      Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_nonneg _) real_inner_self_nonneg, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg real_inner_self_nonneg _)
    have h0 : 0 ≤ a_ode * s := mul_nonneg ha_nn hs.1.le
    exact Real.exp_le_exp.mpr (by nlinarith only [h0, hθ_pos])
  have hstep1 : 2 * ⟪W (Tρ.generator ⟨v, by
        rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩), u⟫_ℝ -
        a_ode * ⟪u, u⟫_ℝ ≤
      -2 * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
        (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ) := by
    rw [hgen_eq]; dsimp only [a_ode]
    exact (sub_le_sub_right hcks _).trans_eq (by ring)
  have halg : κ_ode * (Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ))) =
      2 * Real.exp (-a_ode * s) *
        (C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ))) := by
    dsimp only [κ_ode]; ring
  calc Real.exp (-a_ode * s) *
        (2 * ⟪W (Tρ.generator ⟨v, by
            rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩), u⟫_ℝ -
          a_ode * ⟪u, u⟫_ℝ)
      ≤ Real.exp (-a_ode * s) *
          (-2 * ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
            (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ)) :=
        mul_le_mul_of_nonneg_left hstep1 (Real.exp_nonneg _)
    _ = -(2 * Real.exp (-a_ode * s) *
          ((1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ u₀ +
            (min 1 ρ) ^ (-α) * ⟪u, u⟫_ℝ)) := by ring
    _ ≤ -(2 * Real.exp (-a_ode * s) *
          (C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ))) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hEs_ge
          (mul_nonneg zero_le_two (Real.exp_nonneg _)))
    _ = -(κ_ode * (Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ ^ (1 + α / (d : ℝ)))) := by rw [← halg]
    _ ≤ -(κ_ode * (Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ) ^ (1 + α / (d : ℝ))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hexp_ge hκ_pos.le)
    _ = -κ_ode * (Real.exp (-a_ode * s) * ⟪u, u⟫_ℝ) ^ (1 + α / (d : ℝ)) := by ring

/-- **Tilted $L^1 \to L^2$ Davies Bound for the Truncated Semigroup**:
There exists $C_0 > 0$ depending only on $(d, \alpha, \kappa)$ such that for any compactly
supported $C^2$-bounded test function $\varphi$ satisfying the truncated $L^1$-growth bound
$M_{L1}$ and Davies gauge bound $M_\Gamma$, and any nonnegative $g \in L^1 \cap L^2$,
$$\|e^\varphi P_t^{(\rho)} g\|_2^2 \le C_0\, t^{-d/\alpha}\,
  \exp\!\Bigl(\bigl(2(\min(1, \rho))^{-\alpha} + M_\Gamma + 2 M_{L1}\bigr) t\Bigr)
  \Bigl(\int e^\varphi g\Bigr)^2.$$ -/
theorem exists_tilted_truncatedSemigroup_l1_to_l2 (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C₀ > 0, ∀ {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
      {Mφ K₀ Lφ M₂ M_Γ M_L1 : ℝ}, 0 ≤ Mφ → 0 < K₀ → 0 ≤ Lφ → 0 ≤ M₂ → 0 ≤ M_Γ → 0 ≤ M_L1 →
      (∀ x, |φ x| ≤ Mφ) →
      (∀ x, K₀ ≤ ‖x‖ → φ x = 0) →
      (∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖) →
      (∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2) →
      (∀ x, ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ) →
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
        M_L1 * Real.exp (φ x)) →
      ∀ {t : ℝ}, 0 < t →
      ∀ {g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ) →
        Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        ∫ x, (Real.exp (φ x) *
            ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t g :
              EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
          C₀ * t ^ (-(d : ℝ) / α) *
            Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * t) *
            (∫ x, Real.exp (φ x) * (g : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨C_N, hCN_pos, hNash⟩ := exists_nashConst_truncatedJumpForm hsys.admissible
  let θ : ℝ := α / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos hα_pos hd_pos
  let C₀ : ℝ := (2 * θ / C_N) ^ (-1 / θ)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C₀, hC₀_pos, fun {ρ} hρ {φ} {Mφ K₀ Lφ M₂ M_Γ M_L1} hMφ hK₀ hLφ hM₂ hM_Γ hM_L1
    hφ_bdd hφ_supp hφ_lip hφ_c2 hM_Γ_bd hM_L1_bd {t} ht {g} hg_nn hg_int ↦ ?_⟩
  have hexp_lip := lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) := hexp_lip.continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let W := mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd
  have hW_sq : ∀ u : Lp ℝ 2 (volume.restrict Set.univ),
      ⟪W u, W u⟫_ℝ = ∫ x, (Real.exp (φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    intro u
    rw [L2.inner_def, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM hexp_cont.measurable (Real.exp_nonneg Mφ) hexp_bdd u]
      with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  rw [← hW_sq (Tρ.realOperator t g)]
  let a_ode : ℝ := 2 * (min 1 ρ) ^ (-α) + M_Γ
  -- Step 1: Prove on `Tρ.domain`.
  have hdom : ∀ (h : Tρ.domain),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) →
      Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ⟪W (Tρ.realOperator t h.1), W (Tρ.realOperator t h.1)⟫_ℝ ≤
        C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
          (∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    intro h hh_nn hh_int
    let I₀ : ℝ := ∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hI₀_nn : 0 ≤ I₀ := integral_nonneg_of_ae (hh_nn.mono fun x hx ↦
      mul_nonneg (Real.exp_nonneg _) hx)
    have hhe_int : Integrable (fun x ↦ Real.exp (φ x) * (h.1 : _) x) volume := by
      refine (hh_int.norm.const_mul (Real.exp Mφ)).mono'
        (hexp_cont.measurable.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
    rcases eq_or_lt_of_le hI₀_nn with hI₀_zero | hI₀_pos
    · have hh_zero : (fun x ↦ Real.exp (φ x) * (h.1 : _) x) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (hh_nn.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx) hhe_int).mp hI₀_zero.symm
      have hh_eq0 : h.1 = 0 := by
        refine Lp.ext ?_
        have h1 : (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 :=
          hh_zero.mono fun x hx ↦ by
            have hne : Real.exp (φ x) ≠ 0 := (Real.exp_pos _).ne'
            exact (mul_eq_zero.mp hx).resolve_left hne
        have hzero_rest : (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Set.univ] 0 := by
          simpa only [Measure.restrict_univ] using h1
        exact hzero_rest.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Set.univ)).symm
      rw [hh_eq0, map_zero, map_zero, inner_zero_left]
      positivity
    · let I_max : ℝ := Real.exp (M_L1 * t) * I₀
      have hImax_pos : 0 < I_max := mul_pos (Real.exp_pos _) hI₀_pos
      let κ_ode : ℝ := 2 * C_N⁻¹ * I_max ^ (-(2 * α / (d : ℝ)))
      have hκ_pos : 0 < κ_ode := by positivity
      have hdiff := fun s (hs : s ∈ Ioo 0 t) ↦
        tilted_truncated_ode_step hsys hρ hCN_pos (hNash hρ) hMφ hK₀ hLφ hM₂ hM_Γ hM_L1
          hφ_bdd hφ_supp hφ_lip hφ_c2 hM_Γ_bd hM_L1_bd hexp_cont hexp_bdd hh_nn hh_int
          hI₀_pos hs
      have hode := semigroup_clm_l1_to_l2_ode_abstract Tρ W hθ_pos hκ_pos ht h hdiff
      have hrhs : (θ * κ_ode * t) ^ (-1 / θ) = C₀ * t ^ (-(d : ℝ) / α) * I_max ^ 2 := by
        have hfac : θ * κ_ode * t = (2 * θ / C_N) * t * I_max ^ (-(2 * θ)) := by
          dsimp only [κ_ode, θ]
          rw [show 2 * α / (d : ℝ) = 2 * (α / (d : ℝ)) by ring]; ring
        rw [hfac, Real.mul_rpow (by positivity) (Real.rpow_nonneg hImax_pos.le _),
          Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul hImax_pos.le]
        have he1 : -1 / θ = -(d : ℝ) / α := by
          dsimp only [θ]; field_simp [hd_pos.ne', hα_pos.ne']
        have he2 : -(2 * θ) * (-1 / θ) = (2 : ℕ) := by
          push_cast; field_simp [hθ_pos.ne']
        rw [he2, Real.rpow_natCast, he1]
        dsimp only [C₀]; rw [he1]
      have hImax_sq : I_max ^ 2 = Real.exp (2 * M_L1 * t) * I₀ ^ 2 := by
        dsimp only [I_max]
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      calc ⟪W (Tρ.realOperator t h.1), W (Tρ.realOperator t h.1)⟫_ℝ
          ≤ Real.exp (a_ode * t) * (θ * κ_ode * t) ^ (-1 / θ) := hode
        _ = Real.exp (a_ode * t) * (C₀ * t ^ (-(d : ℝ) / α) *
              (Real.exp (2 * M_L1 * t) * I₀ ^ 2)) := by rw [hrhs, hImax_sq]
        _ = C₀ * t ^ (-(d : ℝ) / α) * (Real.exp (a_ode * t) * Real.exp (2 * M_L1 * t)) *
              I₀ ^ 2 := by ring
        _ = C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) * I₀ ^ 2 := by
            rw [← Real.exp_add]; congr 3; ring
  -- Step 2: Extend from `Tρ.domain` to all nonnegative `g ∈ L¹ ∩ L²` via `Tρ`-orbit averages.
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let gSeq : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun n ↦
    (1 / ε n) • ∫ s in Ioc 0 (ε n), Tρ.realOperator s g
  have hg_dom : ∀ n, gSeq n ∈ Tρ.domain := fun n ↦
    Tρ.domain.smul_mem (1 / ε n) (Tρ.integral_orbit_mem_domain g (ε n))
  have hg_lim : Tendsto gSeq atTop (nhds g) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (Tρ.tendsto_average_orbit_zero g).comp hε_tend
  have hw₀_mem2 : MemLp (fun x ↦ Real.exp (φ x) - 1) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hcont : Continuous (fun x ↦ Real.exp (φ x) - 1) := hexp_cont.sub continuous_const
    have hsupp : HasCompactSupport (fun x ↦ Real.exp (φ x) - 1) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K₀)
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hx (by dsimp only; rw [hφ_supp x hlt.le, Real.exp_zero, sub_self])
    exact hcont.memLp_of_hasCompactSupport hsupp
  let w₀Lp : Lp ℝ 2 (volume.restrict Set.univ) := hw₀_mem2.toLp (fun x ↦ Real.exp (φ x) - 1)
  have hw₀_ae : (fun x ↦ Real.exp (φ x) - 1) =ᵐ[volume]
      (w₀Lp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Filter.EventuallyEq.symm (ae_of_ae_restrict_univ hw₀_mem2.coeFn_toLp)
  have hexp_split : ∀ (u : Lp ℝ 2 (volume.restrict Set.univ)),
      Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∫ x, Real.exp (φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (∫ x, (u : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪u, w₀Lp⟫_ℝ := by
    intro u hu_int
    have h1 : ⟪u, w₀Lp⟫_ℝ = ∫ x, (Real.exp (φ x) - 1) * (u : _) x := by
      rw [L2.inner_def, setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hw₀_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    have hint_diff : Integrable (fun x ↦ (Real.exp (φ x) - 1) * (u : _) x) volume := by
      refine (integrable_inner_L2 u w₀Lp).congr ?_
      filter_upwards [hw₀_ae] with x hx
      rw [← hx, mul_comm]
    rw [h1, ← integral_add hu_int hint_diff]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hbound_n : ∀ n, ⟪W (Tρ.realOperator t (gSeq n)), W (Tρ.realOperator t (gSeq n))⟫_ℝ ≤
      C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g : _) x) + ⟪gSeq n, w₀Lp⟫_ℝ) ^ 2 := fun n ↦ by
    have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
    obtain ⟨h1, h2, h3⟩ := truncated_average_orbit_nonneg_l1 hsys hρ hε_pos hg_nn hg_int
    have hd := hdom ⟨gSeq n, hg_dom n⟩ h1 h2
    have hnn_int : 0 ≤ ∫ x, Real.exp (φ x) * (gSeq n : _) x :=
      integral_nonneg_of_ae (h1.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)
    have hle_int : ∫ x, Real.exp (φ x) * (gSeq n : _) x ≤ (∫ x, (g : _) x) + ⟪gSeq n, w₀Lp⟫_ℝ := by
      rw [hexp_split (gSeq n) h2]; linarith
    have hsq := pow_le_pow_left₀ hnn_int hle_int 2
    exact hd.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hLHS_lim : Tendsto (fun n ↦
      ⟪W (Tρ.realOperator t (gSeq n)), W (Tρ.realOperator t (gSeq n))⟫_ℝ) atTop
      (nhds ⟪W (Tρ.realOperator t g), W (Tρ.realOperator t g)⟫_ℝ) := by
    have hWT : Tendsto (fun n ↦ W (Tρ.realOperator t (gSeq n))) atTop
        (nhds (W (Tρ.realOperator t g))) :=
      (W.continuous.comp (Tρ.realOperator t).continuous).tendsto g |>.comp hg_lim
    exact hWT.inner hWT
  have hRHS_lim : Tendsto (fun n ↦
      C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g : _) x) + ⟪gSeq n, w₀Lp⟫_ℝ) ^ 2) atTop
      (nhds (C₀ * t ^ (-(d : ℝ) / α) * Real.exp ((a_ode + 2 * M_L1) * t) *
        ((∫ x, (g : _) x) + ⟪g, w₀Lp⟫_ℝ) ^ 2)) :=
    (((tendsto_const_nhds.add (hg_lim.inner tendsto_const_nhds)).pow 2).const_mul _)
  rw [← hexp_split g hg_int] at hRHS_lim
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hbound_n)

end TiltedL1ToL2

/-! ### 2. Master Whole-Space Davies Off-Diagonal Heat-Kernel Bound -/

section MasterDaviesBound

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Explicit compactly supported $C^2$ Davies test function
$\varphi(x) = \frac{\lambda R}{16}\, b_{x_0, R}(x)$ with $|\nabla \varphi| \lesssim \lambda$,
$\varphi \equiv \frac{\lambda R}{16}$ on $B(x_0, R/2)$, and $\varphi \equiv 0$ outside
$B(x_0, \frac{3}{4} R)$. -/
noncomputable def daviesBumpTest (x₀ : EuclideanSpace ℝ (Fin d)) (R lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam * R / 16) * unitQuinticBump x₀ R x

lemma daviesBumpTest_def (x₀ : EuclideanSpace ℝ (Fin d)) (R lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    daviesBumpTest x₀ R lam x = (lam * R / 16) * unitQuinticBump x₀ R x := rfl

lemma abs_daviesBumpTest_le {x₀ : EuclideanSpace ℝ (Fin d)} {R lam : ℝ}
    (hR : 0 < R) (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin d)) :
    |daviesBumpTest x₀ R lam x| ≤ lam * R / 16 := by
  rw [daviesBumpTest_def, abs_mul, abs_of_nonneg (by positivity)]
  calc lam * R / 16 * |unitQuinticBump x₀ R x|
      ≤ lam * R / 16 * 1 := mul_le_mul_of_nonneg_left (abs_unitQuinticBump_le_one x₀ R x)
        (by positivity)
    _ = lam * R / 16 := mul_one _

lemma daviesBumpTest_diff_bounds {x₀ : EuclideanSpace ℝ (Fin d)} {R lam : ℝ}
    (hR : 0 < R) (hlam : 0 ≤ lam) (x h : EuclideanSpace ℝ (Fin d)) :
    |daviesBumpTest x₀ R lam (x + h) - daviesBumpTest x₀ R lam x| ≤ lam * ‖h‖ ∧
      |daviesBumpTest x₀ R lam (x + h) + daviesBumpTest x₀ R lam (x - h) -
          2 * daviesBumpTest x₀ R lam x| ≤ (122 * lam / R) * ‖h‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := unitQuinticBump_diff_bounds x₀ hR x h
  constructor
  · rw [daviesBumpTest_def, daviesBumpTest_def, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    calc lam * R / 16 * |unitQuinticBump x₀ R (x + h) - unitQuinticBump x₀ R x|
        ≤ lam * R / 16 * (16 / R * ‖h‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = lam * ‖h‖ := by field_simp [hR.ne']
  · rw [daviesBumpTest_def, daviesBumpTest_def, daviesBumpTest_def]
    have hfac : lam * R / 16 * unitQuinticBump x₀ R (x + h) +
        lam * R / 16 * unitQuinticBump x₀ R (x - h) -
        2 * (lam * R / 16 * unitQuinticBump x₀ R x) =
        lam * R / 16 * (unitQuinticBump x₀ R (x + h) + unitQuinticBump x₀ R (x - h) -
          2 * unitQuinticBump x₀ R x) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    calc lam * R / 16 * |unitQuinticBump x₀ R (x + h) + unitQuinticBump x₀ R (x - h) -
            2 * unitQuinticBump x₀ R x|
        ≤ lam * R / 16 * (1952 / R ^ 2 * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 122 * lam / R * ‖h‖ ^ 2 := by field_simp [hR.ne']; ring

private lemma inner_le_sqrt_mul_sqrt_weighted
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ : ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪u, v⟫_ℝ ≤
      Real.sqrt (∫ x, (Real.exp (-φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
      Real.sqrt (∫ x, (Real.exp (φ x) * (v : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) := by
  have hpos_cont : Continuous (fun x ↦ Real.exp (φ x)) := Real.continuous_exp.comp hφ_cont
  have hneg_cont : Continuous (fun x ↦ Real.exp (-φ x)) := Real.continuous_exp.comp hφ_cont.neg
  have he_pos_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have he_neg_bdd : ∀ x, |Real.exp (-φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hφ_bdd x))
  let Wp := mulWeightCLM hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd
  let Wn := mulWeightCLM hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd
  have hcancel : ⟪u, v⟫_ℝ = ⟪Wn u, Wp v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, setIntegral_univ, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd u,
      coeFn_mulWeightCLM hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd v] with x h1 h2
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2]
    have hexp1 : Real.exp (φ x) * Real.exp (-φ x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (v : EuclideanSpace ℝ (Fin d) → ℝ) x * (u : EuclideanSpace ℝ (Fin d) → ℝ) x
        = (Real.exp (φ x) * Real.exp (-φ x)) *
            ((v : EuclideanSpace ℝ (Fin d) → ℝ) x * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
          rw [hexp1, one_mul]
      _ = Real.exp (φ x) * (v : EuclideanSpace ℝ (Fin d) → ℝ) x *
            (Real.exp (-φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) := by ring
  have hWn_sq : ‖Wn u‖ ^ 2 =
      ∫ x, (Real.exp (-φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM hneg_cont.measurable (Real.exp_nonneg Mφ) he_neg_bdd u]
      with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have hWp_sq : ‖Wp v‖ ^ 2 =
      ∫ x, (Real.exp (φ x) * (v : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM hpos_cont.measurable (Real.exp_nonneg Mφ) he_pos_bdd v]
      with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  calc ⟪u, v⟫_ℝ = ⟪Wn u, Wp v⟫_ℝ := hcancel
    _ ≤ ‖Wn u‖ * ‖Wp v‖ := real_inner_le_norm (Wn u) (Wp v)
    _ = Real.sqrt (‖Wn u‖ ^ 2) * Real.sqrt (‖Wp v‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (∫ x, (Real.exp (-φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) *
        Real.sqrt (∫ x, (Real.exp (φ x) * (v : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) := by
        rw [hWn_sq, hWp_sq]

private lemma davies_gauge_bound_of_lip (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam M_Γ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ lam * ‖h‖)
    (hM_Γ_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (φ (x + h) - φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ := by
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
        (((lipschitzWith_of_diff_bound hlam hφ_lip).continuous.measurable.comp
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

private lemma integral_exp_neg_daviesBumpTest_ball {x₀ : EuclideanSpace ℝ (Fin d)}
    {R lam r : ℝ} (hR : 0 < R) (hr : r < R / 4) :
    ∫ x, Real.exp (-daviesBumpTest x₀ R lam x) *
        (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x =
      Real.exp (-(lam * R / 16)) * volume.real (Metric.ball x₀ r) := by
  have h1 : ∫ x, Real.exp (-daviesBumpTest x₀ R lam x) *
      (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ _x in Metric.ball x₀ r, Real.exp (-(lam * R / 16)) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ballIndicatorLp x₀ r] with x hx
    rw [hx]
    by_cases hxB : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, mul_one]
      have hdist : ‖x - x₀‖ ≤ R / 2 := by
        have := Metric.mem_ball.mp hxB; rw [dist_eq_norm] at this; linarith
      rw [daviesBumpTest_def, unitQuinticBump_eq_one_of_norm_le hR hdist, mul_one]
    · simp [hxB]
  rw [h1, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_exp_daviesBumpTest_ball_far {x₀ y₀ : EuclideanSpace ℝ (Fin d)}
    {lam r : ℝ} (hne : x₀ ≠ y₀) (hr : r < ‖x₀ - y₀‖ / 4) :
    ∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        (ballIndicatorLp y₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x =
      volume.real (Metric.ball y₀ r) := by
  have hR : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 : ∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
      (ballIndicatorLp y₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ _x in Metric.ball y₀ r, (1 : ℝ) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ballIndicatorLp y₀ r] with x hx
    rw [hx]
    by_cases hxB : x ∈ Metric.ball y₀ r
    · rw [Set.indicator_of_mem hxB, mul_one]
      have hdist : (3 / 4 : ℝ) * ‖x₀ - y₀‖ ≤ ‖x - x₀‖ := by
        have hy : ‖x - y₀‖ < ‖x₀ - y₀‖ / 4 := by
          have := Metric.mem_ball.mp hxB; rw [dist_eq_norm] at this; linarith
        have htri := norm_add_le (x - x₀) (y₀ - x)
        rw [show (x - x₀) + (y₀ - x) = -(x₀ - y₀) by abel, norm_neg,
          show y₀ - x = -(x - y₀) by abel, norm_neg] at htri
        linarith
      rw [daviesBumpTest_def, unitQuinticBump_eq_zero_of_le_norm hR hdist, mul_zero,
        Real.exp_zero]
    · simp [hxB]
  rw [h1, setIntegral_const, smul_eq_mul, mul_one]

private lemma davies_bilinear_ball_step (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t ρ lam M_Γ M_L1 M_tail C₀ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hlam : 0 ≤ lam) (hM_tail : 0 ≤ M_tail) (hC₀_pos : 0 < C₀)
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hne : x₀ ≠ y₀)
    (htail : ∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
      stableLikeJumpKernel β α ψ κ x y ≤ M_tail)
    {r : ℝ} (hr : r < ‖x₀ - y₀‖ / 4)
    (hneg_l2 : ∫ x, (Real.exp (-daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator (t / 2)
          (ballIndicatorLp x₀ r) : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
      C₀ * (t / 2) ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) *
        (∫ x, Real.exp (-daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
          (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
    (hpos_l2 : ∫ x, (Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
        ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator (t / 2)
          (ballIndicatorLp y₀ r) : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
      C₀ * (t / 2) ^ (-(d : ℝ) / α) *
        Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) *
        (∫ x, Real.exp (daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) *
          (ballIndicatorLp y₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) :
    ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t
        (ballIndicatorLp x₀ r), ballIndicatorLp y₀ r⟫_ℝ ≤
      (C₀ * (2 : ℝ) ^ ((d : ℝ) / α) * t ^ (-(d : ℝ) / α) *
          Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t -
            lam * ‖x₀ - y₀‖ / 16) + t * M_tail) *
        volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := by
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  have hR_pos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let R : ℝ := ‖x₀ - y₀‖
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  let Mφ : ℝ := lam * R / 16
  let C : ℝ := C₀ * (2 : ℝ) ^ ((d : ℝ) / α)
  let f := ballIndicatorLp x₀ r
  let g := ballIndicatorLp y₀ r
  let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  have hduh := duhamel_wholeSpace_le_truncated hsys hρ hM_tail htail ht.le
    (ballIndicatorLp_nonneg x₀ r) (ballIndicatorLp_nonneg y₀ r)
    (integrable_ballIndicatorLp x₀ r) (integrable_ballIndicatorLp y₀ r)
  rw [integral_ballIndicatorLp, integral_ballIndicatorLp] at hduh
  have hhalf : 0 < t / 2 := half_pos ht
  have hsplit : ⟪Tρ.realOperator t f, g⟫_ℝ =
      ⟪Tρ.realOperator (t / 2) f, Tρ.realOperator (t / 2) g⟫_ℝ := by
    have hadd : t = t / 2 + t / 2 := by ring
    conv_lhs =>
      rw [hadd, Tρ.realOperator_add (t / 2) (t / 2) hhalf.le hhalf.le,
        ContinuousLinearMap.comp_apply]
    exact truncatedSemigroup_inner_comm hsys hρ hhalf.le (Tρ.realOperator (t / 2) f) g
  have hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ lam * ‖h‖ :=
    fun x h ↦ (daviesBumpTest_diff_bounds hR_pos hlam x h).1
  have hcs := inner_le_sqrt_mul_sqrt_weighted (lipschitzWith_of_diff_bound hlam hφ_lip).continuous
    (abs_daviesBumpTest_le hR_pos hlam) (Tρ.realOperator (t / 2) f) (Tρ.realOperator (t / 2) g)
  let K_fac : ℝ := C * t ^ (-(d : ℝ) / α) *
    Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t)
  have hK_nn : 0 ≤ K_fac := by positivity
  have hK_eq : C₀ * (t / 2) ^ (-(d : ℝ) / α) *
      Real.exp ((2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2)) = K_fac := by
    have hdiv : (t / 2) ^ (-(d : ℝ) / α) = t ^ (-(d : ℝ) / α) * (2 : ℝ) ^ ((d : ℝ) / α) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(-(d : ℝ) / α) = (d : ℝ) / α by ring]
    rw [hdiv, show (2 * (min 1 ρ) ^ (-α) + M_Γ + 2 * M_L1) * (t / 2) =
      ((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t by ring]
    dsimp only [K_fac, C]; ring
  have hf_int_eq := integral_exp_neg_daviesBumpTest_ball (x₀ := x₀) (lam := lam) hR_pos hr
  have hg_int_eq := integral_exp_daviesBumpTest_ball_far (x₀ := x₀) (y₀ := y₀) (lam := lam) hne hr
  have hneg_l2' : ∫ x, (Real.exp (-φ x) * (Tρ.realOperator (t / 2) f : _) x) ^ 2 ≤
      K_fac * (Real.exp (-Mφ) * volume.real (Metric.ball x₀ r)) ^ 2 :=
    hneg_l2.trans_eq (by rw [hK_eq, hf_int_eq])
  have hpos_l2' : ∫ x, (Real.exp (φ x) * (Tρ.realOperator (t / 2) g : _) x) ^ 2 ≤
      K_fac * volume.real (Metric.ball y₀ r) ^ 2 :=
    hpos_l2.trans_eq (by rw [hK_eq, hg_int_eq])
  have hsf : Real.sqrt (∫ x, (Real.exp (-φ x) * (Tρ.realOperator (t / 2) f : _) x) ^ 2) ≤
      Real.sqrt K_fac * (Real.exp (-Mφ) * volume.real (Metric.ball x₀ r)) := by
    refine (Real.sqrt_le_sqrt hneg_l2').trans_eq ?_
    rw [Real.sqrt_mul hK_nn, Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
  have hsg : Real.sqrt (∫ x, (Real.exp (φ x) * (Tρ.realOperator (t / 2) g : _) x) ^ 2) ≤
      Real.sqrt K_fac * volume.real (Metric.ball y₀ r) := by
    refine (Real.sqrt_le_sqrt hpos_l2').trans_eq ?_
    rw [Real.sqrt_mul hK_nn, Real.sqrt_sq measureReal_nonneg]
  have hT_bound : ⟪Tρ.realOperator t f, g⟫_ℝ ≤
      K_fac * Real.exp (-Mφ) * volume.real (Metric.ball x₀ r) *
        volume.real (Metric.ball y₀ r) := by
    rw [hsplit]
    calc ⟪Tρ.realOperator (t / 2) f, Tρ.realOperator (t / 2) g⟫_ℝ
        ≤ (Real.sqrt K_fac * (Real.exp (-Mφ) * volume.real (Metric.ball x₀ r))) *
            (Real.sqrt K_fac * volume.real (Metric.ball y₀ r)) :=
          hcs.trans (mul_le_mul hsf hsg (Real.sqrt_nonneg _) (by positivity))
      _ = (Real.sqrt K_fac * Real.sqrt K_fac) * Real.exp (-Mφ) *
            volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := by ring
      _ = K_fac * Real.exp (-Mφ) * volume.real (Metric.ball x₀ r) *
            volume.real (Metric.ball y₀ r) := by rw [Real.mul_self_sqrt hK_nn]
  have hcomb : K_fac * Real.exp (-Mφ) =
      C * t ^ (-(d : ℝ) / α) *
        Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t - lam * R / 16) := by
    dsimp only [K_fac, Mφ]
    rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  calc ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t f, g⟫_ℝ
      ≤ ⟪Tρ.realOperator t f, g⟫_ℝ +
          t * M_tail * volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := hduh
    _ ≤ (K_fac * Real.exp (-Mφ) + t * M_tail) *
          volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) :=
        (add_le_add hT_bound le_rfl).trans_eq (by ring)
    _ = (C * t ^ (-(d : ℝ) / α) *
          Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t - lam * R / 16) +
          t * M_tail) *
          volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := by rw [hcomb]

/-- **Master Whole-Space Davies Off-Diagonal Heat-Kernel Upper Bound**:
There exists $C > 0$ depending only on $(d, \alpha, \kappa)$ such that for all $t > 0$,
$\rho > 0$, $\lambda \ge 0$, distinct $x_0 \ne y_0$, tail kernel bound $M_{\mathrm{tail}}$,
gauge bound $M_\Gamma$, and signed truncated-generator bound $M_{L1}$,
$$p(t, x_0, y_0) \le C\, t^{-d/\alpha}\,
  \exp\!\Bigl(\bigl((\min(1, \rho))^{-\alpha} + \tfrac{1}{2} M_\Gamma + M_{L1}\bigr) t
    - \frac{\lambda \|x_0 - y_0\|}{16}\Bigr) + t\, M_{\mathrm{tail}}.$$ -/
theorem exists_wholeSpace_master_davies_bound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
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
      p t x₀ y₀ ≤
        C * t ^ (-(d : ℝ) / α) *
          Real.exp (((min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M_Γ + M_L1) * t -
            lam * ‖x₀ - y₀‖ / 16) + t * M_tail := by
  obtain ⟨C₀, hC₀_pos, hl2⟩ := exists_tilted_truncatedSemigroup_l1_to_l2 hsys
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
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
    davies_gauge_bound_of_lip hsys.admissible hρ hlam hφ_lip hM_Γ_bd
  have hgauge_neg : ∀ x, ∫ h in Metric.closedBall 0 ρ,
      daviesJumpGauge (-φ (x + h) - -φ x) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M_Γ := by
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
  refine pointwise_le_of_bilinear_ball_bound hsys ht (show 0 < R / 4 by positivity) fun r hr ↦ ?_
  have hneg_l2 := hl2 (φ := fun x ↦ -φ x) hρ hMφ_nn hK₀_pos hlam hM₂_nn hM_Γ hM_L1
    (fun x ↦ by rw [abs_neg]; exact hφ_bdd x)
    (fun x hx ↦ by rw [hφ_supp x hx, neg_zero])
    (fun x h ↦ by
      have : -φ (x + h) - -φ x = -(φ (x + h) - φ x) := by ring
      rw [this, abs_neg]; exact hφ_lip x h)
    (fun x h ↦ by
      have : -φ (x + h) + -φ (x - h) - 2 * -φ x = -(φ (x + h) + φ (x - h) - 2 * φ x) := by ring
      rw [this, abs_neg]; exact hφ_c2 x h)
    hgauge_neg hneg_gen hhalf (ballIndicatorLp_nonneg x₀ r) (integrable_ballIndicatorLp x₀ r)
  have hpos_l2 := hl2 (φ := φ) hρ hMφ_nn hK₀_pos hlam hM₂_nn hM_Γ hM_L1
    hφ_bdd hφ_supp hφ_lip hφ_c2 hgauge_pos hpos_gen
    hhalf (ballIndicatorLp_nonneg y₀ r) (integrable_ballIndicatorLp y₀ r)
  exact davies_bilinear_ball_step hsys ht hρ hlam hM_tail hC₀_pos hne htail hr.2 hneg_l2 hpos_l2

end MasterDaviesBound

end ProbabilityTheory
