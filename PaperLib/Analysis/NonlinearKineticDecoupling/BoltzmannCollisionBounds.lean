module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Collision-Frequency Bounds and Renormalized Damped Gain Domination

Defines the unregularized Boltzmann collision frequency
$L(g)(v) = \int_{\mathbb{R}^d} A(v - v_*) g(v_*)\,dv_*$, establishes its nonnegativity,
factorization $Q^-(g, g)(v) = g(v) L(g)(v)$, pointwise domination of the damped collision
frequency $\widetilde{L}_n(g) \le L(g)$, joint measurability, and velocity-ball $L^1$ estimates
with almost-everywhere inner integrability, together with the velocity-ball $L^1$ domination
bound for the renormalized damped gain operator $\widetilde{Q}_n^+(g)/(1 + \delta g)$ by the
second velocity moment and damped entropy dissipation.

## Main declarations

- `MeasureTheory.ofReal_integral_le_lintegral_ofReal`: upper bound of `ENNReal.ofReal` of a
  nonnegative Bochner integral by the corresponding `lintegral`.
- `MeasureTheory.boltzmannLossFreq`, `MeasureTheory.boltzmannLossFreq_apply`,
  `MeasureTheory.boltzmannLossFreq_nonneg`, `MeasureTheory.boltzmannLossOp_eq_mul_lossFreq`,
  `MeasureTheory.dampedCollisionLossFreq_le_boltzmannLossFreq`,
  `MeasureTheory.measurable_boltzmannLossFreq_param`,
  `MeasureTheory.integrableOn_boltzmannLossFreq_ball`.
- `MeasureTheory.dampedGain_div_ball_integral_bound`: velocity-ball $L^1$ integrability and
  domination bound for $\widetilde{Q}_n^+(g)/(1 + \delta g)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Collision Frequency and Renormalized Gain Estimates -/

section CollisionBallBounds

/-- Nonnegative integral bounded by the corresponding `lintegral` (even without integrability). -/
lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- Unregularized Boltzmann collision frequency
$L(g)(v) = \int_{\mathbb{R}^d} A(v - v_*) g(v_*)\,dv_*$. -/
noncomputable def boltzmannLossFreq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar

@[simp] lemma boltzmannLossFreq_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannLossFreq B g v = ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar := rfl

/-- Nonnegativity $L(g)(v) \ge 0$ of the unregularized collision frequency for nonnegative $g$. -/
lemma boltzmannLossFreq_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ v, 0 ≤ g v) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ boltzmannLossFreq B g v :=
  integral_nonneg fun vStar ↦ mul_nonneg (hB.angularIntegral_nonneg _) (hg vStar)

/-- Factorization $Q^-(g, g)(v) = g(v) L(g)(v)$ of the Boltzmann loss operator. -/
lemma boltzmannLossOp_eq_mul_lossFreq {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannLossOp B g v = g v * boltzmannLossFreq B g v := rfl

/-- Pointwise dominance of damped collision frequency by the unregularized frequency
$\widetilde{L}_n(g)(v) \le L(g)(v)$ whenever the inner loss integrand is integrable. -/
lemma dampedCollisionLossFreq_le_boltzmannLossFreq {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (v : EuclideanSpace ℝ (Fin d))
    (hL_int : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * g vStar) volume) :
    dampedCollisionLossFreq B n g v ≤ boltzmannLossFreq B g v := by
  let E := EuclideanSpace ℝ (Fin d)
  have hshift : ∀ᵐ vStar : E ∂volume, Integrable (B (v - vStar)) (sphereSurfaceMeasure d) := by
    have h1 := (measurePreserving_sub_right (volume : Measure E) v).quasiMeasurePreserving.ae
      hB.ae_integrable
    refine h1.mono fun vStar hv ↦ hv.congr ?_
    refine (ae_norm_eq_one_sphereSurfaceMeasure (d := d)).mono fun ω hω ↦ ?_
    have hneg : vStar - v = -(v - vStar) := by abel
    exact hB.2.2.1 (vStar - v) (v - vStar) ω ω hω hω (by rw [hneg, norm_neg])
      (by rw [hneg, inner_neg_left, abs_neg])
  have hpost1 : Continuous (fun q : E × E ↦ elasticPostVel v q.1 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hpost2 : Continuous (fun q : E × E ↦ elasticPostVelStar v q.1 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hm_prod : Measurable (fun q : E × E ↦
      truncBoltzmannKernel B n (v - q.1) q.2 * g q.1 /
        dampedCollisionDenom n (g (elasticPostVel v q.1 q.2))
          (g (elasticPostVelStar v q.1 q.2)) (g v) (g q.1)) := by
    have hg1 := hg.comp hpost1.measurable
    have hg2 := hg.comp hpost2.measurable
    have hgvs : Measurable (fun q : E × E ↦ g q.1) := hg.comp measurable_fst
    have hD : Measurable (fun q : E × E ↦ dampedCollisionDenom n
        (g (elasticPostVel v q.1 q.2)) (g (elasticPostVelStar v q.1 q.2)) (g v) (g q.1)) := by
      simp only [dampedCollisionDenom_apply]
      exact measurable_const.add (measurable_const.mul
        (((((hg1.add hg2).add measurable_const).add hgvs).add
          (hg1.mul hg2)).add (measurable_const.mul hgvs)))
    exact ((measurable_truncBoltzmannKernel_comp hB.measurable n
      (measurable_const.sub measurable_fst) measurable_snd).mul hgvs).div hD
  have houter_meas : Measurable (fun vStar : E ↦
      ∫ ω, truncBoltzmannKernel B n (v - vStar) ω * g vStar /
        dampedCollisionDenom n (g (elasticPostVel v vStar ω))
          (g (elasticPostVelStar v vStar ω)) (g v) (g vStar) ∂sphereSurfaceMeasure d) :=
    hm_prod.stronglyMeasurable.integral_prod_right.measurable
  have hpt_ae : ∀ᵐ vStar : E ∂volume,
      (∫ ω, truncBoltzmannKernel B n (v - vStar) ω * g vStar /
          dampedCollisionDenom n (g (elasticPostVel v vStar ω))
            (g (elasticPostVelStar v vStar ω)) (g v) (g vStar) ∂sphereSurfaceMeasure d) ≤
        boltzmannAngularIntegral B (v - vStar) * g vStar := by
    refine hshift.mono fun vStar hBi ↦ ?_
    have hinner_le : ∀ ω : E,
        truncBoltzmannKernel B n (v - vStar) ω * g vStar /
          dampedCollisionDenom n (g (elasticPostVel v vStar ω))
            (g (elasticPostVelStar v vStar ω)) (g v) (g vStar) ≤
          B (v - vStar) ω * g vStar := fun ω ↦ by
      have hK_nn := truncBoltzmannKernel_nonneg hB.nonneg n (v - vStar) ω
      have hD_ge : 1 ≤ dampedCollisionDenom n (g (elasticPostVel v vStar ω))
          (g (elasticPostVelStar v vStar ω)) (g v) (g vStar) :=
        one_le_dampedCollisionDenom n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
      exact (div_le_self (mul_nonneg hK_nn (hg_nn vStar)) hD_ge).trans
        (mul_le_mul_of_nonneg_right (truncBoltzmannKernel_le hB.nonneg n _ _) (hg_nn vStar))
    have hLHS_i : Integrable (fun ω : E ↦
        truncBoltzmannKernel B n (v - vStar) ω * g vStar /
          dampedCollisionDenom n (g (elasticPostVel v vStar ω))
            (g (elasticPostVelStar v vStar ω)) (g v) (g vStar)) (sphereSurfaceMeasure d) :=
      (hBi.mul_const (g vStar)).mono'
        (hm_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg
            (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _))
            (dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le)]
          exact hinner_le ω)
    rw [boltzmannAngularIntegral_apply, ← integral_mul_const]
    exact integral_mono hLHS_i (hBi.mul_const (g vStar)) hinner_le
  have hLHS_outer : Integrable (fun vStar : E ↦
      ∫ ω, truncBoltzmannKernel B n (v - vStar) ω * g vStar /
        dampedCollisionDenom n (g (elasticPostVel v vStar ω))
          (g (elasticPostVelStar v vStar ω)) (g v) (g vStar) ∂sphereSurfaceMeasure d) volume :=
    hL_int.mono' houter_meas.aestronglyMeasurable (hpt_ae.mono fun vStar hvStar ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ div_nonneg
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _) (hg_nn _))
        (dampedCollisionDenom_pos n (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le)]
      exact hvStar)
  rw [dampedCollisionLossFreq_apply, boltzmannLossFreq_apply]
  exact integral_mono_ae hLHS_outer hL_int hpt_ae

/-- Joint measurability of $(z, v) \mapsto L(g(z))(v)$ for jointly measurable $g$. -/
lemma measurable_boltzmannLossFreq_param {d : ℕ} {α : Type*} [MeasurableSpace α]
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {g : α → EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ boltzmannLossFreq B (g p.1) p.2) := by
  have hA : Measurable (boltzmannAngularIntegral B) :=
    hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hI : Measurable (Function.uncurry fun (p : α × EuclideanSpace ℝ (Fin d))
      (vStar : EuclideanSpace ℝ (Fin d)) ↦
      boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar) :=
    (hA.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hI.stronglyMeasurable.integral_prod_right.measurable

/-- Velocity-ball $L^1$ bound on $L(g)(v)$ in terms of mass and second velocity moment of $g$,
including almost-everywhere inner integrability. -/
lemma integrableOn_boltzmannLossFreq_ball {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {R C_A : ℝ}
    (hC_A : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ C_A * (1 + ‖vStar‖ ^ 2))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x v, 0 ≤ g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        boltzmannLossFreq B (g p.1) p.2)
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume ∧
    (∫ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannLossFreq B (g p.1) p.2) ≤
      C_A * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * g p.1 p.2 ∧
    (∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
      Integrable (fun vStar ↦ boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar) volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall (0 : E) R
  have hA_meas : Measurable (boltzmannAngularIntegral B) :=
    hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hF_meas : Measurable (fun q : (E × E) × E ↦
      boltzmannAngularIntegral B (q.1.2 - q.2) * g q.1.1 q.2) :=
    (hA_meas.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hC_A_nn : 0 ≤ C_A := by
    have h0 := hC_A 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    exact le_trans (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦
      hB.angularIntegral_nonneg _) h0
  have hA_int_ball : ∀ vStar : E,
      IntegrableOn (fun v : E ↦ boltzmannAngularIntegral B (v - vStar)) B_R volume := fun vStar ↦ by
    have hmp := measurePreserving_sub_right (volume : Measure E) vStar
    have hpre : (fun v : E ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R = B_R := by
      ext v; simp [B_R, Metric.mem_closedBall, dist_eq_norm]
    have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
      (Metric.closedBall (-vStar) R)
    rw [hpre] at hres
    exact (hres.integrable_comp_emb (measurableEmbedding_subRight vStar)).mpr
      (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _))
  have hlint_inner : (∫⁻ p in Set.univ ×ˢ B_R,
      ∫⁻ vStar : E, ENNReal.ofReal (boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar)) ≤
      ENNReal.ofReal (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) := by
    calc (∫⁻ p in Set.univ ×ˢ B_R,
            ∫⁻ vStar : E, ENNReal.ofReal (boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar))
        = ∫⁻ x : E, ∫⁻ v in B_R, ∫⁻ vStar : E,
            ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar) * g x vStar) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          exact lintegral_prod _ (Measurable.lintegral_prod_right'
            (ENNReal.continuous_ofReal.measurable.comp hF_meas)).aemeasurable
      _ = ∫⁻ x : E, ∫⁻ vStar : E, ∫⁻ v in B_R,
            ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar) * g x vStar) := by
          refine lintegral_congr fun x ↦ ?_
          have hm : Measurable (Function.uncurry fun v vStar : E ↦
              ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar) * g x vStar)) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((hA_meas.comp (measurable_fst.sub measurable_snd)).mul
                (hg_meas.comp (measurable_const.prodMk measurable_snd)))
          exact lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ x : E, ∫⁻ vStar : E,
            ENNReal.ofReal (g x vStar) *
              ∫⁻ v in B_R, ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar)) := by
          refine lintegral_congr fun x ↦ lintegral_congr fun vStar ↦ ?_
          have hrew : (fun v : E ↦ ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar) *
              g x vStar)) = fun v : E ↦ ENNReal.ofReal (g x vStar) *
                ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar)) := by
            ext v; rw [mul_comm, ENNReal.ofReal_mul (hg_nn x vStar)]
          have hmA : Measurable (fun v : E ↦
              ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar))) :=
            ENNReal.continuous_ofReal.measurable.comp
              (hA_meas.comp (measurable_id.sub measurable_const))
          rw [hrew, lintegral_const_mul _ hmA]
      _ ≤ ∫⁻ x : E, ∫⁻ vStar : E,
            ENNReal.ofReal (g x vStar) * ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2)) := by
          refine lintegral_mono fun x ↦ lintegral_mono fun vStar ↦ ?_
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal (hA_int_ball vStar)
            (Eventually.of_forall fun v ↦ hB.angularIntegral_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hC_A vStar)
      _ = ∫⁻ p : E × E, ENNReal.ofReal (C_A * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2)) := by
          have hrew : ∀ x vStar : E,
              ENNReal.ofReal (g x vStar) * ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2)) =
                ENNReal.ofReal (C_A * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x vStar ↦ by
            rw [← ENNReal.ofReal_mul (hg_nn x vStar)]; congr 1; ring
          simp_rw [hrew]
          have hmP : Measurable (fun p : E × E ↦
              ENNReal.ofReal (C_A * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
            ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
              ((measurable_const.add
                (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)).mul hg_meas))
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod _ hmP.aemeasurable).symm
      _ = ENNReal.ofReal (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hg_mom.const_mul C_A)
            (Eventually.of_forall fun p ↦
              mul_nonneg hC_A_nn (mul_nonneg (by positivity) (hg_nn p.1 p.2)))]
  have hlint : (∫⁻ p in Set.univ ×ˢ B_R,
      ENNReal.ofReal (boltzmannLossFreq B (g p.1) p.2)) ≤
      ENNReal.ofReal (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) := by
    refine (lintegral_mono fun p ↦ ?_).trans hlint_inner
    rw [boltzmannLossFreq_apply]
    exact ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun vStar ↦
      mul_nonneg (hB.angularIntegral_nonneg _) (hg_nn p.1 vStar))
  have hint : IntegrableOn (fun p : E × E ↦ boltzmannLossFreq B (g p.1) p.2)
      (Set.univ ×ˢ B_R) volume := by
    refine ⟨(measurable_boltzmannLossFreq_param hB hg_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ p : E × E in Set.univ ×ˢ B_R, ‖boltzmannLossFreq B (g p.1) p.2‖ₑ) =
        ∫⁻ p : E × E in Set.univ ×ˢ B_R, ENNReal.ofReal (boltzmannLossFreq B (g p.1) p.2) :=
      lintegral_congr fun p ↦ Real.eNorm_eq_ofReal (boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2)
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  have hRHS_nn : 0 ≤ C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2 :=
    mul_nonneg hC_A_nn (integral_nonneg fun p ↦ mul_nonneg (by positivity) (hg_nn p.1 p.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun p ↦ boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2),
    ENNReal.toReal_ofReal (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_closedBall)
      fun p _ ↦ boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2),
    ENNReal.toReal_ofReal hRHS_nn] at hfin
  have hae_fin : ∀ᵐ p : E × E ∂volume.restrict (Set.univ ×ˢ B_R),
      (∫⁻ vStar : E, ENNReal.ofReal (boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar)) < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp hF_meas))
      (lt_of_le_of_lt hlint_inner ENNReal.ofReal_lt_top).ne
  refine ⟨hint, hfin, hae_fin.mono fun p hp ↦ ?_⟩
  refine ⟨(hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ vStar : E, ‖boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar‖ₑ) =
      ∫⁻ vStar : E, ENNReal.ofReal (boltzmannAngularIntegral B (p.2 - vStar) * g p.1 vStar) :=
    lintegral_congr fun vStar ↦
      Real.eNorm_eq_ofReal (mul_nonneg (hB.angularIntegral_nonneg _) (hg_nn p.1 vStar))
  rw [heq]
  exact hp

private lemma dampedGain_div_term1_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {R C_A K δ : ℝ}
    (hK : 1 < K) (hδ : 0 < δ)
    (hC_A : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ C_A * (1 + ‖vStar‖ ^ 2))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x v, 0 ≤ g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume) :
    (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
        ∂sphereSurfaceMeasure d) ≤
      ENNReal.ofReal ((K / δ) * (C_A * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * g p.1 p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  have hC_A_nn : 0 ≤ C_A := by
    have h0 := hC_A 0
    have h1 : 0 ≤ ∫ v in B_R, boltzmannAngularIntegral B (v - 0) :=
      setIntegral_nonneg measurableSet_closedBall fun v _ ↦ hB.angularIntegral_nonneg _
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    linarith
  have hA_int_ball : ∀ vStar : E, IntegrableOn (fun v ↦ boltzmannAngularIntegral B (v - vStar))
      B_R volume := fun vStar ↦ by
    have hmp := measurePreserving_sub_right (volume : Measure E) vStar
    have hpre : (fun v ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R = B_R := by
      ext v; simp [B_R, Metric.mem_closedBall, dist_eq_norm]
    have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
      (Metric.closedBall (-vStar) R)
    rw [hpre] at hres
    exact (hres.integrable_comp_emb (measurableEmbedding_subRight vStar)).mpr
      (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _))
  have hT1_meas : Measurable (fun q : ((E × E) × E) × E ↦
      ENNReal.ofReal ((K / δ) * (B (q.1.1.2 - q.1.2) q.2 * g q.1.1.1 q.1.2))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((hB.measurable.comp (((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
        (hg_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))))
  have hT1_outer : Measurable (fun p : E × E ↦
      ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
        ∂sphereSurfaceMeasure d) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hT1_meas)
  have hT1_split : ∀ x v vStar : E,
      (∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (v - vStar) ω * g x vStar)) ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (K / δ) * (ENNReal.ofReal (g x vStar) *
          ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) := fun x v vStar ↦ by
    have hm : Measurable (fun ω : E ↦ ENNReal.ofReal (B (v - vStar) ω)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (hB.measurable.comp (measurable_const.prodMk measurable_id))
    have hrew : (fun ω : E ↦ ENNReal.ofReal ((K / δ) * (B (v - vStar) ω * g x vStar))) =
        fun ω ↦ ENNReal.ofReal (K / δ) * (ENNReal.ofReal (g x vStar) *
          ENNReal.ofReal (B (v - vStar) ω)) := by
      ext ω
      rw [ENNReal.ofReal_mul (by positivity), mul_comm (B (v - vStar) ω),
        ENNReal.ofReal_mul (hg_nn x vStar)]
    rw [hrew, lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
  calc (∫⁻ p in Set.univ ×ˢ B_R,
          ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
            ∂sphereSurfaceMeasure d)
      = ∫⁻ x : E, ∫⁻ v in B_R, ∫⁻ vStar : E,
          ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (v - vStar) ω * g x vStar))
            ∂sphereSurfaceMeasure d := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact lintegral_prod _ hT1_outer.aemeasurable
    _ = ∫⁻ x : E, ∫⁻ vStar : E, ∫⁻ v in B_R,
          ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (v - vStar) ω * g x vStar))
            ∂sphereSurfaceMeasure d := by
        refine lintegral_congr fun x ↦ ?_
        have hm : Measurable (Function.uncurry fun v vStar : E ↦
            ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (v - vStar) ω * g x vStar))
              ∂sphereSurfaceMeasure d) :=
          (Measurable.lintegral_prod_right' hT1_meas).comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x : E, ∫⁻ vStar : E,
          ENNReal.ofReal (K / δ) * (ENNReal.ofReal (g x vStar) *
            ∫⁻ v in B_R, ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) := by
        refine lintegral_congr fun x ↦ lintegral_congr fun vStar ↦ ?_
        simp_rw [hT1_split x _ vStar]
        have hm : Measurable (fun v : E ↦
            ∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) :=
          (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
            hB.measurable)).comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
    _ ≤ ∫⁻ x : E, ∫⁻ vStar : E,
          ENNReal.ofReal (K / δ) * (ENNReal.ofReal (g x vStar) *
            ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2))) := by
        refine lintegral_mono fun x ↦ lintegral_mono fun vStar ↦ ?_
        gcongr
        have hae_v : ∀ᵐ v : E ∂volume.restrict B_R,
            (∫⁻ ω, ENNReal.ofReal (B (v - vStar) ω) ∂sphereSurfaceMeasure d) =
              ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar)) := by
          have hshift : ∀ᵐ v : E ∂volume, Integrable (B (v - vStar)) (sphereSurfaceMeasure d) :=
            (measurePreserving_sub_right (volume : Measure E) vStar).quasiMeasurePreserving.ae
              hB.ae_integrable
          refine (ae_restrict_of_ae hshift).mono fun v hv ↦ ?_
          rw [boltzmannAngularIntegral_apply,
            ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall fun ω ↦ hB.nonneg _ _)]
        rw [lintegral_congr_ae hae_v,
          ← ofReal_integral_eq_lintegral_ofReal (hA_int_ball vStar)
            (Eventually.of_forall fun v ↦ hB.angularIntegral_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hC_A vStar)
    _ = ENNReal.ofReal ((K / δ) * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2)) := by
        have hrew : ∀ x vStar : E,
            ENNReal.ofReal (K / δ) * (ENNReal.ofReal (g x vStar) *
              ENNReal.ofReal (C_A * (1 + ‖vStar‖ ^ 2))) =
            ENNReal.ofReal (((K / δ) * C_A) * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x vStar ↦ by
          rw [← ENNReal.ofReal_mul (hg_nn x vStar), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hrew]
        have hm : Measurable (fun p : E × E ↦
            ENNReal.ofReal (((K / δ) * C_A) * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            ((measurable_const.add
              (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)).mul hg_meas))
        rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
          ← ofReal_integral_eq_lintegral_ofReal (hg_mom.const_mul ((K / δ) * C_A))
            (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (hg_nn p.1 p.2))),
          integral_const_mul, mul_assoc]

private lemma dampedEntropyDissipationIntegrand_nonneg_pt {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_pos : ∀ v, 0 < g v)
    (v vStar ω : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedEntropyDissipationIntegrand B n g ((v, vStar), ω) := by
  rw [dampedEntropyDissipationIntegrand_apply]
  dsimp only
  have hK_nn := truncBoltzmannKernel_nonneg hB.nonneg n (v - vStar) ω
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ (hg_pos w).le
  have hD_pos := dampedCollisionDenom_pos n
    (hg_nn (elasticPostVel v vStar ω)) (hg_nn (elasticPostVelStar v vStar ω))
    (hg_nn v) (hg_nn vStar)
  set a := g (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω)
  set bc := g v * g vStar
  have ha : 0 < a := mul_pos (hg_pos _) (hg_pos _)
  have hbc : 0 < bc := mul_pos (hg_pos _) (hg_pos _)
  have hprod : 0 ≤ (a - bc) * Real.log (a / bc) := by
    rcases le_total a bc with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (Real.log_nonpos (div_pos ha hbc).le ((div_le_one hbc).mpr hle))
    · exact mul_nonneg (sub_nonneg.mpr hge) (Real.log_nonneg ((one_le_div hbc).mpr hge))
  rw [mul_assoc]
  exact mul_nonneg (div_nonneg hK_nn hD_pos.le) hprod

private lemma measurable_dampedDiss_ofReal {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g q.1.1) (q.1.2, q.2))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpost1 : Continuous (fun q : (E × E) × E ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hpost2 : Continuous (fun q : (E × E) × E ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hx : Measurable (fun q : (E × (E × E)) × E ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hv : Measurable (fun q : (E × (E × E)) × E ↦ q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hvs : Measurable (fun q : (E × (E × E)) × E ↦ q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hp1 : Measurable (fun q : (E × (E × E)) × E ↦ elasticPostVel q.1.2.1 q.1.2.2 q.2) :=
    hpost1.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hp2 : Measurable (fun q : (E × (E × E)) × E ↦ elasticPostVelStar q.1.2.1 q.1.2.2 q.2) :=
    hpost2.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hg1 := hg_meas.comp (hx.prodMk hp1)
  have hg2 := hg_meas.comp (hx.prodMk hp2)
  have hgv := hg_meas.comp (hx.prodMk hv)
  have hgvs := hg_meas.comp (hx.prodMk hvs)
  have hD : Measurable (fun q : (E × (E × E)) × E ↦
      dampedCollisionDenom n (g q.1.1 (elasticPostVel q.1.2.1 q.1.2.2 q.2))
        (g q.1.1 (elasticPostVelStar q.1.2.1 q.1.2.2 q.2))
        (g q.1.1 q.1.2.1) (g q.1.1 q.1.2.2)) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hg1.add hg2).add hgv).add hgvs).add (hg1.mul hg2)).add (hgv.mul hgvs)))
  have hK_m := measurable_truncBoltzmannKernel_comp hB.measurable n (hv.sub hvs) measurable_snd
  exact ENNReal.continuous_ofReal.measurable.comp
    (((hK_m.div hD).mul ((hg1.mul hg2).sub (hgv.mul hgvs))).mul
      (Real.measurable_log.comp ((hg1.mul hg2).div (hgv.mul hgvs))))

private lemma dampedGain_div_term2_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) {R K : ℝ} (hK : 1 < K)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_pos : ∀ x v, 0 < g x v)
    (hDiss_int : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (dampedEntropyDissipationIntegrand B n (g x))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hD_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B n (g x)) volume) :
    (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((Real.log K)⁻¹ *
        dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
        ∂sphereSurfaceMeasure d) ≤
      ENNReal.ofReal (4 * (Real.log K)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
        dampedEntropyDissipation B n (g x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hDiss_pt_meas := measurable_dampedDiss_ofReal hB n hg_meas
  have hD_rew : ∀ x v vStar ω : E,
      ENNReal.ofReal ((Real.log K)⁻¹ *
        dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω)) =
      ENNReal.ofReal (Real.log K)⁻¹ *
        ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω)) :=
    fun _ _ _ _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr hlogK.le)
  simp_rw [hD_rew]
  have hD_m1 : Measurable (fun p : E × (E × E) ↦
      ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g p.1) (p.2, ω))
        ∂sphereSurfaceMeasure d) :=
    Measurable.lintegral_prod_right' hDiss_pt_meas
  have hD_m2 : Measurable (fun p : E × E ↦
      ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (Real.log K)⁻¹ *
        ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
        ∂sphereSurfaceMeasure d) := by
    have hcomp : Measurable (fun q : ((E × E) × E) × E ↦
        ENNReal.ofReal (Real.log K)⁻¹ *
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g q.1.1.1)
            ((q.1.1.2, q.1.2), q.2))) :=
      measurable_const.mul (hDiss_pt_meas.comp
        (by fun_prop : Measurable fun q : ((E × E) × E) × E ↦ ((q.1.1.1, (q.1.1.2, q.1.2)), q.2)))
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hcomp)
  have hD_pull : ∀ x : E,
      (∫⁻ v in B_R, ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (Real.log K)⁻¹ *
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
          ∂sphereSurfaceMeasure d) ≤
      ENNReal.ofReal (Real.log K)⁻¹ *
        ∫⁻ q, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := fun x ↦ by
    have hm_x : Measurable (fun q : (E × E) × E ↦
        ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) q)) := by
      have hg_x : Measurable (g x) := hg_meas.comp (measurable_const.prodMk measurable_id)
      have hpost1 : Continuous (fun q : (E × E) × E ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      have hpost2 : Continuous (fun q : (E × E) × E ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      have hv : Measurable (fun q : (E × E) × E ↦ q.1.1) := by fun_prop
      have hvs : Measurable (fun q : (E × E) × E ↦ q.1.2) := by fun_prop
      have hg1 := hg_x.comp hpost1.measurable
      have hg2 := hg_x.comp hpost2.measurable
      have hgv := hg_x.comp hv
      have hgvs := hg_x.comp hvs
      have hD : Measurable (fun q : (E × E) × E ↦
          dampedCollisionDenom n (g x (elasticPostVel q.1.1 q.1.2 q.2))
            (g x (elasticPostVelStar q.1.1 q.1.2 q.2)) (g x q.1.1) (g x q.1.2)) := by
        simp only [dampedCollisionDenom_apply]
        exact measurable_const.add (measurable_const.mul
          (((((hg1.add hg2).add hgv).add hgvs).add (hg1.mul hg2)).add (hgv.mul hgvs)))
      have hK_m := measurable_truncBoltzmannKernel_comp hB.measurable n (hv.sub hvs) measurable_snd
      exact ENNReal.continuous_ofReal.measurable.comp
        (((hK_m.div hD).mul ((hg1.mul hg2).sub (hgv.mul hgvs))).mul
          (Real.measurable_log.comp ((hg1.mul hg2).div (hgv.mul hgvs))))
    have hm_pair : Measurable (fun p : E × E ↦
        ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) (p, ω))
          ∂sphereSurfaceMeasure d) :=
      Measurable.lintegral_prod_right' hm_x
    have h1 : ∀ v vStar : E,
        (∫⁻ ω, ENNReal.ofReal (Real.log K)⁻¹ *
            ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
            ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (Real.log K)⁻¹ *
          ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
            ∂sphereSurfaceMeasure d := fun v vStar ↦ by
      have hm_ω : Measurable (fun ω : E ↦
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))) :=
        hm_x.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul _ hm_ω
    simp_rw [h1]
    have h2 : ∀ v : E,
        (∫⁻ vStar, ENNReal.ofReal (Real.log K)⁻¹ *
            ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
              ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (Real.log K)⁻¹ *
          ∫⁻ vStar, ∫⁻ ω,
            ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
            ∂sphereSurfaceMeasure d := fun v ↦ by
      have hm_vs : Measurable (fun vStar : E ↦
          ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
            ∂sphereSurfaceMeasure d) :=
        hm_pair.comp (measurable_const.prodMk measurable_id)
      exact lintegral_const_mul _ hm_vs
    simp_rw [h2]
    have hm_v : Measurable (fun v : E ↦
        ∫⁻ vStar, ∫⁻ ω,
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
          ∂sphereSurfaceMeasure d) :=
      Measurable.lintegral_prod_right' hm_pair
    rw [lintegral_const_mul _ hm_v]
    gcongr
    refine (setLIntegral_le_lintegral B_R _).trans_eq ?_
    have hstep1 : (∫⁻ v, ∫⁻ vStar, ∫⁻ ω,
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
          ∂sphereSurfaceMeasure d) =
        ∫⁻ p : E × E, ∫⁻ ω, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) (p, ω))
          ∂sphereSurfaceMeasure d ∂(volume.prod volume) :=
      (lintegral_prod _ hm_pair.aemeasurable).symm
    have hstep2 : (∫⁻ p : E × E, ∫⁻ ω,
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) (p, ω))
          ∂sphereSurfaceMeasure d ∂(volume.prod volume)) =
        ∫⁻ q : (E × E) × E, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
      (lintegral_prod _ hm_x.aemeasurable).symm
    exact hstep1.trans hstep2
  calc (∫⁻ p in Set.univ ×ˢ B_R,
          ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (Real.log K)⁻¹ *
            ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
            ∂sphereSurfaceMeasure d)
      = ∫⁻ x : E, ∫⁻ v in B_R, ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal (Real.log K)⁻¹ *
          ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω))
          ∂sphereSurfaceMeasure d := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact lintegral_prod _ hD_m2.aemeasurable
    _ ≤ ∫⁻ x : E, ENNReal.ofReal (Real.log K)⁻¹ *
          ∫⁻ q, ENNReal.ofReal (dampedEntropyDissipationIntegrand B n (g x) q)
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
        lintegral_mono hD_pull
    _ = ∫⁻ x : E, ENNReal.ofReal (4 * (Real.log K)⁻¹ * dampedEntropyDissipation B n (g x)) := by
        refine lintegral_congr_ae (hDiss_int.mono fun x hx ↦ ?_)
        dsimp only
        rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun q ↦
              dampedEntropyDissipationIntegrand_nonneg_pt hB n (hg_pos x) q.1.1 q.1.2 q.2),
          integral_prod _ hx, ← Measure.volume_eq_prod,
          show (∫ p : E × E, ∫ ω, dampedEntropyDissipationIntegrand B n (g x) (p, ω)
              ∂sphereSurfaceMeasure d) = 4 * dampedEntropyDissipation B n (g x) by
            rw [dampedEntropyDissipation_def, Measure.volume_eq_prod]; ring,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hlogK.le)]
        congr 1; ring
    _ = ENNReal.ofReal (4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (g x)) := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hD_int.const_mul (4 * (Real.log K)⁻¹))
            (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
              (dampedEntropyDissipation_nonneg hB.nonneg n (hg_pos x)))]

private lemma measurable_dampedGain_div {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) (δ : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpost1 : Continuous (fun q : (E × E) × E ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hpost2 : Continuous (fun q : (E × E) × E ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 : Measurable (fun q : ((E × E) × E) × E ↦
      truncBoltzmannKernel B n (q.1.1.2 - q.1.2) q.2 *
        (g q.1.1.1 (elasticPostVel q.1.1.2 q.1.2 q.2) *
          g q.1.1.1 (elasticPostVelStar q.1.1.2 q.1.2 q.2)) /
        dampedCollisionDenom n (g q.1.1.1 (elasticPostVel q.1.1.2 q.1.2 q.2))
          (g q.1.1.1 (elasticPostVelStar q.1.1.2 q.1.2 q.2))
          (g q.1.1.1 q.1.1.2) (g q.1.1.1 q.1.2)) := by
    have hp1 : Measurable (fun q : ((E × E) × E) × E ↦ elasticPostVel q.1.1.2 q.1.2 q.2) :=
      hpost1.measurable.comp
        (by fun_prop : Measurable fun q : ((E × E) × E) × E ↦ ((q.1.1.2, q.1.2), q.2))
    have hp2 : Measurable (fun q : ((E × E) × E) × E ↦ elasticPostVelStar q.1.1.2 q.1.2 q.2) :=
      hpost2.measurable.comp
        (by fun_prop : Measurable fun q : ((E × E) × E) × E ↦ ((q.1.1.2, q.1.2), q.2))
    have hx : Measurable (fun q : ((E × E) × E) × E ↦ q.1.1.1) := by fun_prop
    have hv : Measurable (fun q : ((E × E) × E) × E ↦ q.1.1.2) := by fun_prop
    have hvs : Measurable (fun q : ((E × E) × E) × E ↦ q.1.2) := by fun_prop
    have hg1 := hg_meas.comp (hx.prodMk hp1)
    have hg2 := hg_meas.comp (hx.prodMk hp2)
    have hgv := hg_meas.comp (hx.prodMk hv)
    have hgvs := hg_meas.comp (hx.prodMk hvs)
    have hD : Measurable (fun q : ((E × E) × E) × E ↦
        dampedCollisionDenom n (g q.1.1.1 (elasticPostVel q.1.1.2 q.1.2 q.2))
          (g q.1.1.1 (elasticPostVelStar q.1.1.2 q.1.2 q.2))
          (g q.1.1.1 q.1.1.2) (g q.1.1.1 q.1.2)) := by
      simp only [dampedCollisionDenom_apply]
      exact measurable_const.add (measurable_const.mul
        (((((hg1.add hg2).add hgv).add hgvs).add (hg1.mul hg2)).add (hgv.mul hgvs)))
    exact ((measurable_truncBoltzmannKernel_comp hB.measurable n
      (hv.sub hvs) measurable_snd).mul (hg1.mul hg2)).div hD
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable.div
    (measurable_const.add (measurable_const.mul hg_meas))

private lemma dampedGain_div_pt_dom {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) {K δ : ℝ} (hK : 1 < K) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_pos : ∀ x v, 0 < g x v) (x v vStar ω : EuclideanSpace ℝ (Fin d)) :
    truncBoltzmannKernel B n (v - vStar) ω *
        (g x (elasticPostVel v vStar ω) * g x (elasticPostVelStar v vStar ω)) /
        dampedCollisionDenom n (g x (elasticPostVel v vStar ω))
          (g x (elasticPostVelStar v vStar ω)) (g x v) (g x vStar) /
        (1 + δ * g x v) ≤
      (K / δ) * (B (v - vStar) ω * g x vStar) +
        (Real.log K)⁻¹ * dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω) := by
  have hg_nn : ∀ y w, 0 ≤ g y w := fun y w ↦ (hg_pos y w).le
  set a := g x (elasticPostVel v vStar ω) * g x (elasticPostVelStar v vStar ω)
  set b := g x v
  set c := g x vStar
  set D := dampedCollisionDenom n (g x (elasticPostVel v vStar ω))
    (g x (elasticPostVelStar v vStar ω)) (g x v) (g x vStar)
  set Kn := truncBoltzmannKernel B n (v - vStar) ω
  have ha : 0 < a := mul_pos (hg_pos x _) (hg_pos x _)
  have hb : 0 < b := hg_pos x v
  have hc : 0 < c := hg_pos x vStar
  have hD_ge : 1 ≤ D := one_le_dampedCollisionDenom n (hg_nn x _) (hg_nn x _) (hg_nn x v)
    (hg_nn x vStar)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
  have hKn_nn : 0 ≤ Kn := truncBoltzmannKernel_nonneg hB.nonneg n (v - vStar) ω
  have hKn_le : Kn ≤ B (v - vStar) ω := truncBoltzmannKernel_le hB.nonneg n (v - vStar) ω
  have hdiv := div_one_add_mul_le_min_add_dissip ha hb hc hK hδ
  have hdiv' : a / (1 + δ * b) ≤
      (K / δ) * c + (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c))) :=
    hdiv.trans (add_le_add (min_le_right _ _) le_rfl)
  have hmul := mul_le_mul_of_nonneg_left hdiv' (div_nonneg hKn_nn hD_pos.le)
  have hLHS_eq : Kn * a / D / (1 + δ * b) = (Kn / D) * (a / (1 + δ * b)) := by ring
  have hT1_le : (Kn / D) * ((K / δ) * c) ≤ (K / δ) * (B (v - vStar) ω * c) := by
    have h1 : Kn / D ≤ B (v - vStar) ω := (div_le_self hKn_nn hD_ge).trans hKn_le
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (K / δ) * c by positivity)
    linarith
  have hT2_eq : (Kn / D) * ((Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) =
      (Real.log K)⁻¹ * dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω) := by
    rw [dampedEntropyDissipationIntegrand_apply]; ring
  rw [hLHS_eq]
  calc (Kn / D) * (a / (1 + δ * b))
      ≤ (Kn / D) * ((K / δ) * c + (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) :=
        hmul
    _ = (Kn / D) * ((K / δ) * c) +
          (Kn / D) * ((Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) := mul_add _ _ _
    _ ≤ (K / δ) * (B (v - vStar) ω * c) +
          (Real.log K)⁻¹ * dampedEntropyDissipationIntegrand B n (g x) ((v, vStar), ω) := by
        rw [hT2_eq]; linarith

private lemma dampedGain_div_pt_lint {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) {K δ : ℝ} (hK : 1 < K) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_pos : ∀ x v, 0 < g x v)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)) ≤
      (∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
        ∂sphereSurfaceMeasure d) +
      (∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((Real.log K)⁻¹ *
        dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
        ∂sphereSurfaceMeasure d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_nn : ∀ x v, 0 ≤ g x v := fun x v ↦ (hg_pos x v).le
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hden_pos : 0 < 1 + δ * g p.1 p.2 := by linarith [mul_pos hδ (hg_pos p.1 p.2)]
  have hT1_meas : Measurable (fun q : E × E ↦
      ENNReal.ofReal ((K / δ) * (B (p.2 - q.1) q.2 * g p.1 q.1))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).mul
        (hg_meas.comp (measurable_const.prodMk measurable_fst))))
  let F : E → E → ℝ := fun vStar ω ↦
    truncBoltzmannKernel B n (p.2 - vStar) ω *
      (g p.1 (elasticPostVel p.2 vStar ω) * g p.1 (elasticPostVelStar p.2 vStar ω)) /
      dampedCollisionDenom n (g p.1 (elasticPostVel p.2 vStar ω))
        (g p.1 (elasticPostVelStar p.2 vStar ω)) (g p.1 p.2) (g p.1 vStar) /
      (1 + δ * g p.1 p.2)
  have hF_nn : ∀ vStar ω, 0 ≤ F vStar ω := fun vStar ω ↦ by
    dsimp only [F]
    have hD_pos := dampedCollisionDenom_pos n
      (hg_nn p.1 (elasticPostVel p.2 vStar ω)) (hg_nn p.1 (elasticPostVelStar p.2 vStar ω))
      (hg_nn p.1 p.2) (hg_nn p.1 vStar)
    exact div_nonneg (div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg n _ _)
      (mul_nonneg (hg_nn p.1 _) (hg_nn p.1 _))) hD_pos.le) hden_pos.le
  have hQ_eq : dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2) =
      ∫ vStar, ∫ ω, F vStar ω ∂sphereSurfaceMeasure d := by
    rw [dampedCollisionGainOp_apply, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun vStar ↦ ?_)
    dsimp only [F]; rw [← integral_div]
  rw [hQ_eq]
  have h1 : ENNReal.ofReal (∫ vStar, ∫ ω, F vStar ω ∂sphereSurfaceMeasure d) ≤
      ∫⁻ vStar, ENNReal.ofReal (∫ ω, F vStar ω ∂sphereSurfaceMeasure d) :=
    ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun vStar ↦
      integral_nonneg fun ω ↦ hF_nn vStar ω)
  refine h1.trans ?_
  have h2 : (∫⁻ vStar, ENNReal.ofReal (∫ ω, F vStar ω ∂sphereSurfaceMeasure d)) ≤
      ∫⁻ vStar, ((∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
          ∂sphereSurfaceMeasure d) +
        (∫⁻ ω, ENNReal.ofReal ((Real.log K)⁻¹ *
          dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
          ∂sphereSurfaceMeasure d)) := by
    refine lintegral_mono fun vStar ↦ ?_
    refine (ofReal_integral_le_lintegral_ofReal
      (Eventually.of_forall fun ω ↦ hF_nn vStar ω)).trans ?_
    have hm_v : Measurable (fun ω : E ↦
        ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))) :=
      hT1_meas.comp (by fun_prop : Measurable fun ω : E ↦ (vStar, ω))
    rw [← lintegral_add_left hm_v]
    refine lintegral_mono fun ω ↦ ?_
    have hdom := dampedGain_div_pt_dom hB n hK hδ hg_pos p.1 p.2 vStar ω
    exact (ENNReal.ofReal_le_ofReal hdom).trans_eq
      (ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (hB.nonneg _ _) (hg_nn _ _)))
        (mul_nonneg (inv_nonneg.mpr hlogK.le)
          (dampedEntropyDissipationIntegrand_nonneg_pt hB n (hg_pos p.1) p.2 vStar ω)))
  refine h2.trans_eq ?_
  exact lintegral_add_left (Measurable.lintegral_prod_right' hT1_meas) _

/-- Uniformly bounded $L^1$ integrability and bound for `dampedCollisionGainOp / (1 + δ f)` on a
velocity ball via the dissipation domination inequality and Tonelli's theorem. -/
lemma dampedGain_div_ball_integral_bound {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ) {R C_A K δ : ℝ}
    (hK : 1 < K) (hδ : 0 < δ)
    (hC_A : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        boltzmannAngularIntegral B (v - vStar)) ≤ C_A * (1 + ‖vStar‖ ^ 2))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hg_pos : ∀ x v, 0 < g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume)
    (hDiss_int : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (dampedEntropyDissipationIntegrand B n (g x))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hD_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B n (g x)) volume) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2))
      (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume ∧
      (∫ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)) ≤
        (K / δ) * (C_A * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.2‖ ^ 2) * g p.1 p.2) +
          4 * (Real.log K)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
            dampedEntropyDissipation B n (g x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  have hg_nn : ∀ x v, 0 ≤ g x v := fun x v ↦ (hg_pos x v).le
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hC_A_nn : 0 ≤ C_A := by
    have h0 := hC_A 0
    have h1 : 0 ≤ ∫ v in B_R, boltzmannAngularIntegral B (v - 0) :=
      setIntegral_nonneg measurableSet_closedBall fun v _ ↦ hB.angularIntegral_nonneg _
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    linarith
  have hGain_meas := measurable_dampedGain_div hB n δ hg_meas
  have hT1_meas : Measurable (fun q : ((E × E) × E) × E ↦
      ENNReal.ofReal ((K / δ) * (B (q.1.1.2 - q.1.2) q.2 * g q.1.1.1 q.1.2))) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((hB.measurable.comp (((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).mul
        (hg_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))))
  have hpt_lint := dampedGain_div_pt_lint hB n hK hδ hg_meas hg_pos
  have hT1_outer_m : Measurable (fun p : E × E ↦
      ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
        ∂sphereSurfaceMeasure d) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hT1_meas)
  have hTerm1_le := dampedGain_div_term1_le hB hK hδ hC_A hg_meas hg_nn hg_mom
  have hTerm2_le := dampedGain_div_term2_le hB n (R := R) hK hg_meas hg_pos hDiss_int hD_int
  have hT1_nn : 0 ≤ (K / δ) * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) :=
    mul_nonneg (by positivity) (mul_nonneg hC_A_nn (integral_nonneg fun p : E × E ↦
      mul_nonneg (by positivity) (hg_nn p.1 p.2)))
  have hT2_nn : 0 ≤ 4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (g x) :=
    mul_nonneg (by positivity) (integral_nonneg fun x : E ↦
      dampedEntropyDissipation_nonneg hB.nonneg n (hg_pos x))
  have hlint_total : (∫⁻ p in Set.univ ×ˢ B_R,
      ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2))) ≤
      ENNReal.ofReal ((K / δ) * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) +
        4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (g x)) := by
    calc (∫⁻ p in Set.univ ×ˢ B_R,
            ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)))
        ≤ ∫⁻ p in Set.univ ×ˢ B_R,
            ((∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
                ∂sphereSurfaceMeasure d) +
              (∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((Real.log K)⁻¹ *
                dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
                ∂sphereSurfaceMeasure d)) := lintegral_mono hpt_lint
      _ = (∫⁻ p in Set.univ ×ˢ B_R,
              ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (p.2 - vStar) ω * g p.1 vStar))
                ∂sphereSurfaceMeasure d) +
            (∫⁻ p in Set.univ ×ˢ B_R,
              ∫⁻ vStar, ∫⁻ ω, ENNReal.ofReal ((Real.log K)⁻¹ *
                dampedEntropyDissipationIntegrand B n (g p.1) ((p.2, vStar), ω))
                ∂sphereSurfaceMeasure d) := lintegral_add_left hT1_outer_m _
      _ ≤ ENNReal.ofReal ((K / δ) * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2)) +
            ENNReal.ofReal (4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (g x)) :=
          add_le_add hTerm1_le hTerm2_le
      _ = ENNReal.ofReal ((K / δ) * (C_A * ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * g p.1 p.2) +
            4 * (Real.log K)⁻¹ * ∫ x : E, dampedEntropyDissipation B n (g x)) :=
          (ENNReal.ofReal_add hT1_nn hT2_nn).symm
  have hLHS_nn : ∀ p : E × E, 0 ≤ dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2) :=
    fun p ↦ div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg n (hg_nn p.1) p.2)
      (by linarith [mul_pos hδ (hg_pos p.1 p.2)])
  have hint : IntegrableOn (fun p : E × E ↦
      dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)) (Set.univ ×ˢ B_R) volume := by
    refine ⟨hGain_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ p : E × E in Set.univ ×ˢ B_R,
          ‖dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)‖ₑ) =
        ∫⁻ p : E × E in Set.univ ×ˢ B_R,
          ENNReal.ofReal (dampedCollisionGainOp B n (g p.1) p.2 / (1 + δ * g p.1 p.2)) :=
      lintegral_congr fun p ↦ Real.eNorm_eq_ofReal (hLHS_nn p)
    rw [heq]
    exact lt_of_le_of_lt hlint_total ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_total
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hLHS_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_closedBall)
      fun p _ ↦ hLHS_nn p),
    ENNReal.toReal_ofReal (add_nonneg hT1_nn hT2_nn)] at hfin
  exact hfin

end CollisionBallBounds

end MeasureTheory
