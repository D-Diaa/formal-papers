module

public import PaperLib.Probability.LevyProcess.BranchingMechanism.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cumulant Semigroups and Grey's Extinction Criterion

This module constructs the backward cumulant semigroup of a continuous-state branching process
(CSBP) branching mechanism by exact quadrature, establishes global ODE satisfaction, global
uniqueness via Grönwall's inequality, the semigroup law, monotonicity, long-time convergence to the
largest root $\Phi(0)$, Grey's integral extinction criterion, and explicit examples.

## Main definitions

- `ProbabilityTheory.BranchingMechanism.cumulantFlow`: the unique global nonnegative solution
  $t \mapsto u_t(\lambda)$ to the backward cumulant ODE $\partial_t u_t(\lambda) =
  -\psi(u_t(\lambda))$, $u_0(\lambda) = \lambda$, constructed by exact quadrature on
  $(\Phi(0), \infty)$ and $(0, \Phi(0))$.

## Main results

- `ProbabilityTheory.BranchingMechanism.hasDerivWithinAt_cumulantFlow`,
  `ProbabilityTheory.BranchingMechanism.hasDerivAt_cumulantFlow`: global satisfaction of the
  backward cumulant ODE on $[0, \infty)$ and $(0, \infty)$.
- `ProbabilityTheory.BranchingMechanism.eq_cumulantFlow_of_hasDerivWithinAt`: global uniqueness of
  positive solutions via local Lipschitz regularity and Grönwall decay.
- `ProbabilityTheory.BranchingMechanism.cumulantFlow_add`,
  `ProbabilityTheory.BranchingMechanism.monotoneOn_cumulantFlow`,
  `ProbabilityTheory.BranchingMechanism.tendsto_cumulantFlow_atTop_time`: semigroup property,
  monotonicity in $\lambda$, and long-time convergence $u_t(\lambda) \to \Phi(0)$ as $t \to \infty$.
- `ProbabilityTheory.BranchingMechanism.exists_tendsto_cumulantFlow_of_isGreyExtinguishing`,
  `ProbabilityTheory.BranchingMechanism.tendsto_cumulantFlow_atTop_of_not_isGreyExtinguishing`,
  `ProbabilityTheory.BranchingMechanism.isGreyExtinguishing_iff_exists_tendsto_cumulantFlow`:
  Grey's extinction theorem characterizing finiteness of $\int_{\Phi(0)+1}^\infty \psi(u)^{-1}\,
  \mathrm{d}u$ via finite limits $v_t = \lim_{\lambda \to \infty} u_t(\lambda)$ satisfying
  $\int_{v_t}^\infty \psi(u)^{-1}\,\mathrm{d}u = t$.
- Explicit examples: critical and supercritical Feller diffusions, linear death, and a
  pure-jump non-Gaussian mechanism.

## Source correspondence

- Standard textbook references: A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*
  (2nd ed., Springer, 2014, Ch. 12); Z. Li, *Measure-Valued Branching Markov Processes*
  (Springer, 2011, Ch. 3).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

namespace BranchingMechanism

/-! ### 1. Quadrature Antiderivatives and Backward Cumulant Flow -/

private def upperQuadrature (bm : BranchingMechanism) (u : ℝ) : ℝ :=
  ∫ v in (bm.largestRoot + 1)..u, (bm.eval v)⁻¹

private def lowerQuadrature (bm : BranchingMechanism) (u : ℝ) : ℝ :=
  ∫ v in (bm.largestRoot / 2)..u, (-bm.eval v)⁻¹

private theorem intervalIntegrable_inv_eval (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {a b : ℝ}
    (ha : bm.largestRoot < a) (hb : bm.largestRoot < b) :
    IntervalIntegrable (fun v : ℝ ↦ (bm.eval v)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (bm.continuousOn_inv_eval htop).mono ?_
  intro v hv
  have hmin : bm.largestRoot < min a b := lt_min ha hb
  exact hmin.trans_le hv.1

private theorem hasDerivAt_upperQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {u : ℝ} (hu : bm.largestRoot < u) :
    HasDerivAt bm.upperQuadrature (bm.eval u)⁻¹ u := by
  refine intervalIntegral.integral_hasDerivAt_right
    (bm.intervalIntegrable_inv_eval htop (by linarith) hu)
    ((bm.continuousOn_inv_eval htop).stronglyMeasurableAtFilter isOpen_Ioi u hu)
    ((bm.continuousOn_inv_eval htop).continuousAt (Ioi_mem_nhds hu))

private theorem strictMonoOn_upperQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    StrictMonoOn bm.upperQuadrature (Ioi bm.largestRoot) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · exact fun u hu ↦ (bm.hasDerivAt_upperQuadrature htop hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(bm.hasDerivAt_upperQuadrature htop hu).deriv]
    exact inv_pos.mpr (bm.eval_pos_of_gt_largestRoot htop hu)

private theorem continuousOn_upperQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    ContinuousOn bm.upperQuadrature (Ioi bm.largestRoot) :=
  fun _ hu ↦ (bm.hasDerivAt_upperQuadrature htop hu).continuousAt.continuousWithinAt

private theorem tendsto_upperQuadrature_nhdsGT (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    Tendsto bm.upperQuadrature (𝓝[>] bm.largestRoot) atBot := by
  let θ : ℝ := bm.largestRoot
  have hθ0 : 0 ≤ θ := bm.largestRoot_nonneg htop
  have hψ1 : 0 < bm.eval (θ + 1) := bm.eval_pos_of_gt_largestRoot htop (by linarith)
  have hbound : ∀ᶠ u in 𝓝[>] θ,
      bm.upperQuadrature u ≤ (bm.eval (θ + 1))⁻¹ * Real.log (u - θ) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : θ < θ + 1)] with u hu
    have hu_le : u ≤ θ + 1 := hu.2.le
    have hlog_int : ∫ v in u..(θ + 1), (v - θ)⁻¹ = -Real.log (u - θ) := by
      have hderiv : ∀ v ∈ uIcc u (θ + 1),
          HasDerivAt (fun x : ℝ ↦ Real.log (x - θ)) (v - θ)⁻¹ v := by
        intro v hv
        rw [uIcc_of_le hu_le] at hv
        have hpos : v - θ ≠ 0 := by linarith [hu.1, hv.1]
        simpa [one_div] using ((hasDerivAt_id v).sub_const θ).log hpos
      have hint : IntervalIntegrable (fun v : ℝ ↦ (v - θ)⁻¹) volume u (θ + 1) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu_le]
        refine ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ by linarith [hu.1, hv.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [add_sub_cancel_left]
    have hmono : ∫ v in u..(θ + 1), (bm.eval (θ + 1))⁻¹ * (v - θ)⁻¹ ≤
        ∫ v in u..(θ + 1), (bm.eval v)⁻¹ := by
      refine intervalIntegral.integral_mono_on hu_le ?_
        (bm.intervalIntegrable_inv_eval htop hu.1 (by linarith)) ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu_le]
        refine ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ by linarith [hu.1, hv.1])
      · intro v hv
        have hv_gt : θ < v := hu.1.trans_le hv.1
        have hv_pos : 0 < bm.eval v := bm.eval_pos_of_gt_largestRoot htop hv_gt
        have hconv_le : bm.eval v ≤ bm.eval (θ + 1) * (v - θ) := by
          have ha : 0 ≤ 1 - (v - θ) := by linarith [hv.2]
          have hb : 0 ≤ v - θ := by linarith [hv_gt]
          have hcomb : (1 - (v - θ)) • θ + (v - θ) • (θ + 1) = v := by
            simp only [smul_eq_mul]; ring
          have hc := bm.convexOn_eval.2 (mem_Ici.mpr hθ0)
            (mem_Ici.mpr (by linarith : 0 ≤ θ + 1)) ha hb (by ring)
          rw [hcomb, bm.eval_largestRoot htop] at hc
          simpa [smul_eq_mul, mul_comm] using hc
        rw [← mul_inv]
        exact inv_anti₀ hv_pos hconv_le
    rw [intervalIntegral.integral_const_mul, hlog_int] at hmono
    have hsym : bm.upperQuadrature u = -(∫ v in u..(θ + 1), (bm.eval v)⁻¹) := by
      rw [upperQuadrature, intervalIntegral.integral_symm]
    linarith
  have hlim : Tendsto (fun u : ℝ ↦ (bm.eval (θ + 1))⁻¹ * Real.log (u - θ)) (𝓝[>] θ) atBot := by
    have hsub : Tendsto (fun u : ℝ ↦ u - θ) (𝓝[>] θ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ ↦ u - θ) (𝓝[>] θ) (𝓝 (θ - θ)) :=
          (continuous_id.sub continuous_const).continuousWithinAt
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.mpr hu
    have hlog : Tendsto (fun u : ℝ ↦ Real.log (u - θ)) (𝓝[>] θ) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsub
    exact Tendsto.const_mul_atBot (inv_pos.mpr hψ1) hlog
  exact tendsto_atBot_mono' (𝓝[>] θ) hbound hlim

private theorem continuousOn_inv_neg_eval (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    ContinuousOn (fun v : ℝ ↦ (-bm.eval v)⁻¹) (Ioo 0 bm.largestRoot) := by
  refine ContinuousOn.inv₀ (ContinuousOn.neg ?_) fun v hv ↦
    ne_of_gt (neg_pos.mpr (bm.eval_neg_of_lt_largestRoot htop hv.1 hv.2))
  exact bm.continuousOn_eval.mono fun v hv ↦ hv.1.le

private theorem intervalIntegrable_inv_neg_eval (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {a b : ℝ}
    (ha : a ∈ Ioo 0 bm.largestRoot) (hb : b ∈ Ioo 0 bm.largestRoot) :
    IntervalIntegrable (fun v : ℝ ↦ (-bm.eval v)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (bm.continuousOn_inv_neg_eval htop).mono ?_
  intro v hv
  exact ⟨(lt_min ha.1 hb.1).trans_le hv.1, hv.2.trans_lt (max_lt ha.2 hb.2)⟩

private theorem hasDerivAt_lowerQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {u : ℝ} (hu : u ∈ Ioo 0 bm.largestRoot) :
    HasDerivAt bm.lowerQuadrature (-bm.eval u)⁻¹ u := by
  have hθ_pos : 0 < bm.largestRoot := hu.1.trans hu.2
  have hhalf : bm.largestRoot / 2 ∈ Ioo 0 bm.largestRoot := ⟨half_pos hθ_pos, half_lt_self hθ_pos⟩
  refine intervalIntegral.integral_hasDerivAt_right
    (bm.intervalIntegrable_inv_neg_eval htop hhalf hu)
    ((bm.continuousOn_inv_neg_eval htop).stronglyMeasurableAtFilter isOpen_Ioo u hu)
    ((bm.continuousOn_inv_neg_eval htop).continuousAt (Ioo_mem_nhds hu.1 hu.2))

private theorem strictMonoOn_lowerQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    StrictMonoOn bm.lowerQuadrature (Ioo 0 bm.largestRoot) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun u hu ↦ (bm.hasDerivAt_lowerQuadrature htop hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(bm.hasDerivAt_lowerQuadrature htop hu).deriv]
    exact inv_pos.mpr (neg_pos.mpr (bm.eval_neg_of_lt_largestRoot htop hu.1 hu.2))

private theorem continuousOn_lowerQuadrature (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    ContinuousOn bm.lowerQuadrature (Ioo 0 bm.largestRoot) :=
  fun _ hu ↦ (bm.hasDerivAt_lowerQuadrature htop hu).continuousAt.continuousWithinAt

private theorem tendsto_lowerQuadrature_nhdsLT (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) (hpos : 0 < bm.largestRoot) :
    Tendsto bm.lowerQuadrature (𝓝[<] bm.largestRoot) atTop := by
  let θ : ℝ := bm.largestRoot
  let d : ℝ := bm.evalDeriv θ
  have hd_pos : 0 < d := bm.evalDeriv_largestRoot_pos htop hpos
  have hnl : bm.IsNonlinear := bm.isNonlinear_of_largestRoot_pos htop hpos
  have hhalf_mem : θ / 2 ∈ Ioo 0 θ := ⟨half_pos hpos, half_lt_self hpos⟩
  have hbound : ∀ᶠ u in 𝓝[<] θ,
      d⁻¹ * (Real.log (θ / 2) - Real.log (θ - u)) ≤ bm.lowerQuadrature u := by
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hpos)] with u hu
    have hlog_int : ∫ v in (θ / 2)..u, (θ - v)⁻¹ = Real.log (θ / 2) - Real.log (θ - u) := by
      have hderiv : ∀ v ∈ uIcc (θ / 2) u,
          HasDerivAt (fun x : ℝ ↦ -Real.log (θ - x)) (θ - v)⁻¹ v := by
        intro v hv
        rw [uIcc_of_le hu.1.le] at hv
        have hv_ne : θ - v ≠ 0 := by linarith [hu.2, hv.2]
        have h1 : HasDerivAt (fun x : ℝ ↦ θ - x) (-1) v := by
          simpa using (hasDerivAt_id v).const_sub θ
        have h2 := (h1.log hv_ne).neg
        convert h2 using 1
        ring
      have hint : IntervalIntegrable (fun v : ℝ ↦ (θ - v)⁻¹) volume (θ / 2) u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu.1.le]
        refine ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ by linarith [hu.2, hv.2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hhalf_sub : θ - θ / 2 = θ / 2 := by ring
      rw [hhalf_sub]
      ring
    have hmono : ∫ v in (θ / 2)..u, d⁻¹ * (θ - v)⁻¹ ≤ ∫ v in (θ / 2)..u, (-bm.eval v)⁻¹ := by
      refine intervalIntegral.integral_mono_on hu.1.le ?_
        (bm.intervalIntegrable_inv_neg_eval htop hhalf_mem ⟨hhalf_mem.1.trans hu.1, hu.2⟩) ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu.1.le]
        refine ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ by linarith [hu.2, hv.2])
      · intro v hv
        have hv_pos : 0 < v := hhalf_mem.1.trans_le hv.1
        have hv_lt : v < θ := hv.2.trans_lt hu.2
        have hneg_pos : 0 < -bm.eval v :=
          neg_pos.mpr (bm.eval_neg_of_lt_largestRoot htop hv_pos hv_lt)
        have hmvt : -bm.eval v ≤ d * (θ - v) := by
          have hcont : ContinuousOn bm.eval (Icc v θ) :=
            bm.continuousOn_eval.mono fun x hx ↦ hv_pos.le.trans hx.1
          have hdiff : ∀ x ∈ Ioo v θ, HasDerivAt bm.eval (bm.evalDeriv x) x :=
            fun x hx ↦ bm.hasDerivAt_eval (hv_pos.trans hx.1)
          obtain ⟨c, hc, hceq⟩ :=
            exists_hasDerivAt_eq_slope bm.eval bm.evalDeriv hv_lt hcont hdiff
          have hcle : bm.evalDeriv c ≤ d :=
            (bm.strictMonoOn_evalDeriv hnl (hv_pos.trans hc.1) hpos hc.2).le
          rw [hceq, bm.eval_largestRoot htop, zero_sub] at hcle
          have hsub_pos : 0 < θ - v := sub_pos.mpr hv_lt
          exact (div_le_iff₀ hsub_pos).mp hcle
        rw [← mul_inv]
        exact inv_anti₀ hneg_pos hmvt
    rw [intervalIntegral.integral_const_mul, hlog_int] at hmono
    exact hmono
  have hlim : Tendsto (fun u : ℝ ↦ d⁻¹ * (Real.log (θ / 2) - Real.log (θ - u)))
      (𝓝[<] θ) atTop := by
    have hsub : Tendsto (fun u : ℝ ↦ θ - u) (𝓝[<] θ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ ↦ θ - u) (𝓝[<] θ) (𝓝 (θ - θ)) :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.mpr hu
    have hneg_log : Tendsto (fun u : ℝ ↦ -Real.log (θ - u)) (𝓝[<] θ) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
    have hadd : Tendsto (fun u : ℝ ↦ Real.log (θ / 2) + (-Real.log (θ - u))) (𝓝[<] θ) atTop :=
      tendsto_const_nhds.add_atTop hneg_log
    simpa [sub_eq_add_neg] using Tendsto.const_mul_atTop (inv_pos.mpr hd_pos) hadd
  exact tendsto_atTop_mono' (𝓝[<] θ) hbound hlim

private theorem exists_upperQuadrature_eq (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam t : ℝ} (hlam : bm.largestRoot < lam) (ht : 0 ≤ t) :
    ∃ u > bm.largestRoot, bm.upperQuadrature u = bm.upperQuadrature lam - t := by
  have hbot := bm.tendsto_upperQuadrature_nhdsGT htop
  have h1 : ∀ᶠ a in 𝓝[>] bm.largestRoot, bm.upperQuadrature a ≤ bm.upperQuadrature lam - t :=
    (tendsto_atBot.mp hbot) (bm.upperQuadrature lam - t)
  have h2 : ∀ᶠ a in 𝓝[>] bm.largestRoot, a ∈ Ioo bm.largestRoot lam := Ioo_mem_nhdsGT hlam
  obtain ⟨a, ha_le, ha_gt, ha_lt⟩ := (h1.and h2).exists
  have hcont : ContinuousOn bm.upperQuadrature (Icc a lam) :=
    (bm.continuousOn_upperQuadrature htop).mono fun v hv ↦ ha_gt.trans_le hv.1
  have hmem : bm.upperQuadrature lam - t ∈ Icc (bm.upperQuadrature a) (bm.upperQuadrature lam) :=
    ⟨ha_le, by linarith⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc ha_lt.le hcont hmem
  exact ⟨u, ha_gt.trans_le hu_mem.1, hu_eq⟩

private theorem exists_lowerQuadrature_eq (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam t : ℝ}
    (hlam : lam ∈ Ioo 0 bm.largestRoot) (ht : 0 ≤ t) :
    ∃ u ∈ Ioo 0 bm.largestRoot, bm.lowerQuadrature u = bm.lowerQuadrature lam + t := by
  have hθ_pos : 0 < bm.largestRoot := hlam.1.trans hlam.2
  have htop_q := bm.tendsto_lowerQuadrature_nhdsLT htop hθ_pos
  have h1 : ∀ᶠ b in 𝓝[<] bm.largestRoot, bm.lowerQuadrature lam + t ≤ bm.lowerQuadrature b :=
    (tendsto_atTop.mp htop_q) (bm.lowerQuadrature lam + t)
  have h2 : ∀ᶠ b in 𝓝[<] bm.largestRoot, b ∈ Ioo lam bm.largestRoot := Ioo_mem_nhdsLT hlam.2
  obtain ⟨b, hb_ge, hb_gt, hb_lt⟩ := (h1.and h2).exists
  have hcont : ContinuousOn bm.lowerQuadrature (Icc lam b) :=
    (bm.continuousOn_lowerQuadrature htop).mono fun v hv ↦
      ⟨hlam.1.trans_le hv.1, hv.2.trans_lt hb_lt⟩
  have hmem : bm.lowerQuadrature lam + t ∈ Icc (bm.lowerQuadrature lam) (bm.lowerQuadrature b) :=
    ⟨by linarith, hb_ge⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hb_gt.le hcont hmem
  exact ⟨u, ⟨hlam.1.trans_le hu_mem.1, hu_mem.2.trans_lt hb_lt⟩, hu_eq⟩

/-- The backward cumulant semigroup $u_t(\lambda)$ solving $\partial_t u_t(\lambda) =
-\psi(u_t(\lambda))$ with initial condition $u_0(\lambda) = \lambda$, constructed via exact
quadrature on $(\Phi(0), \infty)$ and $(0, \Phi(0))$. -/
def cumulantFlow (bm : BranchingMechanism) (t lam : ℝ) : ℝ := by
  classical
  exact
    if lam ≤ 0 then 0
    else if lam = bm.largestRoot then bm.largestRoot
    else if t ≤ 0 then lam
    else if bm.largestRoot < lam then
      if h : ∃ u > bm.largestRoot, bm.upperQuadrature u = bm.upperQuadrature lam - t then
        Classical.choose h
      else lam
    else
      if h : ∃ u ∈ Ioo 0 bm.largestRoot, bm.lowerQuadrature u = bm.lowerQuadrature lam + t then
        Classical.choose h
      else lam

@[simp, grind =]
theorem cumulantFlow_zero_lam (bm : BranchingMechanism) (t : ℝ) :
    bm.cumulantFlow t 0 = 0 := by
  unfold cumulantFlow
  simp

@[simp, grind =]
theorem cumulantFlow_zero_time (bm : BranchingMechanism) {lam : ℝ} (hlam : 0 ≤ lam) :
    bm.cumulantFlow 0 lam = lam := by
  unfold cumulantFlow
  by_cases h0 : lam ≤ 0
  · have hlam0 : lam = 0 := le_antisymm h0 hlam
    simp [hlam0]
  · by_cases hθ : lam = bm.largestRoot
    · rw [hθ] at h0 ⊢
      simp [h0]
    · simp [h0, hθ]

/-- The largest root $\Phi(0)$ is a fixed point of the cumulant flow. -/
theorem cumulantFlow_largestRoot (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    (t : ℝ) : bm.cumulantFlow t bm.largestRoot = bm.largestRoot := by
  unfold cumulantFlow
  by_cases h0 : bm.largestRoot ≤ 0
  · have hθ0 : bm.largestRoot = 0 := le_antisymm h0 (bm.largestRoot_nonneg htop)
    simp [hθ0]
  · simp [h0]

private theorem cumulantFlow_upper_spec (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam t : ℝ} (hlam : bm.largestRoot < lam) (ht : 0 ≤ t) :
    bm.largestRoot < bm.cumulantFlow t lam ∧
      bm.upperQuadrature (bm.cumulantFlow t lam) = bm.upperQuadrature lam - t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bm.cumulantFlow_zero_time ((bm.largestRoot_nonneg htop).trans hlam.le)]
    exact ⟨hlam, by ring⟩
  · have hlam_pos : 0 < lam := (bm.largestRoot_nonneg htop).trans_lt hlam
    have h_ex := bm.exists_upperQuadrature_eq htop hlam ht
    unfold cumulantFlow
    simp only [not_le.mpr hlam_pos, hlam.ne', not_le.mpr ht_pos, hlam, ↓reduceIte, h_ex,
      ↓reduceDIte]
    exact Classical.choose_spec h_ex

private theorem cumulantFlow_lower_spec (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam t : ℝ}
    (hlam : lam ∈ Ioo 0 bm.largestRoot) (ht : 0 ≤ t) :
    bm.cumulantFlow t lam ∈ Ioo 0 bm.largestRoot ∧
      bm.lowerQuadrature (bm.cumulantFlow t lam) = bm.lowerQuadrature lam + t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bm.cumulantFlow_zero_time hlam.1.le]
    exact ⟨hlam, by ring⟩
  · have h_ex := bm.exists_lowerQuadrature_eq htop hlam ht
    unfold cumulantFlow
    simp only [not_le.mpr hlam.1, hlam.2.ne, not_le.mpr ht_pos, not_lt.mpr hlam.2.le, ↓reduceIte,
      h_ex, ↓reduceDIte]
    exact Classical.choose_spec h_ex

/-- The cumulant flow remains strictly positive for $\lambda > 0$ and $t \ge 0$. -/
theorem cumulantFlow_pos (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) : 0 < bm.cumulantFlow t lam := by
  rcases lt_trichotomy lam bm.largestRoot with hlt | heq | hgt
  · exact (bm.cumulantFlow_lower_spec htop ⟨hlam, hlt⟩ ht).1.1
  · rw [heq, bm.cumulantFlow_largestRoot htop]
    linarith
  · exact (bm.largestRoot_nonneg htop).trans_lt (bm.cumulantFlow_upper_spec htop hgt ht).1

/-- The cumulant flow remains nonnegative for $\lambda \ge 0$ and $t \ge 0$. -/
theorem cumulantFlow_nonneg (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ bm.cumulantFlow t lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · exact (bm.cumulantFlow_pos htop ht hpos).le

private theorem tendsto_of_strictMonoOn_open {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hmono : StrictMonoOn f S) {α : Type*} {l : Filter α} {u : α → ℝ} {v : ℝ}
    (hv : v ∈ S) (hu : ∀ᶠ a in l, u a ∈ S) (hf : Tendsto (fun a ↦ f (u a)) l (𝓝 (f v))) :
    Tendsto u l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS v hv
  let δ : ℝ := min (ε / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
  have hvl : v - δ ∈ S := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |v - δ - v| = δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    rw [this]; exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hvr : v + δ ∈ S := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |v + δ - v| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ_pos]
    rw [this]; exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hlt1 : f (v - δ) < f v := hmono hvl hv (by linarith)
  have hlt2 : f v < f (v + δ) := hmono hv hvr (by linarith)
  have hmem : Ioo (f (v - δ)) (f (v + δ)) ∈ 𝓝 (f v) := Ioo_mem_nhds hlt1 hlt2
  filter_upwards [hu, hf hmem] with a ha_S ha_Ioo
  have h1 : v - δ < u a := by
    by_contra hle
    exact not_lt.mpr (hmono.monotoneOn ha_S hvl (not_lt.mp hle)) ha_Ioo.1
  have h2 : u a < v + δ := by
    by_contra hle
    exact not_lt.mpr (hmono.monotoneOn hvr ha_S (not_lt.mp hle)) ha_Ioo.2
  rw [Real.dist_eq, abs_lt]
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  constructor <;> linarith

/-! ### 2. Global ODE Satisfaction, Uniqueness, Semigroup Law, and Asymptotics -/

/-- The cumulant flow satisfies the backward ODE
$\partial_t u_t(\lambda) = -\psi(u_t(\lambda))$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_cumulantFlow (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bm.cumulantFlow s lam)
      (-bm.eval (bm.cumulantFlow t lam)) (Ici 0) t := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [hasDerivWithinAt_const]
  rcases lt_trichotomy lam bm.largestRoot with hlt | rfl | hgt
  · let u : ℝ → ℝ := fun s ↦ bm.cumulantFlow s lam
    have hu_mem : ∀ s ∈ Ici (0 : ℝ), u s ∈ Ioo 0 bm.largestRoot :=
      fun s hs ↦ (bm.cumulantFlow_lower_spec htop ⟨hlam_pos, hlt⟩ hs).1
    have hu_eq : ∀ s ∈ Ici (0 : ℝ),
        bm.lowerQuadrature (u s) = bm.lowerQuadrature lam + s :=
      fun s hs ↦ (bm.cumulantFlow_lower_spec htop ⟨hlam_pos, hlt⟩ hs).2
    have hu_cont : Tendsto u (𝓝[Ici 0] t) (𝓝 (u t)) := by
      refine tendsto_of_strictMonoOn_open isOpen_Ioo (bm.strictMonoOn_lowerQuadrature htop)
        (hu_mem t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hu_mem s hs) ?_
      have hfun : ∀ᶠ s in 𝓝[Ici 0] t,
          bm.lowerQuadrature (u s) = bm.lowerQuadrature lam + s := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hu_eq s hs
      rw [tendsto_congr' hfun, hu_eq t ht]
      exact (continuous_const.add continuous_id).continuousWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hderiv_H := bm.hasDerivAt_lowerQuadrature htop (hu_mem t ht)
    have hslope_H : Tendsto (slope bm.lowerQuadrature (u t)) (𝓝[≠] (u t))
        (𝓝 (-bm.eval (u t))⁻¹) := hasDerivAt_iff_tendsto_slope.mp hderiv_H
    have hu_ne : Tendsto u (𝓝[Ici 0 \ {t}] t) (𝓝[≠] (u t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu_cont.mono_left (nhdsWithin_mono t sdiff_subset), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      intro heq
      have hHs := hu_eq s hs.1
      rw [heq, hu_eq t ht] at hHs
      exact hs.2 (mem_singleton_iff.mpr (by linarith))
    have hcomp := (hslope_H.comp hu_ne).inv₀
      (inv_ne_zero (ne_of_gt (neg_pos.mpr (bm.eval_neg_of_lt_largestRoot htop
        (hu_mem t ht).1 (hu_mem t ht).2))))
    rw [inv_inv] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne_s : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    have hdiff_H : bm.lowerQuadrature (u s) - bm.lowerQuadrature (u t) = s - t := by
      rw [hu_eq s hs.1, hu_eq t ht]; ring
    have hne_u : u s - u t ≠ 0 := by
      intro h0
      have : u s = u t := sub_eq_zero.mp h0
      rw [this, sub_self] at hdiff_H
      exact hne_s hdiff_H.symm
    simp only [Function.comp_apply, slope_def_field, hdiff_H]
    field_simp
    rfl
  · have hconst : (fun s ↦ bm.cumulantFlow s bm.largestRoot) = fun _ ↦ bm.largestRoot :=
      funext (bm.cumulantFlow_largestRoot htop)
    rw [hconst, bm.cumulantFlow_largestRoot htop, bm.eval_largestRoot htop, neg_zero]
    exact hasDerivWithinAt_const _ _ _
  · let u : ℝ → ℝ := fun s ↦ bm.cumulantFlow s lam
    have hu_mem : ∀ s ∈ Ici (0 : ℝ), bm.largestRoot < u s :=
      fun s hs ↦ (bm.cumulantFlow_upper_spec htop hgt hs).1
    have hu_eq : ∀ s ∈ Ici (0 : ℝ),
        bm.upperQuadrature (u s) = bm.upperQuadrature lam - s :=
      fun s hs ↦ (bm.cumulantFlow_upper_spec htop hgt hs).2
    have hu_cont : Tendsto u (𝓝[Ici 0] t) (𝓝 (u t)) := by
      refine tendsto_of_strictMonoOn_open isOpen_Ioi (bm.strictMonoOn_upperQuadrature htop)
        (hu_mem t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hu_mem s hs) ?_
      have hfun : ∀ᶠ s in 𝓝[Ici 0] t,
          bm.upperQuadrature (u s) = bm.upperQuadrature lam - s := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hu_eq s hs
      rw [tendsto_congr' hfun, hu_eq t ht]
      exact (continuous_const.sub continuous_id).continuousWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hderiv_H := bm.hasDerivAt_upperQuadrature htop (hu_mem t ht)
    have hslope_H : Tendsto (slope bm.upperQuadrature (u t)) (𝓝[≠] (u t))
        (𝓝 (bm.eval (u t))⁻¹) := hasDerivAt_iff_tendsto_slope.mp hderiv_H
    have hu_ne : Tendsto u (𝓝[Ici 0 \ {t}] t) (𝓝[≠] (u t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu_cont.mono_left (nhdsWithin_mono t sdiff_subset), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      intro heq
      have hHs := hu_eq s hs.1
      rw [heq, hu_eq t ht] at hHs
      exact hs.2 (mem_singleton_iff.mpr (by linarith))
    have hcomp := ((hslope_H.comp hu_ne).inv₀
      (inv_ne_zero (bm.eval_pos_of_gt_largestRoot htop (hu_mem t ht)).ne')).neg
    rw [inv_inv] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne_s : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    have hdiff_H : bm.upperQuadrature (u s) - bm.upperQuadrature (u t) = -(s - t) := by
      rw [hu_eq s hs.1, hu_eq t ht]; ring
    have hne_u : u s - u t ≠ 0 := by
      intro h0
      have : u s = u t := sub_eq_zero.mp h0
      rw [this, sub_self] at hdiff_H
      exact hne_s (by linarith)
    simp only [Function.comp_apply, slope_def_field, hdiff_H]
    field_simp
    rfl

/-- The cumulant flow is differentiable at every $t > 0$ with derivative $-\psi(u_t(\lambda))$. -/
theorem hasDerivAt_cumulantFlow (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    HasDerivAt (fun s ↦ bm.cumulantFlow s lam) (-bm.eval (bm.cumulantFlow t lam)) t :=
  (bm.hasDerivWithinAt_cumulantFlow htop hlam ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Global uniqueness of positive solutions to the backward cumulant ODE on $[0, \infty)$. -/
theorem eq_cumulantFlow_of_hasDerivWithinAt (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam : ℝ} (hlam : 0 < lam) {y : ℝ → ℝ}
    (hy0 : y 0 = lam) (hy_pos : ∀ s ≥ 0, 0 < y s)
    (hy_deriv : ∀ s ≥ 0, HasDerivWithinAt y (-bm.eval (y s)) (Ici 0) s) :
    ∀ t ≥ 0, y t = bm.cumulantFlow t lam := by
  intro T hT
  let u : ℝ → ℝ := fun s ↦ bm.cumulantFlow s lam
  have hu0 : u 0 = lam := bm.cumulantFlow_zero_time hlam.le
  have hu_pos : ∀ s ≥ 0, 0 < u s := fun s hs ↦ bm.cumulantFlow_pos htop hs hlam
  have hu_deriv : ∀ s ≥ 0, HasDerivWithinAt u (-bm.eval (u s)) (Ici 0) s :=
    fun s hs ↦ bm.hasDerivWithinAt_cumulantFlow htop hlam.le hs
  have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦
    (hy_deriv s hs.1).continuousWithinAt.mono fun _ h ↦ h.1
  have hu_cont : ContinuousOn u (Icc 0 T) := fun s hs ↦
    (hu_deriv s hs.1).continuousWithinAt.mono fun _ h ↦ h.1
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨sy_min, hsy_min, hmin_y⟩ := isCompact_Icc.exists_isMinOn hne hy_cont
  obtain ⟨su_min, hsu_min, hmin_u⟩ := isCompact_Icc.exists_isMinOn hne hu_cont
  obtain ⟨sy_max, hsy_max, hmax_y⟩ := isCompact_Icc.exists_isMaxOn hne hy_cont
  obtain ⟨su_max, hsu_max, hmax_u⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont
  let a : ℝ := min (y sy_min) (u su_min)
  let b : ℝ := max (y sy_max) (u su_max)
  have ha_pos : 0 < a := lt_min (hy_pos sy_min hsy_min.1) (hu_pos su_min hsu_min.1)
  have hsub_ab : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (bm.continuousOn_evalDeriv.mono hsub_ab)
  let L : ℝ := max M 0
  have hLip : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, |bm.eval x₁ - bm.eval x₂| ≤ L * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := bm.eval) (f' := bm.evalDeriv) (s := Icc a b) (C := L)
      (fun x hx ↦ (bm.hasDerivAt_eval (ha_pos.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx ↦ (hM x hx).trans (le_max_left M 0))
      (convex_Icc a b) hx₂ hx₁
    simpa [Real.norm_eq_abs] using hnorm
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * (y s - u s) ^ 2
  have hg_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt g
        (Real.exp (-2 * L * s) * (-2 * L * (y s - u s) ^ 2 +
          2 * (y s - u s) * (-bm.eval (y s) - (-bm.eval (u s)))))
        (Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-2 * L * r))
        ((-2 * L) * Real.exp (-2 * L * s)) (Icc 0 T) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * L * r) (-2 * L) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * L)
      convert hlin.exp.hasDerivWithinAt using 1
      ring
    have hdiff : HasDerivWithinAt (fun r : ℝ ↦ y r - u r)
        (-bm.eval (y s) - (-bm.eval (u s))) (Icc 0 T) s :=
      ((hy_deriv s hs.1).sub (hu_deriv s hs.1)).mono fun _ h ↦ h.1
    have hsq : HasDerivWithinAt (fun r : ℝ ↦ (y r - u r) ^ 2)
        (2 * (y s - u s) * (-bm.eval (y s) - (-bm.eval (u s)))) (Icc 0 T) s := by
      convert hdiff.pow 2 using 1
      ring
    convert hexp.mul hsq using 1
    ring
  have hg_anti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    have hs' : s ∈ Icc 0 T := interior_subset hs
    have hy_ab : y s ∈ Icc a b := ⟨(min_le_left _ _).trans (hmin_y hs'),
      (hmax_y hs').trans (le_max_left _ _)⟩
    have hu_ab : u s ∈ Icc a b := ⟨(min_le_right _ _).trans (hmin_u hs'),
      (hmax_u hs').trans (le_max_right _ _)⟩
    have hlip_s : |bm.eval (y s) - bm.eval (u s)| ≤ L * |y s - u s| := hLip _ hy_ab _ hu_ab
    have hinner : -2 * L * (y s - u s) ^ 2 +
        2 * (y s - u s) * (-bm.eval (y s) - (-bm.eval (u s))) ≤ 0 := by
      have h1 : (y s - u s) * (-bm.eval (y s) - (-bm.eval (u s))) ≤
          |y s - u s| * |bm.eval (y s) - bm.eval (u s)| := by
        calc (y s - u s) * (-bm.eval (y s) - (-bm.eval (u s)))
            ≤ |(y s - u s) * (-(bm.eval (y s) - bm.eval (u s)))| := by
              have heq : -bm.eval (y s) - (-bm.eval (u s)) =
                  -(bm.eval (y s) - bm.eval (u s)) := by ring
              rw [heq]
              exact le_abs_self _
          _ = |y s - u s| * |bm.eval (y s) - bm.eval (u s)| := by rw [abs_mul, abs_neg]
      have h2 : |y s - u s| * |bm.eval (y s) - bm.eval (u s)| ≤ L * (y s - u s) ^ 2 := by
        calc |y s - u s| * |bm.eval (y s) - bm.eval (u s)|
            ≤ |y s - u s| * (L * |y s - u s|) := mul_le_mul_of_nonneg_left hlip_s (abs_nonneg _)
          _ = L * |y s - u s| ^ 2 := by ring
          _ = L * (y s - u s) ^ 2 := by rw [sq_abs]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
  have hgT_le : g T ≤ g 0 := hg_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hg0 : g 0 = 0 := by simp [g, hy0, hu0]
  rw [hg0] at hgT_le
  have hgT_nn : 0 ≤ g T := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hsq0 : (y T - u T) ^ 2 = 0 := by
    have hmul0 : Real.exp (-2 * L * T) * (y T - u T) ^ 2 = 0 := le_antisymm hgT_le hgT_nn
    exact (mul_eq_zero.mp hmul0).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Semigroup property of the cumulant flow: $u_{s + t}(\lambda) = u_s(u_t(\lambda))$ for all
$s, t, \lambda \ge 0$. -/
theorem cumulantFlow_add (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {s t lam : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    bm.cumulantFlow (s + t) lam = bm.cumulantFlow s (bm.cumulantFlow t lam) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  rcases lt_trichotomy lam bm.largestRoot with hlt | rfl | hgt
  · have h1 := bm.cumulantFlow_lower_spec htop ⟨hlam_pos, hlt⟩ ht
    have h2 := bm.cumulantFlow_lower_spec htop h1.1 hs
    have h3 := bm.cumulantFlow_lower_spec htop ⟨hlam_pos, hlt⟩ (add_nonneg hs ht)
    apply (bm.strictMonoOn_lowerQuadrature htop).injOn h3.1 h2.1
    rw [h3.2, h2.2, h1.2]
    ring
  · simp [bm.cumulantFlow_largestRoot htop]
  · have h1 := bm.cumulantFlow_upper_spec htop hgt ht
    have h2 := bm.cumulantFlow_upper_spec htop h1.1 hs
    have h3 := bm.cumulantFlow_upper_spec htop hgt (add_nonneg hs ht)
    apply (bm.strictMonoOn_upperQuadrature htop).injOn h3.1 h2.1
    rw [h3.2, h2.2, h1.2]
    ring

/-- The cumulant flow $\lambda \mapsto u_t(\lambda)$ is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_cumulantFlow (bm : BranchingMechanism) (htop : Tendsto bm.eval atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (bm.cumulantFlow t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases eq_or_lt_of_le hlam₁ with rfl | h1_pos
  · simpa using bm.cumulantFlow_nonneg htop ht hlam₂
  have h2_pos : 0 < lam₂ := h1_pos.trans_le hle
  rcases lt_trichotomy lam₁ bm.largestRoot with h1_lt | rfl | h1_gt
  · rcases lt_trichotomy lam₂ bm.largestRoot with h2_lt | rfl | h2_gt
    · have s1 := bm.cumulantFlow_lower_spec htop ⟨h1_pos, h1_lt⟩ ht
      have s2 := bm.cumulantFlow_lower_spec htop ⟨h2_pos, h2_lt⟩ ht
      have hH : bm.lowerQuadrature (bm.cumulantFlow t lam₁) ≤
          bm.lowerQuadrature (bm.cumulantFlow t lam₂) := by
        rw [s1.2, s2.2]
        have hq := (bm.strictMonoOn_lowerQuadrature htop).monotoneOn
          ⟨h1_pos, h1_lt⟩ ⟨h2_pos, h2_lt⟩ hle
        linarith
      by_contra hgt_u
      push Not at hgt_u
      exact not_lt.mpr hH (bm.strictMonoOn_lowerQuadrature htop s2.1 s1.1 hgt_u)
    · rw [bm.cumulantFlow_largestRoot htop]
      exact (bm.cumulantFlow_lower_spec htop ⟨h1_pos, h1_lt⟩ ht).1.2.le
    · exact (bm.cumulantFlow_lower_spec htop ⟨h1_pos, h1_lt⟩ ht).1.2.le.trans
        (bm.cumulantFlow_upper_spec htop h2_gt ht).1.le
  · rw [bm.cumulantFlow_largestRoot htop]
    rcases eq_or_lt_of_le hle with rfl | h2_gt
    · rw [bm.cumulantFlow_largestRoot htop]
    · exact (bm.cumulantFlow_upper_spec htop h2_gt ht).1.le
  · have h2_gt : bm.largestRoot < lam₂ := h1_gt.trans_le hle
    have s1 := bm.cumulantFlow_upper_spec htop h1_gt ht
    have s2 := bm.cumulantFlow_upper_spec htop h2_gt ht
    have hH : bm.upperQuadrature (bm.cumulantFlow t lam₁) ≤
        bm.upperQuadrature (bm.cumulantFlow t lam₂) := by
      rw [s1.2, s2.2]
      have := (bm.strictMonoOn_upperQuadrature htop).monotoneOn h1_gt h2_gt hle
      linarith
    by_contra hgt_u
    push Not at hgt_u
    exact not_lt.mpr hH (bm.strictMonoOn_upperQuadrature htop s2.1 s1.1 hgt_u)

/-- Long-time convergence: for every $\lambda > 0$, $u_t(\lambda) \to \Phi(0)$ as $t \to \infty$. -/
theorem tendsto_cumulantFlow_atTop_time (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ bm.cumulantFlow t lam) atTop (𝓝 bm.largestRoot) := by
  rcases lt_trichotomy lam bm.largestRoot with hlt | rfl | hgt
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hθ_pos : 0 < bm.largestRoot := hlam.trans hlt
    let δ : ℝ := min (ε / 2) (bm.largestRoot / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hθ_pos)
    have hmem : bm.largestRoot - δ ∈ Ioo 0 bm.largestRoot :=
      ⟨by linarith [min_le_right (ε / 2) (bm.largestRoot / 2)], by linarith⟩
    let T : ℝ := max 0 (bm.lowerQuadrature (bm.largestRoot - δ) - bm.lowerQuadrature lam) + 1
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 : 0 ≤ t := by
      have : 0 ≤ max 0 (bm.lowerQuadrature (bm.largestRoot - δ) - bm.lowerQuadrature lam) :=
        le_max_left _ _
      linarith
    have spec := bm.cumulantFlow_lower_spec htop ⟨hlam, hlt⟩ ht0
    have hH : bm.lowerQuadrature (bm.largestRoot - δ) <
        bm.lowerQuadrature (bm.cumulantFlow t lam) := by
      rw [spec.2]
      have : bm.lowerQuadrature (bm.largestRoot - δ) - bm.lowerQuadrature lam < t := by
        linarith [le_max_right (0 : ℝ)
          (bm.lowerQuadrature (bm.largestRoot - δ) - bm.lowerQuadrature lam)]
      linarith
    have hgt_u : bm.largestRoot - δ < bm.cumulantFlow t lam := by
      by_contra hle
      exact not_lt.mpr ((bm.strictMonoOn_lowerQuadrature htop).monotoneOn spec.1 hmem
        (not_lt.mp hle)) hH
    rw [Real.dist_eq, abs_lt]
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    constructor <;> linarith [spec.1.2]
  · simp_rw [bm.cumulantFlow_largestRoot htop]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    let T : ℝ := max 0 (bm.upperQuadrature lam - bm.upperQuadrature (bm.largestRoot + δ)) + 1
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 : 0 ≤ t := by
      have : 0 ≤ max 0 (bm.upperQuadrature lam - bm.upperQuadrature (bm.largestRoot + δ)) :=
        le_max_left _ _
      linarith
    have spec := bm.cumulantFlow_upper_spec htop hgt ht0
    have hH : bm.upperQuadrature (bm.cumulantFlow t lam) <
        bm.upperQuadrature (bm.largestRoot + δ) := by
      rw [spec.2]
      have : bm.upperQuadrature lam - bm.upperQuadrature (bm.largestRoot + δ) < t := by
        linarith [le_max_right (0 : ℝ)
          (bm.upperQuadrature lam - bm.upperQuadrature (bm.largestRoot + δ))]
      linarith
    have hlt_u : bm.cumulantFlow t lam < bm.largestRoot + δ := by
      by_contra hge
      exact not_lt.mpr ((bm.strictMonoOn_upperQuadrature htop).monotoneOn
        (by linarith : bm.largestRoot < bm.largestRoot + δ) spec.1 (not_lt.mp hge)) hH
    rw [Real.dist_eq, abs_lt]
    dsimp [δ] at hlt_u
    constructor <;> linarith [spec.1]

/-! ### 3. Grey's Extinction Theorem -/

private theorem integral_Ioi_inv_eval_eq (bm : BranchingMechanism)
    (hgrey : bm.IsGreyExtinguishing) {v : ℝ} (hv : bm.largestRoot < v) :
    ∫ u in Ioi v, (bm.eval u)⁻¹ =
      (∫ u in Ioi (bm.largestRoot + 1), (bm.eval u)⁻¹) - bm.upperQuadrature v := by
  obtain ⟨htop, hgrey_fin⟩ := bm.isGreyExtinguishing_iff.mp hgrey
  have hint_v : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi v) volume :=
    (bm.greyIntegral_lt_top_iff_integrableOn htop hv).mp
      ((bm.greyIntegral_lt_top_iff htop hv).mpr hgrey_fin)
  have hint_1 : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi (bm.largestRoot + 1)) volume :=
    (bm.greyIntegral_lt_top_iff_integrableOn htop (by linarith)).mp hgrey_fin
  rcases le_total v (bm.largestRoot + 1) with hle | hge
  · have hunion : Ioi v = Ioc v (bm.largestRoot + 1) ∪ Ioi (bm.largestRoot + 1) :=
      (Ioc_union_Ioi_eq_Ioi hle).symm
    have hdisj : Disjoint (Ioc v (bm.largestRoot + 1)) (Ioi (bm.largestRoot + 1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hint_Ioc :
        IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioc v (bm.largestRoot + 1)) volume :=
      (bm.intervalIntegrable_inv_eval htop hv (by linarith)).1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_1]
    have hquad : bm.upperQuadrature v = -(∫ u in Ioc v (bm.largestRoot + 1), (bm.eval u)⁻¹) := by
      rw [upperQuadrature, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hle]
    linarith
  · have hunion : Ioi (bm.largestRoot + 1) = Ioc (bm.largestRoot + 1) v ∪ Ioi v :=
      (Ioc_union_Ioi_eq_Ioi hge).symm
    have hdisj : Disjoint (Ioc (bm.largestRoot + 1) v) (Ioi v) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hint_Ioc :
        IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioc (bm.largestRoot + 1) v) volume :=
      (bm.intervalIntegrable_inv_eval htop (by linarith) hv).1
    have hsplit : ∫ u in Ioi (bm.largestRoot + 1), (bm.eval u)⁻¹ =
        (∫ u in Ioc (bm.largestRoot + 1) v, (bm.eval u)⁻¹) + ∫ u in Ioi v, (bm.eval u)⁻¹ := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_v
    have hquad : bm.upperQuadrature v = ∫ u in Ioc (bm.largestRoot + 1) v, (bm.eval u)⁻¹ := by
      rw [upperQuadrature, intervalIntegral.integral_of_le hge]
    linarith

/-- Grey's extinction theorem (extinguishing direction): if Grey's condition holds and $t > 0$,
then $u_t(\lambda)$ converges as $\lambda \to \infty$ to a unique finite limit $v > \Phi(0)$
satisfying $\int_v^\infty \psi(u)^{-1}\,\mathrm{d}u = t$. -/
theorem exists_tendsto_cumulantFlow_of_isGreyExtinguishing (bm : BranchingMechanism)
    (hgrey : bm.IsGreyExtinguishing) {t : ℝ} (ht : 0 < t) :
    ∃ v > bm.largestRoot,
      Tendsto (fun lam ↦ bm.cumulantFlow t lam) atTop (𝓝 v) ∧
      bm.greyIntegral v = ENNReal.ofReal t := by
  obtain ⟨htop, hgrey_fin⟩ := bm.isGreyExtinguishing_iff.mp hgrey
  have hint_1 : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi (bm.largestRoot + 1)) volume :=
    (bm.greyIntegral_lt_top_iff_integrableOn htop (by linarith)).mp hgrey_fin
  let G : ℝ := ∫ u in Ioi (bm.largestRoot + 1), (bm.eval u)⁻¹
  have hlim_H : Tendsto bm.upperQuadrature atTop (𝓝 G) :=
    intervalIntegral_tendsto_integral_Ioi (bm.largestRoot + 1) hint_1 tendsto_id
  have hlt_a : ∀ᶠ a in 𝓝[>] bm.largestRoot, bm.upperQuadrature a ≤ G - t :=
    (tendsto_atBot.mp (bm.tendsto_upperQuadrature_nhdsGT htop)) (G - t)
  have hgt_b : ∀ᶠ b in atTop, G - t < bm.upperQuadrature b :=
    (tendsto_order.mp hlim_H).1 (G - t) (by linarith)
  obtain ⟨a, ha_le, ha_gt⟩ := (hlt_a.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_ge⟩ := (hgt_b.and (eventually_ge_atTop a)).exists
  have hcont : ContinuousOn bm.upperQuadrature (Icc a b) :=
    (bm.continuousOn_upperQuadrature htop).mono fun u hu ↦ ha_gt.trans_le hu.1
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hb_ge hcont ⟨ha_le, hb_gt.le⟩
  have hv_gt : bm.largestRoot < v := ha_gt.trans_le hv_mem.1
  refine ⟨v, hv_gt, ?_, ?_⟩
  · refine tendsto_of_strictMonoOn_open isOpen_Ioi
      (bm.strictMonoOn_upperQuadrature htop) hv_gt ?_ ?_
    · filter_upwards [eventually_gt_atTop bm.largestRoot] with lam hlam
      exact (bm.cumulantFlow_upper_spec htop hlam ht.le).1
    · have hcongr : ∀ᶠ lam in atTop,
          bm.upperQuadrature (bm.cumulantFlow t lam) = bm.upperQuadrature lam - t := by
        filter_upwards [eventually_gt_atTop bm.largestRoot] with lam hlam
        exact (bm.cumulantFlow_upper_spec htop hlam ht.le).2
      rw [tendsto_congr' hcongr, hv_eq]
      exact hlim_H.sub tendsto_const_nhds
  · have hint_v : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi v) volume :=
      (bm.greyIntegral_lt_top_iff_integrableOn htop hv_gt).mp
        ((bm.greyIntegral_lt_top_iff htop hv_gt).mpr hgrey_fin)
    have hval : ∫ u in Ioi v, (bm.eval u)⁻¹ = t := by
      rw [bm.integral_Ioi_inv_eval_eq hgrey hv_gt, hv_eq]
      ring
    rw [greyIntegral_def, ← hval]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi v)] fun u : ℝ ↦ (bm.eval u)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact inv_nonneg.mpr (bm.eval_pos_of_gt_largestRoot htop (hv_gt.trans hu)).le
    exact (ofReal_integral_eq_lintegral_ofReal hint_v hnn).symm

/-- Grey's extinction theorem (non-extinguishing direction): if $\psi(\lambda) \to \infty$ and
Grey's condition fails, then $u_t(\lambda) \to \infty$ as $\lambda \to \infty$ for every
$t \ge 0$. -/
theorem tendsto_cumulantFlow_atTop_of_not_isGreyExtinguishing (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) (hngrey : ¬ bm.IsGreyExtinguishing) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun lam ↦ bm.cumulantFlow t lam) atTop atTop := by
  have hinf : bm.greyIntegral (bm.largestRoot + 1) = ⊤ := by
    rw [isGreyExtinguishing_iff] at hngrey
    push Not at hngrey
    exact top_unique (hngrey htop)
  have hH_top : Tendsto bm.upperQuadrature atTop atTop := by
    rw [tendsto_atTop]
    intro M
    by_contra hnot
    rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
    have hbdd : ∀ u ≥ bm.largestRoot + 1, bm.upperQuadrature u ≤ M := by
      intro u hu
      obtain ⟨w, hw_ge, hw_lt⟩ := hnot u
      have hw_lt' : bm.upperQuadrature w < M := not_le.mp hw_lt
      have hu_mem : u ∈ Ioi bm.largestRoot := mem_Ioi.mpr (by linarith)
      have hw_mem : w ∈ Ioi bm.largestRoot := mem_Ioi.mpr (by linarith)
      exact ((bm.strictMonoOn_upperQuadrature htop).monotoneOn hu_mem hw_mem hw_ge).trans
        hw_lt'.le
    have hseq : ∀ n : ℕ, ∫⁻ u in Ioc (bm.largestRoot + 1) (bm.largestRoot + 1 + n),
        ENNReal.ofReal ((bm.eval u)⁻¹) ≤ ENNReal.ofReal (max M 0) := by
      intro n
      have hn : bm.largestRoot + 1 ≤ bm.largestRoot + 1 + n := by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hint_n : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹)
          (Ioc (bm.largestRoot + 1) (bm.largestRoot + 1 + n)) volume :=
        (bm.intervalIntegrable_inv_eval htop (by linarith) (by linarith)).1
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (bm.largestRoot + 1) (bm.largestRoot + 1 + n))]
          fun u : ℝ ↦ (bm.eval u)⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact inv_nonneg.mpr (bm.eval_pos_of_gt_largestRoot htop (by linarith [hu.1])).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn,
        ← intervalIntegral.integral_of_le hn]
      exact ENNReal.ofReal_le_ofReal ((hbdd _ hn).trans (le_max_left _ _))
    have hcov : Ioi (bm.largestRoot + 1) =
        ⋃ n : ℕ, Ioc (bm.largestRoot + 1) (bm.largestRoot + 1 + n) := by
      ext u
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      constructor
      · intro hu
        obtain ⟨n, hn⟩ := exists_nat_gt (u - (bm.largestRoot + 1))
        exact ⟨n, hu, by linarith⟩
      · rintro ⟨_, hu, _⟩; exact hu
    have hmono_sets :
        Monotone (fun n : ℕ ↦ Ioc (bm.largestRoot + 1) (bm.largestRoot + 1 + n)) := by
      intro m n hmn u hu
      exact ⟨hu.1, hu.2.trans (by gcongr)⟩
    have hle_top : bm.greyIntegral (bm.largestRoot + 1) ≤ ENNReal.ofReal (max M 0) := by
      rw [greyIntegral_def, hcov, setLIntegral_iUnion_of_directed _ hmono_sets.directed_le]
      exact iSup_le hseq
    rw [hinf] at hle_top
    exact not_lt_of_ge hle_top ENNReal.ofReal_lt_top
  rw [tendsto_atTop]
  intro M
  let M' : ℝ := max M (bm.largestRoot + 1)
  have hM'_gt : bm.largestRoot < M' := by linarith [le_max_right M (bm.largestRoot + 1)]
  have hev : ∀ᶠ lam in atTop, bm.upperQuadrature M' + t ≤ bm.upperQuadrature lam :=
    (tendsto_atTop.mp hH_top) (bm.upperQuadrature M' + t)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop bm.largestRoot))
  rw [eventually_atTop]
  refine ⟨L, fun lam hlam ↦ ?_⟩
  obtain ⟨hH_le, hlam_gt⟩ := hL lam hlam
  have spec := bm.cumulantFlow_upper_spec htop hlam_gt ht
  have hH_u : bm.upperQuadrature M' ≤ bm.upperQuadrature (bm.cumulantFlow t lam) := by
    rw [spec.2]; linarith
  have hM'_le : M' ≤ bm.cumulantFlow t lam := by
    by_contra hlt_u
    push Not at hlt_u
    exact not_lt.mpr hH_u (bm.strictMonoOn_upperQuadrature htop spec.1 hM'_gt hlt_u)
  exact (le_max_left M (bm.largestRoot + 1)).trans hM'_le

/-- Grey's extinction criterion: under $\psi(\lambda) \to \infty$, Grey's integral is finite if
and only if $\lim_{\lambda \to \infty} u_t(\lambda)$ exists in $\mathbb{R}$ for every $t > 0$. -/
theorem isGreyExtinguishing_iff_exists_tendsto_cumulantFlow (bm : BranchingMechanism)
    (htop : Tendsto bm.eval atTop atTop) :
    bm.IsGreyExtinguishing ↔
      ∀ t > 0, ∃ v : ℝ, Tendsto (fun lam ↦ bm.cumulantFlow t lam) atTop (𝓝 v) := by
  constructor
  · intro hgrey t ht
    obtain ⟨v, _, hlim, _⟩ := bm.exists_tendsto_cumulantFlow_of_isGreyExtinguishing hgrey ht
    exact ⟨v, hlim⟩
  · intro hex
    by_contra hngrey
    obtain ⟨v, hlim⟩ := hex 1 one_pos
    have hdiv := bm.tendsto_cumulantFlow_atTop_of_not_isGreyExtinguishing htop hngrey zero_le_one
    have h1 : ∀ᶠ lam in atTop, bm.cumulantFlow 1 lam < v + 1 :=
      (tendsto_order.mp hlim).2 (v + 1) (by linarith)
    have h2 : ∀ᶠ lam in atTop, v + 1 ≤ bm.cumulantFlow 1 lam :=
      (tendsto_atTop.mp hdiv) (v + 1)
    obtain ⟨lam, hlt, hge⟩ := (h1.and h2).exists
    linarith

/-! ### 4. Explicit Examples -/

/-- Critical Feller diffusion $\psi(\lambda) = \beta \lambda^2$ ($\beta > 0$) has largest root
$0$, is nonlinear, satisfies Grey's extinction condition, and has explicit cumulant semigroup
$u_t(\lambda) = \lambda / (1 + \beta \lambda t)$. -/
theorem feller_critical_properties {β : ℝ} (hβ : 0 < β) :
    let bm := feller 0 β hβ.le
    bm.largestRoot = 0 ∧
      bm.IsNonlinear ∧
      Tendsto bm.eval atTop atTop ∧
      bm.IsGreyExtinguishing ∧
      ∀ t ≥ 0, ∀ lam ≥ 0, bm.cumulantFlow t lam = lam / (1 + β * lam * t) := by
  intro bm
  have heval : ∀ lam : ℝ, bm.eval lam = β * lam ^ 2 := fun lam ↦ by
    simp [bm]
  have htop : Tendsto bm.eval atTop atTop :=
    bm.tendsto_eval_atTop_of_diffusion_pos (by simp [bm, hβ])
  have hroot : bm.largestRoot = 0 := by
    have h0 : bm.eval bm.largestRoot = 0 := bm.eval_largestRoot htop
    rw [heval] at h0
    have hsq : bm.largestRoot ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hβ.ne'
    exact sq_eq_zero_iff.mp hsq
  have hnl : bm.IsNonlinear := bm.isNonlinear_iff.mpr (Or.inl (by simp [bm, hβ]))
  have hgrey : bm.IsGreyExtinguishing := by
    refine bm.isGreyExtinguishing_iff.mpr ⟨htop, ?_⟩
    rw [bm.greyIntegral_lt_top_iff_integrableOn htop (by linarith), hroot, zero_add]
    have hcongr : EqOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (fun u : ℝ ↦ β⁻¹ * (u ^ 2)⁻¹) (Ioi 1) := by
      intro u _
      dsimp only
      rw [heval, mul_inv]
    rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
    have hint_sq : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Ioi (1 : ℝ)) volume := by
      have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) one_pos
      refine h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hu_pos : 0 < u := one_pos.trans hu
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
        Real.rpow_natCast]
    exact hint_sq.const_mul β⁻¹
  refine ⟨hroot, hnl, htop, hgrey, ?_⟩
  intro t ht lam hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  symm
  refine bm.eq_cumulantFlow_of_hasDerivWithinAt htop hlam_pos
    (y := fun s ↦ lam / (1 + β * lam * s))
    (by simp) (fun s hs ↦ div_pos hlam_pos (by
      have hprod : 0 ≤ β * lam * s := mul_nonneg (mul_nonneg hβ.le hlam_pos.le) hs
      linarith)) (fun s hs ↦ ?_) t ht
  have hprod : 0 ≤ β * lam * s := mul_nonneg (mul_nonneg hβ.le hlam_pos.le) hs
  have hden : 1 + β * lam * s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + β * lam * r) (β * lam) s := by
    simpa using ((hasDerivAt_id s).const_mul (β * lam)).const_add 1
  have h2 := (hasDerivAt_const s lam).div h1 hden
  convert h2.hasDerivWithinAt using 1
  rw [heval]
  field_simp
  ring

/-- Pure linear death $\psi(\lambda) = c \lambda$ ($c > 0$) has largest root $0$, is not
nonlinear, fails Grey's extinction condition, and has explicit cumulant semigroup
$u_t(\lambda) = \lambda e^{-c t}$. -/
theorem linear_death_properties {c : ℝ} (hc : 0 < c) :
    let bm := linear (-c)
    bm.largestRoot = 0 ∧
      ¬ bm.IsNonlinear ∧
      Tendsto bm.eval atTop atTop ∧
      ¬ bm.IsGreyExtinguishing ∧
      ∀ t ≥ 0, ∀ lam ≥ 0, bm.cumulantFlow t lam = lam * Real.exp (-c * t) := by
  intro bm
  have heval : ∀ lam : ℝ, bm.eval lam = c * lam := fun lam ↦ by
    simp [bm]
  have htop : Tendsto bm.eval atTop atTop :=
    (bm.tendsto_eval_atTop_iff).mpr ⟨1, one_pos, by rw [heval]; linarith⟩
  have hroot : bm.largestRoot = 0 := by
    have h0 : bm.eval bm.largestRoot = 0 := bm.eval_largestRoot htop
    rw [heval] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc.ne'
  have hnotnl : ¬ bm.IsNonlinear := by
    simp [bm, isNonlinear_iff]
  have hnotgrey : ¬ bm.IsGreyExtinguishing := by
    intro hgrey
    have hgrey_fin := (bm.isGreyExtinguishing_iff.mp hgrey).2
    have hint := (bm.greyIntegral_lt_top_iff_integrableOn htop (by linarith)).mp hgrey_fin
    rw [hroot, zero_add] at hint
    have hcongr : EqOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (fun u : ℝ ↦ c⁻¹ * u⁻¹) (Ioi 1) := by
      intro u _
      dsimp only
      rw [heval, mul_inv]
    rw [integrableOn_congr_fun hcongr measurableSet_Ioi] at hint
    have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioi (1 : ℝ)) volume := by
      have hmul : IntegrableOn (fun u : ℝ ↦ c * (c⁻¹ * u⁻¹)) (Ioi (1 : ℝ)) volume :=
        hint.const_mul c
      refine hmul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [mul_inv_cancel_left₀ hc.ne']
    have hnot : ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_iff (s := -1) one_pos).not.mpr (lt_irrefl _)
    apply hnot
    refine hinv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg_one]
  refine ⟨hroot, hnotnl, htop, hnotgrey, ?_⟩
  intro t ht lam hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  symm
  refine bm.eq_cumulantFlow_of_hasDerivWithinAt htop hlam_pos
    (y := fun s ↦ lam * Real.exp (-c * s)) (by simp)
    (fun s _ ↦ mul_pos hlam_pos (Real.exp_pos _)) (fun s _ ↦ ?_) t ht
  have hlin : HasDerivAt (fun r : ℝ ↦ -c * r) (-c) s := by
    simpa using (hasDerivAt_id s).const_mul (-c)
  have h2 := hlin.exp.const_mul lam
  convert h2.hasDerivWithinAt using 1
  rw [heval]
  ring

/-- The Dirac measure at $1$ is a spectrally positive Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_dirac_one :
    IsSpectrallyPositiveLevyMeasure (Measure.dirac (1 : ℝ)) := by
  rw [isSpectrallyPositiveLevyMeasure_iff, isLevyMeasure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp

/-- A pure-jump non-Gaussian branching mechanism ($\alpha = -1$, $\beta = 0$, $\pi = \delta_1$)
is nonlinear, strictly convex on $[0, \infty)$, diverges to $+\infty$, and does not satisfy
Grey's extinction condition. -/
theorem pureJump_dirac_one_properties :
    let bm : BranchingMechanism :=
      ⟨-1, 0, le_rfl, Measure.dirac 1, isSpectrallyPositiveLevyMeasure_dirac_one⟩
    bm.IsNonlinear ∧
      StrictConvexOn ℝ (Ici 0) bm.eval ∧
      Tendsto bm.eval atTop atTop ∧
      ¬ bm.IsGreyExtinguishing := by
  intro bm
  have hπ_ne : bm.levyMeasure ≠ 0 := by
    intro h0
    have h1 : (Measure.dirac (1 : ℝ)) univ = 0 := by
      change bm.levyMeasure univ = 0
      simp [h0]
    simp at h1
  have hnl : bm.IsNonlinear := bm.isNonlinear_iff.mpr (Or.inr hπ_ne)
  have heval : ∀ lam : ℝ, bm.eval lam = 2 * lam + Real.exp (-lam) - 1 := by
    intro lam
    rw [eval_def]
    have hint : ∫ r in Ioi (0 : ℝ), jumpIntegrand lam r ∂Measure.dirac 1 =
        jumpIntegrand lam 1 := by
      rw [setIntegral_dirac (jumpIntegrand lam) (1 : ℝ) (Ioi (0 : ℝ))]
      simp
    change -(-1) * lam + 0 * lam ^ 2 +
      ∫ r in Ioi (0 : ℝ), jumpIntegrand lam r ∂Measure.dirac 1 = _
    rw [hint, jumpIntegrand_def]
    simp
    ring
  have htop : Tendsto bm.eval atTop atTop :=
    (bm.tendsto_eval_atTop_iff).mpr ⟨1, one_pos, by
      rw [heval]
      linarith [Real.exp_pos (-1 : ℝ)]⟩
  have hroot : bm.largestRoot = 0 := by
    have hnn := bm.largestRoot_nonneg htop
    by_contra hne
    have hpos : 0 < bm.largestRoot := lt_of_le_of_ne hnn (Ne.symm hne)
    have h0 : bm.eval bm.largestRoot = 0 := bm.eval_largestRoot htop
    rw [heval] at h0
    have hexp := Real.add_one_le_exp (-bm.largestRoot)
    linarith
  have hnotgrey : ¬ bm.IsGreyExtinguishing := by
    intro hgrey
    have hgrey_fin := (bm.isGreyExtinguishing_iff.mp hgrey).2
    have hint := (bm.greyIntegral_lt_top_iff_integrableOn htop (by linarith)).mp hgrey_fin
    rw [hroot, zero_add] at hint
    have hle : IntegrableOn (fun u : ℝ ↦ (2 * u)⁻¹) (Ioi (1 : ℝ)) volume := by
      refine hint.mono' ?_ ?_
      · have hcont : ContinuousOn (fun u : ℝ ↦ (2 * u)⁻¹) (Ioi (1 : ℝ)) :=
          ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ by linarith [mem_Ioi.mp hu]
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu1 : 1 < u := hu
        have h2u_pos : 0 < 2 * u := by linarith
        have hψ_pos : 0 < bm.eval u := bm.eval_pos_of_gt_largestRoot htop (by linarith)
        have hψ_le : bm.eval u ≤ 2 * u := by
          rw [heval]
          have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2u_pos)]
        exact inv_anti₀ hψ_pos hψ_le
    have hinv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioi (1 : ℝ)) volume := by
      have hmul : IntegrableOn (fun u : ℝ ↦ 2 * (2 * u)⁻¹) (Ioi (1 : ℝ)) volume :=
        hle.const_mul (2 : ℝ)
      refine hmul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [mul_inv, mul_inv_cancel_left₀ (by norm_num)]
    have hnot : ¬ IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_iff (s := -1) one_pos).not.mpr (lt_irrefl _)
    apply hnot
    refine hinv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg_one]
  exact ⟨hnl, bm.strictConvexOn_eval_Ici hnl, htop, hnotgrey⟩

/-- Supercritical Feller diffusion $\psi(\lambda) = -\alpha \lambda + \beta \lambda^2$
($\alpha > 0$, $\beta > 0$) has strictly positive largest root $\Phi(0) = \alpha / \beta > 0$,
$\psi'(\Phi(0)) > 0$, $\psi(\lambda) < 0$ on $(0, \alpha / \beta)$, is nonlinear, diverges to
$+\infty$, satisfies Grey's extinction condition, and has explicit logistic cumulant flow
$u_t(\lambda) = \alpha \lambda / (\beta \lambda + (\alpha - \beta \lambda) e^{-\alpha t})$. -/
theorem feller_supercritical_properties {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let bm := feller α β hβ.le
    bm.largestRoot = α / β ∧
      0 < bm.largestRoot ∧
      bm.IsNonlinear ∧
      Tendsto bm.eval atTop atTop ∧
      bm.IsGreyExtinguishing ∧
      0 < bm.evalDeriv bm.largestRoot ∧
      (∀ lam ∈ Ioo 0 (α / β), bm.eval lam < 0) ∧
      ∀ t ≥ 0, ∀ lam ≥ 0,
        bm.cumulantFlow t lam = (α * lam) / (β * lam + (α - β * lam) * Real.exp (-α * t)) := by
  intro bm
  have heval : ∀ lam : ℝ, bm.eval lam = -α * lam + β * lam ^ 2 := fun lam ↦ by
    simp [bm]
  have htop : Tendsto bm.eval atTop atTop :=
    bm.tendsto_eval_atTop_of_diffusion_pos (by simp [bm, hβ])
  have hθ_pos : α / β ≤ bm.largestRoot := by
    rw [largestRoot_def, laplaceRightInverse_def]
    refine le_csSup ?_ ⟨(div_pos hα hβ).le, ?_⟩
    · rw [tendsto_atTop_atTop] at htop
      obtain ⟨M, hM⟩ := htop 1
      refine ⟨max M 0, fun w hw ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      linarith [hM w ((le_max_left M 0).trans hlt.le), hw.2]
    · rw [heval]
      have hβ0 : β ≠ 0 := hβ.ne'
      field_simp
      linarith
  have hθ_gt0 : 0 < bm.largestRoot := lt_of_lt_of_le (div_pos hα hβ) hθ_pos
  have hroot : bm.largestRoot = α / β := by
    have h0 : bm.eval bm.largestRoot = 0 := bm.eval_largestRoot htop
    rw [heval] at h0
    have hfac : bm.largestRoot * (β * bm.largestRoot - α) = 0 := by linarith
    have hlin : β * bm.largestRoot - α = 0 := (mul_eq_zero.mp hfac).resolve_left hθ_gt0.ne'
    exact (eq_div_iff hβ.ne').mpr (by linarith)
  have hnl : bm.IsNonlinear := bm.isNonlinear_of_largestRoot_pos htop hθ_gt0
  have hgrey : bm.IsGreyExtinguishing := by
    refine bm.isGreyExtinguishing_iff.mpr ⟨htop, ?_⟩
    have hgt : bm.largestRoot < 2 * (α / β) := by rw [hroot]; linarith [div_pos hα hβ]
    rw [← bm.greyIntegral_lt_top_iff htop hgt,
      bm.greyIntegral_lt_top_iff_integrableOn htop hgt]
    have hle : IntegrableOn (fun u : ℝ ↦ (bm.eval u)⁻¹) (Ioi (2 * (α / β))) volume := by
      have hint_sq : IntegrableOn (fun u : ℝ ↦ (β / 2)⁻¹ * (u ^ 2)⁻¹)
          (Ioi (2 * (α / β))) volume := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 2 * (α / β)) (by norm_num)
          (by positivity)
        refine (h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi).const_mul (β / 2)⁻¹
        have hu_pos : 0 < u := lt_trans (by positivity) hu
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast]
      refine hint_sq.mono' ?_ ?_
      · have hsub : Ioi (2 * (α / β)) ⊆ Ioi bm.largestRoot := fun u hu ↦ hgt.trans hu
        exact ((bm.continuousOn_inv_eval htop).mono hsub).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_gt : 2 * (α / β) < u := hu
        have hα_le : α ≤ (β / 2) * u := by
          have hdiv : (2 * α) / β < u := by rw [mul_div_assoc]; exact hu_gt
          have hmul : 2 * α < u * β := (div_lt_iff₀ hβ).mp hdiv
          linarith
        have hψ_ge : (β / 2) * u ^ 2 ≤ bm.eval u := by
          rw [heval]
          have hu0 : 0 ≤ u := by linarith [div_pos hα hβ]
          nlinarith
        have hhalf_pos : 0 < (β / 2) * u ^ 2 := by
          have hu_pos : 0 < u := by linarith [div_pos hα hβ]
          positivity
        have hψ_pos : 0 < bm.eval u := lt_of_lt_of_le hhalf_pos hψ_ge
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψ_pos), ← mul_inv]
        exact inv_anti₀ hhalf_pos hψ_ge
    exact hle
  refine ⟨hroot, hθ_gt0, hnl, htop, hgrey, bm.evalDeriv_largestRoot_pos htop hθ_gt0, ?_, ?_⟩
  · intro lam hlam
    rw [← hroot] at hlam
    exact bm.eval_neg_of_lt_largestRoot htop hlam.1 hlam.2
  · intro t ht lam hlam
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp
    symm
    let D : ℝ → ℝ := fun s ↦ β * lam + (α - β * lam) * Real.exp (-α * s)
    have hD_pos : ∀ s ≥ 0, 0 < D s := fun s hs ↦ by
      have hexp_le : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : 0 ≤ β * lam * (1 - Real.exp (-α * s)) :=
        mul_nonneg (mul_nonneg hβ.le hlam_pos.le) (by linarith)
      have h2 : 0 < α * Real.exp (-α * s) := mul_pos hα (Real.exp_pos _)
      dsimp only [D]
      linarith
    refine bm.eq_cumulantFlow_of_hasDerivWithinAt htop hlam_pos
      (y := fun s ↦ (α * lam) / D s)
      (by simp [D, hα.ne'])
      (fun s hs ↦ div_pos (mul_pos hα hlam_pos) (hD_pos s hs))
      (fun s hs ↦ ?_) t ht
    have hD_ne : D s ≠ 0 := (hD_pos s hs).ne'
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    have hD_deriv : HasDerivAt D ((α - β * lam) * (-α * Real.exp (-α * s))) s := by
      have hexp := hlin.exp
      simpa [D, mul_comm, mul_left_comm, mul_assoc] using
        ((hexp.const_mul (α - β * lam)).const_add (β * lam))
    have hq_deriv := (hasDerivAt_const s (α * lam)).div hD_deriv hD_ne
    convert hq_deriv.hasDerivWithinAt using 1
    rw [heval]
    field_simp [hD_ne]
    dsimp only [D]
    rw [neg_mul]
    ring

end BranchingMechanism

end ProbabilityTheory
