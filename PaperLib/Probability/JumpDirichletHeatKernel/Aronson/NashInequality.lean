module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.MeyerTrunc

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Small-Scale Massive and Large-Scale Two-Regime Nash Inequalities for Truncated Jump Forms

standard Lean axioms Euclidean Nash inequalities for the $\rho$-truncated nonlocal Dirichlet
form
$\mathcal{E}_{J_\rho}$ of any admissible stable-like jump kernel $(\beta, \alpha, \psi, \kappa)$
on $\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 2)$, $\beta \in [0, \infty]$):

* Section 1: Lower bounds on `stableLikeRadialProfile` on $(0, 1]$ (for all $\beta$) and on
  $(0, \infty)$ (when $\beta = 0$).
* Section 2: Ball-averaging decomposition of $\int u^2$ into $\int_{B(0, R)} \int (u(x+z)-u(x))^2$
  plus the $L^1$ term $\omega_d^{-1} R^{-d} (\int |u|)^2$, direct comparison with
  $\mathcal{E}_{J_\rho}$ at small scales $R \le \rho$, and straight-line telescoping at large
  scales $R \ge 1$ when $\rho \ge 1$.
* Section 3: Radius optimization yielding:
  - `nash_massive_truncDirichletForm`: single-regime massive Nash inequality valid for every
    $\rho > 0$ with mass scale $\rho_0 = \rho$ ($\beta = 0$) or $\rho_0 = \min(\rho, 1)$
    ($\beta \ne 0$).
  - `nash_twoRegime_truncDirichletForm`: massless two-regime ($\alpha/d$ and $2/d$) Nash inequality
    valid for every $\rho \ge 1$.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Lower Bounds on the Radial Jump Profile -/

section RadialProfileLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}

/-- For every $\beta \in [0, \infty]$ and $r \in (0, 1]$, $j(r) = r^{-d - \alpha}$. -/
lemma aronsonRadialProf_eq_rpow_Ioc (hψ : HasTemperingProfile β ψ)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    stableLikeRadialProfile β d α ψ r = r ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ
    exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ hr
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr.1,
      hψ.eq_one_of_mem_Ioc hr, inv_one, mul_one]

/-- In the pure-stable regime $\beta = 0$, $j(r) \ge c_\psi r^{-d - \alpha}$ for all $r > 0$,
with a uniform constant $c_\psi \in (0, 1]$. -/
lemma exists_radialProfile_lower_zero (hψ : HasTemperingProfile 0 ψ) :
    ∃ c_ψ ∈ Ioc (0 : ℝ) 1, ∀ r > 0,
      c_ψ * r ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile 0 d α ψ r := by
  obtain ⟨L₁, L₂, γ₁, γ₂, h⟩ := hψ
  let M : ℝ := max 1 (L₂ * Real.exp γ₂)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  refine ⟨M⁻¹, ⟨inv_pos.mpr hM_pos, inv_le_one_of_one_le₀ hM_ge⟩, fun r hr ↦ ?_⟩
  rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hr, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  refine (inv_le_inv₀ hM_pos (h.pos_of_pos hr)).mpr ?_
  by_cases hr1 : r ≤ 1
  · rw [h.eq_one_of_mem_Ioc ⟨hr, hr1⟩]; exact hM_ge
  · have hup := (h.bounds_of_ne_top ENNReal.zero_ne_top (not_le.mp hr1)).2
    simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hup
    exact hup.trans (le_max_right _ _)

/-- Unified radial lower bound: there exists $c_\psi \in (0, 1]$ depending only on $(\beta, \psi)$
such that $c_\psi r^{-d - \alpha} \le j(r)$ for every $r > 0$ satisfying $r \le 1$ or $\beta = 0$.
-/
lemma exists_radialProfile_lower_unified (hψ : HasTemperingProfile β ψ) :
    ∃ c_ψ ∈ Ioc (0 : ℝ) 1, ∀ {r : ℝ}, 0 < r → (β = 0 ∨ r ≤ 1) →
      c_ψ * r ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ r := by
  by_cases hβ : β = 0
  · subst hβ
    obtain ⟨c_ψ, hc_ψ, hlb⟩ := exists_radialProfile_lower_zero (d := d) (α := α) hψ
    exact ⟨c_ψ, hc_ψ, fun hr _ ↦ hlb _ hr⟩
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun {r} hr hcond ↦ ?_⟩
    rcases hcond with h0 | hr1
    · exact absurd h0 hβ
    · rw [one_mul, aronsonRadialProf_eq_rpow_Ioc hψ ⟨hr, hr1⟩]

end RadialProfileLower

/-! ### 2. Ball Averaging, Small-Scale Comparison, and Large-Scale Telescoping -/

section BallAveragingAndTelescoping

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Spatial ball average $(u_R)(x) = |B(0, R)|^{-1} \int_{B(0, R)} u(x + z)\,dz$. -/
noncomputable def ballAvg (R : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, u (x + z)

private lemma integrable_sq_sub_translate {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_m : Measurable u) (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume)
    (a b : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (u (x + a) - u (x + b)) ^ 2) volume := by
  have hm : Measurable (fun x ↦ (u (x + a) - u (x + b)) ^ 2) :=
    ((hu_m.comp (measurable_id.add measurable_const)).sub
      (hu_m.comp (measurable_id.add measurable_const))).pow_const 2
  refine (((hu_sq.comp_add_right a).add (hu_sq.comp_add_right b)).const_mul 2).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u (x + a) + u (x + b))]

private lemma integrable_sq_sub_translate_zero {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_m : Measurable u) (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (u (x + z) - u x) ^ 2) volume := by
  simpa only [add_zero] using integrable_sq_sub_translate hu_m hu_sq z 0

private lemma integral_sq_sub_translate_le {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_m : Measurable u) (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (u (x + z) - u x) ^ 2 ≤ 4 * ∫ x, (u x) ^ 2 := by
  have hslice := integrable_sq_sub_translate_zero hu_m hu_sq z
  have hle : ∫ x, (u (x + z) - u x) ^ 2 ≤ ∫ x, (2 * (u (x + z)) ^ 2 + 2 * (u x) ^ 2) :=
    integral_mono hslice (((hu_sq.comp_add_right z).const_mul 2).add (hu_sq.const_mul 2))
      fun x ↦ by nlinarith [sq_nonneg (u (x + z) + u x)]
  refine hle.trans_eq ?_
  rw [integral_add ((hu_sq.comp_add_right z).const_mul 2) (hu_sq.const_mul 2),
    integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun x ↦ (u x) ^ 2) z]
  ring

private lemma integrableOn_ball_integral_sq_sub {R : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_m : Measurable u)
    (hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ x, (u (x + z) - u x) ^ 2) (Metric.ball 0 R) volume := by
  have hfin :
      IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top⟩
  have hm : StronglyMeasurable
      (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦ (u (x + z) - u x) ^ 2) :=
    (((hu_m.comp (measurable_snd.add measurable_fst)).sub
      (hu_m.comp measurable_snd)).pow_const 2).stronglyMeasurable
  refine (integrable_const (4 * ∫ x, (u x) ^ 2)).mono'
    hm.integral_prod_right.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)]
  exact integral_sq_sub_translate_le hu_m hu_sq z

/-- Ball-averaging $L^2$ decomposition:
$$\int u^2 \le 2\,(\omega_d R^d)^{-1} \int_{B(0, R)} \int (u(x + z) - u(x))^2\,dx\,dz
  + 2\,\omega_d^{-1} R^{-d} \left(\int |u|\right)^2.$$ -/
lemma integral_sq_le_ballDiff_add_L1 {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_m : Measurable u)
    (hu_L1 : Integrable u volume) (hu_L2 : MemLp u 2 volume) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ x : EuclideanSpace ℝ (Fin d), (u (x + z) - u x) ^ 2)
      (Metric.ball 0 R) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d), (u x) ^ 2 ≤
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d)⁻¹ *
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ x : EuclideanSpace ℝ (Fin d), (u (x + z) - u x) ^ 2) +
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        R ^ (-(d : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin d), |u x|) ^ 2 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hB_m : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfin : IsFiniteMeasure μB :=
    ⟨by simpa only [μB, Measure.restrict_apply_univ] using measure_ball_lt_top⟩
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_unitBall_pos d
  have hvol_eq :
      volume.real B = R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_ball_eq d 0 hR
  have hvol_pos : 0 < volume.real B := by rw [hvol_eq]; positivity
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_m.aestronglyMeasurable).mp hu_L2
  have hprod_abs : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |u (q.1 + q.2)|) (volume.prod μB) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |u (q.1 + q.2)|) :=
      continuous_abs.measurable.comp (hu_m.comp (measurable_fst.add measurable_snd))
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ hu_L1.norm.comp_add_right z, ?_⟩
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖|u (x + z)|‖) =
        fun _ ↦ ∫ x, |u x| := by
      ext z
      simp only [Real.norm_eq_abs, abs_abs]
      exact integral_add_right_eq_self (fun x ↦ |u x|) z
    rw [heq]
    exact integrable_const _
  have hprod_diff : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (q.1 + q.2) - u q.1) ^ 2) (volume.prod μB) := by
    have hm_d : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u (q.1 + q.2) - u q.1) ^ 2) :=
      ((hu_m.comp (measurable_fst.add measurable_snd)).sub
        (hu_m.comp measurable_fst)).pow_const 2
    rw [integrable_prod_iff' hm_d.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ integrable_sq_sub_translate_zero hu_m hu_sq z, ?_⟩
    have hdom : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ 4 * ∫ x, (u x) ^ 2) μB :=
      integrable_const _
    have hm : StronglyMeasurable
        (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦ ‖(u (x + z) - u x) ^ 2‖) :=
      (((hu_m.comp (measurable_snd.add measurable_fst)).sub
        (hu_m.comp measurable_snd)).pow_const 2).norm.stronglyMeasurable
    refine hdom.mono' hm.integral_prod_right.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    have heq : ∫ x, ‖(u (x + z) - u x) ^ 2‖ = ∫ x, (u (x + z) - u x) ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [heq]
    exact integral_sq_sub_translate_le hu_m hu_sq z
  have hdiff_z_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d), (u (x + z) - u x) ^ 2) B volume :=
    hprod_diff.integral_prod_right
  have huR_m : Measurable (ballAvg R u) := by
    have hm : StronglyMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦ u (x + z)) :=
      (hu_m.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    exact measurable_const.mul hm.integral_prod_right.measurable
  have havg_abs_le : ∀ x : EuclideanSpace ℝ (Fin d),
      |ballAvg R u x| ≤ (volume.real B)⁻¹ * ∫ z in B, |u (x + z)| := fun x ↦ by
    dsimp only [ballAvg, B]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ u (x + z))
  have havg_sup : ∀ x : EuclideanSpace ℝ (Fin d),
      |ballAvg R u x| ≤ (volume.real B)⁻¹ * ∫ y, |u y| := fun x ↦ by
    refine (havg_abs_le x).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le))
    have h1 : ∫ z in B, |u (x + z)| ≤ ∫ z, |u (x + z)| :=
      setIntegral_le_integral (hu_L1.norm.comp_add_left x) (ae_of_all _ fun _ ↦ abs_nonneg _)
    exact h1.trans_eq (integral_add_left_eq_self (fun y ↦ |u y|) x)
  have havg_L1 : Integrable (fun x ↦ |ballAvg R u x|) volume := by
    have hint_dom : Integrable (fun x ↦ (volume.real B)⁻¹ * ∫ z in B, |u (x + z)|) volume :=
      hprod_abs.integral_prod_left.const_mul _
    refine hint_dom.mono' (continuous_abs.measurable.comp huR_m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact havg_abs_le x
  have havg_L1_le : ∫ x, |ballAvg R u x| ≤ ∫ x, |u x| := by
    calc ∫ x, |ballAvg R u x|
        ≤ ∫ x, (volume.real B)⁻¹ * ∫ z in B, |u (x + z)| :=
          integral_mono havg_L1 (hprod_abs.integral_prod_left.const_mul _) havg_abs_le
      _ = (volume.real B)⁻¹ * ∫ z in B, ∫ x, |u (x + z)| := by
          rw [integral_const_mul, integral_integral_swap hprod_abs]
      _ = (volume.real B)⁻¹ * ∫ _ in B, (∫ x, |u x|) := by
          congr 1
          refine setIntegral_congr_fun hB_m fun z _ ↦ ?_
          exact integral_add_right_eq_self (fun x ↦ |u x|) z
      _ = ∫ x, |u x| := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hvol_pos.ne', one_mul]
  have havg_sq_int : Integrable (fun x ↦ (ballAvg R u x) ^ 2) volume := by
    refine (havg_L1.const_mul ((volume.real B)⁻¹ * ∫ y, |u y|)).mono'
      (huR_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (havg_sup x) (abs_nonneg _)
  have havg_sq_le : ∫ x, (ballAvg R u x) ^ 2 ≤ (volume.real B)⁻¹ * (∫ x, |u x|) ^ 2 := by
    calc ∫ x, (ballAvg R u x) ^ 2
        ≤ ∫ x, ((volume.real B)⁻¹ * ∫ y, |u y|) * |ballAvg R u x| := by
          refine integral_mono havg_sq_int (havg_L1.const_mul _) fun x ↦ ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (havg_sup x) (abs_nonneg _)
      _ = ((volume.real B)⁻¹ * ∫ y, |u y|) * ∫ x, |ballAvg R u x| := integral_const_mul _ _
      _ ≤ ((volume.real B)⁻¹ * ∫ y, |u y|) * ∫ x, |u x| :=
          mul_le_mul_of_nonneg_left havg_L1_le
            (mul_nonneg (inv_nonneg.mpr hvol_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _))
      _ = (volume.real B)⁻¹ * (∫ x, |u x|) ^ 2 := by ring
  have hdiff_pt : ∀ᵐ x, (u x - ballAvg R u x) ^ 2 ≤
      (volume.real B)⁻¹ * ∫ z in B, (u (x + z) - u x) ^ 2 := by
    filter_upwards [(integrable_prod_iff hprod_diff.aestronglyMeasurable).mp hprod_diff |>.1,
      (integrable_prod_iff hprod_abs.aestronglyMeasurable).mp hprod_abs |>.1] with x hx2 hx1
    have hu_z_int : Integrable (fun z ↦ u (x + z)) μB :=
      hx1.mono' (hu_m.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs])
    have hdiff_eq : u x - ballAvg R u x =
        (volume.real B)⁻¹ * ∫ z in B, (u x - u (x + z)) := by
      dsimp only [ballAvg, B]
      rw [integral_sub (integrable_const (u x)) hu_z_int, setIntegral_const, smul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
    have h1_L2 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 μB := memLp_const 1
    have hd_L2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ u x - u (x + z)) 2 μB := by
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ u x - u (x + z)) :=
        measurable_const.sub (hu_m.comp (measurable_const.add measurable_id))
      rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
      exact hx2.congr (ae_of_all _ fun z ↦ by ring)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1_L2 hd_L2
    have hcs1 : ∫ z in B, (1 : ℝ) * (u x - u (x + z)) = ∫ z in B, (u x - u (x + z)) := by
      simp only [one_mul]
    have hcs2 : ∫ _ in B, ((1 : ℝ) ^ 2) = volume.real B := by
      simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
    have hcs3 : ∫ z in B, (u x - u (x + z)) ^ 2 = ∫ z in B, (u (x + z) - u x) ^ 2 :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hcs1, hcs2, hcs3] at hcs
    rw [hdiff_eq, mul_pow]
    calc ((volume.real B)⁻¹) ^ 2 * (∫ z in B, (u x - u (x + z))) ^ 2
        ≤ ((volume.real B)⁻¹) ^ 2 * (volume.real B * ∫ z in B, (u (x + z) - u x) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (volume.real B)⁻¹ * ∫ z in B, (u (x + z) - u x) ^ 2 := by
          field_simp [hvol_pos.ne']
  have hdiff_sq_int : Integrable (fun x ↦ (u x - ballAvg R u x) ^ 2) volume := by
    refine ((hu_sq.add havg_sq_int).const_mul 2).mono'
      ((hu_m.sub huR_m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (u x + ballAvg R u x)]
  have hdiff_sq_le : ∫ x, (u x - ballAvg R u x) ^ 2 ≤
      (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u (x + z) - u x) ^ 2 := by
    calc ∫ x, (u x - ballAvg R u x) ^ 2
        ≤ ∫ x, (volume.real B)⁻¹ * ∫ z in B, (u (x + z) - u x) ^ 2 :=
          integral_mono_ae hdiff_sq_int (hprod_diff.integral_prod_left.const_mul _) hdiff_pt
      _ = (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u (x + z) - u x) ^ 2 := by
          rw [integral_const_mul, integral_integral_swap hprod_diff]
  have hsplit : ∫ x, (u x) ^ 2 ≤
      (2 * ∫ x, (u x - ballAvg R u x) ^ 2) + (2 * ∫ x, (ballAvg R u x) ^ 2) := by
    calc ∫ x, (u x) ^ 2
        ≤ ∫ x, (2 * (u x - ballAvg R u x) ^ 2 + 2 * (ballAvg R u x) ^ 2) :=
          integral_mono hu_sq ((hdiff_sq_int.const_mul 2).add (havg_sq_int.const_mul 2)) fun x ↦ by
            nlinarith [sq_nonneg (u x - 2 * ballAvg R u x)]
      _ = (∫ x, 2 * (u x - ballAvg R u x) ^ 2) + (∫ x, 2 * (ballAvg R u x) ^ 2) :=
          integral_add (hdiff_sq_int.const_mul 2) (havg_sq_int.const_mul 2)
      _ = (2 * ∫ x, (u x - ballAvg R u x) ^ 2) + (2 * ∫ x, (ballAvg R u x) ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
  have hvol_inv_eq : (volume.real B)⁻¹ =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d)⁻¹ := by
    rw [hvol_eq, mul_comm]
  have hvol_inv_rpow : (volume.real B)⁻¹ =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * R ^ (-(d : ℝ)) := by
    rw [hvol_eq, mul_inv, mul_comm, Real.rpow_neg hR.le, Real.rpow_natCast]
  refine ⟨hdiff_z_int, ?_⟩
  have hterm1_eq : 2 * ((volume.real B)⁻¹ * ∫ z in B, ∫ x, (u (x + z) - u x) ^ 2) =
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d)⁻¹ *
        ∫ z in B, ∫ x, (u (x + z) - u x) ^ 2 := by
    rw [hvol_inv_eq, mul_assoc]
  have hterm2_eq : 2 * ((volume.real B)⁻¹ * (∫ x, |u x|) ^ 2) =
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        R ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2 := by
    rw [hvol_inv_rpow]; ring
  calc ∫ x, (u x) ^ 2
      ≤ 2 * ((volume.real B)⁻¹ * ∫ z in B, ∫ x, (u (x + z) - u x) ^ 2) +
          2 * ((volume.real B)⁻¹ * (∫ x, |u x|) ^ 2) := by linarith
    _ = 2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d)⁻¹ *
          (∫ z in B, ∫ x, (u (x + z) - u x) ^ 2) +
        2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          R ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2 := by rw [hterm1_eq, hterm2_eq]

/-- Direct comparison of the ball-averaged squared differences with the truncated Dirichlet form
$\mathcal{E}_{J_\rho}(u, u)$ at small scale $0 < R \le \rho$. -/
lemma ballDiff_le_truncDirichletForm_small (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ r₀ c_ψ ρ R : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    (hc_ψ : 0 < c_ψ) (_hρ : 0 < ρ) (hR_pos : 0 < R) (hR_le : R ≤ ρ)
    (hlb : ∀ s ∈ Ioc 0 R, c_ψ * s ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ x : EuclideanSpace ℝ (Fin d), (u (x + z) - u x) ^ 2 ≤
      L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * truncDirichletForm β α ψ κ ρ u u := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hu_m : Measurable u := hu_dom.1
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_m.aestronglyMeasurable).mp hu_L2
  have hfull_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * aronsonTruncJK β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have hfull : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) * (u q.1 - u q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (volume.prod volume) := by
      simpa only [univ_prod_univ, integrableOn_univ] using
        integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ_has hu_dom hu_dom
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u q.1 - u q.2) ^ 2 * aronsonTruncJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
      (((hu_m.comp measurable_fst).sub (hu_m.comp measurable_snd)).pow_const 2 |>.mul
        (measurable_uncurry_truncJumpKernel hψ hκ_has ρ)).aestronglyMeasurable
    refine hfull.norm.mono' hsm (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (aronsonTruncJK_nonneg hψ hκ_has ρ q.1 q.2)),
      ← sq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (stableLikeJumpKernel_nonneg hψ hκ_has q.1 q.2))]
    exact mul_le_mul_of_nonneg_left (truncJumpKernel_le hψ hκ_has ρ q.1 q.2) (sq_nonneg _)
  have hshear_prod :
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2 * aronsonTruncJK β α ψ κ ρ q.1 (q.1 + q.2))
        (volume.prod volume) := by
    have hmk : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (q.1, q.1 + q.2)) :=
      measurable_fst.prodMk (measurable_fst.add measurable_snd)
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2) :=
      ((hu_m.comp measurable_fst).sub (hu_m.comp (measurable_fst.add measurable_snd))).pow_const 2
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        aronsonTruncJK β α ψ κ ρ q.1 (q.1 + q.2)) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (measurable_uncurry_truncJumpKernel hψ hκ_has ρ).comp hmk
    have hmeas_sh : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2 * aronsonTruncJK β α ψ κ ρ q.1 (q.1 + q.2)) :=
      h1.mul h2
    rw [integrable_prod_iff hmeas_sh.aestronglyMeasurable]
    have hfull_slices := (integrable_prod_iff hfull_prod.aestronglyMeasurable).mp hfull_prod
    refine ⟨?_, ?_⟩
    · filter_upwards [hfull_slices.1] with x hx
      simpa only [Function.comp_def] using hx.comp_add_left x
    · refine hfull_slices.2.congr (ae_of_all _ fun x ↦ ?_)
      exact (integral_add_left_eq_self
        (fun y ↦ ‖(u x - u y) ^ 2 * aronsonTruncJK β α ψ κ ρ x y‖) x).symm
  have hC_nn : 0 ≤ L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) :=
    mul_nonneg (mul_nonneg hκ.L₃_pos.le (inv_nonneg.mpr hc_ψ.le))
      (Real.rpow_nonneg hR_pos.le _)
  have hpt_z : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)),
      ∫ x, (u (x + z) - u x) ^ 2 ≤
        L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
          ∫ x, (u x - u (x + z)) ^ 2 * aronsonTruncJK β α ψ κ ρ x (x + z) := by
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
    have hne0 : ∀ᵐ z : EuclideanSpace ℝ (Fin d), z ≠ 0 := by
      have h0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) = 0 := measure_singleton 0
      exact compl_mem_ae_iff.mpr h0
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, ae_restrict_of_ae hne0,
      ae_restrict_of_ae ((integrable_prod_iff' hshear_prod.aestronglyMeasurable).mp
        hshear_prod |>.1)] with z hz hz0 hz_int
    have hz_lt_R : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_le_ρ : ‖z‖ ≤ ρ := hz_lt_R.le.trans hR_le
    have hK_lb : ∀ x,
        L₃⁻¹ * c_ψ * R ^ (-(d : ℝ) - α) ≤ aronsonTruncJK β α ψ κ ρ x (x + z) := by
      intro x
      have hnorm : ‖x - (x + z)‖ = ‖z‖ := by
        rw [show x - (x + z) = -z by abel, norm_neg]
      rw [truncJumpKernel_apply]
      simp only [hnorm, hz_le_ρ, ↓reduceIte, stableLikeJumpKernel_apply]
      have hj_lb : c_ψ * R ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ ‖z‖ := by
        refine (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz_pos hz_lt_R.le
            (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d])) hc_ψ.le).trans ?_
        exact hlb ‖z‖ ⟨hz_pos, hz_lt_R.le⟩
      calc L₃⁻¹ * c_ψ * R ^ (-(d : ℝ) - α)
          = L₃⁻¹ * (c_ψ * R ^ (-(d : ℝ) - α)) := by ring
        _ ≤ κ x (x + z) * stableLikeRadialProfile β d α ψ ‖z‖ :=
          mul_le_mul (hκ.lower_le x (x + z)) hj_lb
            (mul_nonneg hc_ψ.le (Real.rpow_nonneg hR_pos.le _)) (hκ.nonneg x (x + z))
    have hslice_x := integrable_sq_sub_translate_zero hu_m hu_sq z
    rw [← integral_const_mul]
    refine integral_mono hslice_x (hz_int.const_mul _) fun x ↦ ?_
    have hsq_eq : (u (x + z) - u x) ^ 2 = (u x - u (x + z)) ^ 2 := by ring
    rw [hsq_eq]
    have hinv :
        L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * (L₃⁻¹ * c_ψ * R ^ (-(d : ℝ) - α)) = 1 := by
      have h1 : R ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α) = 1 := by
        rw [← Real.rpow_add hR_pos,
          show ((d : ℝ) + α) + (-(d : ℝ) - α) = 0 by ring, Real.rpow_zero]
      calc L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * (L₃⁻¹ * c_ψ * R ^ (-(d : ℝ) - α))
          = (L₃ * L₃⁻¹) * (c_ψ⁻¹ * c_ψ) *
              (R ^ ((d : ℝ) + α) * R ^ (-(d : ℝ) - α)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hκ.L₃_pos.ne', inv_mul_cancel₀ hc_ψ.ne', h1]; ring
    calc (u x - u (x + z)) ^ 2
        = L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
            ((u x - u (x + z)) ^ 2 * (L₃⁻¹ * c_ψ * R ^ (-(d : ℝ) - α))) := by
          linear_combination -(u x - u (x + z)) ^ 2 * hinv
      _ ≤ L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
            ((u x - u (x + z)) ^ 2 * aronsonTruncJK β α ψ κ ρ x (x + z)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hK_lb x) (sq_nonneg _)) hC_nn
  have hint_lhs : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ x, (u (x + z) - u x) ^ 2) (Metric.ball 0 R) volume :=
    integrableOn_ball_integral_sq_sub hu_m hu_sq
  calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∫ x, (u (x + z) - u x) ^ 2
      ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
            ∫ x, (u x - u (x + z)) ^ 2 * aronsonTruncJK β α ψ κ ρ x (x + z) :=
        integral_mono_ae hint_lhs (hshear_prod.integral_prod_right.integrableOn.const_mul _) hpt_z
    _ = L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ∫ x, (u x - u (x + z)) ^ 2 * aronsonTruncJK β α ψ κ ρ x (x + z) :=
        integral_const_mul _ _
    _ ≤ L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) *
          ∫ z, ∫ x, (u x - u (x + z)) ^ 2 * aronsonTruncJK β α ψ κ ρ x (x + z) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        exact setIntegral_le_integral hshear_prod.integral_prod_right
          (ae_of_all _ fun z ↦ integral_nonneg fun x ↦
            mul_nonneg (sq_nonneg _) (aronsonTruncJK_nonneg hψ hκ_has ρ x (x + z)))
    _ = L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * truncDirichletForm β α ψ κ ρ u u := by
        congr 1
        rw [← integral_integral_swap hshear_prod, truncDirichletForm_def]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have htr := integral_add_left_eq_self (μ := volume)
          (fun y ↦ (u x - u y) ^ 2 * aronsonTruncJK β α ψ κ ρ x y) x
        exact htr.trans (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sq]))

/-- Straight-line telescoping comparison at large scale $R \ge 1$ when $\rho \ge 1$:
$$\int_{B(0, R)} \int (u(x + z) - u(x))^2\,dx\,dz
  \le 9\,L_3\,R^{d + 2}\,\mathcal{E}_{J_\rho}(u, u).$$ -/
lemma ballDiff_le_truncDirichletForm_large (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ r₀ ρ R : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    (hρ : 1 ≤ ρ) (hR : 1 ≤ R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_L2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ x : EuclideanSpace ℝ (Fin d), (u (x + z) - u x) ^ 2 ≤
      9 * L₃ * R ^ ((d : ℝ) + 2) * truncDirichletForm β α ψ κ ρ u u := by
  have hu_m : Measurable u := hu_dom.1
  have hu_sq : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_m.aestronglyMeasurable).mp hu_L2
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let N : ℕ := Nat.ceil (2 * R)
  have hN_ge : 2 * R ≤ (N : ℝ) := Nat.le_ceil (2 * R)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_le : (N : ℝ) ≤ 3 * R := by
    have hlt : (N : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hRN_pos : 0 < R / (N : ℝ) := div_pos hR_pos hN_pos
  have hRN_le_half : R / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
  have hRN_le_one : R / (N : ℝ) ≤ 1 := hRN_le_half.trans (by norm_num)
  have hRN_le_ρ : R / (N : ℝ) ≤ ρ := hRN_le_one.trans hρ
  have htele : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x, (u (x + z) - u x) ^ 2 ≤
        (N : ℝ) ^ 2 * ∫ x, (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2 := fun z ↦ by
    let w : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • z
    have hsum_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        u (x + z) - u x = ∑ k ∈ Finset.range N,
          (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) := fun x ↦ by
      rw [Finset.sum_range_sub (fun k ↦ u (x + (k : ℝ) • w)) N,
        Nat.cast_zero, zero_smul, add_zero]
      congr 2
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
    have hslice_k : ∀ k : ℕ,
        Integrable (fun x ↦
          (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) ^ 2) volume := fun k ↦
      integrable_sq_sub_translate hu_m hu_sq (((k + 1 : ℕ) : ℝ) • w) ((k : ℝ) • w)
    have hslice_z := integrable_sq_sub_translate_zero hu_m hu_sq z
    have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
        (u (x + z) - u x) ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N,
          (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) ^ 2 := fun x ↦ by
      rw [hsum_eq x]
      simpa only [Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range N)
          (f := fun k ↦ u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w))
    calc ∫ x, (u (x + z) - u x) ^ 2
        ≤ ∫ x, (N : ℝ) * ∑ k ∈ Finset.range N,
            (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) ^ 2 :=
          integral_mono hslice_z
            ((integrable_finsetSum _ fun k _ ↦ hslice_k k).const_mul (N : ℝ)) hpt_x
      _ = (N : ℝ) * ∑ k ∈ Finset.range N,
            ∫ x, (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hslice_k k]
      _ = (N : ℝ) * ∑ _ ∈ Finset.range N, ∫ x, (u (x + w) - u x) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hshift : (fun x : EuclideanSpace ℝ (Fin d) ↦
              (u (x + ((k + 1 : ℕ) : ℝ) • w) - u (x + (k : ℝ) • w)) ^ 2) =
              fun x ↦ (u ((x + (k : ℝ) • w) + w) - u (x + (k : ℝ) • w)) ^ 2 := by
            ext x
            have hvec : x + ((k + 1 : ℕ) : ℝ) • w = (x + (k : ℝ) • w) + w := by
              rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
            rw [hvec]
          rw [hshift]
          exact integral_add_right_eq_self (fun y ↦ (u (y + w) - u y) ^ 2) ((k : ℝ) • w)
      _ = (N : ℝ) ^ 2 * ∫ x, (u (x + w) - u x) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hint_diff : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ x, (u (x + z) - u x) ^ 2) (Metric.ball 0 R) volume :=
    integrableOn_ball_integral_sq_sub hu_m hu_sq
  have hint_scaled : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      (N : ℝ) ^ 2 * ∫ x, (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2)
      (Metric.ball 0 R) volume := by
    have hfin :
        IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top⟩
    have hm : StronglyMeasurable
        (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦
          (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2) :=
      (((hu_m.comp (measurable_snd.add (measurable_fst.const_smul (N : ℝ)⁻¹))).sub
        (hu_m.comp measurable_snd)).pow_const 2).stronglyMeasurable
    refine (integrable_const ((N : ℝ) ^ 2 * (4 * ∫ x, (u x) ^ 2))).mono'
      (measurable_const.mul hm.integral_prod_right.measurable).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (integral_sq_sub_translate_le hu_m hu_sq ((N : ℝ)⁻¹ • z)) (sq_nonneg _)
  have hscale_int :
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ x, (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2 =
        (N : ℝ) ^ d *
          ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / (N : ℝ)),
            ∫ x, (u (x + w) - u x) ^ 2 := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ x, (u (x + w) - u x) ^ 2
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    have hind : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun z ↦ g ((N : ℝ)⁻¹ • z)) =
        fun z ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / (N : ℝ))).indicator g
          ((N : ℝ)⁻¹ • z) := by
      ext z
      have hmem : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ↔
          (N : ℝ)⁻¹ • z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / (N : ℝ)) := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_eq_div]
        exact (div_lt_div_iff_of_pos_right hN_pos).symm
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz)]
    rw [hind, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hN_pos.le d), smul_eq_mul]
  have hsmall := ballDiff_le_truncDirichletForm_small hadm hκ zero_lt_one
    (zero_lt_one.trans_le hρ) hRN_pos hRN_le_ρ
    (fun s hs ↦ by
      rw [one_mul, aronsonRadialProf_eq_rpow_Ioc hadm.hasTemperingProfile
        ⟨hs.1, hs.2.trans hRN_le_one⟩])
    hu_L2 hu_dom
  have hconst_le :
      (N : ℝ) ^ 2 * (N : ℝ) ^ d *
        (L₃ * (1 : ℝ)⁻¹ * (R / (N : ℝ)) ^ ((d : ℝ) + α)) ≤
      9 * L₃ * R ^ ((d : ℝ) + 2) := by
    rw [inv_one, mul_one, Real.div_rpow hR_pos.le hN_pos.le]
    have hpow_N :
        (N : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ ((d : ℝ) + α) = (N : ℝ) ^ (2 - α) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast (N : ℝ) d,
        ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
      congr 1; ring
    have hpow_R : R ^ ((d : ℝ) + α) * R ^ (2 - α) = R ^ ((d : ℝ) + 2) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hN2a : (N : ℝ) ^ (2 - α) ≤ 9 * R ^ (2 - α) := by
      have h1 : (N : ℝ) ^ (2 - α) ≤ (3 * R) ^ (2 - α) :=
        Real.rpow_le_rpow hN_pos.le hN_le (by linarith [hadm.alpha_lt_two])
      rw [Real.mul_rpow (by norm_num) hR_pos.le] at h1
      have h3 : (3 : ℝ) ^ (2 - α) ≤ 9 := by
        calc (3 : ℝ) ^ (2 - α) ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hadm.alpha_pos])
          _ = 9 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hR_pos.le _))
    calc (N : ℝ) ^ 2 * (N : ℝ) ^ d *
            (L₃ * (R ^ ((d : ℝ) + α) / (N : ℝ) ^ ((d : ℝ) + α)))
        = L₃ * R ^ ((d : ℝ) + α) *
            ((N : ℝ) ^ 2 * (N : ℝ) ^ d / (N : ℝ) ^ ((d : ℝ) + α)) := by ring
      _ = L₃ * R ^ ((d : ℝ) + α) * (N : ℝ) ^ (2 - α) := by rw [hpow_N]
      _ ≤ L₃ * R ^ ((d : ℝ) + α) * (9 * R ^ (2 - α)) :=
          mul_le_mul_of_nonneg_left hN2a (mul_nonneg hκ.L₃_pos.le (Real.rpow_nonneg hR_pos.le _))
      _ = 9 * L₃ * (R ^ ((d : ℝ) + α) * R ^ (2 - α)) := by ring
      _ = 9 * L₃ * R ^ ((d : ℝ) + 2) := by rw [hpow_R]
  calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ∫ x, (u (x + z) - u x) ^ 2
      ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          (N : ℝ) ^ 2 * ∫ x, (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2 :=
        setIntegral_mono_on hint_diff hint_scaled Metric.isOpen_ball.measurableSet
          (fun z _ ↦ htele z)
    _ = (N : ℝ) ^ 2 * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ x, (u (x + ((N : ℝ)⁻¹ • z)) - u x) ^ 2 := integral_const_mul _ _
    _ = (N : ℝ) ^ 2 * ((N : ℝ) ^ d *
          ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / (N : ℝ)),
            ∫ x, (u (x + w) - u x) ^ 2) := by rw [hscale_int]
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ d *
          (L₃ * (1 : ℝ)⁻¹ * (R / (N : ℝ)) ^ ((d : ℝ) + α) *
            truncDirichletForm β α ψ κ ρ u u)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hN_pos.le d))
          (sq_nonneg _)
    _ = ((N : ℝ) ^ 2 * (N : ℝ) ^ d *
            (L₃ * (1 : ℝ)⁻¹ * (R / (N : ℝ)) ^ ((d : ℝ) + α))) *
          truncDirichletForm β α ψ κ ρ u u := by ring
    _ ≤ 9 * L₃ * R ^ ((d : ℝ) + 2) * truncDirichletForm β α ψ κ ρ u u :=
        mul_le_mul_of_nonneg_right hconst_le
          (truncDirichletForm_self_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff ρ u)

end BallAveragingAndTelescoping

/-! ### 3. Massive Single-Regime and Massless Two-Regime Nash Inequalities -/

section NashInequalities

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Massive single-regime Nash inequality for $\mathcal{E}_{J_\rho}$ valid for every $\rho > 0$,
with mass scale $\rho_0 = \rho$ ($\beta = 0$) or $\rho_0 = \min(\rho, 1)$ ($\beta \neq 0$) and
constants $(c_N, C_M)$ independent of $\rho$ and $u$. -/
theorem nash_massive_truncDirichletForm (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ c_N > 0, ∃ C_M > 0, ∀ {ρ : ℝ}, 0 < ρ →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
        Integrable u volume → MemLp u 2 volume →
        u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        0 < ∫ x, |u x| →
        let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
        c_N * ((∫ x, (u x) ^ 2) / (∫ x, |u x|) ^ 2) ^ (α / (d : ℝ)) * (∫ x, (u x) ^ 2) ≤
          (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u +
            C_M * ρ₀ ^ (-α) * (∫ x, (u x) ^ 2) := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨c_ψ, hc_ψ, hlb⟩ := exists_radialProfile_lower_unified (d := d) (α := α)
    hadm.hasTemperingProfile
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    have := hadm.one_le_dim; omega))
  have hα_pos : 0 < α := hadm.alpha_pos
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := volume_real_unitBall_pos d
  let A₁ : ℝ := 2 * L₃ * c_ψ⁻¹ * ω⁻¹
  let A₂ : ℝ := 2 * ω⁻¹
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; have := hc_ψ.1; have := hκ.L₃_pos; positivity
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  let c_N : ℝ := (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)))⁻¹
  let C_M : ℝ := (4 * A₁)⁻¹
  have hc_N : 0 < c_N := by positivity
  have hC_M : 0 < C_M := by positivity
  refine ⟨c_N, hc_N, C_M, hC_M, fun {ρ} hρ {u} hu_L1 hu_L2 hu_dom hI1 ↦ ?_⟩
  dsimp only
  let ρ₀ : ℝ := if β = 0 then ρ else min ρ 1
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp only [ρ₀]; split_ifs
    · exact hρ
    · exact lt_min hρ zero_lt_one
  have hρ₀_le : ρ₀ ≤ ρ := by
    dsimp only [ρ₀]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let I2 : ℝ := ∫ x, (u x) ^ 2
  let I1 : ℝ := ∫ x, |u x|
  let E : ℝ := (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
    (truncDirichletForm_self_nonneg hadm.hasTemperingProfile hκ.hasEllipticHolderJumpCoeff ρ u)
  change c_N * (I2 / I1 ^ 2) ^ (α / (d : ℝ)) * I2 ≤ E + C_M * ρ₀ ^ (-α) * I2
  rcases hI2_nn.eq_or_lt with hI2_zero | hI2_pos
  · rw [← hI2_zero, zero_div, Real.zero_rpow (div_pos hα_pos hd_pos).ne', mul_zero, mul_zero]
    positivity
  · let v : ℝ := I2 / I1 ^ 2
    have hv_pos : 0 < v := div_pos hI2_pos (sq_pos_of_pos hI1)
    let R : ℝ := (2 * A₂ / v) ^ ((d : ℝ)⁻¹)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by positivity) hv_pos) _
    have hRd : R ^ (d : ℝ) = 2 * A₂ / v := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_nonneg (by positivity) hv_pos.le), inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    have hRα : R ^ α = (2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_nonneg (by positivity) hv_pos.le),
        show (d : ℝ)⁻¹ * α = α / (d : ℝ) by ring,
        Real.div_rpow (by positivity) hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
    by_cases hR_le : R ≤ ρ₀
    · have hcond : ∀ s ∈ Ioc 0 R,
          c_ψ * s ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ s := by
        intro s hs
        refine hlb hs.1 ?_
        by_cases hβ0 : β = 0
        · exact Or.inl hβ0
        · refine Or.inr (hs.2.trans (hR_le.trans ?_))
          dsimp only [ρ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]; exact min_le_right _ _
      have hdecomp := (integral_sq_le_ballDiff_add_L1 hR_pos hu_dom.1 hu_L1 hu_L2).2
      have hsmall := ballDiff_le_truncDirichletForm_small hadm hκ hc_ψ.1 hρ hR_pos
        (hR_le.trans hρ₀_le) hcond hu_L2 hu_dom
      have hterm2 : A₂ * R ^ (-(d : ℝ)) * I1 ^ 2 = (1 / 2 : ℝ) * I2 := by
        have hI1_ne : I1 ≠ 0 := hI1.ne'
        rw [Real.rpow_neg hR_pos.le, hRd]
        dsimp only [v]
        field_simp [hA₂.ne', hI2_pos.ne', hI1_ne]
      have hterm1 : 2 * (ω * R ^ d)⁻¹ * (L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * (2 * E)) =
          2 * A₁ * R ^ α * E := by
        have hpow : (R ^ d)⁻¹ * R ^ ((d : ℝ) + α) = R ^ α := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]
          congr 1; ring
        dsimp only [A₁]
        rw [mul_inv, mul_comm ω⁻¹ (R ^ d)⁻¹]
        calc 2 * ((R ^ d)⁻¹ * ω⁻¹) * (L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * (2 * E))
            = 2 * (2 * L₃ * c_ψ⁻¹ * ω⁻¹) *
                ((R ^ d)⁻¹ * R ^ ((d : ℝ) + α)) * E := by ring
          _ = 2 * (2 * L₃ * c_ψ⁻¹ * ω⁻¹) * R ^ α * E := by rw [hpow]
      have hI2_le : I2 ≤ 2 * A₁ * R ^ α * E + (1 / 2 : ℝ) * I2 := by
        have h1 : 2 * (ω * R ^ d)⁻¹ *
            (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
              ∫ x, (u (x + z) - u x) ^ 2) ≤
            2 * (ω * R ^ d)⁻¹ * (L₃ * c_ψ⁻¹ * R ^ ((d : ℝ) + α) * (2 * E)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [E, show 2 * ((1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u) =
            truncDirichletForm β α ψ κ ρ u u by ring] using hsmall
        have h2 : 2 * ω⁻¹ * R ^ (-(d : ℝ)) * I1 ^ 2 = (1 / 2 : ℝ) * I2 := hterm2
        change I2 ≤ _ at hdecomp
        linarith
      have hI2_bound :
          I2 ≤ 4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) * E := by
        have : I2 ≤ 4 * A₁ * R ^ α * E := by linarith
        simpa only [hRα, mul_assoc] using this
      have hcN_le : c_N * v ^ (α / (d : ℝ)) * I2 ≤ E := by
        have hmul := mul_le_mul_of_nonneg_left hI2_bound
          (mul_nonneg hc_N.le (Real.rpow_nonneg hv_pos.le (α / (d : ℝ))))
        have hcancel : c_N * v ^ (α / (d : ℝ)) *
            (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) * E) = E := by
          have hv1 : v ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) = 1 := by
            rw [← Real.rpow_add hv_pos, add_neg_cancel, Real.rpow_zero]
          have hpos_den : 0 < 4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)) := by positivity
          calc c_N * v ^ (α / (d : ℝ)) *
                (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) * E)
              = (c_N * (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)))) *
                (v ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ)))) * E := by ring
            _ = E := by
                dsimp only [c_N]
                rw [inv_mul_cancel₀ hpos_den.ne', hv1]; ring
        linarith
      exact hcN_le.trans (le_add_of_nonneg_right (by positivity))
    · push Not at hR_le
      have hρd_lt : ρ₀ ^ (d : ℝ) < 2 * A₂ / v := by
        rw [← hRd]
        exact Real.rpow_lt_rpow hρ₀_pos.le hR_le hd_pos
      have hv_lt : v < 2 * A₂ * ρ₀ ^ (-(d : ℝ)) := by
        have h1 : v * ρ₀ ^ (d : ℝ) < 2 * A₂ := by
          simpa only [mul_comm] using (lt_div_iff₀ hv_pos).mp hρd_lt
        rw [Real.rpow_neg hρ₀_pos.le, ← div_eq_mul_inv,
          lt_div_iff₀ (Real.rpow_pos_of_pos hρ₀_pos _)]
        exact h1
      have hv_pow : v ^ (α / (d : ℝ)) ≤ (2 * A₂) ^ (α / (d : ℝ)) * ρ₀ ^ (-α) := by
        calc v ^ (α / (d : ℝ))
            ≤ (2 * A₂ * ρ₀ ^ (-(d : ℝ))) ^ (α / (d : ℝ)) :=
              Real.rpow_le_rpow hv_pos.le hv_lt.le (div_nonneg hα_pos.le hd_pos.le)
          _ = (2 * A₂) ^ (α / (d : ℝ)) * (ρ₀ ^ (-(d : ℝ))) ^ (α / (d : ℝ)) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ₀_pos.le _)
          _ = (2 * A₂) ^ (α / (d : ℝ)) * ρ₀ ^ (-α) := by
              rw [← Real.rpow_mul hρ₀_pos.le,
                show -(d : ℝ) * (α / (d : ℝ)) = -α by field_simp [hd_pos.ne']]
      have hCM_eq : c_N * (2 * A₂) ^ (α / (d : ℝ)) = C_M := by
        dsimp only [c_N, C_M]
        have h1 : 0 < (2 * A₂) ^ (α / (d : ℝ)) := by positivity
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
      have hmass : c_N * v ^ (α / (d : ℝ)) * I2 ≤ C_M * ρ₀ ^ (-α) * I2 := by
        calc c_N * v ^ (α / (d : ℝ)) * I2
            ≤ c_N * ((2 * A₂) ^ (α / (d : ℝ)) * ρ₀ ^ (-α)) * I2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_pow hc_N.le) hI2_pos.le
          _ = (c_N * (2 * A₂) ^ (α / (d : ℝ))) * ρ₀ ^ (-α) * I2 := by ring
          _ = C_M * ρ₀ ^ (-α) * I2 := by rw [hCM_eq]
      exact hmass.trans (le_add_of_nonneg_left hE_nn)

/-- Massless two-regime ($\alpha/d$ and $2/d$) Nash inequality for $\mathcal{E}_{J_\rho}$ valid
for every $\rho \ge 1$ and every $\beta \in [0, \infty]$, with constant $c_N > 0$ independent of
$\rho$ and $u$. -/
theorem nash_twoRegime_truncDirichletForm (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ c_N > 0, ∀ {ρ : ℝ}, 1 ≤ ρ →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
        Integrable u volume → MemLp u 2 volume →
        u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
        0 < ∫ x, |u x| →
        let v : ℝ := (∫ x, (u x) ^ 2) / (∫ x, |u x|) ^ 2
        c_N * min (v ^ (α / (d : ℝ))) (v ^ ((2 : ℝ) / (d : ℝ))) * (∫ x, (u x) ^ 2) ≤
          (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    have := hadm.one_le_dim; omega))
  have hα_pos : 0 < α := hadm.alpha_pos
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := volume_real_unitBall_pos d
  let A₁ : ℝ := 18 * L₃ * ω⁻¹
  let A₂ : ℝ := 2 * ω⁻¹
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; have := hκ.L₃_pos; positivity
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  let c₁ : ℝ := (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)))⁻¹
  let c₂ : ℝ := (4 * A₁ * (2 * A₂) ^ ((2 : ℝ) / (d : ℝ)))⁻¹
  let c_N : ℝ := min c₁ c₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc_N : 0 < c_N := lt_min hc₁ hc₂
  refine ⟨c_N, hc_N, fun {ρ} hρ {u} hu_L1 hu_L2 hu_dom hI1 ↦ ?_⟩
  dsimp only
  let I2 : ℝ := ∫ x, (u x) ^ 2
  let I1 : ℝ := ∫ x, |u x|
  let E : ℝ := (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E := mul_nonneg (by positivity)
    (truncDirichletForm_self_nonneg hadm.hasTemperingProfile hκ.hasEllipticHolderJumpCoeff ρ u)
  change c_N * min ((I2 / I1 ^ 2) ^ (α / (d : ℝ))) ((I2 / I1 ^ 2) ^ ((2 : ℝ) / (d : ℝ))) * I2 ≤ E
  rcases hI2_nn.eq_or_lt with hI2_zero | hI2_pos
  · rw [← hI2_zero, mul_zero]; exact hE_nn
  · let v : ℝ := I2 / I1 ^ 2
    have hv_pos : 0 < v := div_pos hI2_pos (sq_pos_of_pos hI1)
    let R : ℝ := (2 * A₂ / v) ^ ((d : ℝ)⁻¹)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by positivity) hv_pos) _
    have hRd : R ^ (d : ℝ) = 2 * A₂ / v := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_nonneg (by positivity) hv_pos.le), inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    have hdecomp := (integral_sq_le_ballDiff_add_L1 hR_pos hu_dom.1 hu_L1 hu_L2).2
    have hterm2 : 2 * ω⁻¹ * R ^ (-(d : ℝ)) * I1 ^ 2 = (1 / 2 : ℝ) * I2 := by
      have hI1_ne : I1 ≠ 0 := hI1.ne'
      rw [Real.rpow_neg hR_pos.le, hRd]
      dsimp only [A₂, v]
      field_simp [hω_pos.ne', hI2_pos.ne', hI1_ne]
    by_cases hR1 : R ≤ 1
    · have hsmall := ballDiff_le_truncDirichletForm_small hadm hκ zero_lt_one
        (zero_lt_one.trans_le hρ) hR_pos (hR1.trans hρ)
        (fun s hs ↦ by
          rw [one_mul, aronsonRadialProf_eq_rpow_Ioc hadm.hasTemperingProfile
            ⟨hs.1, hs.2.trans hR1⟩])
        hu_L2 hu_dom
      have hterm1 :
          2 * (ω * R ^ d)⁻¹ * (L₃ * (1 : ℝ)⁻¹ * R ^ ((d : ℝ) + α) * (2 * E)) ≤
            2 * A₁ * R ^ α * E := by
        have hpow : (R ^ d)⁻¹ * R ^ ((d : ℝ) + α) = R ^ α := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]
          congr 1; ring
        have hEq :
            2 * (ω * R ^ d)⁻¹ * (L₃ * (1 : ℝ)⁻¹ * R ^ ((d : ℝ) + α) * (2 * E)) =
              4 * L₃ * ω⁻¹ * R ^ α * E := by
          rw [mul_inv, inv_one, mul_one]
          calc 2 * (ω⁻¹ * (R ^ d)⁻¹) * (L₃ * R ^ ((d : ℝ) + α) * (2 * E))
              = 4 * L₃ * ω⁻¹ * ((R ^ d)⁻¹ * R ^ ((d : ℝ) + α)) * E := by ring
            _ = 4 * L₃ * ω⁻¹ * R ^ α * E := by rw [hpow]
        rw [hEq]
        dsimp only [A₁]
        have : 0 ≤ L₃ * ω⁻¹ * R ^ α * E := by
          have := hκ.L₃_pos; positivity
        linarith
      have hI2_le : I2 ≤ 4 * A₁ * R ^ α * E := by
        have h1 : 2 * (ω * R ^ d)⁻¹ *
            (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
              ∫ x, (u (x + z) - u x) ^ 2) ≤
            2 * (ω * R ^ d)⁻¹ * (L₃ * (1 : ℝ)⁻¹ * R ^ ((d : ℝ) + α) * (2 * E)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [E, show 2 * ((1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u) =
            truncDirichletForm β α ψ κ ρ u u by ring] using hsmall
        change I2 ≤ _ at hdecomp
        linarith
      have hRα : R ^ α = (2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_nonneg (by positivity) hv_pos.le),
          show (d : ℝ)⁻¹ * α = α / (d : ℝ) by ring,
          Real.div_rpow (by positivity) hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
      rw [hRα] at hI2_le
      have hc1_le : c₁ * v ^ (α / (d : ℝ)) * I2 ≤ E := by
        have hmul := mul_le_mul_of_nonneg_left hI2_le
          (mul_nonneg hc₁.le (Real.rpow_nonneg hv_pos.le (α / (d : ℝ))))
        have hcancel : c₁ * v ^ (α / (d : ℝ)) *
            (4 * A₁ * ((2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ)))) * E) = E := by
          have hv1 : v ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ))) = 1 := by
            rw [← Real.rpow_add hv_pos, add_neg_cancel, Real.rpow_zero]
          have hpos_den : 0 < 4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)) := by positivity
          calc c₁ * v ^ (α / (d : ℝ)) *
                (4 * A₁ * ((2 * A₂) ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ)))) * E)
              = (c₁ * (4 * A₁ * (2 * A₂) ^ (α / (d : ℝ)))) *
                (v ^ (α / (d : ℝ)) * v ^ (-(α / (d : ℝ)))) * E := by ring
            _ = E := by dsimp only [c₁]; rw [inv_mul_cancel₀ hpos_den.ne', hv1]; ring
        linarith
      calc c_N * min (v ^ (α / (d : ℝ))) (v ^ ((2 : ℝ) / (d : ℝ))) * I2
          ≤ c₁ * v ^ (α / (d : ℝ)) * I2 := by
            refine mul_le_mul_of_nonneg_right ?_ hI2_pos.le
            exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
              (le_min (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg hv_pos.le _)) hc₁.le
        _ ≤ E := hc1_le
    · push Not at hR1
      have hlarge := ballDiff_le_truncDirichletForm_large hadm hκ hρ hR1.le hu_L2 hu_dom
      have hterm1 : 2 * (ω * R ^ d)⁻¹ * (9 * L₃ * R ^ ((d : ℝ) + 2) * (2 * E)) =
          2 * A₁ * R ^ (2 : ℝ) * E := by
        have hpow : (R ^ d)⁻¹ * R ^ ((d : ℝ) + 2) = R ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]
          congr 1; ring
        dsimp only [A₁]
        rw [mul_inv]
        calc 2 * (ω⁻¹ * (R ^ d)⁻¹) * (9 * L₃ * R ^ ((d : ℝ) + 2) * (2 * E))
            = 2 * (18 * L₃ * ω⁻¹) * ((R ^ d)⁻¹ * R ^ ((d : ℝ) + 2)) * E := by ring
          _ = 2 * (18 * L₃ * ω⁻¹) * R ^ (2 : ℝ) * E := by rw [hpow]
      have hI2_le : I2 ≤ 4 * A₁ * R ^ (2 : ℝ) * E := by
        have h1 : 2 * (ω * R ^ d)⁻¹ *
            (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
              ∫ x, (u (x + z) - u x) ^ 2) ≤
            2 * (ω * R ^ d)⁻¹ * (9 * L₃ * R ^ ((d : ℝ) + 2) * (2 * E)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [E, show 2 * ((1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u u) =
            truncDirichletForm β α ψ κ ρ u u by ring] using hlarge
        change I2 ≤ _ at hdecomp
        linarith
      have hR2 :
          R ^ (2 : ℝ) = (2 * A₂) ^ ((2 : ℝ) / (d : ℝ)) * v ^ (-((2 : ℝ) / (d : ℝ))) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_nonneg (by positivity) hv_pos.le),
          show (d : ℝ)⁻¹ * (2 : ℝ) = (2 : ℝ) / (d : ℝ) by ring,
          Real.div_rpow (by positivity) hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
      rw [hR2] at hI2_le
      have hc2_le : c₂ * v ^ ((2 : ℝ) / (d : ℝ)) * I2 ≤ E := by
        have hmul := mul_le_mul_of_nonneg_left hI2_le
          (mul_nonneg hc₂.le (Real.rpow_nonneg hv_pos.le ((2 : ℝ) / (d : ℝ))))
        have hcancel : c₂ * v ^ ((2 : ℝ) / (d : ℝ)) *
            (4 * A₁ * ((2 * A₂) ^ ((2 : ℝ) / (d : ℝ)) *
              v ^ (-((2 : ℝ) / (d : ℝ)))) * E) = E := by
          have hv1 : v ^ ((2 : ℝ) / (d : ℝ)) * v ^ (-((2 : ℝ) / (d : ℝ))) = 1 := by
            rw [← Real.rpow_add hv_pos, add_neg_cancel, Real.rpow_zero]
          have hpos_den : 0 < 4 * A₁ * (2 * A₂) ^ ((2 : ℝ) / (d : ℝ)) := by positivity
          calc c₂ * v ^ ((2 : ℝ) / (d : ℝ)) *
                (4 * A₁ * ((2 * A₂) ^ ((2 : ℝ) / (d : ℝ)) *
                  v ^ (-((2 : ℝ) / (d : ℝ)))) * E)
              = (c₂ * (4 * A₁ * (2 * A₂) ^ ((2 : ℝ) / (d : ℝ)))) *
                (v ^ ((2 : ℝ) / (d : ℝ)) * v ^ (-((2 : ℝ) / (d : ℝ)))) * E := by ring
            _ = E := by dsimp only [c₂]; rw [inv_mul_cancel₀ hpos_den.ne', hv1]; ring
        linarith
      calc c_N * min (v ^ (α / (d : ℝ))) (v ^ ((2 : ℝ) / (d : ℝ))) * I2
          ≤ c₂ * v ^ ((2 : ℝ) / (d : ℝ)) * I2 := by
            refine mul_le_mul_of_nonneg_right ?_ hI2_pos.le
            exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
              (le_min (Real.rpow_nonneg hv_pos.le _) (Real.rpow_nonneg hv_pos.le _)) hc₂.le
        _ ≤ E := hc2_le

end NashInequalities

end ProbabilityTheory
