module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiRegularity

import PaperLib.Probability.SpinGlassConformalKPZ.NestedParisi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Maximum Principle, Dyadic Convergence, and Weak-$*$ Continuity of `parisiFunctional`

Proves the time-derivative Parisi PDE for `parisiStepOp`, joint continuity, a finite-box
maximum principle comparing `α₁ ≤ α₂`, uniform $O(2^{-n})$ convergence of `parisiDyadicInit`
to `parisiInit`, sharp $L^1$-CDF stability, and weak-$*$ continuity of `parisiFunctional β h`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section StepOpMaximumPrinciple

private lemma continuous_parisiStepOp_of_lip {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) :
    Continuous (fun p : ℝ × ℝ ↦ parisiStepOp α p.1 f p.2) := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  by_cases hpos : 0 < α
  · have hZ_cont : Continuous
        (fun p : ℝ × ℝ ↦ ∫ z : ℝ, Real.exp (α * f (p.2 + z * Real.sqrt p.1))
          ∂gaussianReal 0 1) := by
      refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
      refine continuousAt_of_dominated
        (bound := fun z ↦ Real.exp (α * (|f p₀.2| + 1)) *
          Real.exp (α * Real.sqrt (|p₀.1| + 1) * |z|))
        (Eventually.of_forall fun p ↦ (Real.continuous_exp.comp
          (continuous_const.mul (hcf.comp (by fun_prop)))).aestronglyMeasurable)
        (Eventually.mono (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦
          ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hx : |p.2 - p₀.2| < 1 :=
              (le_max_right _ _ : dist p.2 p₀.2 ≤ dist p p₀).trans_lt hp
            have hs : |p.1 - p₀.1| < 1 :=
              (le_max_left _ _ : dist p.1 p₀.1 ≤ dist p p₀).trans_lt hp
            have hs1 : Real.sqrt p.1 ≤ Real.sqrt (|p₀.1| + 1) :=
              Real.sqrt_le_sqrt (by linarith [le_abs_self p₀.1, (abs_lt.mp hs).2])
            have hfx : f (p.2 + z * Real.sqrt p.1) ≤
                |f p₀.2| + 1 + Real.sqrt (|p₀.1| + 1) * |z| := by
              have h1 := hf (p.2 + z * Real.sqrt p.1) p₀.2
              rw [show (p.2 + z * Real.sqrt p.1) - p₀.2 =
                (p.2 - p₀.2) + z * Real.sqrt p.1 by ring] at h1
              have h2 : |(p.2 - p₀.2) + z * Real.sqrt p.1| ≤
                  1 + Real.sqrt (|p₀.1| + 1) * |z| := by
                refine (abs_add_le _ _).trans (add_le_add hx.le ?_)
                rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg p.1), mul_comm |z|]
                exact mul_le_mul_of_nonneg_right hs1 (abs_nonneg z)
              linarith [le_abs_self (f p₀.2), (abs_le.mp (h1.trans h2)).2]
            calc α * f (p.2 + z * Real.sqrt p.1)
                ≤ α * (|f p₀.2| + 1 + Real.sqrt (|p₀.1| + 1) * |z|) :=
                  mul_le_mul_of_nonneg_left hfx hα
              _ = α * (|f p₀.2| + 1) + α * Real.sqrt (|p₀.1| + 1) * |z| := by ring)
        ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
        (ae_of_all _ fun z ↦ (Real.continuous_exp.comp
          (continuous_const.mul (hcf.comp (by fun_prop)))).continuousAt)
    have heq : (fun p : ℝ × ℝ ↦ parisiStepOp α p.1 f p.2) =
        fun p ↦ α⁻¹ * Real.log (∫ z : ℝ, Real.exp (α * f (p.2 + z * Real.sqrt p.1))
          ∂gaussianReal 0 1) := by
      ext p; simp [parisiStepOp_def, hpos, parisiLogMoment_def]
    rw [heq]
    refine continuous_const.mul (hZ_cont.log fun p ↦ ?_)
    exact (integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hf α p.1 p.2)).ne'
  · have heq : (fun p : ℝ × ℝ ↦ parisiStepOp α p.1 f p.2) =
        fun p ↦ ∫ z : ℝ, f (p.2 + z * Real.sqrt p.1) ∂gaussianReal 0 1 := by
      ext p; simp [parisiStepOp_def, hpos]
    rw [heq]
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    refine continuousAt_of_dominated
      (bound := fun z ↦ |f p₀.2| + 1 + Real.sqrt (|p₀.1| + 1) * |z|)
      (Eventually.of_forall fun p ↦ (hcf.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.mono (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦
        ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          have hx : |p.2 - p₀.2| < 1 :=
            (le_max_right _ _ : dist p.2 p₀.2 ≤ dist p p₀).trans_lt hp
          have hs : |p.1 - p₀.1| < 1 :=
            (le_max_left _ _ : dist p.1 p₀.1 ≤ dist p p₀).trans_lt hp
          have hs1 : Real.sqrt p.1 ≤ Real.sqrt (|p₀.1| + 1) :=
            Real.sqrt_le_sqrt (by linarith [le_abs_self p₀.1, (abs_lt.mp hs).2])
          have h1 := hf (p.2 + z * Real.sqrt p.1) p₀.2
          rw [show (p.2 + z * Real.sqrt p.1) - p₀.2 =
            (p.2 - p₀.2) + z * Real.sqrt p.1 by ring] at h1
          have h2 : |(p.2 - p₀.2) + z * Real.sqrt p.1| ≤
              1 + Real.sqrt (|p₀.1| + 1) * |z| := by
            refine (abs_add_le _ _).trans (add_le_add hx.le ?_)
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg p.1), mul_comm |z|]
            exact mul_le_mul_of_nonneg_right hs1 (abs_nonneg z)
          calc |f (p.2 + z * Real.sqrt p.1)|
              ≤ |f (p.2 + z * Real.sqrt p.1) - f p₀.2| + |f p₀.2| := by
                simpa [sub_add_cancel] using abs_add_le (f (p.2 + z * Real.sqrt p.1) - f p₀.2)
                  (f p₀.2)
            _ ≤ |f p₀.2| + 1 + Real.sqrt (|p₀.1| + 1) * |z| := by linarith [h1.trans h2])
      ((integrable_const _).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
      (ae_of_all _ fun z ↦ (hcf.comp (by fun_prop)).continuousAt)

private lemma hasDerivAt_parisiStepOp_time {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ParisiStepReg 0 f) {s₀ : ℝ} (hs₀ : 0 < s₀) (x : ℝ) :
    HasDerivAt (fun s ↦ parisiStepOp α s f x)
      ((1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α s₀ f)) x +
        α * (deriv (parisiStepOp α s₀ f) x) ^ 2)) s₀ := by
  have hlip := hf.lip
  have hfd1 := hf.differentiable
  have hfd2 := hf.differentiable_deriv
  have hfc2 := hf.continuous_deriv2
  have hf2_le : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [hf.deriv2_pos y], hf.deriv2_le_one le_rfl y⟩
  obtain ⟨_, _, _, hc2_pos, hc2_zero⟩ := parisiStepOp_c2 hα s₀ hf
  have hsqrt_pos : 0 < Real.sqrt (s₀ / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_s₀ : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr hs₀
  by_cases hpos : 0 < α
  · let Z_t : ℝ → ℝ :=
      fun s ↦ ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt s)) ∂gaussianReal 0 1
    have hZ_pos : 0 < Z_t s₀ :=
      integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hlip α s₀ x)
    let φ : ℝ → ℝ := fun z ↦
      deriv f (x + z * Real.sqrt s₀) * Real.exp (α * f (x + z * Real.sqrt s₀))
    have hφ_diff : Differentiable ℝ φ := fun z ↦ by
      have hd1 : HasDerivAt (fun y ↦ f (x + y * Real.sqrt s₀))
          (Real.sqrt s₀ * deriv f (x + z * Real.sqrt s₀)) z := by
        have hd := (hfd1 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
          (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
        simpa [Function.comp_def, mul_comm] using hd
      have hd2 : HasDerivAt (fun y ↦ deriv f (x + y * Real.sqrt s₀))
          (Real.sqrt s₀ * deriv (deriv f) (x + z * Real.sqrt s₀)) z := by
        have hd := (hfd2 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
          (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
        simpa [Function.comp_def, mul_comm] using hd
      exact (hd2.mul (hd1.const_mul α).exp).differentiableAt
    have hφ_deriv : ∀ z : ℝ, deriv φ z =
        Real.sqrt s₀ * ((deriv (deriv f) (x + z * Real.sqrt s₀) +
          α * (deriv f (x + z * Real.sqrt s₀)) ^ 2) *
            Real.exp (α * f (x + z * Real.sqrt s₀))) := fun z ↦ by
      have hd1 : HasDerivAt (fun y ↦ f (x + y * Real.sqrt s₀))
          (Real.sqrt s₀ * deriv f (x + z * Real.sqrt s₀)) z := by
        have hd := (hfd1 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
          (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
        simpa [Function.comp_def, mul_comm] using hd
      have hd2 : HasDerivAt (fun y ↦ deriv f (x + y * Real.sqrt s₀))
          (Real.sqrt s₀ * deriv (deriv f) (x + z * Real.sqrt s₀)) z := by
        have hd := (hfd2 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
          (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
        simpa [Function.comp_def, mul_comm] using hd
      convert (hd2.mul (hd1.const_mul α).exp).deriv using 1; ring
    have hint_zφ : Integrable (fun z ↦ z * φ z) (gaussianReal 0 1) := by
      refine ((integrable_abs_mul_exp_abs_gaussianReal (α * Real.sqrt s₀)).const_mul
        (Real.exp (α * |f x|))).mono'
        (continuous_id.mul ((hfd2.continuous.comp (by fun_prop)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfx : α * f (x + z * Real.sqrt s₀) ≤ α * |f x| + α * Real.sqrt s₀ * |z| := by
        have h1 := hlip (x + z * Real.sqrt s₀) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hsqrt_s₀.le, mul_comm |z|] at h1
        have h2 : f (x + z * Real.sqrt s₀) ≤ |f x| + Real.sqrt s₀ * |z| := by
          linarith [le_abs_self (f x), (abs_le.mp h1).2]
        nlinarith
      calc |z| * (|deriv f (x + z * Real.sqrt s₀)| * Real.exp (α * f (x + z * Real.sqrt s₀)))
          ≤ |z| * (1 * Real.exp (α * |f x| + α * Real.sqrt s₀ * |z|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hf.abs_deriv_le _) (Real.exp_le_exp.mpr hfx)
                (Real.exp_pos _).le zero_le_one) (abs_nonneg z)
        _ = Real.exp (α * |f x|) * (|z| * Real.exp (α * Real.sqrt s₀ * |z|)) := by
            rw [Real.exp_add]; ring
    have hint_dφ : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [show deriv φ = fun z ↦ Real.sqrt s₀ * ((deriv (deriv f) (x + z * Real.sqrt s₀) +
          α * (deriv f (x + z * Real.sqrt s₀)) ^ 2) * Real.exp (α * f (x + z * Real.sqrt s₀)))
        from funext hφ_deriv]
      refine ((integrable_exp_abs_mul_gaussianReal (α * Real.sqrt s₀)).const_mul
        (Real.sqrt s₀ * (1 + α) * Real.exp (α * |f x|))).mono'
        ((continuous_const.mul (((hfc2.comp (by fun_prop)).add
          (continuous_const.mul ((hfd2.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_s₀.le, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hbd : |deriv (deriv f) (x + z * Real.sqrt s₀) +
          α * (deriv f (x + z * Real.sqrt s₀)) ^ 2| ≤ 1 + α := by
        refine (abs_add_le _ _).trans (add_le_add (hf2_le _) ?_)
        rw [abs_mul, abs_of_nonneg hα, abs_sq]
        exact mul_le_of_le_one_right hα (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
      have hfx : α * f (x + z * Real.sqrt s₀) ≤ α * |f x| + α * Real.sqrt s₀ * |z| := by
        have h1 := hlip (x + z * Real.sqrt s₀) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hsqrt_s₀.le, mul_comm |z|] at h1
        have h2 : f (x + z * Real.sqrt s₀) ≤ |f x| + Real.sqrt s₀ * |z| := by
          linarith [le_abs_self (f x), (abs_le.mp h1).2]
        nlinarith
      calc Real.sqrt s₀ * (|deriv (deriv f) (x + z * Real.sqrt s₀) +
              α * (deriv f (x + z * Real.sqrt s₀)) ^ 2| *
              Real.exp (α * f (x + z * Real.sqrt s₀)))
          ≤ Real.sqrt s₀ * ((1 + α) * Real.exp (α * |f x| + α * Real.sqrt s₀ * |z|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hbd (Real.exp_le_exp.mpr hfx) (Real.exp_pos _).le (by positivity))
              hsqrt_s₀.le
        _ = Real.sqrt s₀ * (1 + α) * Real.exp (α * |f x|) *
              Real.exp (α * Real.sqrt s₀ * |z|) := by rw [Real.exp_add]; ring
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
      hint_zφ hint_dφ
    simp_rw [hφ_deriv, integral_const_mul] at hibp
    have hZ_der : HasDerivAt Z_t
        ((α / (2 * Real.sqrt s₀)) * ∫ z : ℝ, z * φ z ∂gaussianReal 0 1) s₀ := by
      have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s₀ (s₀ / 2))
        (F := fun s z ↦ Real.exp (α * f (x + z * Real.sqrt s)))
        (F' := fun s z ↦ (z / (2 * Real.sqrt s)) *
          (α * deriv f (x + z * Real.sqrt s) * Real.exp (α * f (x + z * Real.sqrt s))))
        (bound := fun z ↦ (α * Real.exp (α * |f x|) / (2 * Real.sqrt (s₀ / 2))) *
          (|z| * Real.exp (α * Real.sqrt (2 * s₀) * |z|)))
        (Metric.ball_mem_nhds s₀ (half_pos hs₀))
        (Eventually.of_forall fun s ↦ (Real.continuous_exp.comp
          (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))).aestronglyMeasurable)
        (integrable_exp_stepOp_fn hlip α s₀ x)
        (Continuous.aestronglyMeasurable (by
          refine (continuous_id.div_const (2 * Real.sqrt s₀)).mul
            ((continuous_const.mul (hfd2.continuous.comp (continuous_const.add
              (continuous_id.mul continuous_const)))).mul
            (Real.continuous_exp.comp (continuous_const.mul (hfd1.continuous.comp
              (continuous_const.add (continuous_id.mul continuous_const)))))) :
            Continuous fun z : ℝ ↦ (z / (2 * Real.sqrt s₀)) *
              (α * deriv f (x + z * Real.sqrt s₀) *
                Real.exp (α * f (x + z * Real.sqrt s₀)))))
        (ae_of_all _ fun z s hs ↦ ?_)
        ((integrable_abs_mul_exp_abs_gaussianReal _).const_mul _)
        (ae_of_all _ fun z s hs ↦ ?_)
      · refine hm.2.congr_deriv ?_
        simp only [φ, ← integral_const_mul]
        congr 1; ext z; ring
      · have hs' : |s - s₀| < s₀ / 2 := by simpa [Real.dist_eq] using hs
        have hslo : s₀ / 2 < s := by linarith [(abs_lt.mp hs').1]
        have hshi : s < 2 * s₀ := by linarith [(abs_lt.mp hs').2]
        have hs_pos : 0 < s := by linarith
        have hsq_lo : Real.sqrt (s₀ / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt hslo.le
        have hsq_hi : Real.sqrt s ≤ Real.sqrt (2 * s₀) := Real.sqrt_le_sqrt hshi.le
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hs_pos)),
          abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (Real.exp_pos _)]
        have hfx : α * f (x + z * Real.sqrt s) ≤
            α * |f x| + α * Real.sqrt (2 * s₀) * |z| := by
          have h1 := hlip (x + z * Real.sqrt s) x
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s),
            mul_comm |z|] at h1
          have h2 : f (x + z * Real.sqrt s) ≤ |f x| + Real.sqrt (2 * s₀) * |z| := by
            have h3 : Real.sqrt s * |z| ≤ Real.sqrt (2 * s₀) * |z| :=
              mul_le_mul_of_nonneg_right hsq_hi (abs_nonneg z)
            linarith [le_abs_self (f x), (abs_le.mp h1).2]
          nlinarith
        calc (|z| / (2 * Real.sqrt s)) *
              (α * |deriv f (x + z * Real.sqrt s)| * Real.exp (α * f (x + z * Real.sqrt s)))
            ≤ (|z| / (2 * Real.sqrt (s₀ / 2))) *
                (α * 1 * Real.exp (α * |f x| + α * Real.sqrt (2 * s₀) * |z|)) := by
              refine mul_le_mul
                (div_le_div_of_nonneg_left (abs_nonneg z) (by positivity) (by linarith))
                (mul_le_mul (mul_le_mul_of_nonneg_left (hf.abs_deriv_le _) hα)
                  (Real.exp_le_exp.mpr hfx) (Real.exp_pos _).le (by positivity))
                (by positivity) (by positivity)
          _ = (α * Real.exp (α * |f x|) / (2 * Real.sqrt (s₀ / 2))) *
                (|z| * Real.exp (α * Real.sqrt (2 * s₀) * |z|)) := by
              rw [Real.exp_add]; ring
      · have hs' : |s - s₀| < s₀ / 2 := by simpa [Real.dist_eq] using hs
        have hs_pos : 0 < s := by linarith [(abs_lt.mp hs').1]
        have hsqrt_d : HasDerivAt (fun u ↦ x + z * Real.sqrt u)
            (z / (2 * Real.sqrt s)) s := by
          have hd := ((Real.hasDerivAt_sqrt hs_pos.ne').const_mul z).const_add x
          convert hd using 1; ring
        have hf_d : HasDerivAt (fun u ↦ f (x + z * Real.sqrt u))
            (deriv f (x + z * Real.sqrt s) * (z / (2 * Real.sqrt s))) s :=
          (hfd1 (x + z * Real.sqrt s)).hasDerivAt.comp s hsqrt_d
        convert (hf_d.const_mul α).exp using 1; ring
    have heq : (fun s ↦ parisiStepOp α s f x) = fun s ↦ α⁻¹ * Real.log (Z_t s) := by
      ext s; simp [parisiStepOp_def, hpos, parisiLogMoment_def, Z_t]
    rw [heq]
    have hlog := ((hZ_der.log hZ_pos.ne').const_mul α⁻¹)
    refine hlog.congr_deriv ?_
    rw [hibp, hc2_pos x hpos]
    set I := ∫ a : ℝ, (deriv (deriv f) (x + a * Real.sqrt s₀) +
      α * (deriv f (x + a * Real.sqrt s₀)) ^ 2) *
      Real.exp (α * f (x + a * Real.sqrt s₀)) ∂gaussianReal 0 1
    change α⁻¹ * ((α / (2 * Real.sqrt s₀) * (Real.sqrt s₀ * I)) / Z_t s₀) =
      1 / 2 * (I / Z_t s₀)
    field_simp [hpos.ne', hsqrt_s₀.ne', hZ_pos.ne']
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hpos) hα
    let Z_t : ℝ → ℝ := fun s ↦ ∫ z : ℝ, f (x + z * Real.sqrt s) ∂gaussianReal 0 1
    let φ : ℝ → ℝ := fun z ↦ deriv f (x + z * Real.sqrt s₀)
    have hφ_diff : Differentiable ℝ φ := fun z ↦ by
      have hd := (hfd2 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
        (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
      exact hd.differentiableAt
    have hφ_deriv : ∀ z : ℝ, deriv φ z =
        Real.sqrt s₀ * deriv (deriv f) (x + z * Real.sqrt s₀) := fun z ↦ by
      have hd := (hfd2 (x + z * Real.sqrt s₀)).hasDerivAt.comp z
        (((hasDerivAt_id z).mul_const (Real.sqrt s₀)).const_add x)
      simpa [Function.comp_def, mul_comm] using hd.deriv
    have hint_zφ : Integrable (fun z ↦ z * φ z) (gaussianReal 0 1) :=
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        (continuous_id.mul (hfd2.continuous.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg z) (hf.abs_deriv_le _))
    have hint_dφ : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [show deriv φ = fun z ↦ Real.sqrt s₀ * deriv (deriv f) (x + z * Real.sqrt s₀) from
        funext hφ_deriv]
      exact (integrable_const (Real.sqrt s₀)).mono'
        (continuous_const.mul (hfc2.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsqrt_s₀.le]
          exact mul_le_of_le_one_right hsqrt_s₀.le (hf2_le _))
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
      hint_zφ hint_dφ
    simp_rw [hφ_deriv, integral_const_mul] at hibp
    have hZ_der : HasDerivAt Z_t
        ((1 / (2 * Real.sqrt s₀)) * ∫ z : ℝ, z * φ z ∂gaussianReal 0 1) s₀ := by
      have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s₀ (s₀ / 2))
        (F := fun s z ↦ f (x + z * Real.sqrt s))
        (F' := fun s z ↦ (z / (2 * Real.sqrt s)) * deriv f (x + z * Real.sqrt s))
        (bound := fun z ↦ (1 / (2 * Real.sqrt (s₀ / 2))) * |z|)
        (Metric.ball_mem_nhds s₀ (half_pos hs₀))
        (Eventually.of_forall fun s ↦ (hfd1.continuous.comp (by fun_prop)).aestronglyMeasurable)
        (integrable_stepOp_fn hlip s₀ x)
        (((continuous_id.div_const (2 * Real.sqrt s₀)).mul
          (hfd2.continuous.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun z s hs ↦ ?_)
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
        (ae_of_all _ fun z s hs ↦ ?_)
      · refine hm.2.congr_deriv ?_
        simp only [φ, ← integral_const_mul]
        congr 1; ext z; ring
      · have hs' : |s - s₀| < s₀ / 2 := by simpa [Real.dist_eq] using hs
        have hslo : s₀ / 2 < s := by linarith [(abs_lt.mp hs').1]
        have hs_pos : 0 < s := by linarith
        have hsq_lo : Real.sqrt (s₀ / 2) ≤ Real.sqrt s := Real.sqrt_le_sqrt hslo.le
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hs_pos))]
        calc (|z| / (2 * Real.sqrt s)) * |deriv f (x + z * Real.sqrt s)|
            ≤ (|z| / (2 * Real.sqrt (s₀ / 2))) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg z) (by positivity) (by linarith))
                (hf.abs_deriv_le _) (abs_nonneg _) (by positivity)
          _ = (1 / (2 * Real.sqrt (s₀ / 2))) * |z| := by ring
      · have hs' : |s - s₀| < s₀ / 2 := by simpa [Real.dist_eq] using hs
        have hs_pos : 0 < s := by linarith [(abs_lt.mp hs').1]
        have hsqrt_d : HasDerivAt (fun u ↦ x + z * Real.sqrt u)
            (z / (2 * Real.sqrt s)) s := by
          have hd := ((Real.hasDerivAt_sqrt hs_pos.ne').const_mul z).const_add x
          convert hd using 1; ring
        have hf_d := (hfd1 (x + z * Real.sqrt s)).hasDerivAt.comp s hsqrt_d
        exact hf_d.congr_deriv (by ring)
    have heq : (fun s ↦ parisiStepOp α s f x) = Z_t := by
      ext s; simp [parisiStepOp_def, hpos, Z_t]
    rw [heq]
    refine hZ_der.congr_deriv ?_
    rw [hibp, hc2_zero x hα0, hα0, zero_mul, add_zero]
    field_simp [hsqrt_s₀.ne']

private lemma deriv2_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiff ℝ 2 g) (hmax : IsLocalMax g x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable one_ne_zero
  have hc2 : Continuous (deriv (deriv g)) :=
    (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2).2
  have hder0 : deriv g x₀ = 0 := hmax.hasDerivAt_eq_zero (hd1 x₀).hasDerivAt
  have hpos_nhds : ∀ᶠ x in 𝓝 x₀, 0 < deriv (deriv g) x :=
    hc2.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.eventually_nhds_iff_ball.mp hpos_nhds
  obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.eventually_nhds_iff_ball.mp hmax
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hderiv_pos : ∀ t ∈ Set.Icc x₀ (x₀ + δ / 2), 0 ≤ deriv (deriv g) t := fun t ht ↦
    (hball1 t (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left δ₁ δ₂])).le
  have hmono_der : StrictMonoOn (deriv g) (Set.Icc x₀ (x₀ + δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + δ / 2)) hd2.continuous.continuousOn
      fun t ht ↦ hball1 t (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have ht' : x₀ < t ∧ t < x₀ + δ / 2 := by simpa [interior_Icc] using ht
        constructor <;> linarith [ht'.1, ht'.2, min_le_left δ₁ δ₂])
  have hmono_g : StrictMonoOn g (Set.Icc x₀ (x₀ + δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + δ / 2)) hd1.continuous.continuousOn
      fun t ht ↦ by
        have ht' : x₀ < t ∧ t < x₀ + δ / 2 := by simpa [interior_Icc] using ht
        rw [← hder0]
        exact hmono_der ⟨le_rfl, by linarith⟩ ⟨ht'.1.le, ht'.2.le⟩ ht'.1
  have hlt_g := hmono_g ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith : x₀ < x₀ + δ / 2)
  have hle_g := hball2 (x₀ + δ / 2) (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith [min_le_right δ₁ δ₂])
  linarith

lemma parisiStepOp_alpha_sub_le {α₁ α₂ v : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (hv : 0 ≤ v) {f : ℝ → ℝ} (hf : ParisiStepReg 0 f) (x₀ : ℝ) :
    parisiStepOp α₂ v f x₀ - parisiStepOp α₁ v f x₀ ≤ (v / 2) * (α₂ - α₁) := by
  by_cases hv0 : v = 0
  · subst hv0; simp [parisiStepOp_of_nonpos le_rfl]
  have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let C₀ : ℝ :=
    Real.sqrt v * max 1 (∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1)
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (Real.sqrt_nonneg v) (le_trans zero_le_one (le_max_left _ _))
  have hdiff_bd : ∀ s ∈ Set.Icc 0 v, ∀ x : ℝ,
      |parisiStepOp α₂ s f x - parisiStepOp α₁ s f x| ≤ 2 * C₀ := fun s hs x ↦ by
    have hs_sqrt : Real.sqrt s ≤ Real.sqrt v := Real.sqrt_le_sqrt hs.2
    have hC_s_le : Real.sqrt s *
        max 1 (∫ z : ℝ, |z| * Real.exp (Real.sqrt s * |z|) ∂gaussianReal 0 1) ≤ C₀ := by
      refine mul_le_mul hs_sqrt (max_le_max le_rfl (integral_mono ?_ ?_ fun z ↦ ?_))
        (by positivity) (Real.sqrt_nonneg v)
      · exact integrable_abs_mul_exp_abs_gaussianReal _
      · exact integrable_abs_mul_exp_abs_gaussianReal _
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hs_sqrt (abs_nonneg z))) (abs_nonneg z)
    have h1 :=
      (abs_parisiStepOp_sub_self_le hα₁ (hα.trans hα₂) hf.lip (v := s) x).trans hC_s_le
    have h2 :=
      (abs_parisiStepOp_sub_self_le (hα₁.trans hα) hα₂ hf.lip (v := s) x).trans hC_s_le
    calc |parisiStepOp α₂ s f x - parisiStepOp α₁ s f x|
        = |(parisiStepOp α₂ s f x - f x) - (parisiStepOp α₁ s f x - f x)| := by ring_nf
      _ ≤ |parisiStepOp α₂ s f x - f x| + |parisiStepOp α₁ s f x - f x| := abs_sub _ _
      _ ≤ 2 * C₀ := by linarith
  let A : ℝ := 2 * v * (|x₀| + 3) + x₀ ^ 2
  have hA_pos : 0 < A := by positivity
  let B : ℝ := 2 * v * Real.sqrt (2 * C₀)
  have hB_nn : 0 ≤ B := by positivity
  let ε : ℝ := min ((δ / 2) / A) ((δ / 2) ^ 2 / (B ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let R : ℝ := max (|x₀| + 1) (Real.sqrt (2 * C₀ / ε) + 1)
  have hR_x₀ : |x₀| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg x₀) hR_x₀
  have hR_sq : 2 * C₀ ≤ ε * R ^ 2 := by
    have hR2 : Real.sqrt (2 * C₀ / ε) ≤ R := le_trans (by linarith) (le_max_right _ _)
    have hsq : 2 * C₀ / ε ≤ R ^ 2 := by
      calc 2 * C₀ / ε = (Real.sqrt (2 * C₀ / ε)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR2 2
    exact (div_le_iff₀' hε_pos).mp hsq
  let Cs : ℝ := (α₂ - α₁) / 2 + (2 * R + 2) * ε
  let H : ℝ × ℝ → ℝ := fun p ↦
    parisiStepOp α₂ p.1 f p.2 - parisiStepOp α₁ p.1 f p.2 - Cs * p.1 - ε * p.2 ^ 2
  let K : Set (ℝ × ℝ) := Set.Icc 0 v ×ˢ Set.Icc (-R) R
  have hK_cpct : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(v, x₀), ⟨hv, le_rfl⟩, abs_le.mp hR_x₀.le⟩
  have hH_cont : Continuous H :=
    (((continuous_parisiStepOp_of_lip (hα₁.trans hα) hf.lip).sub
      (continuous_parisiStepOp_of_lip hα₁ hf.lip)).sub
      (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul (continuous_snd.pow 2))
  obtain ⟨⟨sStar, xStar⟩, hpStar, hmax⟩ := hK_cpct.exists_isMaxOn hK_ne hH_cont.continuousOn
  have hH_le_zero : H (sStar, xStar) ≤ 0 := by
    by_cases hs0 : sStar = 0
    · simp only [H, hs0, parisiStepOp_of_nonpos le_rfl, sub_self, mul_zero, zero_sub]
      linarith [mul_nonneg hε_pos.le (sq_nonneg xStar)]
    by_cases hxR : xStar = -R ∨ xStar = R
    · have hxSq : xStar ^ 2 = R ^ 2 := by rcases hxR with rfl | rfl <;> ring
      have hbd := (abs_le.mp (hdiff_bd sStar hpStar.1 xStar)).2
      have hCs_nn : 0 ≤ Cs := by
        dsimp only [Cs]
        have h1 : 0 ≤ (α₂ - α₁) / 2 := by linarith
        have h2 : 0 ≤ (2 * R + 2) * ε := by positivity
        linarith
      have hCs_s : 0 ≤ Cs * sStar := mul_nonneg hCs_nn hpStar.1.1
      dsimp only [H]; rw [hxSq]; linarith
    have hs_pos : 0 < sStar := lt_of_le_of_ne hpStar.1.1 (Ne.symm hs0)
    have hx_lt_R : |xStar| < R := by
      rcases not_or.mp hxR with ⟨h1, h2⟩
      exact abs_lt.mpr ⟨lt_of_le_of_ne hpStar.2.1 (Ne.symm h1), lt_of_le_of_ne hpStar.2.2 h2⟩
    have hx_mem_Ioo : xStar ∈ Set.Ioo (-R) R := abs_lt.mp hx_lt_R
    have hx_nhds : Set.Icc (-R) R ∈ 𝓝 xStar :=
      Icc_mem_nhds hx_mem_Ioo.1 hx_mem_Ioo.2
    have hlmax_x : IsLocalMax (fun x ↦ H (sStar, x)) xStar :=
      Eventually.mono hx_nhds fun x hx ↦ hmax ⟨hpStar.1, hx⟩
    obtain ⟨hc2_2, hder1_2, _, _, _⟩ := parisiStepOp_c2 (hα₁.trans hα) sStar hf
    obtain ⟨hc2_1, hder1_1, _, _, _⟩ := parisiStepOp_c2 hα₁ sStar hf
    have hH_c2 : ContDiff ℝ 2 (fun x ↦ H (sStar, x)) :=
      ((hc2_2.sub hc2_1).sub (contDiff_const (c := Cs * sStar))).sub
        ((contDiff_const (c := ε)).mul (contDiff_id.pow 2))
    have hd1_2 := (hc2_2.differentiable (by norm_num) xStar).hasDerivAt
    have hd1_1 := (hc2_1.differentiable (by norm_num) xStar).hasDerivAt
    have hd1_H : HasDerivAt (fun x ↦ H (sStar, x))
        (deriv (parisiStepOp α₂ sStar f) xStar - deriv (parisiStepOp α₁ sStar f) xStar -
          0 - ε * (2 * xStar)) xStar := by
      have hx2 : HasDerivAt (fun x : ℝ ↦ ε * x ^ 2) (ε * (2 * xStar)) xStar := by
        simpa using ((hasDerivAt_pow 2 xStar).const_mul ε)
      exact ((hd1_2.sub hd1_1).sub (hasDerivAt_const xStar (Cs * sStar))).sub hx2
    have hder_H0 : deriv (parisiStepOp α₂ sStar f) xStar -
        deriv (parisiStepOp α₁ sStar f) xStar = 2 * ε * xStar := by
      have h0 := hlmax_x.hasDerivAt_eq_zero hd1_H
      linarith
    have hd2_2 := (((contDiff_succ_iff_deriv (n := 1)).mp hc2_2).2.2.differentiable
      one_ne_zero xStar).hasDerivAt
    have hd2_1 := (((contDiff_succ_iff_deriv (n := 1)).mp hc2_1).2.2.differentiable
      one_ne_zero xStar).hasDerivAt
    have hder_H_fn : deriv (fun x ↦ H (sStar, x)) = fun x ↦
        deriv (parisiStepOp α₂ sStar f) x -
          deriv (parisiStepOp α₁ sStar f) x - 2 * ε * x := by
      ext x
      have hx2 : HasDerivAt (fun y : ℝ ↦ ε * y ^ 2) (ε * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul ε)
      have h1 := (((hc2_2.differentiable (by norm_num) x).hasDerivAt.sub
        (hc2_1.differentiable (by norm_num) x).hasDerivAt).sub
        (hasDerivAt_const x (Cs * sStar))).sub hx2
      have h1d : deriv (fun x ↦ H (sStar, x)) x =
          deriv (parisiStepOp α₂ sStar f) x - deriv (parisiStepOp α₁ sStar f) x -
            0 - ε * (2 * x) := h1.deriv
      linarith [h1d]
    have hd2_H : deriv (deriv (fun x ↦ H (sStar, x))) xStar =
        deriv (deriv (parisiStepOp α₂ sStar f)) xStar -
          deriv (deriv (parisiStepOp α₁ sStar f)) xStar - 2 * ε := by
      rw [hder_H_fn]
      have hx_lin : HasDerivAt (fun x : ℝ ↦ 2 * ε * x) (2 * ε) xStar := by
        simpa using (hasDerivAt_id xStar).const_mul (2 * ε)
      exact ((hd2_2.sub hd2_1).sub hx_lin).deriv
    have hd2_nonpos : deriv (deriv (parisiStepOp α₂ sStar f)) xStar -
        deriv (deriv (parisiStepOp α₁ sStar f)) xStar ≤ 2 * ε := by
      linarith [deriv2_nonpos_of_isLocalMax hH_c2 hlmax_x]
    have hs_der : HasDerivAt (fun s ↦ H (s, xStar))
        ((1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₂ sStar f)) xStar +
            α₂ * (deriv (parisiStepOp α₂ sStar f) xStar) ^ 2) -
          (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₁ sStar f)) xStar +
            α₁ * (deriv (parisiStepOp α₁ sStar f) xStar) ^ 2) - (Cs + 0)) sStar := by
      convert ((hasDerivAt_parisiStepOp_time (hα₁.trans hα) hf hs_pos xStar).sub
        (hasDerivAt_parisiStepOp_time hα₁ hf hs_pos xStar)).sub
        (((hasDerivAt_id sStar).const_mul Cs).add (hasDerivAt_const sStar (ε * xStar ^ 2)))
        using 1
      · ext s; dsimp only [H]; simp only [Pi.sub_apply, Pi.add_apply, id_eq]; ring
      · ring
    have hs_nonneg : 0 ≤ (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₂ sStar f)) xStar +
          α₂ * (deriv (parisiStepOp α₂ sStar f) xStar) ^ 2) -
        (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₁ sStar f)) xStar +
          α₁ * (deriv (parisiStepOp α₁ sStar f) xStar) ^ 2) - (Cs + 0) := by
      have hm_s : ∀ s ∈ Set.Icc 0 sStar,
          (fun t ↦ H (t, xStar)) s ≤ (fun t ↦ H (t, xStar)) sStar := fun s hs ↦
        hmax ⟨⟨hs.1, hs.2.trans hpStar.1.2⟩, hpStar.2⟩
      by_contra hlt
      push Not at hlt
      have hm_neg : (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₂ sStar f)) xStar +
            α₂ * (deriv (parisiStepOp α₂ sStar f) xStar) ^ 2) -
          (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₁ sStar f)) xStar +
            α₁ * (deriv (parisiStepOp α₁ sStar f) xStar) ^ 2) - (Cs + 0) < (0 : ℝ) := by
        linarith
      obtain ⟨δs, hδs, hball_s⟩ := Metric.eventually_nhds_iff_ball.mp
        (eventually_nhdsWithin_iff.mp
          (hs_der.tendsto_slope_zero_left (isOpen_Iio.mem_nhds hm_neg)))
      let t := -min (δs / 2) (sStar / 2)
      have ht_neg : t < 0 := by
        dsimp only [t]; linarith [lt_min (half_pos hδs) (half_pos hs_pos)]
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δs := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht_neg]
        dsimp only [t]; linarith [min_le_left (δs / 2) (sStar / 2)]
      have hslope_lt : t⁻¹ * (H (sStar + t, xStar) - H (sStar, xStar)) < 0 :=
        hball_s t ht_ball ht_neg
      have hdiff_pos : 0 < H (sStar + t, xStar) - H (sStar, xStar) := by
        have h1 := mul_pos_of_neg_of_neg ht_neg hslope_lt
        rwa [← mul_assoc, mul_inv_cancel₀ ht_neg.ne, one_mul] at h1
      have hs_mem : sStar + t ∈ Set.Icc 0 sStar := by
        dsimp only [t]
        constructor <;> linarith [min_le_right (δs / 2) (sStar / 2), half_pos hs_pos]
      linarith [hm_s (sStar + t) hs_mem]
    set u2 := deriv (parisiStepOp α₂ sStar f) xStar
    set u1 := deriv (parisiStepOp α₁ sStar f) xStar
    have hu2_bd : u2 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.mpr (hder1_2 xStar)
    have hu_diff_bd : α₁ * (u2 ^ 2 - u1 ^ 2) ≤ 4 * ε * R := by
      have hdiff_u : |u2 - u1| ≤ 2 * ε * R := by
        rw [hder_H0, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left hx_lt_R.le (by positivity)
      have hsum_u : |u2 + u1| ≤ 2 :=
        (abs_add_le u2 u1).trans (by linarith [hder1_2 xStar, hder1_1 xStar])
      have hprod : |u2 ^ 2 - u1 ^ 2| ≤ 4 * ε * R := by
        rw [show u2 ^ 2 - u1 ^ 2 = (u2 - u1) * (u2 + u1) by ring, abs_mul]
        calc |u2 - u1| * |u2 + u1| ≤ (2 * ε * R) * 2 :=
              mul_le_mul hdiff_u hsum_u (abs_nonneg _) (by positivity)
          _ = 4 * ε * R := by ring
      calc α₁ * (u2 ^ 2 - u1 ^ 2)
          ≤ α₁ * |u2 ^ 2 - u1 ^ 2| := mul_le_mul_of_nonneg_left (le_abs_self _) hα₁
        _ ≤ 1 * (4 * ε * R) :=
            mul_le_mul (hα.trans hα₂) hprod (abs_nonneg _) zero_le_one
        _ = 4 * ε * R := one_mul _
    have hα_quad : α₂ * u2 ^ 2 - α₁ * u1 ^ 2 ≤ (α₂ - α₁) + 4 * ε * R := by
      have h1 : α₂ * u2 ^ 2 - α₁ * u1 ^ 2 =
          (α₂ - α₁) * u2 ^ 2 + α₁ * (u2 ^ 2 - u1 ^ 2) := by ring
      have h2 : (α₂ - α₁) * u2 ^ 2 ≤ α₂ - α₁ :=
        mul_le_of_le_one_right (by linarith) hu2_bd
      linarith
    dsimp only [Cs] at hs_nonneg
    linarith
  have hH_vx₀ : H (v, x₀) ≤ H (sStar, xStar) :=
    hmax ⟨⟨hv, le_rfl⟩, abs_le.mp hR_x₀.le⟩
  have herr_le : v * (2 * R + 2) * ε + ε * x₀ ^ 2 < δ := by
    have hR_le : R ≤ |x₀| + 1 + (Real.sqrt (2 * C₀ / ε) + 1) := by
      dsimp only [R]
      exact max_le (by linarith [Real.sqrt_nonneg (2 * C₀ / ε)])
        (by linarith [abs_nonneg x₀])
    have hsqrt_le : ε * Real.sqrt (2 * C₀ / ε) = Real.sqrt (2 * C₀ * ε) := by
      calc ε * Real.sqrt (2 * C₀ / ε)
          = Real.sqrt (ε ^ 2) * Real.sqrt (2 * C₀ / ε) := by rw [Real.sqrt_sq hε_pos.le]
        _ = Real.sqrt (ε ^ 2 * (2 * C₀ / ε)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
        _ = Real.sqrt (2 * C₀ * ε) := by congr 1; field_simp [hε_pos.ne']
    have h1 : A * ε ≤ δ / 2 := by
      have hle : ε ≤ (δ / 2) / A := min_le_left _ _
      exact mul_comm A ε ▸ (le_div_iff₀ hA_pos).mp hle
    have h2 : B * Real.sqrt ε < δ / 2 := by
      have hle : ε ≤ (δ / 2) ^ 2 / (B ^ 2 + 1) := min_le_right _ _
      have hsq1 : ε * (B ^ 2 + 1) ≤ (δ / 2) ^ 2 := (le_div_iff₀ (by positivity)).mp hle
      have hsq2 : B ^ 2 * ε < (δ / 2) ^ 2 := by nlinarith [hε_pos]
      have hrt := Real.sqrt_lt_sqrt (by positivity) hsq2
      rwa [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB_nn,
        Real.sqrt_sq (half_pos hδ).le] at hrt
    have h3 : B * Real.sqrt ε = 2 * v * Real.sqrt (2 * C₀ * ε) := by
      dsimp only [B]; rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    calc v * (2 * R + 2) * ε + ε * x₀ ^ 2
        ≤ v * (2 * (|x₀| + 1 + (Real.sqrt (2 * C₀ / ε) + 1)) + 2) * ε + ε * x₀ ^ 2 := by
          gcongr
      _ = A * ε + 2 * v * (ε * Real.sqrt (2 * C₀ / ε)) := by
          dsimp only [A]; ring
      _ = A * ε + B * Real.sqrt ε := by rw [hsqrt_le, h3]
      _ < δ := by linarith
  have hH_expand : H (v, x₀) = parisiStepOp α₂ v f x₀ - parisiStepOp α₁ v f x₀ -
      (v / 2) * (α₂ - α₁) - (v * (2 * R + 2) * ε + ε * x₀ ^ 2) := by
    dsimp only [H, Cs]; ring
  linarith

end StepOpMaximumPrinciple

section DyadicConvergenceAndContinuity

lemma abs_parisiStepOp_alpha_sub_le {α₁ α₂ v : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ParisiStepReg 0 f) (x : ℝ) :
    |parisiStepOp α₂ v f x - parisiStepOp α₁ v f x| ≤ (v / 2) * (α₂ - α₁) := by
  have hnonneg : 0 ≤ parisiStepOp α₂ v f x - parisiStepOp α₁ v f x :=
    sub_nonneg.mpr (parisiStepOp_mono_alpha hα hf.lip x)
  rw [abs_of_nonneg hnonneg]
  exact parisiStepOp_alpha_sub_le hα₁ hα hα₂ hv hf x

lemma parisiCDF_nonneg (ζ : ParisiMeasure) (t : ℝ) : 0 ≤ parisiCDF ζ t := by
  rw [parisiCDF_def]; exact MeasureTheory.measureReal_nonneg

lemma parisiCDF_le_one (ζ : ParisiMeasure) (t : ℝ) : parisiCDF ζ t ≤ 1 := by
  rw [parisiCDF_def]
  exact MeasureTheory.measureReal_le_one

lemma parisiCDF_mono (ζ : ParisiMeasure) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    parisiCDF ζ t₁ ≤ parisiCDF ζ t₂ := by
  rw [parisiCDF_def, parisiCDF_def]
  exact MeasureTheory.measureReal_mono fun u hu ↦ le_trans hu ht

private lemma pSpinCovSecondDeriv_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
  refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).tsum_le_tsum
    (fun k ↦ ?_) (hβ.summable_covSecondDeriv (by norm_num))
  have hpow : t ^ k ≤ (1 : ℝ) ^ k := pow_le_pow_left₀ ht.1 ht.2 k
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma pSpinCovDeriv_sub_le_mul_secondDeriv {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pSpinCovDeriv β b - pSpinCovDeriv β a ≤ pSpinCovSecondDeriv β 1 * (b - a) := by
  have hcont : ContinuousOn (pSpinCovSecondDeriv β) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_pSpinCovSecondDeriv hβ).mono
      (Set.Icc_subset_Icc (by linarith) hb)
  have hder :
      ∀ t ∈ Set.uIcc a b, HasDerivAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) t := by
    rw [Set.uIcc_of_le hab]; intro t ht
    exact hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hb⟩)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hle : ∫ t in a..b, pSpinCovSecondDeriv β t ≤
      ∫ _ in a..b, pSpinCovSecondDeriv β 1 :=
    intervalIntegral.integral_mono_on hab hcont.intervalIntegrable intervalIntegrable_const
      fun t ht ↦ pSpinCovSecondDeriv_le_one hβ ⟨ha.trans ht.1, ht.2.trans hb⟩
  exact hle.trans_eq (by simp [mul_comm])

private lemma parisiStepReg_parisiDyadicBackward_top {β : ℕ → ℝ}
    (_hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    ParisiStepReg (parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
      (parisiDyadicBackward β ζ n m) := by
  induction m with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    rw [hq1, parisiDyadicBackward_zero]
    exact parisiStepReg_parisiTerminal (parisiCDF_le_one ζ 1)
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    have hr_le : r ≤ 2 ^ n - m := by omega
    have hq_le : (r : ℝ) / (2 : ℝ) ^ n ≤ ((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr
    have hα_le : parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) ≤
        parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      parisiCDF_mono ζ hq_le
    have hf_reg := (ih (Nat.le_of_lt hlt)).mono_alpha hα_le
    have hreg_step := parisiStepReg_parisiStepOp (parisiCDF_nonneg ζ _)
      (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) hf_reg
    simpa [show 2 ^ n - (m + 1) = r by omega] using hreg_step

private lemma parisiStepReg_parisiDyadicBackward {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) :
    ParisiStepReg 0 (parisiDyadicBackward β ζ n m) := by
  induction m with
  | zero => exact parisiStepReg_parisiTerminal zero_le_one
  | succ m ih =>
    by_cases hm : m < 2 ^ n
    · exact (parisiStepReg_parisiDyadicBackward_top hβ ζ n (m + 1) hm).mono_alpha
        (parisiCDF_nonneg _ _)
    · simp only [parisiDyadicBackward_succ, hm, ↓reduceIte]
      exact ih

private lemma abs_parisiDyadicBackward_succ_sub_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n)
    (x : ℝ) :
    |parisiDyadicBackward β ζ (n + 1) (2 * m) x - parisiDyadicBackward β ζ n m x| ≤
      (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
        (parisiCDF ζ 1 - parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    have hlt1 : 2 * m < 2 ^ (n + 1) := by omega
    have hlt2 : 2 * m + 1 < 2 ^ (n + 1) := by omega
    have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hsucc]
    simp only [parisiDyadicBackward_succ, hlt, hlt1, hlt2, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    have hr1 : 2 ^ (n + 1) - 1 - 2 * m = 2 * r + 1 := by omega
    have hr2 : 2 ^ (n + 1) - 1 - (2 * m + 1) = 2 * r := by omega
    rw [hr1, hr2]
    set qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    set qMid : ℝ := ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    set qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hqR_eq : ((2 * r : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = qR := by
      dsimp only [qR]; push_cast; rw [pow_succ]; ring
    have hqNext_eq : (((2 * r + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) = qNext := by
      dsimp only [qNext]; push_cast; rw [pow_succ]; ring
    have hqMid_eq : (((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) = qMid := rfl
    have hq_nn : 0 ≤ qR := by positivity
    have hqR_mid : qR ≤ qMid := by
      rw [← hqR_eq, ← hqMid_eq]; gcongr; exact_mod_cast Nat.le_succ (2 * r)
    have hqMid_next : qMid ≤ qNext := by
      rw [← hqNext_eq, ← hqMid_eq]; gcongr; exact_mod_cast Nat.le_succ (2 * r)
    have hqNext_le : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv1 : 0 ≤ pSpinCovDeriv β qMid - pSpinCovDeriv β qR :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
        ⟨hq_nn, (hqR_mid.trans hqMid_next).trans hqNext_le⟩
        ⟨hq_nn.trans hqR_mid, hqMid_next.trans hqNext_le⟩ hqR_mid)
    have hv2 : 0 ≤ pSpinCovDeriv β qNext - pSpinCovDeriv β qMid :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
        ⟨hq_nn.trans hqR_mid, hqMid_next.trans hqNext_le⟩
        ⟨hq_nn.trans (hqR_mid.trans hqMid_next), hqNext_le⟩ hqMid_next)
    rw [hqR_eq, hqNext_eq]
    have hsemi : parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
          (parisiDyadicBackward β ζ n m) x =
        parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qMid - pSpinCovDeriv β qR)
          (parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
            (parisiDyadicBackward β ζ n m)) x := by
      have hsum : (pSpinCovDeriv β qMid - pSpinCovDeriv β qR) +
          (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) =
          pSpinCovDeriv β qNext - pSpinCovDeriv β qR := by ring
      rw [← hsum]
      exact (parisiStepOp_semigroup hv1 hv2
        (parisiStepReg_parisiDyadicBackward hβ ζ n m).lip x).symm
    rw [hsemi]
    have hreg_n := parisiStepReg_parisiDyadicBackward hβ ζ n m
    have hreg_n1 := parisiStepReg_parisiDyadicBackward hβ ζ (n + 1) (2 * m)
    have hlip_step_n : ∀ a b,
        |parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
            (parisiDyadicBackward β ζ n m) a -
          parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
            (parisiDyadicBackward β ζ n m) b| ≤ |a - b| := by
      have hc2 := parisiStepOp_c2 (parisiCDF_nonneg ζ qR)
        (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) hreg_n
      intro a b
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (hc2.1.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hc2.2.1 z)
        convex_univ (Set.mem_univ b) (Set.mem_univ a)
      simpa [Real.norm_eq_abs] using hmv
    have hlip_step_n1 : ∀ a b,
        |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
            (parisiDyadicBackward β ζ (n + 1) (2 * m)) a -
          parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
            (parisiDyadicBackward β ζ (n + 1) (2 * m)) b| ≤ |a - b| := by
      have hc2 := parisiStepOp_c2 (parisiCDF_nonneg ζ qMid)
        (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) hreg_n1
      intro a b
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (hc2.1.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hc2.2.1 z)
        convex_univ (Set.mem_univ b) (Set.mem_univ a)
      simpa [Real.norm_eq_abs] using hmv
    have hstep1 := abs_parisiStepOp_sub_le (α := parisiCDF ζ qR)
      (v := pSpinCovDeriv β qMid - pSpinCovDeriv β qR)
      (ε := (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) * (parisiCDF ζ 1 - parisiCDF ζ qR))
      hlip_step_n1 hlip_step_n
      (fun y ↦ by
        have htri :
            |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ (n + 1) (2 * m)) y -
              parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y| ≤
            |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ (n + 1) (2 * m)) y -
              parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y| +
            |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y -
              parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y| := abs_sub_le _ _ _
        have ha :
            |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ (n + 1) (2 * m)) y -
              parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y| ≤
            (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
              (parisiCDF ζ 1 - parisiCDF ζ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
          abs_parisiStepOp_sub_le hreg_n1.lip hreg_n.lip
            (fun z ↦ ih (Nat.le_of_lt hlt) z) y
        have hb :
            |parisiStepOp (parisiCDF ζ qMid) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y -
              parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid)
                (parisiDyadicBackward β ζ n m) y| ≤
            ((pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) / 2) *
              (parisiCDF ζ qMid - parisiCDF ζ qR) :=
          abs_parisiStepOp_alpha_sub_le (parisiCDF_nonneg ζ _) (parisiCDF_mono ζ hqR_mid)
            (parisiCDF_le_one ζ _) hv2 hreg_n y
        have hv2_bd : (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) / 2 ≤
            pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2) := by
          have h1 := pSpinCovDeriv_sub_le_mul_secondDeriv hβ
            (hq_nn.trans hqR_mid) hqMid_next hqNext_le
          have hqdiff : qNext - qMid = 1 / (2 : ℝ) ^ (n + 1) := by
            rw [← hqNext_eq, ← hqMid_eq]; push_cast; ring
          rw [hqdiff] at h1
          calc (pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) / 2
              ≤ (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ (n + 1))) / 2 := by linarith
            _ = pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
        have hα_bd :
            parisiCDF ζ qMid - parisiCDF ζ qR ≤ parisiCDF ζ qNext - parisiCDF ζ qR :=
          sub_le_sub_right (parisiCDF_mono ζ hqMid_next) _
        have hb' : ((pSpinCovDeriv β qNext - pSpinCovDeriv β qMid) / 2) *
              (parisiCDF ζ qMid - parisiCDF ζ qR) ≤
            (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
              (parisiCDF ζ qNext - parisiCDF ζ qR) :=
          mul_le_mul hv2_bd hα_bd (sub_nonneg.mpr (parisiCDF_mono ζ hqR_mid))
            (div_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
        have hsum_α :
            (parisiCDF ζ 1 - parisiCDF ζ qNext) + (parisiCDF ζ qNext - parisiCDF ζ qR) =
            parisiCDF ζ 1 - parisiCDF ζ qR := by ring
        have hdist :
            (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
              (parisiCDF ζ 1 - parisiCDF ζ qNext) +
            (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
              (parisiCDF ζ qNext - parisiCDF ζ qR) =
            (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
              (parisiCDF ζ 1 - parisiCDF ζ qR) := by
          rw [← mul_add, hsum_α]
        have hqNext_m : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
          dsimp only [qNext]; congr 1; norm_cast; omega
        rw [hqNext_m] at ha
        linarith [htri, ha, hb, hb', hdist]) x
    have hq_succ : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
      dsimp only [qR]; congr 1; norm_cast; omega
    rw [hq_succ]
    exact hstep1

lemma abs_parisiDyadicInit_succ_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    |parisiDyadicInit β ζ (n + 1) x - parisiDyadicInit β ζ n x| ≤
      pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2) := by
  rw [parisiDyadicInit_def, parisiDyadicInit_def, pow_succ']
  refine (abs_parisiDyadicBackward_succ_sub_le hβ ζ n (2 ^ n) le_rfl x).trans ?_
  have h1 :
      parisiCDF ζ 1 - parisiCDF ζ (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
    have hnn := parisiCDF_nonneg ζ (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n)
    linarith [parisiCDF_le_one ζ 1]
  exact mul_le_of_le_one_right
    (div_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity)) h1

theorem cauchySeq_parisiDyadicInit {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (x : ℝ) : CauchySeq (fun n ↦ parisiDyadicInit β ζ n x) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (pSpinCovSecondDeriv β 1 / 4) (by norm_num)
    fun n ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_parisiDyadicInit_succ_sub_le hβ ζ n x).trans_eq ?_
  rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]
  ring

theorem tendsto_parisiDyadicInit {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (x : ℝ) :
    Tendsto (fun n ↦ parisiDyadicInit β ζ n x) atTop (𝓝 (parisiInit β ζ x)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_parisiDyadicInit hβ ζ x)
  rwa [parisiInit_def, hL.limUnder_eq]

lemma abs_parisiInit_sub_parisiDyadicInit_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    |parisiInit β ζ x - parisiDyadicInit β ζ n x| ≤
      pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1) := by
  have hbd (m : ℕ) :
      |parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x| ≤
        pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1) := by
    have hsum : |parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x| ≤
        ∑ k ∈ Finset.range m, pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + k + 2) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep := abs_parisiDyadicInit_succ_sub_le hβ ζ (n + m) x
        rw [show n + m + 1 = n + (m + 1) by omega, show n + m + 2 = n + m + 2 by rfl] at hstep
        have htri : |parisiDyadicInit β ζ (n + (m + 1)) x - parisiDyadicInit β ζ n x| ≤
            |parisiDyadicInit β ζ (n + (m + 1)) x - parisiDyadicInit β ζ (n + m) x| +
              |parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x| := by
          simpa [abs_sub_comm] using abs_sub_le
            (parisiDyadicInit β ζ (n + (m + 1)) x)
            (parisiDyadicInit β ζ (n + m) x)
            (parisiDyadicInit β ζ n x)
        linarith
    have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m]
      have hpow := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m
      have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
      linarith
    have hrew : ∑ k ∈ Finset.range m, pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + k + 2) =
        (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
          ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + k + 2 = (n + 2) + k by omega, pow_add, one_div, inv_pow]; ring
    rw [hrew] at hsum
    calc |parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x|
        ≤ (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) *
            ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := hsum
      _ ≤ (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 2)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom
            (div_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
      _ = pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
  have htend : Tendsto (fun m ↦ |parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x|)
      atTop (𝓝 |parisiInit β ζ x - parisiDyadicInit β ζ n x|) := by
    have ht1 : Tendsto (fun m ↦ |parisiDyadicInit β ζ (m + n) x - parisiDyadicInit β ζ n x|)
        atTop (𝓝 |parisiInit β ζ x - parisiDyadicInit β ζ n x|) :=
      (((tendsto_parisiDyadicInit hβ ζ x).comp (tendsto_add_atTop_nat n)).sub_const _).abs
    simpa [add_comm] using ht1
  exact le_of_tendsto htend (Eventually.of_forall hbd)

theorem parisiInit_lip {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure)
    (x y : ℝ) : |parisiInit β ζ x - parisiInit β ζ y| ≤ |x - y| := by
  have ht : Tendsto (fun n ↦ |parisiDyadicInit β ζ n x - parisiDyadicInit β ζ n y|)
      atTop (𝓝 |parisiInit β ζ x - parisiInit β ζ y|) :=
    ((tendsto_parisiDyadicInit hβ ζ x).sub (tendsto_parisiDyadicInit hβ ζ y)).abs
  refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  exact (parisiStepReg_parisiDyadicBackward hβ ζ n (2 ^ n)).lip x y

private lemma intervalIntegrable_covSecondDeriv_mul_abs_cdf {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ₁ ζ₂ : ParisiMeasure) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t ↦ pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|)
      volume a b := by
  have hm1 : Measurable (parisiCDF ζ₁) :=
    Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ₁ h
  have hm2 : Measurable (parisiCDF ζ₂) :=
    Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ₂ h
  have hcont : ContinuousOn (pSpinCovSecondDeriv β) (Set.Icc a b) :=
    (continuousOn_pSpinCovSecondDeriv hβ).mono (Set.Icc_subset_Icc (by linarith) hb)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
  refine (integrableOn_const (C := pSpinCovSecondDeriv β 1)
    (hs := measure_Icc_lt_top.ne)).mono'
    ((hcont.aestronglyMeasurable measurableSet_Icc).mul
      ((continuous_abs.measurable.comp (hm1.sub hm2)).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pSpinCovSecondDeriv_nonneg (ha.trans ht.1)),
    abs_abs]
  have hdiff : |parisiCDF ζ₁ t - parisiCDF ζ₂ t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [parisiCDF_nonneg ζ₁ t, parisiCDF_le_one ζ₁ t,
      parisiCDF_nonneg ζ₂ t, parisiCDF_le_one ζ₂ t]
  calc pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|
      ≤ pSpinCovSecondDeriv β t * 1 :=
        mul_le_mul_of_nonneg_left hdiff (pSpinCovSecondDeriv_nonneg (ha.trans ht.1))
    _ ≤ pSpinCovSecondDeriv β 1 := by
        simpa using pSpinCovSecondDeriv_le_one hβ ⟨ha.trans ht.1, ht.2.trans hb⟩

private lemma abs_parisiDyadicBackward_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    |parisiDyadicBackward β ζ₁ n m x - parisiDyadicBackward β ζ₂ n m x| ≤
      (1 / 2 : ℝ) * (∫ t in ((((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))..1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
      (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) *
        ((parisiCDF ζ₁ 1 - parisiCDF ζ₁ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
         (parisiCDF ζ₂ 1 - parisiCDF ζ₂ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte]
    set r : ℕ := 2 ^ n - 1 - m
    set qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    set qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hq_nn : 0 ≤ qR := by positivity
    have hqR_next : qR ≤ qNext := by
      dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext_le : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqNext_m : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
      dsimp only [qNext]; congr 1; norm_cast; omega
    have hqR_m1 : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
      dsimp only [qR]; congr 1; norm_cast; omega
    have hv : 0 ≤ pSpinCovDeriv β qNext - pSpinCovDeriv β qR :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq_nn, hqR_next.trans hqNext_le⟩
        ⟨hq_nn.trans hqR_next, hqNext_le⟩ hqR_next)
    have hreg1 := parisiStepReg_parisiDyadicBackward hβ ζ₁ n m
    have hreg2 := parisiStepReg_parisiDyadicBackward hβ ζ₂ n m
    have htri :
        |parisiStepOp (parisiCDF ζ₁ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₁ n m) x -
          parisiStepOp (parisiCDF ζ₂ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x| ≤
        |parisiStepOp (parisiCDF ζ₁ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₁ n m) x -
          parisiStepOp (parisiCDF ζ₁ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x| +
        |parisiStepOp (parisiCDF ζ₁ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x -
          parisiStepOp (parisiCDF ζ₂ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x| := abs_sub_le _ _ _
    have ha := abs_parisiStepOp_sub_le (α := parisiCDF ζ₁ qR)
      (v := pSpinCovDeriv β qNext - pSpinCovDeriv β qR) hreg1.lip hreg2.lip
      (fun y ↦ ih (Nat.le_of_lt hlt) y) x
    rw [hqNext_m] at ha
    have hb : |parisiStepOp (parisiCDF ζ₁ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x -
          parisiStepOp (parisiCDF ζ₂ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
            (parisiDyadicBackward β ζ₂ n m) x| ≤
        ((pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2) *
          |parisiCDF ζ₁ qR - parisiCDF ζ₂ qR| := by
      rcases le_total (parisiCDF ζ₁ qR) (parisiCDF ζ₂ qR) with hle | hle
      · rw [abs_sub_comm (parisiStepOp (parisiCDF ζ₁ qR) _ _ x),
          abs_sub_comm (parisiCDF ζ₁ qR), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_parisiStepOp_alpha_sub_le (parisiCDF_nonneg ζ₁ qR) hle
          (parisiCDF_le_one ζ₂ qR) hv hreg2 x
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_parisiStepOp_alpha_sub_le (parisiCDF_nonneg ζ₂ qR) hle
          (parisiCDF_le_one ζ₁ qR) hv hreg2 x
    let stepErr : ℝ :=
      (parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) + (parisiCDF ζ₂ qNext - parisiCDF ζ₂ qR)
    have hstep_nonneg : 0 ≤ stepErr :=
      add_nonneg (sub_nonneg.mpr (parisiCDF_mono ζ₁ hqR_next))
        (sub_nonneg.mpr (parisiCDF_mono ζ₂ hqR_next))
    have hpt_step : ∀ t ∈ Set.Icc qR qNext,
        |parisiCDF ζ₁ qR - parisiCDF ζ₂ qR| ≤
          |parisiCDF ζ₁ t - parisiCDF ζ₂ t| + stepErr := by
      intro t ht
      have h1t := parisiCDF_mono ζ₁ ht.1
      have ht1 := parisiCDF_mono ζ₁ ht.2
      have h2t := parisiCDF_mono ζ₂ ht.1
      have ht2 := parisiCDF_mono ζ₂ ht.2
      rw [abs_le]; constructor
      · have :
            -(|parisiCDF ζ₁ t - parisiCDF ζ₂ t|) ≤ parisiCDF ζ₁ t - parisiCDF ζ₂ t :=
          neg_le_of_abs_le le_rfl
        linarith
      · have : parisiCDF ζ₁ t - parisiCDF ζ₂ t ≤ |parisiCDF ζ₁ t - parisiCDF ζ₂ t| :=
          le_abs_self _
        linarith
    have hint_cd :=
      intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ₁ ζ₂ hq_nn hqR_next hqNext_le
    have hcont2 : ContinuousOn (pSpinCovSecondDeriv β) (Set.uIcc qR qNext) := by
      rw [Set.uIcc_of_le hqR_next]
      exact (continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by linarith) hqNext_le)
    have hder2 : ∀ t ∈ Set.uIcc qR qNext,
        HasDerivAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) t := by
      rw [Set.uIcc_of_le hqR_next]; intro t ht
      exact hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hqNext_le⟩)
    have hftc : ∫ t in qR..qNext, pSpinCovSecondDeriv β t =
        pSpinCovDeriv β qNext - pSpinCovDeriv β qR :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder2 hcont2.intervalIntegrable
    have hint_l : IntervalIntegrable
        (fun t ↦ pSpinCovSecondDeriv β t * |parisiCDF ζ₁ qR - parisiCDF ζ₂ qR|)
        volume qR qNext :=
      hcont2.intervalIntegrable.mul_const _
    have hint_r : IntervalIntegrable
        (fun t ↦ pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t| +
          pSpinCovSecondDeriv β t * stepErr) volume qR qNext :=
      hint_cd.add (hcont2.intervalIntegrable.mul_const _)
    have hmono_int := intervalIntegral.integral_mono_on hqR_next hint_l hint_r fun t ht ↦ by
      have hnonneg : 0 ≤ pSpinCovSecondDeriv β t := pSpinCovSecondDeriv_nonneg (hq_nn.trans ht.1)
      have hm := mul_le_mul_of_nonneg_left (hpt_step t ht) hnonneg
      simpa [mul_add] using hm
    rw [intervalIntegral.integral_mul_const, hftc,
      intervalIntegral.integral_add hint_cd (hcont2.intervalIntegrable.mul_const _),
      intervalIntegral.integral_mul_const, hftc] at hmono_int
    have hv_bd : (pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2 ≤
        pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1) := by
      have h1 := pSpinCovDeriv_sub_le_mul_secondDeriv hβ hq_nn hqR_next hqNext_le
      have hqdiff : qNext - qR = 1 / (2 : ℝ) ^ n := by
        dsimp only [qR, qNext]; push_cast; ring
      rw [hqdiff] at h1
      calc (pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2
          ≤ (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) / 2 := by linarith
        _ = pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hb_bd : ((pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2) *
          |parisiCDF ζ₁ qR - parisiCDF ζ₂ qR| ≤
        (1 / 2 : ℝ) * (∫ t in qR..qNext,
            pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
          (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) * stepErr := by
      have h1 : ((pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2) *
            |parisiCDF ζ₁ qR - parisiCDF ζ₂ qR| ≤
          (1 / 2 : ℝ) * (∫ t in qR..qNext,
              pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
            ((pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2) * stepErr := by linarith
      have h2 : ((pSpinCovDeriv β qNext - pSpinCovDeriv β qR) / 2) * stepErr ≤
          (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) * stepErr :=
        mul_le_mul_of_nonneg_right hv_bd hstep_nonneg
      linarith
    have hint_adj :
        (∫ t in qR..qNext, pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
        (∫ t in qNext..1, pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) =
        ∫ t in qR..1, pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t| :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ₁ ζ₂ hq_nn hqR_next hqNext_le)
        (intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ₁ ζ₂ (hq_nn.trans hqR_next)
          hqNext_le le_rfl)
    rw [hqR_m1]
    linarith [htri, ha, hb, hb_bd, hint_adj]

lemma abs_parisiInit_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) (x : ℝ) :
    |parisiInit β ζ₁ x - parisiInit β ζ₂ x| ≤
      (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t| := by
  have ht : Tendsto (fun n ↦ |parisiDyadicInit β ζ₁ n x - parisiDyadicInit β ζ₂ n x|)
      atTop (𝓝 |parisiInit β ζ₁ x - parisiInit β ζ₂ x|) :=
    ((tendsto_parisiDyadicInit hβ ζ₁ x).sub (tendsto_parisiDyadicInit hβ ζ₂ x)).abs
  have hbound : ∀ n : ℕ, |parisiDyadicInit β ζ₁ n x - parisiDyadicInit β ζ₂ n x| ≤
      ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
          pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
        pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := fun n ↦ by
    rw [parisiDyadicInit_def, parisiDyadicInit_def]
    refine (abs_parisiDyadicBackward_sub_le hβ ζ₁ ζ₂ n (2 ^ n) le_rfl x).trans ?_
    have hq0 : (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) = 0 := by simp
    rw [hq0, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hdiff1 : parisiCDF ζ₁ 1 - parisiCDF ζ₁ 0 ≤ 1 := by
      linarith [parisiCDF_le_one ζ₁ 1, parisiCDF_nonneg ζ₁ 0]
    have hdiff2 : parisiCDF ζ₂ 1 - parisiCDF ζ₂ 0 ≤ 1 := by
      linarith [parisiCDF_le_one ζ₂ 1, parisiCDF_nonneg ζ₂ 0]
    have hle : (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) *
          ((parisiCDF ζ₁ 1 - parisiCDF ζ₁ 0) + (parisiCDF ζ₂ 1 - parisiCDF ζ₂ 0)) ≤
        pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by
      calc (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) *
            ((parisiCDF ζ₁ 1 - parisiCDF ζ₁ 0) + (parisiCDF ζ₂ 1 - parisiCDF ζ₂ 0))
          ≤ (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ (n + 1)) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
        _ = pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith
  have hrhs : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|) +
      pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n)
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|)) := by
    have hz : Tendsto (fun n : ℕ ↦ pSpinCovSecondDeriv β 1 * ((1 / 2 : ℝ) ^ n))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (pSpinCovSecondDeriv β 1)
    simpa [one_div, inv_pow, div_eq_mul_inv] using
      tendsto_const_nhds.add hz
  exact le_of_tendsto_of_tendsto ht hrhs (Eventually.of_forall hbound)

lemma abs_parisiFunctional_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ)
    (ζ₁ ζ₂ : ParisiMeasure) :
    |parisiFunctional β h ζ₁ - parisiFunctional β h ζ₂| ≤
      ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t| := by
  rw [parisiFunctional_def, parisiFunctional_def]
  have hint_t (ζ : ParisiMeasure) : IntegrableOn
      (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t) (Set.Icc 0 1) volume := by
    have hm : Measurable (parisiCDF ζ) := Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ h
    have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) :=
      continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))
    refine (integrableOn_const (C := pSpinCovSecondDeriv β 1)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hcont.aestronglyMeasurable measurableSet_Icc).mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht.1), abs_of_nonneg (parisiCDF_nonneg ζ t)]
    calc t * pSpinCovSecondDeriv β t * parisiCDF ζ t
        ≤ 1 * pSpinCovSecondDeriv β 1 * 1 :=
          mul_le_mul (mul_le_mul ht.2 (pSpinCovSecondDeriv_le_one hβ ht)
            (pSpinCovSecondDeriv_nonneg ht.1) zero_le_one)
            (parisiCDF_le_one ζ t) (parisiCDF_nonneg ζ t)
            (mul_nonneg zero_le_one (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one))
      _ = pSpinCovSecondDeriv β 1 := by ring
  have hsub_int :
      |((1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) -
        ((1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t)| ≤
      (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← integral_sub (hint_t ζ₁) (hint_t ζ₂)]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by norm_num)
    have hint_rhs : IntegrableOn
        (fun t ↦ pSpinCovSecondDeriv β t * |parisiCDF ζ₁ t - parisiCDF ζ₂ t|)
        (Set.Icc 0 1) volume := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ₁ ζ₂ le_rfl zero_le_one le_rfl)
      have hs :
          volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rwa [IntegrableOn, hs]
    refine setIntegral_mono_on ((hint_t ζ₁).sub (hint_t ζ₂)).abs hint_rhs measurableSet_Icc ?_
    intro t ht
    have heq : t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t -
        t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t =
        (t * pSpinCovSecondDeriv β t) * (parisiCDF ζ₁ t - parisiCDF ζ₂ t) := by ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg ht.1 (pSpinCovSecondDeriv_nonneg ht.1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pSpinCovSecondDeriv_nonneg ht.1) ht.2) (abs_nonneg _)
  have h1 := abs_parisiInit_sub_le hβ ζ₁ ζ₂ h
  have htri :
      |(parisiInit β ζ₁ h - (1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) -
        (parisiInit β ζ₂ h - (1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t)| ≤
      |parisiInit β ζ₁ h - parisiInit β ζ₂ h| +
      |((1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) -
        ((1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t)| := by
    have heq :
        (parisiInit β ζ₁ h - (1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) -
        (parisiInit β ζ₂ h - (1 / 2 : ℝ) *
          ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t) =
        (parisiInit β ζ₁ h - parisiInit β ζ₂ h) -
          (((1 / 2 : ℝ) *
              ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) -
            ((1 / 2 : ℝ) *
              ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₂ t)) := by
      ring
    rw [heq]
    exact abs_sub _ _
  linarith

private lemma continuous_parisiFunctional_of_covSecondDeriv_pos {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) (hpos : 0 < pSpinCovSecondDeriv β 1) :
    Continuous (parisiFunctional β h) := by
  refine continuous_iff_continuousAt.mpr fun ζ₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (6 * pSpinCovSecondDeriv β 1 / ε)
  let M : ℕ := max M₀ 1
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hM_term : 3 * pSpinCovSecondDeriv β 1 / (M : ℝ) < ε / 2 := by
    have h1 : 6 * pSpinCovSecondDeriv β 1 / ε < (M : ℝ) :=
      hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have h2 : 6 * pSpinCovSecondDeriv β 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    exact (div_lt_iff₀ hM_pos).mpr (by linarith)
  let δ : ℝ := ε / (2 * pSpinCovSecondDeriv β 1)
  have hδ_pos : 0 < δ := by positivity
  let g (j : Fin (M + 2)) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ max 0 (min 1 ((j : ℝ) - (M : ℝ) * (x : ℝ))), by fun_prop⟩
  have hg_cont (j : Fin (M + 2)) :
      Continuous (fun ζ : ParisiMeasure ↦ ∫ x, g j x ∂(ζ : Measure _)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g j)
  let U : Set ParisiMeasure := ⋂ j : Fin (M + 2),
    {ζ | |∫ x, g j x ∂(ζ : Measure _) - ∫ x, g j x ∂(ζ₀ : Measure _)| < δ}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_lt ((hg_cont j).sub continuous_const).abs continuous_const
  have hU_mem : ζ₀ ∈ U := Set.mem_iInter.mpr fun j ↦ by simpa using hδ_pos
  refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun ζ hζU ↦ ?_
  have hg_lo (ζ' : ParisiMeasure) (j : Fin (M + 2)) :
      parisiCDF ζ' (((j : ℝ) - 1) / (M : ℝ)) ≤ ∫ x, g j x ∂(ζ' : Measure _) := by
    let S : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) ≤ ((j : ℝ) - 1) / (M : ℝ)}
    have hS_meas : MeasurableSet S :=
      (isClosed_le continuous_subtype_val continuous_const).measurableSet
    have hi1 : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (ζ' : Measure _) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hi2 : Integrable (fun x ↦ g j x) (ζ' : Measure _) :=
      (g j).integrable (μ := (ζ' : Measure _))
    have hpt : ∀ x : Set.Icc (0 : ℝ) 1,
        S.indicator (fun _ ↦ (1 : ℝ)) x ≤ g j x := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hle : (M : ℝ) * (x : ℝ) ≤ (j : ℝ) - 1 := by
          have hx' : (x : ℝ) ≤ ((j : ℝ) - 1) / (M : ℝ) := hx
          linarith [(le_div_iff₀' hM_pos).mp hx']
        have hge1 : 1 ≤ (j : ℝ) - (M : ℝ) * (x : ℝ) := by linarith
        dsimp only [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem hx]
        dsimp only [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        exact le_max_left _ _
    have hint_le := integral_mono hi1 hi2 hpt
    have hind : ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(ζ' : Measure _) =
        (ζ' : Measure _).real S := by
      rw [show (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one hS_meas, Measure.real]
    rw [hind] at hint_le
    simpa [parisiCDF_def, S] using hint_le
  have hg_hi (ζ' : ParisiMeasure) (j : Fin (M + 2)) :
      ∫ x, g j x ∂(ζ' : Measure _) ≤ parisiCDF ζ' ((j : ℝ) / (M : ℝ)) := by
    let S : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) ≤ (j : ℝ) / (M : ℝ)}
    have hS_meas : MeasurableSet S :=
      (isClosed_le continuous_subtype_val continuous_const).measurableSet
    have hi1 : Integrable (fun x ↦ g j x) (ζ' : Measure _) :=
      (g j).integrable (μ := (ζ' : Measure _))
    have hi2 : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (ζ' : Measure _) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hpt : ∀ x : Set.Icc (0 : ℝ) 1,
        g j x ≤ S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      dsimp only [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact max_le zero_le_one (min_le_left _ _)
      · rw [Set.indicator_of_notMem hx]
        have hgt : (j : ℝ) / (M : ℝ) < (x : ℝ) := not_le.mp hx
        have hlt0 : (j : ℝ) - (M : ℝ) * (x : ℝ) < 0 := by
          linarith [(div_lt_iff₀' hM_pos).mp hgt]
        exact max_le le_rfl ((min_le_right _ _).trans hlt0.le)
    have hint_le := integral_mono hi1 hi2 hpt
    have hind : ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(ζ' : Measure _) =
        (ζ' : Measure _).real S := by
      rw [show (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one hS_meas, Measure.real]
    rw [hind] at hint_le
    simpa [parisiCDF_def, S] using hint_le
  have hpt_diff (k : ℕ) (hk : k < M) {t : ℝ}
      (ht : t ∈ Set.Icc ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
      |parisiCDF ζ t - parisiCDF ζ₀ t| ≤
        δ + (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
          parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ))) := by
    let jk : Fin (M + 2) := ⟨k, by omega⟩
    let jk2 : Fin (M + 2) := ⟨k + 2, by omega⟩
    have hdk : |∫ x, g jk x ∂(ζ : Measure _) - ∫ x, g jk x ∂(ζ₀ : Measure _)| < δ :=
      Set.mem_iInter.mp hζU jk
    have hdk2 : |∫ x, g jk2 x ∂(ζ : Measure _) - ∫ x, g jk2 x ∂(ζ₀ : Measure _)| < δ :=
      Set.mem_iInter.mp hζU jk2
    have hhi : parisiCDF ζ t ≤ parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) + δ := by
      have h1 : parisiCDF ζ t ≤ parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) :=
        parisiCDF_mono ζ ht.2
      have hjk2 : (((jk2 : ℕ) : ℝ) - 1) / (M : ℝ) = ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
        dsimp only [jk2]; push_cast; ring
      have h2 : parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
          ∫ x, g jk2 x ∂(ζ : Measure _) := hjk2 ▸ hg_lo ζ jk2
      have h3 : ∫ x, g jk2 x ∂(ζ₀ : Measure _) ≤
          parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) := hg_hi ζ₀ jk2
      linarith [(abs_lt.mp hdk2).2]
    have hlo : parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)) - δ ≤ parisiCDF ζ t := by
      have h1 : parisiCDF ζ ((k : ℝ) / (M : ℝ)) ≤ parisiCDF ζ t := parisiCDF_mono ζ ht.1
      have h2 : ∫ x, g jk x ∂(ζ : Measure _) ≤ parisiCDF ζ ((k : ℝ) / (M : ℝ)) :=
        hg_hi ζ jk
      have h3 : parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)) ≤
          ∫ x, g jk x ∂(ζ₀ : Measure _) := hg_lo ζ₀ jk
      linarith [(abs_lt.mp hdk).1]
    have h0hi : parisiCDF ζ₀ t ≤ parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) :=
      parisiCDF_mono ζ₀ (ht.2.trans (by gcongr; omega))
    have h0lo : parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)) ≤ parisiCDF ζ₀ t :=
      parisiCDF_mono ζ₀ (le_trans (by gcongr; linarith) ht.1)
    rw [abs_le]; constructor <;> linarith
  have hint_eq : ∫ t in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF ζ₀ t| =
      ∑ k ∈ Finset.range M,
        ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)),
          pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF ζ₀ t| := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hpart := intervalIntegral.sum_integral_adjacent_intervals (n := M)
      (f := fun t ↦ pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF ζ₀ t|)
      (a := fun k : ℕ ↦ (k : ℝ) / (M : ℝ)) fun k hk ↦
        intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ ζ₀ (by positivity)
          (by gcongr; exact_mod_cast Nat.le_succ k)
          (by rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt hk)
    simpa [show ((0 : ℕ) : ℝ) / (M : ℝ) = 0 by simp,
      show (M : ℝ) / (M : ℝ) = 1 by field_simp [hM_pos.ne']] using hpart.symm
  have hsum_le : ∑ k ∈ Finset.range M,
        ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)),
          pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF ζ₀ t| ≤
      pSpinCovSecondDeriv β 1 * (δ + 3 / (M : ℝ)) := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
        ∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)),
            pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF ζ₀ t| ≤
          (pSpinCovSecondDeriv β 1 / (M : ℝ)) *
            (δ + (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
              parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)))) := by
      have hkM : k < M := Finset.mem_range.mp hk
      have hka : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := by positivity
      have hkab : (k : ℝ) / (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hkb : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt hkM
      have hmono := intervalIntegral.integral_mono_on hkab
        (intervalIntegrable_covSecondDeriv_mul_abs_cdf hβ ζ ζ₀ hka hkab hkb)
        intervalIntegrable_const
        (g := fun _ ↦ pSpinCovSecondDeriv β 1 *
          (δ + (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
            parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ))))) fun t ht ↦
          mul_le_mul (pSpinCovSecondDeriv_le_one hβ ⟨hka.trans ht.1, ht.2.trans hkb⟩)
            (hpt_diff k hkM ht) (abs_nonneg _) (pSpinCovSecondDeriv_nonneg zero_le_one)
      have hlen : ((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; ring
      exact hmono.trans_eq (by rw [intervalIntegral.integral_const, hlen, smul_eq_mul]; ring)
    have hsum1 := Finset.sum_le_sum hterm
    let F (k : ℕ) : ℝ := parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ))
    have hsum_F : ∑ k ∈ Finset.range M,
        (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
          parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ))) ≤ 3 := by
      have hrew : ∀ k : ℕ, parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
          parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)) = F (k + 3) - F k := fun k ↦ by
        dsimp only [F]; congr 2; push_cast; ring
      simp_rw [hrew]
      have htel (m : ℕ) : ∑ k ∈ Finset.range m, (F (k + 3) - F k) =
          (F (m + 2) + F (m + 1) + F m) - (F 2 + F 1 + F 0) := by
        induction m with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
      rw [htel M]
      have hbd (k : ℕ) : F k ∈ Set.Icc (0 : ℝ) 1 := ⟨parisiCDF_nonneg _ _, parisiCDF_le_one _ _⟩
      linarith [(hbd (M + 2)).2, (hbd (M + 1)).2, (hbd M).2, (hbd 2).1, (hbd 1).1, (hbd 0).1]
    have hfactor : ∑ k ∈ Finset.range M, (pSpinCovSecondDeriv β 1 / (M : ℝ)) *
          (δ + (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
            parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)))) =
        (pSpinCovSecondDeriv β 1 / (M : ℝ)) * ((M : ℝ) * δ + ∑ k ∈ Finset.range M,
          (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) / (M : ℝ)) -
            parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ)))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hfactor] at hsum1
    have hsum_add : (M : ℝ) * δ + ∑ k ∈ Finset.range M, (parisiCDF ζ₀ (((k + 2 : ℕ) : ℝ) /
        (M : ℝ)) - parisiCDF ζ₀ (((k : ℝ) - 1) / (M : ℝ))) ≤ (M : ℝ) * δ + 3 := by linarith
    exact (hsum1.trans (mul_le_mul_of_nonneg_left hsum_add (div_nonneg
      (pSpinCovSecondDeriv_nonneg zero_le_one) hM_pos.le))).trans_eq (by field_simp [hM_pos.ne'])
  have hlt_ε : pSpinCovSecondDeriv β 1 * (δ + 3 / (M : ℝ)) < ε := by
    have h1 : pSpinCovSecondDeriv β 1 * δ = ε / 2 := by dsimp only [δ]; field_simp [hpos.ne']
    have h2 : pSpinCovSecondDeriv β 1 * (3 / (M : ℝ)) < ε / 2 := by
      linarith [hM_term, show pSpinCovSecondDeriv β 1 * (3 / (M : ℝ)) =
        3 * pSpinCovSecondDeriv β 1 / (M : ℝ) by ring]
    linarith
  change dist (parisiFunctional β h ζ) (parisiFunctional β h ζ₀) < ε
  rw [Real.dist_eq]
  exact (abs_parisiFunctional_sub_le hβ h ζ ζ₀).trans_lt
    ((hint_eq.symm ▸ hsum_le).trans_lt hlt_ε)

theorem continuous_parisiFunctional {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) : Continuous (parisiFunctional β h) := by
  by_cases hpos : 0 < pSpinCovSecondDeriv β 1
  · exact continuous_parisiFunctional_of_covSecondDeriv_pos hβ h hpos
  · have hzero : pSpinCovSecondDeriv β 1 = 0 :=
      le_antisymm (not_lt.mp hpos) (pSpinCovSecondDeriv_nonneg zero_le_one)
    have hint_zero (ζ : ParisiMeasure) :
        parisiFunctional β h ζ = parisiFunctional β h parisiDiracZero := by
      have h1 : ∫ t in Set.Icc (0 : ℝ) 1,
          pSpinCovSecondDeriv β t * |parisiCDF ζ t - parisiCDF parisiDiracZero t| = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hle := pSpinCovSecondDeriv_le_one hβ ht
        have hnn := pSpinCovSecondDeriv_nonneg (β := β) ht.1
        rw [hzero] at hle; rw [le_antisymm hle hnn, zero_mul]
      have habs := (abs_parisiFunctional_sub_le hβ h ζ parisiDiracZero).trans_eq h1
      linarith [abs_nonneg (parisiFunctional β h ζ - parisiFunctional β h parisiDiracZero),
        abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))]
    rw [show parisiFunctional β h = fun _ ↦ parisiFunctional β h parisiDiracZero from
      funext hint_zero]
    exact continuous_const

end DyadicConvergenceAndContinuity

end ProbabilityTheory
