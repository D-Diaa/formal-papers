module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMeasure

import PaperLib.Probability.SpinGlassConformalKPZ.NestedParisi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Regularity, Dyadic Convergence, and Weak-$*$ Continuity of the Parisi Functional

Standard Lean axioms regularity theory for `parisiStepOp`, uniform $O(2^{-n})$ convergence of
`parisiDyadicInit` to `parisiInit`, $L^1$-CDF stability, and weak-$*$ continuity of
`parisiFunctional β h` on `ParisiMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Gaussian Integral and Lipschitz Helpers -/

section StepOpHelpers

private lemma lipschitz_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ x : ℝ, |deriv f x| ≤ 1) (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := 1) (x := y) (y := x)
    (fun z _ ↦ (hf z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hb z) convex_univ trivial trivial
  simpa [Real.norm_eq_abs, one_mul] using h

lemma integrable_stepOp_fn {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    (v x : ℝ) :
    Integrable (fun z : ℝ ↦ f (x + z * Real.sqrt v)) (gaussianReal 0 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  refine (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)).add
    (integrable_const |f x|)).mono' (hc.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := hf (x + z * Real.sqrt v) x
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|] at h1
  calc |f (x + z * Real.sqrt v)|
      = |(f (x + z * Real.sqrt v) - f x) + f x| := by ring_nf
    _ ≤ |f (x + z * Real.sqrt v) - f x| + |f x| := abs_add_le _ _
    _ ≤ Real.sqrt v * |z| + |f x| := by gcongr

lemma integrable_exp_stepOp_fn {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    (α v x : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  refine ((integrable_exp_abs_mul_gaussianReal (|α| * Real.sqrt v)).const_mul
    (Real.exp (|α| * |f x|))).mono'
    (Real.continuous_exp.comp
      (continuous_const.mul (hc.comp (by fun_prop)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : α * f (x + z * Real.sqrt v) ≤ |α| * |f (x + z * Real.sqrt v)| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |f (x + z * Real.sqrt v)| ≤ |f x| + Real.sqrt v * |z| := by
    have hlip := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|] at hlip
    calc |f (x + z * Real.sqrt v)|
        = |(f (x + z * Real.sqrt v) - f x) + f x| := by ring_nf
      _ ≤ |f (x + z * Real.sqrt v) - f x| + |f x| := abs_add_le _ _
      _ ≤ Real.sqrt v * |z| + |f x| := by gcongr
      _ = |f x| + Real.sqrt v * |z| := add_comm _ _
  calc α * f (x + z * Real.sqrt v)
      ≤ |α| * |f (x + z * Real.sqrt v)| := h1
    _ ≤ |α| * (|f x| + Real.sqrt v * |z|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg α)
    _ = |α| * |f x| + |α| * Real.sqrt v * |z| := by ring

lemma integral_exp_pos_of_integrable {g : ℝ → ℝ}
    (hg : Integrable (fun z : ℝ ↦ Real.exp (g z)) (gaussianReal 0 1)) :
    0 < ∫ z : ℝ, Real.exp (g z) ∂gaussianReal 0 1 := by
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun z : ℝ ↦ Real.exp (g z)) = Set.univ := by
    ext z; simp [(Real.exp_pos _).ne']
  simp [hsupp]

lemma parisiStepOp_mono_f {α v : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x y, |f₁ x - f₁ y| ≤ |x - y|)
    (hf₂ : ∀ x y, |f₂ x - f₂ y| ≤ |x - y|)
    (hle : ∀ y, f₁ y ≤ f₂ y) (x : ℝ) :
    parisiStepOp α v f₁ x ≤ parisiStepOp α v f₂ x := by
  by_cases hpos : 0 < α
  · simp only [parisiStepOp_def, hpos, ↓reduceIte]
    exact parisiLogMoment_mono_ae hpos (ae_of_all _ fun z ↦ hle _)
      (integrable_exp_stepOp_fn hf₁ α v x) (integrable_exp_stepOp_fn hf₂ α v x)
  · simp only [parisiStepOp_def, hpos, ↓reduceIte]
    exact integral_mono (integrable_stepOp_fn hf₁ v x) (integrable_stepOp_fn hf₂ v x)
      fun z ↦ hle _

lemma parisiStepOp_add_const {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) (c x : ℝ) :
    parisiStepOp α v (fun y ↦ f y + c) x = parisiStepOp α v f x + c := by
  by_cases hpos : 0 < α
  · simp only [parisiStepOp_def, hpos, ↓reduceIte]
    exact parisiLogMoment_add_const hpos.ne' (integrable_exp_stepOp_fn hf α v x) c
  · simp only [parisiStepOp_def, hpos, ↓reduceIte]
    rw [integral_add (integrable_stepOp_fn hf v x) (integrable_const c),
      integral_const, probReal_univ, one_smul]

lemma abs_parisiStepOp_sub_le {α v : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x y, |f₁ x - f₁ y| ≤ |x - y|)
    (hf₂ : ∀ x y, |f₂ x - f₂ y| ≤ |x - y|)
    {ε : ℝ} (hε : ∀ y, |f₁ y - f₂ y| ≤ ε) (x : ℝ) :
    |parisiStepOp α v f₁ x - parisiStepOp α v f₂ x| ≤ ε := by
  have hf₁c : ∀ a b, |(f₁ a + ε) - (f₁ b + ε)| ≤ |a - b| := fun a b ↦ by
    simpa [add_sub_add_right_eq_sub] using hf₁ a b
  have hf₂c : ∀ a b, |(f₂ a + ε) - (f₂ b + ε)| ≤ |a - b| := fun a b ↦ by
    simpa [add_sub_add_right_eq_sub] using hf₂ a b
  have h1 : parisiStepOp α v f₁ x - parisiStepOp α v f₂ x ≤ ε := by
    have hle := parisiStepOp_mono_f (α := α) (v := v) hf₁ hf₂c
      (fun y ↦ by linarith [(abs_le.mp (hε y)).2]) x
    rw [parisiStepOp_add_const hf₂] at hle; linarith
  have h2 : parisiStepOp α v f₂ x - parisiStepOp α v f₁ x ≤ ε := by
    have hle := parisiStepOp_mono_f (α := α) (v := v) hf₂ hf₁c
      (fun y ↦ by linarith [(abs_le.mp (hε y)).1]) x
    rw [parisiStepOp_add_const hf₁] at hle; linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

lemma parisiStepOp_shift {α v : ℝ} (f : ℝ → ℝ) (a x : ℝ) :
    parisiStepOp α v (fun y ↦ f (y + a)) x = parisiStepOp α v f (x + a) := by
  simp only [parisiStepOp_def, add_right_comm]

lemma parisiStepOp_lip {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) (x y : ℝ) :
    |parisiStepOp α v f x - parisiStepOp α v f y| ≤ |x - y| := by
  have h1 : parisiStepOp α v f x = parisiStepOp α v (fun u ↦ f (u + (x - y))) y := by
    rw [parisiStepOp_shift]; congr 1; ring
  rw [h1]
  refine abs_parisiStepOp_sub_le (fun a b ↦ ?_) hf (fun u ↦ ?_) y
  · simpa [add_sub_add_right_eq_sub] using hf (a + (x - y)) (b + (x - y))
  · simpa [add_sub_cancel_left] using hf (u + (x - y)) u

lemma parisiStepOp_mono_alpha {α₁ α₂ v : ℝ} (hα : α₁ ≤ α₂) {f : ℝ → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) (x : ℝ) :
    parisiStepOp α₁ v f x ≤ parisiStepOp α₂ v f x := by
  by_cases h1 : 0 < α₁
  · have h2 : 0 < α₂ := lt_of_lt_of_le h1 hα
    simp only [parisiStepOp_def, h1, h2, ↓reduceIte]
    exact parisiLogMoment_mono_exponent h1 hα (integrable_exp_stepOp_fn hf α₁ v x)
      (integrable_exp_stepOp_fn hf α₂ v x)
  · by_cases h2 : 0 < α₂
    · simp only [parisiStepOp_def, h1, h2, ↓reduceIte]
      exact integral_le_parisiLogMoment h2 (integrable_stepOp_fn hf v x)
        (integrable_exp_stepOp_fn hf α₂ v x)
    · simp only [parisiStepOp_def, h1, h2, ↓reduceIte, le_rfl]

lemma abs_parisiStepOp_sub_self_le {α v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) (x : ℝ) :
    |parisiStepOp α v f x - f x| ≤ Real.sqrt v *
      max 1 (∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1) := by
  set C : ℝ := max 1 (∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 :
      ∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1 ≤ C := le_max_right _ _
  have hlow : f x - Real.sqrt v * C ≤ parisiStepOp α v f x := by
    have h0 := parisiStepOp_mono_alpha (v := v) hα0 hf x
    simp only [parisiStepOp_zero_left] at h0
    have hint1 : Integrable (fun z : ℝ ↦ f x - Real.sqrt v * |z|) (gaussianReal 0 1) :=
      (integrable_const _).sub ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
    have hmono := integral_mono hint1 (integrable_stepOp_fn hf v x) fun z ↦ by
      have hlip := hf (x + z * Real.sqrt v) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|] at hlip
      linarith [(abs_le.mp hlip).1]
    rw [integral_sub (integrable_const _)
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_abs_gaussianReal] at hmono
    have hsqrt2pi : Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
      simp only [NNReal.coe_one, mul_one]
      exact (div_le_one Real.pi_pos).mpr hpi.le
    have hleC : Real.sqrt v * Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) / Real.pi) ≤ Real.sqrt v * C :=
      mul_le_mul_of_nonneg_left (hsqrt2pi.trans hC1) (Real.sqrt_nonneg v)
    linarith
  have hup : parisiStepOp α v f x ≤ f x + Real.sqrt v * C := by
    by_cases hpos : 0 < α
    · simp only [parisiStepOp_def, hpos, ↓reduceIte, parisiLogMoment_def]
      have hint0 : Integrable (fun z : ℝ ↦ Real.exp (α * (f (x + z * Real.sqrt v) - f x)))
          (gaussianReal 0 1) := by
        have h := (integrable_exp_stepOp_fn hf α v x).mul_const (Real.exp (-(α * f x)))
        refine h.congr (ae_of_all _ fun z ↦ ?_)
        simp only [← Real.exp_add]; congr 1; ring
      have hintRhs : Integrable
          (fun z : ℝ ↦ 1 + α * Real.sqrt v * (|z| * Real.exp (Real.sqrt v * |z|)))
          (gaussianReal 0 1) :=
        (integrable_const 1).add ((integrable_abs_mul_exp_abs_gaussianReal _).const_mul _)
      have hmono := integral_mono hint0 hintRhs fun z ↦ by
        have hfx : α * (f (x + z * Real.sqrt v) - f x) ≤ α * Real.sqrt v * |z| := by
          have hlip := hf (x + z * Real.sqrt v) x
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v),
            mul_comm |z|] at hlip
          calc α * (f (x + z * Real.sqrt v) - f x)
              ≤ α * (Real.sqrt v * |z|) :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) hα0
            _ = α * Real.sqrt v * |z| := by ring
        set u : ℝ := α * Real.sqrt v * |z|
        have hexp_u : Real.exp u ≤ 1 + u * Real.exp u := by
          have h2 : Real.exp (-u) ≥ 1 - u := by linarith [Real.add_one_le_exp (-u)]
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos u).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
          linarith
        have hle_sv : u ≤ Real.sqrt v * |z| := by
          dsimp only [u]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (Real.sqrt_nonneg v) hα1) (abs_nonneg z)
        calc Real.exp (α * (f (x + z * Real.sqrt v) - f x))
            ≤ Real.exp u := Real.exp_le_exp.mpr hfx
          _ ≤ 1 + u * Real.exp u := hexp_u
          _ ≤ 1 + (α * Real.sqrt v * |z|) * Real.exp (Real.sqrt v * |z|) := by gcongr
          _ = 1 + α * Real.sqrt v * (|z| * Real.exp (Real.sqrt v * |z|)) := by ring
      rw [integral_add (integrable_const 1)
          ((integrable_abs_mul_exp_abs_gaussianReal _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
      have hintEq :
          ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ∂gaussianReal 0 1 =
          Real.exp (-(α * f x)) *
            ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 := by
        rw [← integral_const_mul]
        congr 1; ext z; rw [← Real.exp_add]; congr 1; ring
      rw [hintEq] at hmono
      have hposInt : 0 < ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 :=
        integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hf α v x)
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hposInt) hmono
      rw [Real.log_mul (Real.exp_ne_zero _) hposInt.ne', Real.log_exp] at hlog
      have hlog1 : Real.log (1 + α * Real.sqrt v *
            ∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1) ≤
          α * Real.sqrt v * C := by
        have hposArg : 0 < 1 + α * Real.sqrt v *
            ∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1 := by
          have : 0 ≤ ∫ z : ℝ, |z| * Real.exp (Real.sqrt v * |z|) ∂gaussianReal 0 1 :=
            integral_nonneg fun z ↦ mul_nonneg (abs_nonneg z) (Real.exp_pos _).le
          positivity
        refine (Real.log_le_sub_one_of_pos hposArg).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hC2 (by positivity)
      have h1 : Real.log
          (∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) ≤
          α * (f x + Real.sqrt v * C) := by linarith
      calc α⁻¹ * Real.log
            (∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1)
          ≤ α⁻¹ * (α * (f x + Real.sqrt v * C)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα0)
        _ = f x + Real.sqrt v * C := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · simp only [parisiStepOp_def, hpos, ↓reduceIte]
      have hint1 : Integrable (fun z : ℝ ↦ f x + Real.sqrt v * |z|) (gaussianReal 0 1) :=
        (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      have hmono := integral_mono (integrable_stepOp_fn hf v x) hint1 fun z ↦ by
        have hlip := hf (x + z * Real.sqrt v) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v),
          mul_comm |z|] at hlip
        linarith [(abs_le.mp hlip).2]
      rw [integral_add (integrable_const _)
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        TauCeti.Probability.integral_abs_gaussianReal] at hmono
      have hsqrt2pi : Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) / Real.pi) ≤ 1 := by
        rw [Real.sqrt_le_one]
        have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
        simp only [NNReal.coe_one, mul_one]
        exact (div_le_one Real.pi_pos).mpr hpi.le
      have hleC : Real.sqrt v * Real.sqrt (2 * ((1 : ℝ≥0) : ℝ) / Real.pi) ≤
          Real.sqrt v * C :=
        mul_le_mul_of_nonneg_left (hsqrt2pi.trans hC1) (Real.sqrt_nonneg v)
      linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma map_gaussianReal_add_mul {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcf_map : ∀ c : ℝ,
      charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ z * c)) t =
        Complex.exp (-((c ^ 2 : ℝ) * (t : ℂ) ^ 2 / 2)) := fun c ↦ by
    have heq : (fun z : ℝ ↦ z * c) = (fun z : ℝ ↦ c * z) := funext fun z ↦ mul_comm z c
    rw [heq, gaussianReal_map_const_mul, charFun_gaussianReal]
    simp [sq]
  have hLHS : charFun (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) t =
      Complex.exp (-(((Real.sqrt v₁) ^ 2 + (Real.sqrt v₂) ^ 2 : ℝ) * (t : ℂ) ^ 2 / 2)) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have heq0 : (∫ p : ℝ × ℝ,
        Complex.exp ((t : ℂ) * ↑(p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) * Complex.I)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
        ∫ p : ℝ × ℝ,
          Complex.exp ((t : ℂ) * ↑(p.1 * Real.sqrt v₁) * Complex.I) *
            Complex.exp ((t : ℂ) * ↑(p.2 * Real.sqrt v₂) * Complex.I)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      congr 1; ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [heq0]
    rw [integral_prod_mul
      (f := fun z ↦ Complex.exp ((t : ℂ) * ↑(z * Real.sqrt v₁) * Complex.I))
      (g := fun z ↦ Complex.exp ((t : ℂ) * ↑(z * Real.sqrt v₂) * Complex.I))]
    have h1 : (∫ z : ℝ, Complex.exp ((t : ℂ) * ↑(z * Real.sqrt v₁) * Complex.I)
          ∂gaussianReal 0 1) =
        charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt v₁)) t := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have h2 : (∫ z : ℝ, Complex.exp ((t : ℂ) * ↑(z * Real.sqrt v₂) * Complex.I)
          ∂gaussianReal 0 1) =
        charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt v₂)) t := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    rw [h1, h2, hcf_map (Real.sqrt v₁), hcf_map (Real.sqrt v₂), ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hLHS, hcf_map (Real.sqrt (v₁ + v₂)), Real.sq_sqrt hv₁, Real.sq_sqrt hv₂,
    Real.sq_sqrt (add_nonneg hv₁ hv₂)]

lemma parisiStepOp_semigroup {α v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ |x - y|) (x : ℝ) :
    parisiStepOp α v₁ (parisiStepOp α v₂ f) x = parisiStepOp α (v₁ + v₂) f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
      (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hmap := map_gaussianReal_add_mul hv₁ hv₂
  by_cases hpos : 0 < α
  · simp only [parisiStepOp_def, hpos, ↓reduceIte, parisiLogMoment_def]
    have hexp_inner (z₁ : ℝ) :
        Real.exp (α * (α⁻¹ * Real.log
          (∫ z₂ : ℝ, Real.exp (α * f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂))
            ∂gaussianReal 0 1))) =
        ∫ z₂ : ℝ, Real.exp (α * f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂))
          ∂gaussianReal 0 1 := by
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, Real.exp_log]
      exact integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hf α v₂ _)
    simp_rw [hexp_inner]
    have hcexp : Continuous (fun u : ℝ ↦ Real.exp (α * f (x + u))) :=
      Real.continuous_exp.comp (continuous_const.mul (hc.comp (continuous_const.add continuous_id)))
    have hint_lin : Integrable (fun u : ℝ ↦ Real.exp (α * f (x + u)))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) := by
      rw [integrable_map_measure hcexp.aestronglyMeasurable (by fun_prop)]
      exact integrable_exp_stepOp_fn hf α (v₁ + v₂) x
    have hint_prod : Integrable
        (fun p : ℝ × ℝ ↦ Real.exp (α * f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hmap, integrable_map_measure hcexp.aestronglyMeasurable (by fun_prop)] at hint_lin
      exact hint_lin.congr (ae_of_all _ fun p ↦ by simp [add_assoc])
    have hprod_eq : (∫ z₁ : ℝ,
          ∫ z₂ : ℝ, Real.exp (α * f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂))
            ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
        ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt (v₁ + v₂))) ∂gaussianReal 0 1 := by
      rw [← integral_prod _ hint_prod]
      have h1 : (∫ p : ℝ × ℝ,
            Real.exp (α * f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
          ∫ u : ℝ, Real.exp (α * f (x + u))
            ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
              (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) := by
        rw [integral_map (by fun_prop) hcexp.aestronglyMeasurable]
        congr 1; ext p; simp [add_assoc]
      rw [h1, hmap, integral_map (by fun_prop) hcexp.aestronglyMeasurable]
    rw [hprod_eq]
  · simp only [parisiStepOp_def, hpos, ↓reduceIte]
    have hcf : Continuous (fun u : ℝ ↦ f (x + u)) :=
      hc.comp (continuous_const.add continuous_id)
    have hint_lin : Integrable (fun u : ℝ ↦ f (x + u))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) := by
      rw [integrable_map_measure hcf.aestronglyMeasurable (by fun_prop)]
      exact integrable_stepOp_fn hf (v₁ + v₂) x
    have hint_prod : Integrable
        (fun p : ℝ × ℝ ↦ f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hmap, integrable_map_measure hcf.aestronglyMeasurable (by fun_prop)] at hint_lin
      exact hint_lin.congr (ae_of_all _ fun p ↦ by simp [add_assoc])
    rw [← integral_prod _ hint_prod]
    have h1 : (∫ p : ℝ × ℝ, f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
        ∫ u : ℝ, f (x + u)
          ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
            (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) := by
      rw [integral_map (by fun_prop) hcf.aestronglyMeasurable]
      congr 1; ext p; simp [add_assoc]
    rw [h1, hmap, integral_map (by fun_prop) hcf.aestronglyMeasurable]

end StepOpHelpers

/-! ### $C^2$ Regularity Propagation for `parisiStepOp` -/

section StepOpC2Regularity

/-- Regularity invariant propagated backward along the Parisi cascade: `f` is $C^2$,
$|f'| \le 1$, $f'' > 0$, and $f'' + \alpha (f')^2 \le 1$. -/
structure ParisiStepReg (α : ℝ) (f : ℝ → ℝ) : Prop where
  diff2 : ContDiff ℝ 2 f
  abs_deriv_le : ∀ x : ℝ, |deriv f x| ≤ 1
  deriv2_pos : ∀ x : ℝ, 0 < deriv (deriv f) x
  pde_sub : ∀ x : ℝ, deriv (deriv f) x + α * (deriv f x) ^ 2 ≤ 1

lemma ParisiStepReg.differentiable {α : ℝ} {f : ℝ → ℝ} (hf : ParisiStepReg α f) :
    Differentiable ℝ f :=
  hf.diff2.differentiable (by norm_num)

lemma ParisiStepReg.differentiable_deriv {α : ℝ} {f : ℝ → ℝ} (hf : ParisiStepReg α f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf.diff2).2.2.differentiable one_ne_zero

lemma ParisiStepReg.continuous_deriv2 {α : ℝ} {f : ℝ → ℝ} (hf : ParisiStepReg α f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp hf.diff2).2.2).2

lemma ParisiStepReg.lip {α : ℝ} {f : ℝ → ℝ} (hf : ParisiStepReg α f) (x y : ℝ) :
    |f x - f y| ≤ |x - y| :=
  lipschitz_of_abs_deriv_le hf.differentiable hf.abs_deriv_le x y

lemma ParisiStepReg.deriv2_le_one {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ParisiStepReg α f) (x : ℝ) : deriv (deriv f) x ≤ 1 := by
  linarith [hf.pde_sub x, mul_nonneg hα (sq_nonneg (deriv f x))]

lemma ParisiStepReg.mono_alpha {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {f : ℝ → ℝ}
    (hf : ParisiStepReg α₂ f) : ParisiStepReg α₁ f where
  diff2 := hf.diff2
  abs_deriv_le := hf.abs_deriv_le
  deriv2_pos := hf.deriv2_pos
  pde_sub x := by
    have h1 := mul_le_mul_of_nonneg_right hα (sq_nonneg (deriv f x))
    linarith [hf.pde_sub x]

lemma parisiStepReg_parisiTerminal {α : ℝ} (hα : α ≤ 1) :
    ParisiStepReg α parisiTerminal := by
  have hdiff : ContDiff ℝ 2 parisiTerminal := by
    have hlog : ContDiff ℝ 2 (fun x ↦ Real.log (2 * Real.cosh x)) :=
      (contDiff_const.mul (Real.contDiff_cosh (n := 2))).log fun x ↦
        (mul_pos two_pos (Real.cosh_pos x)).ne'
    exact hlog
  have hder : deriv parisiTerminal = Real.tanh :=
    funext fun x ↦ (hasDerivAt_parisiTerminal x).deriv
  have hder2 : ∀ x, deriv (deriv parisiTerminal) x = 1 / (Real.cosh x) ^ 2 := fun x ↦ by
    rw [hder]
    have hd : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
      rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne' using 1
      congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]
    exact hd.deriv
  refine ⟨hdiff, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hder, abs_le]
    have h2 : (Real.sinh x) ^ 2 < (Real.cosh x) ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    have hlt : |Real.sinh x| < Real.cosh x := by
      rw [← abs_of_pos (Real.cosh_pos x)]; exact sq_lt_sq.mp h2
    rw [Real.tanh_eq_sinh_div_cosh]
    have h1 : |Real.sinh x / Real.cosh x| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.cosh_pos x)]
      exact (div_le_one (Real.cosh_pos x)).mpr hlt.le
    exact abs_le.mp h1
  · rw [hder2 x]; positivity
  · rw [hder2 x, hder]
    have hid : 1 / (Real.cosh x) ^ 2 + (Real.tanh x) ^ 2 = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [(Real.cosh_pos x).ne']
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hle : α * (Real.tanh x) ^ 2 ≤ (Real.tanh x) ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hα
    linarith

lemma parisiStepOp_of_nonpos {α v : ℝ} (hv : v ≤ 0) (f : ℝ → ℝ) (x : ℝ) :
    parisiStepOp α v f x = f x := by
  have hs : Real.sqrt v = 0 := Real.sqrt_eq_zero'.mpr hv
  by_cases hpos : 0 < α
  · simp [parisiStepOp_def, hpos, hs, parisiLogMoment_const hpos.ne']
  · simp [parisiStepOp_def, hpos, hs]

lemma parisiStepOp_c2 {α : ℝ} (hα : 0 ≤ α) (v : ℝ)
    {f : ℝ → ℝ} (hf : ParisiStepReg 0 f) :
    ContDiff ℝ 2 (parisiStepOp α v f) ∧
      (∀ x : ℝ, |deriv (parisiStepOp α v f) x| ≤ 1) ∧
      (∀ x : ℝ, 0 < deriv (deriv (parisiStepOp α v f)) x) ∧
      (∀ x : ℝ, 0 < α →
        deriv (deriv (parisiStepOp α v f)) x + α * (deriv (parisiStepOp α v f) x) ^ 2 =
          (∫ z : ℝ, (deriv (deriv f) (x + z * Real.sqrt v) +
              α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) /
          ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) ∧
      (∀ x : ℝ, α = 0 →
        deriv (deriv (parisiStepOp α v f)) x =
          ∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) ∂gaussianReal 0 1) := by
  have hlip := hf.lip
  have hfd1 := hf.differentiable
  have hfd2 := hf.differentiable_deriv
  have hfc2 := hf.continuous_deriv2
  have hf2_le : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [hf.deriv2_pos y], hf.deriv2_le_one le_rfl y⟩
  by_cases hpos : 0 < α
  · let Z : ℝ → ℝ :=
      fun x ↦ ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1
    let N1 : ℝ → ℝ := fun x ↦
      ∫ z : ℝ, deriv f (x + z * Real.sqrt v) *
        Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1
    let N2 : ℝ → ℝ := fun x ↦
      ∫ z : ℝ, (deriv (deriv f) (x + z * Real.sqrt v) +
          α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
        Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1
    have hZ_pos : ∀ x : ℝ, 0 < Z x := fun x ↦
      integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hlip α v x)
    have hint_N1 : ∀ x : ℝ, Integrable
        (fun z : ℝ ↦ deriv f (x + z * Real.sqrt v) *
          Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := fun x ↦ by
      refine (integrable_exp_stepOp_fn hlip α v x).mono'
        ((hfd2.continuous.comp (by fun_prop)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hf.abs_deriv_le _)
    have hint_N2 : ∀ x : ℝ, Integrable
        (fun z : ℝ ↦ (deriv (deriv f) (x + z * Real.sqrt v) +
            α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
          Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := fun x ↦ by
      refine ((integrable_exp_stepOp_fn hlip α v x).const_mul (1 + α)).mono'
        (((hfc2.comp (by fun_prop)).add
          (continuous_const.mul ((hfd2.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd : |deriv (deriv f) (x + z * Real.sqrt v) +
          α * (deriv f (x + z * Real.sqrt v)) ^ 2| ≤ 1 + α := by
        refine (abs_add_le _ _).trans (add_le_add (hf2_le _) ?_)
        rw [abs_mul, abs_of_nonneg hα, abs_sq]
        exact mul_le_of_le_one_right hα (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
      exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    have hbound_exp : ∀ x₀ : ℝ, ∀ z : ℝ, ∀ x ∈ Metric.ball x₀ 1,
        Real.exp (α * f (x + z * Real.sqrt v)) ≤
          Real.exp (α * (|f x₀| + 1)) *
            Real.exp (α * Real.sqrt v * |z|) := fun x₀ z x hx ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hx' : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have hfx : f (x + z * Real.sqrt v) ≤ |f x₀| + 1 + Real.sqrt v * |z| := by
        have h1 := hlip (x + z * Real.sqrt v) x₀
        rw [show (x + z * Real.sqrt v) - x₀ = (x - x₀) + z * Real.sqrt v by ring] at h1
        have h2 : |(x - x₀) + z * Real.sqrt v| ≤ 1 + Real.sqrt v * |z| := by
          refine (abs_add_le _ _).trans (add_le_add hx'.le ?_)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z|]
        linarith [le_abs_self (f x₀), (abs_le.mp (h1.trans h2)).2]
      calc α * f (x + z * Real.sqrt v)
          ≤ α * (|f x₀| + 1 + Real.sqrt v * |z|) := mul_le_mul_of_nonneg_left hfx hα
        _ = α * (|f x₀| + 1) + α * Real.sqrt v * |z| := by ring
    have hZ_deriv : ∀ x₀ : ℝ, HasDerivAt Z (α * N1 x₀) x₀ := fun x₀ ↦ by
      have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball x₀ 1)
        (F := fun x z ↦ Real.exp (α * f (x + z * Real.sqrt v)))
        (F' := fun x z ↦ α * deriv f (x + z * Real.sqrt v) *
          Real.exp (α * f (x + z * Real.sqrt v)))
        (bound := fun z ↦ α * Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|))
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦ (Real.continuous_exp.comp
          (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))).aestronglyMeasurable)
        (integrable_exp_stepOp_fn hlip α v x₀)
        ((continuous_const.mul (hfd2.continuous.comp (by fun_prop))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_pos (Real.exp_pos _)]
          calc α * |deriv f (x + z * Real.sqrt v)| * Real.exp (α * f (x + z * Real.sqrt v))
              ≤ α * 1 * (Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hf.abs_deriv_le _) hα)
                  (hbound_exp x₀ z x hx) (Real.exp_pos _).le (by positivity)
            _ = _ := by ring)
        ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
        (ae_of_all _ fun z x _ ↦ by
          have hd1 : HasDerivAt (fun y ↦ f (y + z * Real.sqrt v))
              (deriv f (x + z * Real.sqrt v)) x := by
            have hd := (hfd1 (x + z * Real.sqrt v)).hasDerivAt.comp x
              ((hasDerivAt_id x).add_const (z * Real.sqrt v))
            simpa [Function.comp_def, mul_one] using hd
          convert (hd1.const_mul α).exp using 1; ring)
      simpa only [N1, mul_assoc, integral_const_mul] using hm.2
    have hN1_deriv : ∀ x₀ : ℝ, HasDerivAt N1 (N2 x₀) x₀ := fun x₀ ↦ by
      have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball x₀ 1)
        (F := fun x z ↦ deriv f (x + z * Real.sqrt v) *
          Real.exp (α * f (x + z * Real.sqrt v)))
        (F' := fun x z ↦ (deriv (deriv f) (x + z * Real.sqrt v) +
            α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
          Real.exp (α * f (x + z * Real.sqrt v)))
        (bound := fun z ↦ (1 + α) *
          Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|))
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦ ((hfd2.continuous.comp (by fun_prop)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable)
        (hint_N1 x₀)
        (((hfc2.comp (by fun_prop)).add
          (continuous_const.mul ((hfd2.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hbd : |deriv (deriv f) (x + z * Real.sqrt v) +
              α * (deriv f (x + z * Real.sqrt v)) ^ 2| ≤ 1 + α := by
            refine (abs_add_le _ _).trans (add_le_add (hf2_le _) ?_)
            rw [abs_mul, abs_of_nonneg hα, abs_sq]
            exact mul_le_of_le_one_right hα (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
          calc |deriv (deriv f) (x + z * Real.sqrt v) +
                α * (deriv f (x + z * Real.sqrt v)) ^ 2| *
                Real.exp (α * f (x + z * Real.sqrt v))
              ≤ (1 + α) *
                  (Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|)) :=
                mul_le_mul hbd (hbound_exp x₀ z x hx) (Real.exp_pos _).le (by positivity)
            _ = _ := by ring)
        ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
        (ae_of_all _ fun z x _ ↦ by
          have hd1 : HasDerivAt (fun y ↦ f (y + z * Real.sqrt v))
              (deriv f (x + z * Real.sqrt v)) x := by
            have hd := (hfd1 (x + z * Real.sqrt v)).hasDerivAt.comp x
              ((hasDerivAt_id x).add_const (z * Real.sqrt v))
            simpa [Function.comp_def, mul_one] using hd
          have hd2 : HasDerivAt (fun y ↦ deriv f (y + z * Real.sqrt v))
              (deriv (deriv f) (x + z * Real.sqrt v)) x := by
            have hd := (hfd2 (x + z * Real.sqrt v)).hasDerivAt.comp x
              ((hasDerivAt_id x).add_const (z * Real.sqrt v))
            simpa [Function.comp_def, mul_one] using hd
          convert hd2.mul (hd1.const_mul α).exp using 1; ring)
      exact hm.2
    have hN2_cont : Continuous N2 := continuous_iff_continuousAt.mpr fun x₀ ↦ by
      refine continuousAt_of_dominated
        (bound := fun z ↦
          (1 + α) * Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|))
        (Eventually.of_forall fun x ↦ (((hfc2.comp (by fun_prop)).add
          (continuous_const.mul ((hfd2.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable)
        (Eventually.mono (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
          ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hbd : |deriv (deriv f) (x + z * Real.sqrt v) +
              α * (deriv f (x + z * Real.sqrt v)) ^ 2| ≤ 1 + α := by
            refine (abs_add_le _ _).trans (add_le_add (hf2_le _) ?_)
            rw [abs_mul, abs_of_nonneg hα, abs_sq]
            exact mul_le_of_le_one_right hα (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
          calc |deriv (deriv f) (x + z * Real.sqrt v) +
                α * (deriv f (x + z * Real.sqrt v)) ^ 2| *
                Real.exp (α * f (x + z * Real.sqrt v))
              ≤ (1 + α) * (Real.exp (α * (|f x₀| + 1)) * Real.exp (α * Real.sqrt v * |z|)) :=
                mul_le_mul hbd (hbound_exp x₀ z x hx) (Real.exp_pos _).le (by positivity)
            _ = _ := by ring)
        ((integrable_exp_abs_mul_gaussianReal _).const_mul _)
        (ae_of_all _ fun z ↦ ((hfc2.comp (by fun_prop)).add
          (continuous_const.mul ((hfd2.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop)))) |>.continuousAt)
    have hg_eq : parisiStepOp α v f = fun x ↦ α⁻¹ * Real.log (Z x) := by
      ext x; simp [parisiStepOp_def, hpos, parisiLogMoment_def, Z]
    have hg_der : ∀ x, HasDerivAt (parisiStepOp α v f) (N1 x / Z x) x := fun x ↦ by
      rw [hg_eq]
      have hlog := ((hZ_deriv x).log (hZ_pos x).ne').const_mul α⁻¹
      convert hlog using 1
      field_simp [hpos.ne', (hZ_pos x).ne']
    have hder_eq : deriv (parisiStepOp α v f) = fun x ↦ N1 x / Z x :=
      funext fun x ↦ (hg_der x).deriv
    have hg_der2 : ∀ x, HasDerivAt (deriv (parisiStepOp α v f))
        ((N2 x * Z x - α * (N1 x) ^ 2) / (Z x) ^ 2) x := fun x ↦ by
      rw [hder_eq]
      convert (hN1_deriv x).div (hZ_deriv x) (hZ_pos x).ne' using 1
      ring
    have hder2_eq : deriv (deriv (parisiStepOp α v f)) =
        fun x ↦ (N2 x * Z x - α * (N1 x) ^ 2) / (Z x) ^ 2 :=
      funext fun x ↦ (hg_der2 x).deriv
    have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun x₀ ↦
      (hZ_deriv x₀).continuousAt
    have hN1_cont : Continuous N1 := continuous_iff_continuousAt.mpr fun x₀ ↦
      (hN1_deriv x₀).continuousAt
    have hdiff2 : ContDiff ℝ 2 (parisiStepOp α v f) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hg_der x).differentiableAt, fun h ↦ by simp at h, ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (hg_der2 x).differentiableAt, ?_⟩
      rw [hder2_eq]
      exact ((hN2_cont.mul hZ_cont).sub (continuous_const.mul (hN1_cont.pow 2))).div
        (hZ_cont.pow 2) fun x ↦ pow_ne_zero 2 (hZ_pos x).ne'
    refine ⟨hdiff2, fun x ↦ ?_, fun x ↦ ?_, fun x _ ↦ ?_, fun x h0 ↦ absurd h0 hpos.ne'⟩
    · rw [hder_eq, abs_div, abs_of_pos (hZ_pos x), div_le_one (hZ_pos x)]
      have hle := integral_mono (hint_N1 x).abs (integrable_exp_stepOp_fn hlip α v x) fun z ↦ by
        simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hf.abs_deriv_le _)
      exact (abs_integral_le_integral_abs).trans hle
    · rw [hder2_eq, div_pos_iff_of_pos_right (pow_pos (hZ_pos x) 2)]
      set c : ℝ := N1 x / Z x
      have hint_var : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v) - c) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
        have hsq : (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v) - c) ^ 2 *
              Real.exp (α * f (x + z * Real.sqrt v))) =
            fun z ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
                Real.exp (α * f (x + z * Real.sqrt v)) -
              2 * c * (deriv f (x + z * Real.sqrt v) * Real.exp (α * f (x + z * Real.sqrt v))) +
              c ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)) := by
          ext z; ring
        rw [hsq]
        have hint_sq : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
          refine (integrable_exp_stepOp_fn hlip α v x).mono'
            (((hfd2.continuous.comp (by fun_prop)).pow 2).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
        exact (hint_sq.sub ((hint_N1 x).const_mul (2 * c))).add
          ((integrable_exp_stepOp_fn hlip α v x).const_mul (c ^ 2))
      have hvar_nn : 0 ≤ ∫ z : ℝ, (deriv f (x + z * Real.sqrt v) - c) ^ 2 *
          Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 :=
        integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have hvar_eq : (∫ z : ℝ, (deriv f (x + z * Real.sqrt v) - c) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) * Z x =
          (∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) * Z x - (N1 x) ^ 2 := by
        have hsq : (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v) - c) ^ 2 *
              Real.exp (α * f (x + z * Real.sqrt v))) =
            fun z ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
                Real.exp (α * f (x + z * Real.sqrt v)) -
              2 * c * (deriv f (x + z * Real.sqrt v) * Real.exp (α * f (x + z * Real.sqrt v))) +
              c ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)) := by
          ext z; ring
        have hint_sq : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
          refine (integrable_exp_stepOp_fn hlip α v x).mono'
            (((hfd2.continuous.comp (by fun_prop)).pow 2).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
        have hadd1 := integral_add
          (f := fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)) -
            2 * c * (deriv f (x + z * Real.sqrt v) * Real.exp (α * f (x + z * Real.sqrt v))))
          (g := fun z : ℝ ↦ c ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)))
          (hint_sq.sub ((hint_N1 x).const_mul (2 * c)))
          ((integrable_exp_stepOp_fn hlip α v x).const_mul (c ^ 2))
        have hsub1 := integral_sub
          (f := fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)))
          (g := fun z : ℝ ↦ 2 * c * (deriv f (x + z * Real.sqrt v) *
            Real.exp (α * f (x + z * Real.sqrt v))))
          hint_sq ((hint_N1 x).const_mul (2 * c))
        rw [hsq, hadd1, hsub1, integral_const_mul, integral_const_mul]
        change (_ - 2 * c * N1 x + c ^ 2 * Z x) * Z x = _
        have hcZ : c * Z x = N1 x := div_mul_cancel₀ _ (hZ_pos x).ne'
        calc ((_ - 2 * c * N1 x + c ^ 2 * Z x) * Z x)
            = _ * Z x - 2 * (c * Z x) * N1 x + (c * Z x) ^ 2 := by ring
          _ = _ * Z x - N1 x ^ 2 := by rw [hcZ]; ring
      have hint_f2 : Integrable (fun z : ℝ ↦ deriv (deriv f) (x + z * Real.sqrt v) *
          Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
        refine (integrable_exp_stepOp_fn hlip α v x).mono'
          ((hfc2.comp (by fun_prop)).mul (Real.continuous_exp.comp
            (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hf2_le _)
      have hf2_pos : 0 < ∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) *
          Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 := by
        rw [integral_pos_iff_support_of_nonneg
          (fun z ↦ mul_nonneg (hf.deriv2_pos _).le (Real.exp_pos _).le) hint_f2]
        have hsupp : Function.support (fun z : ℝ ↦ deriv (deriv f) (x + z * Real.sqrt v) *
            Real.exp (α * f (x + z * Real.sqrt v))) = Set.univ := by
          ext z; simp [(hf.deriv2_pos _).ne', (Real.exp_pos _).ne']
        simp [hsupp]
      have hN2_split : N2 x = (∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) +
          α * (∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) := by
        have hint_sq : Integrable (fun z : ℝ ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
          refine (integrable_exp_stepOp_fn hlip α v x).mono'
            (((hfd2.continuous.comp (by fun_prop)).pow 2).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (hfd1.continuous.comp (by fun_prop))))).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
        dsimp only [N2]
        have hadd : (fun z : ℝ ↦ (deriv (deriv f) (x + z * Real.sqrt v) +
              α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
            Real.exp (α * f (x + z * Real.sqrt v))) =
            fun z ↦ deriv (deriv f) (x + z * Real.sqrt v) *
              Real.exp (α * f (x + z * Real.sqrt v)) +
            α * ((deriv f (x + z * Real.sqrt v)) ^ 2 *
              Real.exp (α * f (x + z * Real.sqrt v))) := by
          ext z; ring
        rw [hadd, integral_add hint_f2 (hint_sq.const_mul α), integral_const_mul]
      rw [hN2_split]
      have h1 : 0 ≤ α * ((∫ z : ℝ, (deriv f (x + z * Real.sqrt v)) ^ 2 *
            Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1) * Z x - (N1 x) ^ 2) :=
        mul_nonneg hα (hvar_eq ▸ mul_nonneg hvar_nn (hZ_pos x).le)
      nlinarith [hZ_pos x]
    · rw [hder2_eq, hder_eq]
      have hZ0 : Z x ≠ 0 := (hZ_pos x).ne'
      have hcalc : (N2 x * Z x - α * N1 x ^ 2) / Z x ^ 2 + α * (N1 x / Z x) ^ 2 =
          N2 x / Z x := by field_simp [hZ0]; ring
      exact hcalc
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hpos) hα
    have hg_eq : parisiStepOp α v f =
        fun x ↦ ∫ z : ℝ, f (x + z * Real.sqrt v) ∂gaussianReal 0 1 := by
      ext x; simp [parisiStepOp_def, hpos]
    let g1 : ℝ → ℝ := fun x ↦ ∫ z : ℝ, deriv f (x + z * Real.sqrt v) ∂gaussianReal 0 1
    let g2 : ℝ → ℝ :=
      fun x ↦ ∫ z : ℝ, deriv (deriv f) (x + z * Real.sqrt v) ∂gaussianReal 0 1
    have hint1 : ∀ x, Integrable (fun z ↦ deriv f (x + z * Real.sqrt v)) (gaussianReal 0 1) :=
      fun x ↦ (integrable_const 1).mono' (hfd2.continuous.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf.abs_deriv_le _)
    have hint2 : ∀ x, Integrable (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))
        (gaussianReal 0 1) := fun x ↦
      (integrable_const 1).mono' (hfc2.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf2_le _)
    have hg_der : ∀ x₀, HasDerivAt (parisiStepOp α v f) (g1 x₀) x₀ := fun x₀ ↦ by
      rw [hg_eq]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball x₀ 1)
        (F := fun x z ↦ f (x + z * Real.sqrt v))
        (F' := fun x z ↦ deriv f (x + z * Real.sqrt v))
        (bound := fun _ ↦ (1 : ℝ))
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦ (hfd1.continuous.comp (by fun_prop)).aestronglyMeasurable)
        (integrable_stepOp_fn hlip v x₀)
        (hfd2.continuous.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z x _ ↦ by simpa [Real.norm_eq_abs] using hf.abs_deriv_le _)
        (integrable_const 1)
        (ae_of_all _ fun z x _ ↦ by
          have hd := (hfd1 (x + z * Real.sqrt v)).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const (z * Real.sqrt v))
          simpa [Function.comp_def, mul_one] using hd)).2
    have hder_eq : deriv (parisiStepOp α v f) = g1 := funext fun x ↦ (hg_der x).deriv
    have hg_der2 : ∀ x₀,
        HasDerivAt (deriv (parisiStepOp α v f)) (g2 x₀) x₀ := fun x₀ ↦ by
      rw [hder_eq]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball x₀ 1)
        (F := fun x z ↦ deriv f (x + z * Real.sqrt v))
        (F' := fun x z ↦ deriv (deriv f) (x + z * Real.sqrt v))
        (bound := fun _ ↦ (1 : ℝ))
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦
          (hfd2.continuous.comp (by fun_prop)).aestronglyMeasurable)
        (hint1 x₀)
        (hfc2.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z x _ ↦ by simpa [Real.norm_eq_abs] using hf2_le _)
        (integrable_const 1)
        (ae_of_all _ fun z x _ ↦ by
          have hd := (hfd2 (x + z * Real.sqrt v)).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const (z * Real.sqrt v))
          simpa [Function.comp_def, mul_one] using hd)).2
    have hder2_eq : deriv (deriv (parisiStepOp α v f)) = g2 := funext fun x ↦ (hg_der2 x).deriv
    have hg2_cont : Continuous g2 := continuous_iff_continuousAt.mpr fun x₀ ↦
      continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun x ↦ (hfc2.comp (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using hf2_le _)
        (integrable_const 1)
        (ae_of_all _ fun z ↦ (hfc2.comp (by fun_prop)).continuousAt)
    have hdiff2 : ContDiff ℝ 2 (parisiStepOp α v f) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hg_der x).differentiableAt, fun h ↦ by simp at h, ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (hg_der2 x).differentiableAt, ?_⟩
      rw [hder2_eq]; exact hg2_cont
    refine ⟨hdiff2, fun x ↦ ?_, fun x ↦ ?_, fun _ h0 ↦ absurd hα0 h0.ne', fun x _ ↦ ?_⟩
    · rw [hder_eq]
      refine abs_integral_le_integral_abs.trans ?_
      exact (integral_mono (hint1 x).abs (integrable_const 1) fun z ↦ hf.abs_deriv_le _).trans_eq
        (by simp)
    · rw [hder2_eq]
      rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hf.deriv2_pos _).le) (hint2 x)]
      have hsupp : Function.support (fun z : ℝ ↦ deriv (deriv f) (x + z * Real.sqrt v)) =
          Set.univ := by ext z; simp [(hf.deriv2_pos _).ne']
      simp [hsupp]
    · rw [hder2_eq]

lemma parisiStepReg_parisiStepOp {α : ℝ} (hα : 0 ≤ α) (v : ℝ)
    {f : ℝ → ℝ} (hf : ParisiStepReg α f) :
    ParisiStepReg α (parisiStepOp α v f) := by
  obtain ⟨hdiff2, h1, h2, hpos, hzero⟩ := parisiStepOp_c2 hα v (hf.mono_alpha hα)
  refine ⟨hdiff2, h1, h2, fun x ↦ ?_⟩
  by_cases hαpos : 0 < α
  · rw [hpos x hαpos]
    have hZ_pos : 0 < ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 :=
      integral_exp_pos_of_integrable (integrable_exp_stepOp_fn hf.lip α v x)
    rw [div_le_one hZ_pos]
    have hf2_le : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦
      abs_le.mpr ⟨by linarith [hf.deriv2_pos y], hf.deriv2_le_one hα y⟩
    have hint_N2 : Integrable (fun z : ℝ ↦
        (deriv (deriv f) (x + z * Real.sqrt v) + α * (deriv f (x + z * Real.sqrt v)) ^ 2) *
          Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
      refine ((integrable_exp_stepOp_fn hf.lip α v x).const_mul (1 + α)).mono'
        (((hf.continuous_deriv2.comp (by fun_prop)).add
          (continuous_const.mul
            ((hf.differentiable_deriv.continuous.comp (by fun_prop)).pow 2))).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hf.differentiable.continuous.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd : |deriv (deriv f) (x + z * Real.sqrt v) +
          α * (deriv f (x + z * Real.sqrt v)) ^ 2| ≤ 1 + α := by
        refine (abs_add_le _ _).trans (add_le_add (hf2_le _) ?_)
        rw [abs_mul, abs_of_nonneg hα, abs_sq]
        exact mul_le_of_le_one_right hα (sq_le_one_iff_abs_le_one _ |>.mpr (hf.abs_deriv_le _))
      exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    exact integral_mono hint_N2 (integrable_exp_stepOp_fn hf.lip α v x) fun z ↦
      mul_le_of_le_one_left (Real.exp_pos _).le (hf.pde_sub _)
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hαpos) hα
    rw [hzero x hα0, hα0, zero_mul, add_zero]
    have hint2 : Integrable (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) (gaussianReal 0 1) :=
      (integrable_const 1).mono'
        (hf.continuous_deriv2.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using abs_le.mpr
            ⟨by linarith [hf.deriv2_pos (x + z * Real.sqrt v)],
              hf.deriv2_le_one hα (x + z * Real.sqrt v)⟩)
    exact (integral_mono hint2 (integrable_const 1) fun z ↦
      hf.deriv2_le_one hα (x + z * Real.sqrt v)).trans_eq (by simp)

end StepOpC2Regularity

end ProbabilityTheory

