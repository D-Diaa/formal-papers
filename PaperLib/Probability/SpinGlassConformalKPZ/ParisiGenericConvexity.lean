module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiPullback

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Control Representation and Strict Convexity of the Parisi Functional

Establishes the discrete-time stochastic control lower and upper bounds for `parisiStepOp` and
`parisiDyadicInit`, deduces convexity and Auffinger–Chen strict convexity
`IsStrictlyConvexParisiFunctional (parisiFunctional β h)` whenever `0 < pSpinCovSeries β 1`, and
provides existence, uniqueness, and stability of `parisiMinimizer β h` under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiStepControl

private lemma abs_exp_sub_one_sub_le' (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp t - 1 - t ≤ t ^ 2 * Real.exp t := fun t ht ↦ by
    have he : Real.exp t - 1 - t = ∫ s in (0 : ℝ)..t, (Real.exp s - 1) := by
      have hc : Continuous (fun s : ℝ ↦ Real.exp s - 1) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ Real.exp s - s)
        (fun s _ ↦ (Real.hasDerivAt_exp s).sub (hasDerivAt_id s)) (hc.intervalIntegrable 0 t)]
      simp; ring
    rw [he]
    have hle : ∫ s in (0 : ℝ)..t, (Real.exp s - 1) ≤ ∫ _ in (0 : ℝ)..t, t * Real.exp t := by
      refine intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous fun s ↦ Real.exp s - 1).intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ ?_
      have hsm : Real.exp s - 1 ≤ s * Real.exp s := by
        have h0 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
        have h1' := mul_le_mul_of_nonneg_right h0 (Real.exp_pos s).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos s).ne'] at h1'
        linarith
      calc Real.exp s - 1 ≤ s * Real.exp s := hsm
        _ ≤ t * Real.exp t :=
            mul_le_mul hs.2 (Real.exp_le_exp.mpr hs.2) (Real.exp_pos s).le ht
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, sq, mul_assoc] using hle
  rcases le_total 0 u with hu | hu
  · have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hnn, abs_of_nonneg hu]
    exact h1 u hu
  · have hneg : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hneg, abs_of_nonpos hu]
    have ht : 0 ≤ -u := neg_nonneg.mpr hu
    have hm : Real.exp u - 1 - u ≤ (-u) ^ 2 * Real.exp (-u) := by
      have he : Real.exp u - 1 - u = ∫ s in u..(0 : ℝ), (1 - Real.exp s) := by
        have hc : Continuous (fun s : ℝ ↦ 1 - Real.exp s) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ s - Real.exp s)
          (fun s _ ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_exp s)) (hc.intervalIntegrable u 0)]
        simp; ring
      rw [he]
      have hle : ∫ s in u..(0 : ℝ), (1 - Real.exp s) ≤ ∫ _ in u..(0 : ℝ), (-u) * 1 := by
        refine intervalIntegral.integral_mono_on hu
          ((by fun_prop : Continuous fun s ↦ 1 - Real.exp s).intervalIntegrable u 0)
          intervalIntegrable_const fun s hs ↦ ?_
        have h0 : 1 - Real.exp s ≤ -s := by linarith [Real.add_one_le_exp s]
        linarith [hs.1]
      have hint : ∫ _ in u..(0 : ℝ), (-u) * 1 = (-u) ^ 2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul, sq]
      rw [hint] at hle
      exact hle.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ht))
    simpa [sq] using hm

lemma integral_gaussianReal_eq_integral_shift (c : ℝ) {F : ℝ → ℝ} :
    ∫ z : ℝ, F z ∂(gaussianReal 0 1) =
      ∫ y : ℝ, Real.exp (-(c * y) - c ^ 2 / 2) * F (y + c) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, integral_const_mul]
  congr 1
  have heq : (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)) * (Real.exp (-(c * y) - c ^ 2 / 2) * F (y + c))) =
      fun y : ℝ ↦ Real.exp (-((y + c) ^ 2 / 2)) * F (y + c) := by
    ext y
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integral_add_right_eq_self (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)) * F z) c).symm

private lemma integrable_exp_shift_parisi {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x u : ℝ) :
    Integrable (fun y : ℝ ↦
      f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
        (1 / 2 : ℝ) * α * v * u ^ 2) (gaussianReal 0 1) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
      f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
        (1 / 2 : ℝ) * α * v * u ^ 2) (gaussianReal 0 1) := by
    have hcont : Continuous (fun y : ℝ ↦
        f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2) := by
      refine (hf_cont.comp ?_).sub (continuous_const.mul continuous_id) |>.sub continuous_const
      exact (continuous_const.add (continuous_id.mul continuous_const)).add continuous_const
    exact hcont.aestronglyMeasurable
  let C := |f (x + α * v * u)| + (1 / 2 : ℝ) * |α * v * u ^ 2|
  let K := Real.sqrt v + |Real.sqrt v * u|
  refine ((integrable_const C).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul K)).mono' hmeas ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  have h1 : |f (x + y * Real.sqrt v + α * v * u) - f (x + α * v * u)| ≤ Real.sqrt v * |y| := by
    have h := hf (x + y * Real.sqrt v + α * v * u) (x + α * v * u)
    rw [show (x + y * Real.sqrt v + α * v * u) - (x + α * v * u) = y * Real.sqrt v by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h
    linarith
  have h2 : |f (x + y * Real.sqrt v + α * v * u)| ≤
      |f (x + α * v * u)| + Real.sqrt v * |y| := by
    linarith [abs_sub_abs_le_abs_sub (f (x + y * Real.sqrt v + α * v * u)) (f (x + α * v * u))]
  have h3 : |Real.sqrt v * u * y| = |Real.sqrt v * u| * |y| := abs_mul _ _
  have h4 : |(1 / 2 : ℝ) * α * v * u ^ 2| = (1 / 2 : ℝ) * |α * v * u ^ 2| := by
    rw [show (1 / 2 : ℝ) * α * v * u ^ 2 = (1 / 2 : ℝ) * (α * v * u ^ 2) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
  calc |f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2|
      ≤ |f (x + y * Real.sqrt v + α * v * u)| + |Real.sqrt v * u * y| +
          |(1 / 2 : ℝ) * α * v * u ^ 2| := by
        linarith [abs_sub (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y)
          ((1 / 2 : ℝ) * α * v * u ^ 2),
          abs_sub (f (x + y * Real.sqrt v + α * v * u)) (Real.sqrt v * u * y)]
    _ ≤ C + K * |y| := by rw [h3, h4]; dsimp only [C, K]; linarith

private lemma integrable_exp_mul_shift_parisi {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x u : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (α * (f (x + y * Real.sqrt v + α * v * u) -
      Real.sqrt v * u * y - (1 / 2 : ℝ) * α * v * u ^ 2))) (gaussianReal 0 1) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (α *
      (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
        (1 / 2 : ℝ) * α * v * u ^ 2))) (gaussianReal 0 1) := by
    have hcont : Continuous (fun y : ℝ ↦ Real.exp (α *
        (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2))) := by
      refine Real.continuous_exp.comp (continuous_const.mul
        (((hf_cont.comp ?_).sub (continuous_const.mul continuous_id)).sub continuous_const))
      exact (continuous_const.add (continuous_id.mul continuous_const)).add continuous_const
    exact hcont.aestronglyMeasurable
  let C := |α| * (|f (x + α * v * u)| + (1 / 2 : ℝ) * |α * v * u ^ 2|)
  let K := |α| * (Real.sqrt v + |Real.sqrt v * u|)
  refine ((integrable_exp_mul_abs_gaussianReal K).const_mul (Real.exp C)).mono' hmeas ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |f (x + y * Real.sqrt v + α * v * u) - f (x + α * v * u)| ≤ Real.sqrt v * |y| := by
    have h := hf (x + y * Real.sqrt v + α * v * u) (x + α * v * u)
    rw [show (x + y * Real.sqrt v + α * v * u) - (x + α * v * u) = y * Real.sqrt v by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h
    linarith
  have h2 : |f (x + y * Real.sqrt v + α * v * u)| ≤
      |f (x + α * v * u)| + Real.sqrt v * |y| := by
    linarith [abs_sub_abs_le_abs_sub (f (x + y * Real.sqrt v + α * v * u)) (f (x + α * v * u))]
  have h3 : |Real.sqrt v * u * y| = |Real.sqrt v * u| * |y| := abs_mul _ _
  have h4 : |(1 / 2 : ℝ) * α * v * u ^ 2| = (1 / 2 : ℝ) * |α * v * u ^ 2| := by
    rw [show (1 / 2 : ℝ) * α * v * u ^ 2 = (1 / 2 : ℝ) * (α * v * u ^ 2) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
  calc α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2)
      ≤ |α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2)| := le_abs_self _
    _ = |α| * |f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
          (1 / 2 : ℝ) * α * v * u ^ 2| := abs_mul _ _
    _ ≤ |α| * (|f (x + α * v * u)| + Real.sqrt v * |y| + |Real.sqrt v * u| * |y| +
          (1 / 2 : ℝ) * |α * v * u ^ 2|) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← h3, ← h4]
        linarith [abs_sub (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y)
          ((1 / 2 : ℝ) * α * v * u ^ 2),
          abs_sub (f (x + y * Real.sqrt v + α * v * u)) (Real.sqrt v * u * y)]
    _ = C + K * |y| := by dsimp only [C, K]; ring

theorem parisiStepOp_ge_shift_expect {α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x u : ℝ) :
    (∫ z : ℝ, f (x + z * Real.sqrt v + α * v * u) ∂(gaussianReal 0 1)) -
        (1 / 2 : ℝ) * α * v * u ^ 2 ≤
      parisiStepOp α v f x := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [parisiStepOp_zero_left]
  · simp only [parisiStepOp_def, hα_pos, ↓reduceIte, parisiLogMoment_def]
    let c : ℝ := α * Real.sqrt v * u
    have hshift :
        ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂(gaussianReal 0 1) =
          ∫ y : ℝ, Real.exp (α * (f (x + y * Real.sqrt v + α * v * u) -
            Real.sqrt v * u * y - (1 / 2 : ℝ) * α * v * u ^ 2)) ∂(gaussianReal 0 1) := by
      rw [integral_gaussianReal_eq_integral_shift c]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv
      have harg : x + (y + c) * Real.sqrt v = x + y * Real.sqrt v + α * v * u := by
        dsimp only [c]
        calc x + (y + α * Real.sqrt v * u) * Real.sqrt v
            = x + y * Real.sqrt v + α * (Real.sqrt v * Real.sqrt v) * u := by ring
          _ = x + y * Real.sqrt v + α * v * u := by rw [hsq]
      rw [harg]
      dsimp only [c]
      calc -(α * Real.sqrt v * u * y) - (α * Real.sqrt v * u) ^ 2 / 2 +
            α * f (x + y * Real.sqrt v + α * v * u)
          = α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y) -
              (1 / 2 : ℝ) * α ^ 2 * (Real.sqrt v * Real.sqrt v) * u ^ 2 := by ring
        _ = α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
              (1 / 2 : ℝ) * α * v * u ^ 2) := by rw [hsq]; ring
    let g : ℝ → ℝ := fun y ↦
      f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y - (1 / 2 : ℝ) * α * v * u ^ 2
    have hg_int : Integrable g (gaussianReal 0 1) := integrable_exp_shift_parisi hf x u
    have heg_int : Integrable (fun y ↦ Real.exp (α * g y)) (gaussianReal 0 1) :=
      integrable_exp_mul_shift_parisi hf x u
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hg_int.const_mul α) heg_int
    have hj' : Real.exp (α * ∫ y : ℝ, g y ∂(gaussianReal 0 1)) ≤
        ∫ y : ℝ, Real.exp (α * g y) ∂(gaussianReal 0 1) := by
      simpa [integral_const_mul] using hj
    have hlog := Real.log_le_log (Real.exp_pos _) hj'
    rw [Real.log_exp] at hlog
    rw [hshift]
    have hdiv : ∫ y : ℝ, g y ∂(gaussianReal 0 1) ≤
        α⁻¹ * Real.log (∫ y : ℝ, Real.exp (α * g y) ∂(gaussianReal 0 1)) := by
      rw [le_inv_mul_iff₀ hα_pos]
      exact hlog
    refine le_trans ?_ hdiv
    have hy1 : Integrable (fun y : ℝ ↦ Real.sqrt v * u * y) (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |Real.sqrt v * u|).mono'
        ((continuous_const.mul continuous_id).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_mul])
    have hf1 : Integrable (fun y ↦ f (x + y * Real.sqrt v + α * v * u)) (gaussianReal 0 1) := by
      have h0 := integrable_exp_shift_parisi (α := α) (v := v) hf x u
      have hl : Integrable (fun y : ℝ ↦ Real.sqrt v * u * y + (1 / 2 : ℝ) * α * v * u ^ 2)
          (gaussianReal 0 1) :=
        hy1.add (integrable_const _)
      convert h0.add hl using 1
      ext y; simp only [Pi.add_apply]; ring
    have h0y : ∫ y : ℝ, Real.sqrt v * u * y ∂(gaussianReal 0 1) = 0 := by
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    have hg_eval : ∫ y : ℝ, g y ∂(gaussianReal 0 1) =
        (∫ y : ℝ, f (x + y * Real.sqrt v + α * v * u) ∂(gaussianReal 0 1)) -
          (1 / 2 : ℝ) * α * v * u ^ 2 := by
      dsimp only [g]
      rw [integral_sub (f := fun y ↦ f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y)
          (g := fun _ ↦ (1 / 2 : ℝ) * α * v * u ^ 2) (hf1.sub hy1) (integrable_const _),
        integral_sub (f := fun y ↦ f (x + y * Real.sqrt v + α * v * u))
          (g := fun y ↦ Real.sqrt v * u * y) hf1 hy1,
        h0y, sub_zero, integral_const, probReal_univ, one_smul]
    rw [hg_eval]

/-- Universal constant for the `O(v^2)` upper error in a single discrete Parisi control step. -/
noncomputable def parisiControlErrConst : ℝ :=
  2 * Real.exp 1 * ∫ y : ℝ, (y ^ 4 + 1) * Real.exp |y| ∂(gaussianReal 0 1)

lemma parisiControlErrConst_nonneg : 0 ≤ parisiControlErrConst := by
  unfold parisiControlErrConst
  refine mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) ?_
  exact integral_nonneg fun y ↦ mul_nonneg (by positivity) (Real.exp_pos _).le

private lemma parisi_taylor_rem_le {M : ℝ} {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x δ : ℝ) :
    |f (x + δ) - f x - deriv f x * δ| ≤ δ ^ 2 / 2 := by
  have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hdf_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
  have hint : f (x + δ) - f x - deriv f x * δ =
      ∫ t in (0 : ℝ)..δ, (deriv f (x + t) - deriv f x) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ ↦ f (x + s) - deriv f x * s) (deriv f (x + t) - deriv f x) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ f (x + s)) (deriv f (x + t)) t := by
        simpa [Function.comp_def] using
          ((hf_diff (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x))
      have h2 : HasDerivAt (fun s : ℝ ↦ deriv f x * s) (deriv f x) t := by
        simpa using (hasDerivAt_id t).const_mul (deriv f x)
      exact h1.sub h2
    have hcont : Continuous (fun t : ℝ ↦ deriv f (x + t) - deriv f x) :=
      (hdf_cont.comp (continuous_const.add continuous_id)).sub continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 δ)]
    simp; ring
  rw [hint]
  have hcont_abs : Continuous (fun t : ℝ ↦ |deriv f (x + t) - deriv f x|) :=
    ((hdf_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs
  rcases le_total 0 δ with hδ | hδ
  · calc |∫ t in (0 : ℝ)..δ, (deriv f (x + t) - deriv f x)|
        ≤ ∫ t in (0 : ℝ)..δ, |deriv f (x + t) - deriv f x| := by
          rw [← Real.norm_eq_abs]
          exact (intervalIntegral.norm_integral_le_integral_norm hδ).trans_eq (by
            simp [Real.norm_eq_abs])
      _ ≤ ∫ t in (0 : ℝ)..δ, t := by
          refine intervalIntegral.integral_mono_on hδ (hcont_abs.intervalIntegrable 0 δ)
            (continuous_id.intervalIntegrable 0 δ) fun t ht ↦ ?_
          have h := hf.deriv_lipschitz_one (x + t) x
          simpa [add_sub_cancel_left, abs_of_nonneg ht.1] using h
      _ = δ ^ 2 / 2 := by simp
  · rw [intervalIntegral.integral_symm δ 0, abs_neg]
    calc |∫ t in δ..(0 : ℝ), (deriv f (x + t) - deriv f x)|
        ≤ ∫ t in δ..(0 : ℝ), |deriv f (x + t) - deriv f x| := by
          rw [← Real.norm_eq_abs]
          exact (intervalIntegral.norm_integral_le_integral_norm hδ).trans_eq (by
            simp [Real.norm_eq_abs])
      _ ≤ ∫ t in δ..(0 : ℝ), (-t) := by
          refine intervalIntegral.integral_mono_on hδ (hcont_abs.intervalIntegrable δ 0)
            ((continuous_neg).intervalIntegrable δ 0) fun t ht ↦ ?_
          have h := hf.deriv_lipschitz_one (x + t) x
          simpa [add_sub_cancel_left, abs_of_nonpos ht.2] using h
      _ = δ ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg, integral_id]
          ring

theorem parisiStepOp_le_shift_expect_add {α M v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 8) {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x : ℝ) :
    parisiStepOp α v f x ≤
      (∫ z : ℝ, f (x + z * Real.sqrt v + α * v * deriv f x) ∂(gaussianReal 0 1)) -
        (1 / 2 : ℝ) * α * v * (deriv f x) ^ 2 +
        parisiControlErrConst * v ^ 2 := by
  have hf_lip := hf.lipschitz_one
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · rw [parisiStepOp_zero_left]
    simp only [zero_mul, add_zero, one_div, mul_zero, sub_zero, le_add_iff_nonneg_right]
    exact mul_nonneg parisiControlErrConst_nonneg (sq_nonneg v)
  · let u : ℝ := deriv f x
    have hu_le : |u| ≤ 1 := hf.abs_deriv_le_one x
    have hu_sq : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr hu_le
    let g : ℝ → ℝ := fun y ↦
      f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y - (1 / 2 : ℝ) * α * v * u ^ 2
    let w : ℝ → ℝ := fun y ↦ g y - f x
    let c : ℝ := α * Real.sqrt v * u
    have hshift :
        ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂(gaussianReal 0 1) =
          ∫ y : ℝ, Real.exp (α * g y) ∂(gaussianReal 0 1) := by
      rw [integral_gaussianReal_eq_integral_shift c]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [g, c]
      rw [← Real.exp_add]
      congr 1
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv0
      have harg : x + (y + α * Real.sqrt v * u) * Real.sqrt v =
          x + y * Real.sqrt v + α * v * u := by
        calc x + (y + α * Real.sqrt v * u) * Real.sqrt v
            = x + y * Real.sqrt v + α * (Real.sqrt v * Real.sqrt v) * u := by ring
          _ = x + y * Real.sqrt v + α * v * u := by rw [hsq]
      rw [harg]
      calc -(α * Real.sqrt v * u * y) - (α * Real.sqrt v * u) ^ 2 / 2 +
            α * f (x + y * Real.sqrt v + α * v * u)
          = α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y) -
              (1 / 2 : ℝ) * α ^ 2 * (Real.sqrt v * Real.sqrt v) * u ^ 2 := by ring
        _ = α * (f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y -
              (1 / 2 : ℝ) * α * v * u ^ 2) := by rw [hsq]; ring
    have hg_int : Integrable g (gaussianReal 0 1) := integrable_exp_shift_parisi hf_lip x u
    have hw_int : Integrable w (gaussianReal 0 1) := hg_int.sub (integrable_const (f x))
    have heg_int : Integrable (fun y ↦ Real.exp (α * g y)) (gaussianReal 0 1) :=
      integrable_exp_mul_shift_parisi hf_lip x u
    have hew_int : Integrable (fun y ↦ Real.exp (α * w y)) (gaussianReal 0 1) := by
      have heq : (fun y ↦ Real.exp (α * w y)) =
          fun y ↦ Real.exp (-(α * f x)) * Real.exp (α * g y) := by
        ext y; dsimp only [w]; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact heg_int.const_mul _
    have hew_pos : 0 < ∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1) := by
      refine (integral_pos_iff_support_of_nonneg (fun y ↦ (Real.exp_pos _).le) hew_int).mpr ?_
      have hsupp : Function.support (fun y ↦ Real.exp (α * w y)) = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ (Real.exp_pos _).ne'
      rw [hsupp]
      simp
    have hstep_eq : parisiStepOp α v f x =
        f x + α⁻¹ * Real.log (∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1)) := by
      simp only [parisiStepOp_def, hα_pos, ↓reduceIte, parisiLogMoment_def]
      rw [hshift]
      have hfactor : ∫ y : ℝ, Real.exp (α * g y) ∂(gaussianReal 0 1) =
          Real.exp (α * f x) * ∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [w]; rw [← Real.exp_add]; congr 1; ring
      rw [hfactor, Real.log_mul (Real.exp_pos _).ne' hew_pos.ne', Real.log_exp]
      rw [mul_add, inv_mul_cancel_left₀ hα_pos.ne']
    have hw_sq_bd : ∀ y : ℝ, |w y| ≤ v * (y ^ 2 + 1) := fun y ↦ by
      let δ := y * Real.sqrt v + α * v * u
      have hw_eq : w y = (f (x + δ) - f x - u * δ) + (1 / 2 : ℝ) * α * v * u ^ 2 := by
        have harg : x + δ = x + y * Real.sqrt v + α * v * u := by dsimp only [δ]; ring
        dsimp only [w, g]
        rw [harg]
        dsimp only [δ]
        ring
      have hrem := parisi_taylor_rem_le hf x δ
      have hδ_sq : δ ^ 2 / 2 ≤ v * y ^ 2 + v ^ 2 := by
        have hsq : δ ^ 2 ≤ 2 * (y * Real.sqrt v) ^ 2 + 2 * (α * v * u) ^ 2 := by
          dsimp only [δ]; nlinarith [sq_nonneg (y * Real.sqrt v - α * v * u)]
        have h1 : (y * Real.sqrt v) ^ 2 = v * y ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hv0]; ring
        have h2 : (α * v * u) ^ 2 ≤ v ^ 2 := by
          have hα_sq : α ^ 2 ≤ 1 :=
            (sq_le_one_iff_abs_le_one α).mpr (abs_le.mpr ⟨by linarith, hα1⟩)
          have hαu : (α * u) ^ 2 ≤ 1 := by
            rw [mul_pow]
            calc α ^ 2 * u ^ 2 ≤ 1 * 1 :=
                  mul_le_mul hα_sq hu_sq (sq_nonneg u) zero_le_one
              _ = 1 := one_mul 1
          calc (α * v * u) ^ 2 = (α * u) ^ 2 * v ^ 2 := by ring
            _ ≤ 1 * v ^ 2 := by gcongr
            _ = v ^ 2 := one_mul _
        linarith
      have hterm2 : |(1 / 2 : ℝ) * α * v * u ^ 2| ≤ (1 / 2 : ℝ) * v := by
        rw [abs_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * α * v * u ^ 2 ≤ (1 / 2 : ℝ) * 1 * v * 1 := by gcongr
          _ = (1 / 2 : ℝ) * v := by ring
      calc |w y| ≤ |f (x + δ) - f x - u * δ| + |(1 / 2 : ℝ) * α * v * u ^ 2| := by
            rw [hw_eq]; exact abs_add_le _ _
        _ ≤ v * y ^ 2 + v ^ 2 + (1 / 2 : ℝ) * v := by linarith
        _ ≤ v * y ^ 2 + v * (1 / 8 : ℝ) + (1 / 2 : ℝ) * v := by
            gcongr; nlinarith [hv0, hv1]
        _ ≤ v * (y ^ 2 + 1) := by linarith
    have hw_lin_bd : ∀ y : ℝ, |α * w y| ≤ |y| + 1 := fun y ↦ by
      have hflip : |f (x + y * Real.sqrt v + α * v * u) - f x| ≤
          Real.sqrt v * |y| + α * v := by
        have h := hf_lip (x + y * Real.sqrt v + α * v * u) x
        rw [show (x + y * Real.sqrt v + α * v * u) - x = y * Real.sqrt v + α * v * u by ring] at h
        have h1 : |y * Real.sqrt v| = Real.sqrt v * |y| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
        have h2 : |α * v * u| ≤ α * v := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
          calc α * v * |u| ≤ α * v * 1 := by gcongr
            _ = α * v := mul_one _
        exact h.trans ((abs_add_le _ _).trans (by linarith))
      have hw_abs : |w y| ≤ 2 * Real.sqrt v * |y| + (3 / 2 : ℝ) * v := by
        have hw_eq : w y = (f (x + y * Real.sqrt v + α * v * u) - f x) -
            Real.sqrt v * u * y - (1 / 2 : ℝ) * α * v * u ^ 2 := by
          dsimp only [w, g]; ring
        have ht2 : |Real.sqrt v * u * y| ≤ Real.sqrt v * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
          calc Real.sqrt v * |u| * |y| ≤ Real.sqrt v * 1 * |y| := by gcongr
            _ = Real.sqrt v * |y| := by ring
        have ht3 : |(1 / 2 : ℝ) * α * v * u ^ 2| ≤ (1 / 2 : ℝ) * v := by
          rw [abs_of_nonneg (by positivity)]
          calc (1 / 2 : ℝ) * α * v * u ^ 2 ≤ (1 / 2 : ℝ) * 1 * v * 1 := by gcongr
            _ = (1 / 2 : ℝ) * v := by ring
        have hαv : α * v ≤ v := mul_le_of_le_one_left hv0 hα1
        have htri : |w y| ≤ |f (x + y * Real.sqrt v + α * v * u) - f x| + |Real.sqrt v * u * y| +
            |(1 / 2 : ℝ) * α * v * u ^ 2| := by
          rw [hw_eq]
          linarith [abs_sub (f (x + y * Real.sqrt v + α * v * u) - f x - Real.sqrt v * u * y)
            ((1 / 2 : ℝ) * α * v * u ^ 2),
            abs_sub (f (x + y * Real.sqrt v + α * v * u) - f x) (Real.sqrt v * u * y)]
        linarith
      have hsq_half : Real.sqrt v ≤ 1 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      rw [abs_mul, abs_of_nonneg hα0]
      calc α * |w y| ≤ 1 * |w y| := by gcongr
        _ = |w y| := one_mul _
        _ ≤ 2 * Real.sqrt v * |y| + (3 / 2 : ℝ) * v := hw_abs
        _ ≤ 2 * (1 / 2 : ℝ) * |y| + (3 / 2 : ℝ) * (1 / 8 : ℝ) := by gcongr
        _ ≤ |y| + 1 := by linarith
    let B : ℝ → ℝ := fun y ↦ 1 + α * w y +
      α ^ 2 * v ^ 2 * (2 * Real.exp 1 * ((y ^ 4 + 1) * Real.exp |y|))
    have hB_pt : ∀ y : ℝ, Real.exp (α * w y) ≤ B y := fun y ↦ by
      have hexp := abs_exp_sub_one_sub_le' (α * w y)
      have hexp' : Real.exp (α * w y) ≤ 1 + α * w y + (α * w y) ^ 2 * Real.exp |α * w y| := by
        linarith [(abs_le.mp hexp).2]
      have hsq_bd : (α * w y) ^ 2 ≤ α ^ 2 * v ^ 2 * (2 * (y ^ 4 + 1)) := by
        have h1 : |w y| ^ 2 ≤ (v * (y ^ 2 + 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hw_sq_bd y) 2
        have h2 : (y ^ 2 + 1) ^ 2 ≤ 2 * (y ^ 4 + 1) := by nlinarith [sq_nonneg (y ^ 2 - 1)]
        calc (α * w y) ^ 2 = α ^ 2 * |w y| ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ α ^ 2 * (v * (y ^ 2 + 1)) ^ 2 := by gcongr
          _ = α ^ 2 * v ^ 2 * (y ^ 2 + 1) ^ 2 := by ring
          _ ≤ α ^ 2 * v ^ 2 * (2 * (y ^ 4 + 1)) := by gcongr
      have he_bd : Real.exp |α * w y| ≤ Real.exp 1 * Real.exp |y| := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hw_lin_bd y])
      calc Real.exp (α * w y) ≤ 1 + α * w y + (α * w y) ^ 2 * Real.exp |α * w y| := hexp'
        _ ≤ 1 + α * w y +
            (α ^ 2 * v ^ 2 * (2 * (y ^ 4 + 1))) * (Real.exp 1 * Real.exp |y|) := by gcongr
        _ = B y := by dsimp only [B]; ring
    have hint_err : Integrable (fun y : ℝ ↦ (y ^ 4 + 1) * Real.exp |y|) (gaussianReal 0 1) := by
      have h4 := integrable_exp_mul_abs_mul_pow_gaussianReal 1 4
      have h0 := integrable_exp_mul_abs_gaussianReal 1
      have h4' : Integrable (fun y : ℝ ↦ Real.exp |y| * y ^ 4) (gaussianReal 0 1) := by
        refine h4.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [one_mul, show y ^ 4 = (y ^ 2) ^ 2 by ring, ← sq_abs y]; ring
      have h0' : Integrable (fun y : ℝ ↦ Real.exp |y|) (gaussianReal 0 1) := by
        simpa [one_mul] using h0
      convert h4'.add h0' using 1
      ext y; simp only [Pi.add_apply]; ring
    have hB_int : Integrable B (gaussianReal 0 1) :=
      ((integrable_const 1).add (hw_int.const_mul α)).add
        ((hint_err.const_mul (2 * Real.exp 1)).const_mul (α ^ 2 * v ^ 2))
    have hI_le : ∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1) ≤
        1 + α * (∫ y : ℝ, w y ∂(gaussianReal 0 1)) +
          α ^ 2 * parisiControlErrConst * v ^ 2 := by
      have hm := integral_mono hew_int hB_int hB_pt
      have hB_eval : ∫ y : ℝ, B y ∂(gaussianReal 0 1) =
          1 + α * (∫ y : ℝ, w y ∂(gaussianReal 0 1)) +
            α ^ 2 * parisiControlErrConst * v ^ 2 := by
        dsimp only [B]
        rw [integral_add
            (f := fun y : ℝ ↦ 1 + α * w y)
            (g := fun y : ℝ ↦ α ^ 2 * v ^ 2 * (2 * Real.exp 1 * ((y ^ 4 + 1) * Real.exp |y|)))
            ((integrable_const 1).add (hw_int.const_mul α))
            ((hint_err.const_mul (2 * Real.exp 1)).const_mul (α ^ 2 * v ^ 2)),
          integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ α * w y)
            (integrable_const 1) (hw_int.const_mul α),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_const_mul, integral_const_mul]
        unfold parisiControlErrConst
        ring
      exact hm.trans_eq hB_eval
    have hlog_le : Real.log (∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1)) ≤
        α * (∫ y : ℝ, w y ∂(gaussianReal 0 1)) + α ^ 2 * parisiControlErrConst * v ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos hew_pos]
    have hmul_inv : α⁻¹ * Real.log (∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1)) ≤
        (∫ y : ℝ, w y ∂(gaussianReal 0 1)) + α * parisiControlErrConst * v ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hα_pos.le)
      calc α⁻¹ * Real.log (∫ y : ℝ, Real.exp (α * w y) ∂(gaussianReal 0 1))
          ≤ α⁻¹ * (α * (∫ y : ℝ, w y ∂(gaussianReal 0 1)) +
              α ^ 2 * parisiControlErrConst * v ^ 2) := h
        _ = (∫ y : ℝ, w y ∂(gaussianReal 0 1)) + α * parisiControlErrConst * v ^ 2 := by
            field_simp [hα_pos.ne']
    have hw_eval : ∫ y : ℝ, w y ∂(gaussianReal 0 1) =
        (∫ y : ℝ, g y ∂(gaussianReal 0 1)) - f x := by
      dsimp only [w]
      rw [integral_sub hg_int (integrable_const (f x)), integral_const, probReal_univ, one_smul]
    have hy1 : Integrable (fun y : ℝ ↦ Real.sqrt v * u * y) (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |Real.sqrt v * u|).mono'
        ((continuous_const.mul continuous_id).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_mul])
    have hf1 : Integrable (fun y ↦ f (x + y * Real.sqrt v + α * v * u)) (gaussianReal 0 1) := by
      have hl : Integrable (fun y : ℝ ↦ Real.sqrt v * u * y + (1 / 2 : ℝ) * α * v * u ^ 2)
          (gaussianReal 0 1) :=
        hy1.add (integrable_const _)
      convert hg_int.add hl using 1
      ext y; simp only [Pi.add_apply]; ring
    have h0y : ∫ y : ℝ, Real.sqrt v * u * y ∂(gaussianReal 0 1) = 0 := by
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    have hg_eval : ∫ y : ℝ, g y ∂(gaussianReal 0 1) =
        (∫ y : ℝ, f (x + y * Real.sqrt v + α * v * u) ∂(gaussianReal 0 1)) -
          (1 / 2 : ℝ) * α * v * u ^ 2 := by
      dsimp only [g]
      rw [integral_sub (f := fun y ↦ f (x + y * Real.sqrt v + α * v * u) - Real.sqrt v * u * y)
          (g := fun _ ↦ (1 / 2 : ℝ) * α * v * u ^ 2) (hf1.sub hy1) (integrable_const _),
        integral_sub (f := fun y ↦ f (x + y * Real.sqrt v + α * v * u))
          (g := fun y ↦ Real.sqrt v * u * y) hf1 hy1,
        h0y, sub_zero, integral_const, probReal_univ, one_smul]
    have herr_le : α * parisiControlErrConst * v ^ 2 ≤ parisiControlErrConst * v ^ 2 := by
      have : α * (parisiControlErrConst * v ^ 2) ≤ 1 * (parisiControlErrConst * v ^ 2) :=
        mul_le_mul_of_nonneg_right hα1 (mul_nonneg parisiControlErrConst_nonneg (sq_nonneg v))
      linarith
    linarith

end ParisiStepControl

section ParisiDiscreteControl

/-- Level-`n` discrete backward control value from step `r` with `m` steps remaining under an
adapted control `U : (k : ℕ) → (Fin k → ℝ) → ℝ`. -/
noncomputable def parisiCtrlValue (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) : (m r : ℕ) → (Fin r → ℝ) → ℝ → ℝ
  | 0, _, _, x => parisiTerminal x
  | m + 1, r, z, x =>
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let u : ℝ := U r z
    (∫ w : ℝ, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
        (x + w * Real.sqrt v + α * v * u) ∂(gaussianReal 0 1)) -
      (1 / 2 : ℝ) * α * v * u ^ 2

lemma parisiCtrlValue_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (r : ℕ) (z : Fin r → ℝ) (x : ℝ) :
    parisiCtrlValue β ζ n U 0 r z x = parisiTerminal x := rfl

lemma parisiCtrlValue_succ (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (m r : ℕ) (z : Fin r → ℝ) (x : ℝ) :
    parisiCtrlValue β ζ n U (m + 1) r z x =
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let u : ℝ := U r z
      (∫ w : ℝ, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (x + w * Real.sqrt v + α * v * u) ∂(gaussianReal 0 1)) -
        (1 / 2 : ℝ) * α * v * u ^ 2 := rfl

private lemma abs_parisiTerminal_le (x : ℝ) : |parisiTerminal x| ≤ |x| + Real.log 2 := by
  have h1 := abs_parisiTerminal_sub_le x 0
  rw [sub_zero, parisiTerminal_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (parisiTerminal x) (Real.log 2)
  rw [abs_of_pos (Real.log_pos (by norm_num))] at h2
  linarith

private lemma continuous_fin_snoc_right {r : ℕ} (z : Fin r → ℝ) :
    Continuous (fun w : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z w) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact continuous_id
  · simp only [Fin.snoc_castSucc]; exact continuous_const

private lemma continuous_fin_snoc_left {r : ℕ} (w : ℝ) :
    Continuous (fun z : Fin r → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z w) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]; exact continuous_apply j

private lemma parisiCtrlValue_bounds_aux {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1) :
    ∀ (m r : ℕ), r + m ≤ 2 ^ n →
      (∀ z x y, |parisiCtrlValue β ζ n U m r z x - parisiCtrlValue β ζ n U m r z y| ≤ |x - y|) ∧
      (∀ z x, |parisiCtrlValue β ζ n U m r z x| ≤
        |x| + Real.log 2 +
          (m : ℝ) * (pSpinCovDeriv β 1 * (∫ w : ℝ, |w| ∂(gaussianReal 0 1) + 2) +
            Real.sqrt (pSpinCovDeriv β 1) * ∫ w : ℝ, |w| ∂(gaussianReal 0 1))) ∧
      Continuous (fun p : (Fin r → ℝ) × ℝ ↦ parisiCtrlValue β ζ n U m r p.1 p.2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let M₁ : ℝ := ∫ w : ℝ, |w| ∂γ
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun w ↦ abs_nonneg w
  let Kstep : ℝ := pSpinCovDeriv β 1 * (M₁ + 2) + Real.sqrt (pSpinCovDeriv β 1) * M₁
  have hξ1 : 0 ≤ pSpinCovDeriv β 1 := pSpinCovDeriv_nonneg zero_le_one
  have hKstep : 0 ≤ Kstep := by positivity
  intro m
  induction m with
  | zero =>
    intro r _
    refine ⟨fun _ x y ↦ abs_parisiTerminal_sub_le x y, fun _ x ↦ ?_, ?_⟩
    · exact (abs_parisiTerminal_le x).trans (by simp)
    · have hc : Continuous parisiTerminal := continuous_iff_continuousAt.mpr fun t ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦
          ⟨ε, hε, fun s hs ↦
            (abs_parisiTerminal_sub_le s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
      exact hc.comp continuous_snd
  | succ m ih =>
    intro r hrm
    obtain ⟨ih_lip, ih_bd, ih_cont⟩ := ih (r + 1) (by omega)
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqRNext : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqRNext.trans hqNext1⟩ ⟨hqR0.trans hqRNext, hqNext1⟩
        hqRNext)
    have hv1 : v ≤ pSpinCovDeriv β 1 := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqRNext, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
        hqNext1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    have hv_le : Real.sqrt v ≤ Real.sqrt (pSpinCovDeriv β 1) := Real.sqrt_le_sqrt hv1
    have hα0 : 0 ≤ α := parisiCDF_nonnegGen ζ qR
    have hα1 : α ≤ 1 := parisiCDF_le_oneGen ζ qR
    have hint_integrand : ∀ (z : Fin r → ℝ) (x : ℝ),
        Integrable (fun w : ℝ ↦ parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (x + w * Real.sqrt v + α * v * U r z)) γ := fun z x ↦ by
      let C₀ := |x| + α * v + Real.log 2 + (m : ℝ) * Kstep
      have hdom : Integrable (fun w : ℝ ↦ C₀ + Real.sqrt v * |w|) γ :=
        (integrable_const C₀).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ parisiCtrlValue β ζ n U m (r + 1)
          (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z)) γ := by
        have hpair : Continuous (fun w : ℝ ↦
            (Fin.snoc (α := fun _ ↦ ℝ) z w, x + w * Real.sqrt v + α * v * U r z)) :=
          (continuous_fin_snoc_right z).prodMk
            ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
        exact (ih_cont.comp hpair).aestronglyMeasurable
      refine hdom.mono' hmeas (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := ih_bd (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z)
      have h2 : |x + w * Real.sqrt v + α * v * U r z| ≤ |x| + Real.sqrt v * |w| + α * v := by
        have hU : |α * v * U r z| ≤ α * v := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
          calc α * v * |U r z| ≤ α * v * 1 := by gcongr; exact hUb r z
            _ = α * v := mul_one _
        have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
        linarith [abs_add_le (x + w * Real.sqrt v) (α * v * U r z),
          abs_add_le x (w * Real.sqrt v)]
      dsimp only [C₀, M₁, Kstep]
      linarith
    have hlip : ∀ z x y,
        |parisiCtrlValue β ζ n U (m + 1) r z x - parisiCtrlValue β ζ n U (m + 1) r z y| ≤
          |x - y| := fun z x y ↦ by
      simp only [parisiCtrlValue_succ]
      have hsub : (∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
            (x + w * Real.sqrt v + α * v * U r z) ∂γ) -
          (∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
            (y + w * Real.sqrt v + α * v * U r z) ∂γ) =
          ∫ w, (parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) -
            parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (y + w * Real.sqrt v + α * v * U r z)) ∂γ :=
        (integral_sub (hint_integrand z x) (hint_integrand z y)).symm
      rw [show ((∫ w, _ ∂γ) - (1 / 2 : ℝ) * α * v * U r z ^ 2) -
            ((∫ w, _ ∂γ) - (1 / 2 : ℝ) * α * v * U r z ^ 2) =
          (∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) ∂γ) -
            (∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (y + w * Real.sqrt v + α * v * U r z) ∂γ) by ring,
        hsub]
      calc |∫ w, (parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) -
            parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (y + w * Real.sqrt v + α * v * U r z)) ∂γ|
          ≤ ∫ w, |parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) -
            parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (y + w * Real.sqrt v + α * v * U r z)| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, |x - y| ∂γ := by
            refine integral_mono ((hint_integrand z x).sub (hint_integrand z y)).abs
              (integrable_const _) fun w ↦ ?_
            have h := ih_lip (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z)
              (y + w * Real.sqrt v + α * v * U r z)
            simpa [show (x + w * Real.sqrt v + α * v * U r z) -
              (y + w * Real.sqrt v + α * v * U r z) = x - y by ring] using h
        _ = |x - y| := by rw [integral_const, probReal_univ, one_smul]
    have hbd : ∀ z x, |parisiCtrlValue β ζ n U (m + 1) r z x| ≤
        |x| + Real.log 2 + ((m + 1 : ℕ) : ℝ) * Kstep := fun z x ↦ by
      simp only [parisiCtrlValue_succ]
      have hInt_bd : |∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (x + w * Real.sqrt v + α * v * U r z) ∂γ| ≤
          |x| + Real.sqrt v * M₁ + v + Real.log 2 + (m : ℝ) * Kstep := by
        have hdom' : Integrable (fun w : ℝ ↦
            Real.sqrt v * |w| + (|x| + v + Real.log 2 + (m : ℝ) * Kstep)) γ :=
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)).add
            (integrable_const (|x| + v + Real.log 2 + (m : ℝ) * Kstep))
        have hmono : ∫ w, |parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z)| ∂γ ≤
            ∫ w, (Real.sqrt v * |w| + (|x| + v + Real.log 2 + (m : ℝ) * Kstep)) ∂γ := by
          refine integral_mono (hint_integrand z x).abs hdom' fun w ↦ ?_
          have h1 := ih_bd (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z)
          have hU : |α * v * U r z| ≤ v := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
            calc α * v * |U r z| ≤ 1 * v * 1 := by gcongr; exact hUb r z
              _ = v := by ring
          have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
          have h2 : |x + w * Real.sqrt v + α * v * U r z| ≤ |x| + Real.sqrt v * |w| + v := by
            linarith [abs_add_le (x + w * Real.sqrt v) (α * v * U r z),
              abs_add_le x (w * Real.sqrt v)]
          dsimp only [M₁, Kstep] at h1 ⊢
          linarith
        have heval : ∫ w, (Real.sqrt v * |w| + (|x| + v + Real.log 2 + (m : ℝ) * Kstep)) ∂γ =
            |x| + Real.sqrt v * M₁ + v + Real.log 2 + (m : ℝ) * Kstep := by
          rw [integral_add
              ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))
              (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
          dsimp only [M₁]; ring
        exact abs_integral_le_integral_abs.trans (hmono.trans_eq heval)
      have hpen : |(1 / 2 : ℝ) * α * v * U r z ^ 2| ≤ v := by
        have husq : U r z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (U r z)).mpr (hUb r z)
        rw [abs_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * α * v * U r z ^ 2 ≤ 1 * 1 * v * 1 := by gcongr; norm_num
          _ = v := by ring
      have hstep : Real.sqrt v * M₁ + v + v ≤ Kstep := by
        dsimp only [Kstep]
        have hm0 : Real.sqrt v * M₁ ≤ Real.sqrt (pSpinCovDeriv β 1) * M₁ :=
          mul_le_mul_of_nonneg_right hv_le hM₁
        have hv2 : 2 * v ≤ pSpinCovDeriv β 1 * (M₁ + 2) := by
          calc 2 * v ≤ 2 * pSpinCovDeriv β 1 := by linarith
            _ ≤ (M₁ + 2) * pSpinCovDeriv β 1 := by gcongr; linarith
            _ = pSpinCovDeriv β 1 * (M₁ + 2) := mul_comm _ _
        linarith
      calc |(∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) ∂γ) - (1 / 2 : ℝ) * α * v * U r z ^ 2|
          ≤ |∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
              (x + w * Real.sqrt v + α * v * U r z) ∂γ| +
              |(1 / 2 : ℝ) * α * v * U r z ^ 2| := abs_sub _ _
        _ ≤ |x| + Real.sqrt v * M₁ + v + Real.log 2 + (m : ℝ) * Kstep + v := by linarith
        _ ≤ |x| + Real.log 2 + ((m + 1 : ℕ) : ℝ) * Kstep := by
            push_cast; linarith
    have hcont : Continuous (fun p : (Fin r → ℝ) × ℝ ↦
        parisiCtrlValue β ζ n U (m + 1) r p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨z₀, x₀⟩
      let F : ((Fin r → ℝ) × ℝ) → ℝ → ℝ := fun p w ↦
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc p.1 w)
          (p.2 + w * Real.sqrt v + α * v * U r p.1)
      let bound : ℝ → ℝ := fun w ↦
        (|x₀| + 1) + Real.sqrt v * |w| + v + Real.log 2 + (m : ℝ) * Kstep
      have hF_meas : ∀ᶠ p in 𝓝 (z₀, x₀), AEStronglyMeasurable (F p) γ :=
        Eventually.of_forall fun p ↦ by
          have hpair : Continuous (fun w : ℝ ↦
              (Fin.snoc (α := fun _ ↦ ℝ) p.1 w, p.2 + w * Real.sqrt v + α * v * U r p.1)) :=
            (continuous_fin_snoc_right p.1).prodMk
              ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
          exact (ih_cont.comp hpair).aestronglyMeasurable
      have hbound_int : Integrable bound γ := by
        have h1 : Integrable (fun w : ℝ ↦ Real.sqrt v * |w| +
            ((|x₀| + 1) + v + Real.log 2 + (m : ℝ) * Kstep)) γ :=
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)).add
            (integrable_const _)
        exact h1.congr (ae_of_all _ fun w ↦ by dsimp only [bound]; ring)
      have hF_bd : ∀ᶠ p in 𝓝 (z₀, x₀), ∀ᵐ w ∂γ, ‖F p w‖ ≤ bound w := by
        have hnh : {p : (Fin r → ℝ) × ℝ | |p.2 - x₀| < 1} ∈ 𝓝 (z₀, x₀) :=
          (continuous_snd.sub continuous_const).abs.isOpen_preimage _ isOpen_Iio
            |>.mem_nhds (by simp)
        filter_upwards [hnh] with p hp
        refine ae_of_all _ fun w ↦ ?_
        rw [Real.norm_eq_abs]
        have hx : |p.2| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub p.2 x₀, hp]
        have h1 := ih_bd (Fin.snoc p.1 w) (p.2 + w * Real.sqrt v + α * v * U r p.1)
        have hU : |α * v * U r p.1| ≤ v := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
          calc α * v * |U r p.1| ≤ 1 * v * 1 := by gcongr; exact hUb r p.1
            _ = v := by ring
        have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
        have h2 : |p.2 + w * Real.sqrt v + α * v * U r p.1| ≤ |p.2| + Real.sqrt v * |w| + v := by
          linarith [abs_add_le (p.2 + w * Real.sqrt v) (α * v * U r p.1),
            abs_add_le p.2 (w * Real.sqrt v)]
        dsimp only [F, bound, M₁, Kstep] at h1 ⊢
        linarith
      have hF_cont : ∀ᵐ w ∂γ, ContinuousAt (fun p : (Fin r → ℝ) × ℝ ↦ F p w) (z₀, x₀) :=
        ae_of_all _ fun w ↦ by
          have hpair : Continuous (fun p : (Fin r → ℝ) × ℝ ↦
              (Fin.snoc (α := fun _ ↦ ℝ) p.1 w, p.2 + w * Real.sqrt v + α * v * U r p.1)) :=
            ((continuous_fin_snoc_left w).comp continuous_fst).prodMk
              ((continuous_snd.add continuous_const).add
                (continuous_const.mul ((hUc r).comp continuous_fst)))
          exact (ih_cont.comp hpair).continuousAt
      have hint_cont : ContinuousAt (fun p : (Fin r → ℝ) × ℝ ↦ ∫ w, F p w ∂γ) (z₀, x₀) :=
        continuousAt_of_dominated hF_meas hF_bd hbound_int hF_cont
      have hpen_cont : Continuous (fun p : (Fin r → ℝ) × ℝ ↦
          (1 / 2 : ℝ) * α * v * (U r p.1) ^ 2) :=
        continuous_const.mul (((hUc r).comp continuous_fst).pow 2)
      exact hint_cont.sub hpen_cont.continuousAt
    exact ⟨hlip, hbd, hcont⟩

lemma parisiCtrlValue_lipschitz_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + m ≤ 2 ^ n) (z : Fin r → ℝ) (x y : ℝ) :
    |parisiCtrlValue β ζ n U m r z x - parisiCtrlValue β ζ n U m r z y| ≤ |x - y| :=
  (parisiCtrlValue_bounds_aux hβ ζ n hUc hUb m r hrm).1 z x y

lemma abs_parisiCtrlValue_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + m ≤ 2 ^ n) (z : Fin r → ℝ) (x : ℝ) :
    |parisiCtrlValue β ζ n U m r z x| ≤
      |x| + Real.log 2 +
        (m : ℝ) * (pSpinCovDeriv β 1 * (∫ w : ℝ, |w| ∂(gaussianReal 0 1) + 2) +
          Real.sqrt (pSpinCovDeriv β 1) * ∫ w : ℝ, |w| ∂(gaussianReal 0 1)) :=
  (parisiCtrlValue_bounds_aux hβ ζ n hUc hUb m r hrm).2.1 z x

lemma continuous_parisiCtrlValue {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + m ≤ 2 ^ n) :
    Continuous (fun p : (Fin r → ℝ) × ℝ ↦ parisiCtrlValue β ζ n U m r p.1 p.2) :=
  (parisiCtrlValue_bounds_aux hβ ζ n hUc hUb m r hrm).2.2

private lemma integrable_lip_shift {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (x v α u : ℝ) :
    Integrable (fun w : ℝ ↦ f (x + w * Real.sqrt v + α * v * u)) (gaussianReal 0 1) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hdom : Integrable (fun w : ℝ ↦ Real.sqrt v * |w| + (|f x| + |α * v * u|))
      (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)).add
      (integrable_const _)
  refine hdom.mono' ((hf_cont.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).add
        continuous_const)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have hd := hf (x + w * Real.sqrt v + α * v * u) x
  rw [show (x + w * Real.sqrt v + α * v * u) - x = w * Real.sqrt v + α * v * u by ring] at hd
  have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
  have htri : |w * Real.sqrt v + α * v * u| ≤ Real.sqrt v * |w| + |α * v * u| :=
    (abs_add_le _ _).trans_eq (by rw [hws])
  linarith [abs_sub_abs_le_abs_sub (f (x + w * Real.sqrt v + α * v * u)) (f x)]

theorem parisiCtrlValue_le_parisiDyadicBackward_of_add {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) (n : ℕ)
    {U : (k : ℕ) → (Fin k → ℝ) → ℝ} (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1) :
    ∀ (m r : ℕ), r + m = 2 ^ n → ∀ (z : Fin r → ℝ) (x : ℝ),
      parisiCtrlValue β ζ n U m r z x ≤ parisiDyadicBackward β ζ n m x := by
  intro m
  induction m with
  | zero =>
    intro r _ z x
    simp [parisiCtrlValue_zero]
  | succ m ih =>
    intro r hrm z x
    have hlt : m < 2 ^ n := by omega
    have hr_val : r = 2 ^ n - 1 - m := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqRNext : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqRNext.trans hqNext1⟩ ⟨hqR0.trans hqRNext, hqNext1⟩
        hqRNext)
    have hα0 : 0 ≤ α := parisiCDF_nonnegGen ζ qR
    have hih_w : ∀ w y : ℝ,
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w) y ≤
          parisiDyadicBackward β ζ n m y := fun w y ↦
      ih (r + 1) (by omega) (Fin.snoc z w) y
    let γ : Measure ℝ := gaussianReal 0 1
    let u : ℝ := U r z
    have hintL : Integrable (fun w : ℝ ↦ parisiCtrlValue β ζ n U m (r + 1)
        (Fin.snoc z w) (x + w * Real.sqrt v + α * v * u)) γ := by
      have hcont := (parisiCtrlValue_bounds_aux hβ ζ n hUc hUb m (r + 1) (by omega)).2.2
      have hbd := (parisiCtrlValue_bounds_aux hβ ζ n hUc hUb m (r + 1) (by omega)).2.1
      have hpair : Continuous (fun w : ℝ ↦
          (Fin.snoc (α := fun _ ↦ ℝ) z w, x + w * Real.sqrt v + α * v * u)) :=
        (continuous_fin_snoc_right z).prodMk
          ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
      let Cbd : ℝ := |x| + |α * v * u| + Real.log 2 +
        (m : ℝ) * (pSpinCovDeriv β 1 * (∫ w : ℝ, |w| ∂(gaussianReal 0 1) + 2) +
          Real.sqrt (pSpinCovDeriv β 1) * ∫ w : ℝ, |w| ∂(gaussianReal 0 1))
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)
          |>.add (integrable_const Cbd)).mono'
        (hcont.comp hpair).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 := hbd (Fin.snoc z w) (x + w * Real.sqrt v + α * v * u)
      have h2 : |x + w * Real.sqrt v + α * v * u| ≤ |x| + Real.sqrt v * |w| + |α * v * u| := by
        have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
        linarith [abs_add_le (x + w * Real.sqrt v) (α * v * u), abs_add_le x (w * Real.sqrt v)]
      dsimp only [Pi.add_apply, Cbd]
      linarith
    have hintR : Integrable (fun w : ℝ ↦
        parisiDyadicBackward β ζ n m (x + w * Real.sqrt v + α * v * u)) γ :=
      integrable_lip_shift (parisiDyadicBackward_lipschitz_one β ζ n m) x v α u
    have hstep_mono :
        (∫ w, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
            (x + w * Real.sqrt v + α * v * u) ∂γ) - (1 / 2 : ℝ) * α * v * u ^ 2 ≤
          (∫ w, parisiDyadicBackward β ζ n m (x + w * Real.sqrt v + α * v * u) ∂γ) -
            (1 / 2 : ℝ) * α * v * u ^ 2 :=
      sub_le_sub_right (integral_mono hintL hintR fun w ↦ hih_w w _) _
    have hge := parisiStepOp_ge_shift_expect hα0 hv0
      (parisiDyadicBackward_lipschitz_one β ζ n m) x u
    have hback_eq : parisiDyadicBackward β ζ n (m + 1) x =
        parisiStepOp α v (parisiDyadicBackward β ζ n m) x := by
      rw [parisiDyadicBackward_succ_lt β ζ n m hlt, ← hr_val]
    rw [parisiCtrlValue_succ, hback_eq]
    exact hstep_mono.trans hge

theorem parisiCtrlValue_le_parisiDyadicInit {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1) (x : ℝ) :
    parisiCtrlValue β ζ n U (2 ^ n) 0 Fin.elim0 x ≤ parisiDyadicInit β ζ n x := by
  rw [parisiDyadicInit_def]
  exact parisiCtrlValue_le_parisiDyadicBackward_of_add hβ ζ n hUc hUb (2 ^ n) 0 (zero_add _)
    Fin.elim0 x

end ParisiDiscreteControl

end ProbabilityTheory
