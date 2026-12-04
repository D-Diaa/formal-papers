module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiWeakStab
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMinimizer

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# First Variation of the Parisi Functional and Euler–Lagrange Optimality

Establishes the uniform-in-`n` first-order expansion of `parisiDyadicInit` along convex
combinations `(1 - ε) • ζ₀ + ε • ζ₁` via `parisiStepOp` perturbation derivatives, discrete
Grönwall bounds on `deriv (parisiDyadicBackward ...)`, and `abs_parisiStepOp_alpha_approx`.
Deduces Euler–Lagrange optimality on `supp(ζStar)` for any minimizer `ζStar` of
`parisiFunctional β h`, yielding `parisiDyadicDt β p ζStar ((β p)^2) n (2^n) h →
(1/2) * p * (1 - ∫ q^p dζStar)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section StepPerturbation

private lemma hasDerivAt_parisiStepOp_linear_pert {α v B L : ℝ} (hα : 0 ≤ α)
    (hB : 0 ≤ B) (_hL : 0 ≤ L) {f φ : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (hφ_c : Continuous φ) (hφ_b : ∀ y, |φ y| ≤ B)
    (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|)
    (x : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ parisiStepOp α v (fun y ↦ f y + t * φ y) x)
      (tiltStep α v (fun y ↦ f y + s * φ y) φ x) s := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun u hu ↦ (hf u t).trans_lt (by simpa [Real.dist_eq] using hu)⟩
  have hconn : Continuous (fun z : ℝ ↦ x + z * Real.sqrt v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hf_int : Integrable (fun z ↦ f (x + z * Real.sqrt v)) γ := by
    refine ((integrable_const (|f x|)).add
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))).mono'
      ((hf_cont.comp hconn).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hv0] at h1
    dsimp only [Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (f (x + z * Real.sqrt v)) (f x)]
  have hφ_int : Integrable (fun z ↦ φ (x + z * Real.sqrt v)) γ :=
    Integrable.of_bound (hφ_c.comp hconn).aestronglyMeasurable B (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact hφ_b _)
  rcases hα.eq_or_lt with rfl | hα_pos
  · have heq : (fun t : ℝ ↦ parisiStepOp 0 v (fun y ↦ f y + t * φ y) x) =
        fun t : ℝ ↦ (∫ z, f (x + z * Real.sqrt v) ∂γ) +
          t * (∫ z, φ (x + z * Real.sqrt v) ∂γ) := by
      ext t
      rw [parisiStepOp_zero_left]
      change (∫ z, f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v) ∂γ) = _
      rw [integral_add hf_int (hφ_int.const_mul t), integral_const_mul]
    have ht0 : tiltStep 0 v (fun y ↦ f y + s * φ y) φ x =
        ∫ z, φ (x + z * Real.sqrt v) ∂γ := by
      rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def]
      simp [γ]
    rw [heq, ht0]
    simpa using ((hasDerivAt_id s).mul_const (∫ z, φ (x + z * Real.sqrt v) ∂γ)).const_add
      (∫ z, f (x + z * Real.sqrt v) ∂γ)
  · let A : ℝ := |f x| + 2 * B
    have hA0 : 0 ≤ A := by positivity
    let bnd : ℝ → ℝ := fun z ↦
      α * B * Real.exp (α * A) * Real.exp (α * Real.sqrt v * |z|)
    have hbm : Integrable bnd γ :=
      (integrable_exp_mul_abs_gaussianReal (α * Real.sqrt v)).const_mul _
    let Z : ℝ → ℝ := fun t ↦
      ∫ z, Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))) ∂γ
    have hintZ : ∀ t ∈ Metric.ball s 1, Integrable
        (fun z ↦ Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v)))) γ :=
      fun t ht ↦ by
      have ht2 : |t| ≤ 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        linarith [abs_sub_abs_le_abs_sub t s]
      refine ((integrable_exp_mul_abs_gaussianReal (α * Real.sqrt v)).const_mul
        (Real.exp (α * A))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul ((hf_cont.comp hconn).add
          (continuous_const.mul (hφ_c.comp hconn))))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hfx := hf (x + z * Real.sqrt v) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hv0] at hfx
      have h1 : f (x + z * Real.sqrt v) ≤ |f x| + |z| * Real.sqrt v := by
        linarith [(abs_le.mp hfx).2, le_abs_self (f x)]
      have h2 : t * φ (x + z * Real.sqrt v) ≤ 2 * B := by
        calc t * φ (x + z * Real.sqrt v) ≤ |t * φ (x + z * Real.sqrt v)| := le_abs_self _
          _ = |t| * |φ (x + z * Real.sqrt v)| := abs_mul _ _
          _ ≤ 2 * B := mul_le_mul ht2 (hφ_b _) (abs_nonneg _) zero_le_two
      calc α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))
          ≤ α * ((|f x| + |z| * Real.sqrt v) + 2 * B) :=
            mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        _ = α * A + α * Real.sqrt v * |z| := by dsimp only [A]; ring
    have hderivZ : HasDerivAt Z
        (∫ z, Real.exp (α * (f (x + z * Real.sqrt v) + s * φ (x + z * Real.sqrt v))) *
          (α * φ (x + z * Real.sqrt v)) ∂γ) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t z ↦
          Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))))
        (F' := fun t z ↦
          Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))) *
            (α * φ (x + z * Real.sqrt v)))
        (Metric.ball_mem_nhds s zero_lt_one)
        (eventually_of_mem (Metric.ball_mem_nhds s zero_lt_one) fun t _ ↦
          (Real.continuous_exp.comp (continuous_const.mul ((hf_cont.comp hconn).add
            (continuous_const.mul (hφ_c.comp hconn))))).aestronglyMeasurable)
        (hintZ s (Metric.mem_ball_self zero_lt_one))
        (((Real.continuous_exp.comp (continuous_const.mul ((hf_cont.comp hconn).add
          (continuous_const.mul (hφ_c.comp hconn))))).mul
          (continuous_const.mul (hφ_c.comp hconn))).aestronglyMeasurable)
        (ae_of_all _ fun z t ht ↦ ?_) hbm (ae_of_all _ fun z t _ ↦ ?_)).2
      · have ht2 : |t| ≤ 2 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
          linarith [abs_sub_abs_le_abs_sub t s]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
          abs_of_pos hα_pos]
        have hfx := hf (x + z * Real.sqrt v) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hv0] at hfx
        have h1 : f (x + z * Real.sqrt v) ≤ |f x| + |z| * Real.sqrt v := by
          linarith [(abs_le.mp hfx).2, le_abs_self (f x)]
        have h2 : t * φ (x + z * Real.sqrt v) ≤ 2 * B := by
          calc t * φ (x + z * Real.sqrt v) ≤ |t * φ (x + z * Real.sqrt v)| := le_abs_self _
            _ = |t| * |φ (x + z * Real.sqrt v)| := abs_mul _ _
            _ ≤ 2 * B := mul_le_mul ht2 (hφ_b _) (abs_nonneg _) zero_le_two
        have hexp : Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))) ≤
            Real.exp (α * A) * Real.exp (α * Real.sqrt v * |z|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          calc α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))
              ≤ α * ((|f x| + |z| * Real.sqrt v) + 2 * B) :=
                mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
            _ = α * A + α * Real.sqrt v * |z| := by dsimp only [A]; ring
        calc Real.exp (α * (f (x + z * Real.sqrt v) + t * φ (x + z * Real.sqrt v))) *
              (α * |φ (x + z * Real.sqrt v)|)
            ≤ (Real.exp (α * A) * Real.exp (α * Real.sqrt v * |z|)) * (α * B) :=
              mul_le_mul hexp (mul_le_mul_of_nonneg_left (hφ_b _) hα_pos.le) (by positivity)
                (by positivity)
          _ = bnd z := by dsimp only [bnd]; ring
      · have hlin : HasDerivAt
            (fun r ↦ α * (f (x + z * Real.sqrt v) + r * φ (x + z * Real.sqrt v)))
            (α * φ (x + z * Real.sqrt v)) t := by
          simpa using (((hasDerivAt_id t).mul_const (φ (x + z * Real.sqrt v))).const_add
            (f (x + z * Real.sqrt v))).const_mul α
        exact hlin.exp
    have hgs_lip : ∀ a b, |(f a + s * φ a) - (f b + s * φ b)| ≤ (1 + L) * |a - b| :=
      fun a b ↦ by
      rw [show (f a + s * φ a) - (f b + s * φ b) = (f a - f b) + s * (φ a - φ b) by ring]
      calc |(f a - f b) + s * (φ a - φ b)|
          ≤ |f a - f b| + |s * (φ a - φ b)| := abs_add_le _ _
        _ ≤ |a - b| + 1 * (L * |a - b|) := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact add_le_add (hf a b) (mul_le_mul hs.2 (hφ_lip a b) (abs_nonneg _) zero_le_one)
        _ = (1 + L) * |a - b| := by ring
    have hZ_pos : 0 < Z s := by
      have hint_lin : Integrable (fun z ↦ α * (f (x + z * Real.sqrt v) +
          s * φ (x + z * Real.sqrt v))) γ :=
        (hf_int.add (hφ_int.const_mul s)).const_mul α
      have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) hint_lin (hintZ s (Metric.mem_ball_self zero_lt_one))
      exact (Real.exp_pos _).trans_le hj
    have hlog := (hderivZ.log hZ_pos.ne').const_mul α⁻¹
    have heq_fn : (fun t : ℝ ↦ parisiStepOp α v (fun y ↦ f y + t * φ y) x) =
        fun t : ℝ ↦ α⁻¹ * Real.log (Z t) := by
      ext t
      simp only [parisiStepOp_def, hα_pos, ↓reduceIte, parisiLogMoment_def]
      rfl
    rw [heq_fn]
    refine hlog.congr_deriv ?_
    have heqI : (∫ z, Real.exp (α * (f (x + z * Real.sqrt v) + s * φ (x + z * Real.sqrt v))) *
          (α * φ (x + z * Real.sqrt v)) ∂γ) =
        α * ∫ z, Real.exp (α * (f (x + z * Real.sqrt v) + s * φ (x + z * Real.sqrt v))) *
          φ (x + z * Real.sqrt v) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def, heqI]
    change α⁻¹ * ((α * _) / Z s) = (Z s)⁻¹ * _
    rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, div_eq_inv_mul]

lemma abs_parisiStepOp_add_sub_tiltStep {α v V B L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) (hB : 0 ≤ B) (hL : 0 ≤ L) {f φ : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (hf_add : ∀ a b, |(f a + φ a) - (f b + φ b)| ≤ |a - b|)
    (hφ_b : ∀ y, |φ y| ≤ B) (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (x : ℝ) :
    |parisiStepOp α v (fun y ↦ f y + φ y) x - parisiStepOp α v f x -
        tiltStep α v f φ x| ≤
      parisiCovBound V * L ^ 2 * v := by
  have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (L + 1), by positivity, fun u hu ↦ (hφ_lip u t).trans_lt ?_⟩
      have hd : |u - t| < ε / (L + 1) := by simpa [Real.dist_eq] using hu
      calc L * |u - t| ≤ L * (ε / (L + 1)) := by gcongr
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by linarith)
  let F : ℝ → ℝ := fun s ↦
    parisiStepOp α v (fun y ↦ f y + s * φ y) x - s * tiltStep α v f φ x
  let D : ℝ → ℝ := fun s ↦
    tiltStep α v (fun y ↦ f y + s * φ y) φ x - tiltStep α v f φ x
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (D s) (Set.Icc 0 1) s :=
    fun s hs ↦ by
      have hd1 := (hasDerivAt_parisiStepOp_linear_pert (v := v) hα0 hB hL hf hφ_c hφ_b hφ_lip x
        hs).hasDerivWithinAt (s := Set.Icc 0 1)
      have hd2 : HasDerivWithinAt (fun y : ℝ ↦ y * tiltStep α v f φ x)
          (tiltStep α v f φ x) (Set.Icc 0 1) s := by
        simpa using ((hasDerivAt_id s).mul_const (tiltStep α v f φ x)).hasDerivWithinAt
      exact hd1.fun_sub hd2
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖D s‖ ≤ parisiCovBound V * L ^ 2 * v := fun s hs ↦ by
    have hgs : ∀ a b, |(f a + s * φ a) - (f b + s * φ b)| ≤ |a - b| := fun a b ↦ by
      rw [show (f a + s * φ a) - (f b + s * φ b) =
          (1 - s) * (f a - f b) + s * ((f a + φ a) - (f b + φ b)) by ring]
      calc |(1 - s) * (f a - f b) + s * ((f a + φ a) - (f b + φ b))|
          ≤ |(1 - s) * (f a - f b)| + |s * ((f a + φ a) - (f b + φ b))| := abs_add_le _ _
        _ = (1 - s) * |f a - f b| + s * |(f a + φ a) - (f b + φ b)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
        _ ≤ (1 - s) * |a - b| + s * |a - b| :=
            add_le_add (mul_le_mul_of_nonneg_left (hf a b) (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left (hf_add a b) hs.1)
        _ = |a - b| := by ring
    have hdiff : ∀ a b, |((f a + s * φ a) - f a) - ((f b + s * φ b) - f b)| ≤
        (s * L) * |a - b| := fun a b ↦ by
      rw [show ((f a + s * φ a) - f a) - ((f b + s * φ b) - f b) = s * (φ a - φ b) by ring,
        abs_mul, abs_of_nonneg hs.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hφ_lip a b) hs.1
    have hts := abs_tiltStep_f_sub_le hα0 hα1 hv0 hvV hL hB (mul_nonneg hs.1 hL)
      hf hgs hφ_lip hφ_b hdiff x
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine hts.trans ?_
    calc parisiCovBound V * L * (s * L) * v
        ≤ parisiCovBound V * L * (1 * L) * v := by
          have := parisiCovBound_nonneg V
          gcongr; exact hs.2
      _ = parisiCovBound V * L ^ 2 * v := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F, Real.norm_eq_abs, one_mul, zero_mul, add_zero, sub_zero, abs_one, mul_one] at hmvt
  rwa [sub_right_comm]
end StepPerturbation

section UniformCDFLip

private lemma dyadicStep_v_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {n r : ℕ} (hr : r + 1 ≤ 2 ^ n) :
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    0 ≤ qR ∧ qR ≤ qNext ∧ qNext ≤ 1 ∧ 0 ≤ v ∧ v ≤ pSpinCovDeriv β 1 ∧
      0 ≤ pSpinCovDeriv β 1 - pSpinCovDeriv β qNext := by
  intro qR qNext v
  have hqR0 : 0 ≤ qR := by positivity
  have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
  have hqNext1 : qNext ≤ 1 := by
    dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hr
  have hv0 : 0 ≤ v := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqLe.trans hqNext1⟩
    ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
  have hΔV0 : 0 ≤ pSpinCovDeriv β 1 - pSpinCovDeriv β qNext :=
    sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
      hqNext1)
  have hvV : v ≤ pSpinCovDeriv β 1 := by
    have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
      hqNext1
    linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
  exact ⟨hqR0, hqLe, hqNext1, hv0, hvV, hΔV0⟩

private lemma dyadicStep_succ_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {n m : ℕ} (hlt : m < 2 ^ n) :
    let r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    r + 1 = 2 ^ n - m ∧ 0 ≤ qR ∧ qR ≤ qNext ∧ qNext ≤ 1 ∧ 0 ≤ v ∧
      v ≤ pSpinCovDeriv β 1 ∧ 0 ≤ pSpinCovDeriv β 1 - pSpinCovDeriv β qNext :=
  ⟨by omega, dyadicStep_v_bounds hβ (by omega : (2 ^ n - 1 - m) + 1 ≤ 2 ^ n)⟩

lemma abs_parisiDyadicBackward_sub_of_sup_cdf_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcdf : ∀ t : ℝ, |parisiCDF ζ₁ t - parisiCDF ζ₂ t| ≤ δ) (n m : ℕ) (hm : m ≤ 2 ^ n)
    (y : ℝ) :
    |parisiDyadicBackward β ζ₁ n m y - parisiDyadicBackward β ζ₂ n m y| ≤
      (parisiCovBound (pSpinCovDeriv β 1) / 2) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) * δ := by
  let _ := hδ
  let V := pSpinCovDeriv β 1
  have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    obtain ⟨hrSucc, hqR0, hqLe, hqNext1, hv0, hvV, -⟩ := dyadicStep_succ_bounds hβ hlt
    let r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let f₁ := parisiDyadicBackward β ζ₁ n m
    let f₂ := parisiDyadicBackward β ζ₂ n m
    let α₁ := parisiCDF ζ₁ qR
    let α₂ := parisiCDF ζ₂ qR
    rw [parisiDyadicBackward_succ_lt β ζ₁ n m hlt, parisiDyadicBackward_succ_lt β ζ₂ n m hlt]
    change |parisiStepOp α₁ v f₁ y - parisiStepOp α₂ v f₂ y| ≤ _
    have htri := abs_sub_le (parisiStepOp α₁ v f₁ y) (parisiStepOp α₁ v f₂ y)
      (parisiStepOp α₂ v f₂ y)
    have h1 : |parisiStepOp α₁ v f₁ y - parisiStepOp α₁ v f₂ y| ≤
        (parisiCovBound V / 2) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) * δ :=
      abs_parisiStepOp_sub_leGen (parisiCDF_nonnegGen ζ₁ qR)
        (parisiDyadicBackward_lipschitz_one β ζ₁ n m)
        (parisiDyadicBackward_lipschitz_one β ζ₂ n m) (ih hlt.le) y
    have h2 : |parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y| ≤
        (parisiCovBound V / 2) * v * δ := by
      rcases le_total α₁ α₂ with hle | hle
      · have hs := parisiStepOp_alpha_sub_leGen (parisiCDF_nonnegGen ζ₁ qR) hle
          (parisiCDF_le_oneGen ζ₂ qR) hv0 hvV (parisiDyadicBackward_lipschitz_one β ζ₂ n m) y
        have hmo := parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ₁ qR) hle
          (parisiCDF_le_oneGen ζ₂ qR) hv0 hvV (parisiDyadicBackward_lipschitz_one β ζ₂ n m) y
        have hpos : |parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y| =
            parisiStepOp α₂ v f₂ y - parisiStepOp α₁ v f₂ y := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmo)]
        have ha : α₂ - α₁ ≤ δ := (le_abs_self _).trans (by rw [abs_sub_comm]; exact hcdf qR)
        calc |parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y|
            = parisiStepOp α₂ v f₂ y - parisiStepOp α₁ v f₂ y := hpos
          _ ≤ (parisiCovBound V / 2) * (α₂ - α₁) * v := hs
          _ = (parisiCovBound V / 2) * v * (α₂ - α₁) := by ring
          _ ≤ (parisiCovBound V / 2) * v * δ := by gcongr
      · have hs := parisiStepOp_alpha_sub_leGen (parisiCDF_nonnegGen ζ₂ qR) hle
          (parisiCDF_le_oneGen ζ₁ qR) hv0 hvV (parisiDyadicBackward_lipschitz_one β ζ₂ n m) y
        have hmo := parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ₂ qR) hle
          (parisiCDF_le_oneGen ζ₁ qR) hv0 hvV (parisiDyadicBackward_lipschitz_one β ζ₂ n m) y
        have hpos : |parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y| =
            parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y :=
          abs_of_nonneg (sub_nonneg.mpr hmo)
        have ha : α₁ - α₂ ≤ δ := (le_abs_self _).trans (hcdf qR)
        calc |parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y|
            = parisiStepOp α₁ v f₂ y - parisiStepOp α₂ v f₂ y := hpos
          _ ≤ (parisiCovBound V / 2) * (α₁ - α₂) * v := hs
          _ = (parisiCovBound V / 2) * v * (α₁ - α₂) := by ring
          _ ≤ (parisiCovBound V / 2) * v * δ := by gcongr
    have hr_eq : 2 ^ n - (m + 1) = r := by omega
    have hsum : (parisiCovBound V / 2) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) * δ +
        (parisiCovBound V / 2) * v * δ =
        (parisiCovBound V / 2) *
          (pSpinCovDeriv β 1 -
            pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)) * δ := by
      rw [hr_eq, show 2 ^ n - m = r + 1 from hrSucc.symm]
      dsimp only [v, qR, qNext]; ring
    linarith [htri, h1, h2, hsum]

lemma abs_deriv_parisiDyadicBackward_sub_of_sup_cdf_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ₁ ζ₂ : ParisiMeasure) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcdf : ∀ t : ℝ, |parisiCDF ζ₁ t - parisiCDF ζ₂ t| ≤ δ) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    let V := pSpinCovDeriv β 1
    let C := Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1
    ∀ y : ℝ, |deriv (parisiDyadicBackward β ζ₁ n m) y -
        deriv (parisiDyadicBackward β ζ₂ n m) y| ≤ C * δ := by
  let V := pSpinCovDeriv β 1
  let A := parisiCovBound V * (1 + stabB1 V)
  have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have hsb1 : 0 ≤ stabB1 V := stabB1_nonneg V
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have h_gron : ∀ (m : ℕ), m ≤ 2 ^ n → ∀ y : ℝ,
      |deriv (parisiDyadicBackward β ζ₁ n m) y -
          deriv (parisiDyadicBackward β ζ₂ n m) y| ≤
        (Real.exp (A * (pSpinCovDeriv β 1 -
            pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1) * δ := by
    intro m
    induction m with
    | zero =>
      intro _ y
      simp
    | succ m ih =>
      intro hm y
      have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
      have ih' := ih hlt.le
      obtain ⟨hrSucc, hqR0, hqLe, hqNext1, hv0, hvV, hΔV0⟩ := dyadicStep_succ_bounds hβ hlt
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let ΔV := pSpinCovDeriv β 1 - pSpinCovDeriv β qNext
      let f₁ := parisiDyadicBackward β ζ₁ n m
      let f₂ := parisiDyadicBackward β ζ₂ n m
      let α₁ := parisiCDF ζ₁ qR
      let α₂ := parisiCDF ζ₂ qR
      have hf₁b := hasParisiBounds_parisiDyadicBackward hβ ζ₁ n m hlt.le
      have hf₂b := hasParisiBounds_parisiDyadicBackward hβ ζ₂ n m hlt.le
      have hd1 : deriv (parisiDyadicBackward β ζ₁ n (m + 1)) y =
          tiltStep α₁ v f₁ (deriv f₁) y := by
        rw [parisiDyadicBackward_succ_lt β ζ₁ n m hlt,
          (hasDerivAt_parisiStepOp_of_bounds (parisiCDF_nonnegGen ζ₁ qR) hf₁b y).deriv,
          tiltStep_def]
      have hd2 : deriv (parisiDyadicBackward β ζ₂ n (m + 1)) y =
          tiltStep α₂ v f₂ (deriv f₂) y := by
        rw [parisiDyadicBackward_succ_lt β ζ₂ n m hlt,
          (hasDerivAt_parisiStepOp_of_bounds (parisiCDF_nonnegGen ζ₂ qR) hf₂b y).deriv,
          tiltStep_def]
      rw [hd1, hd2]
      have htri1 := abs_sub_le (tiltStep α₁ v f₁ (deriv f₁) y) (tiltStep α₁ v f₁ (deriv f₂) y)
        (tiltStep α₂ v f₂ (deriv f₂) y)
      have htri2 := abs_sub_le (tiltStep α₁ v f₁ (deriv f₂) y) (tiltStep α₁ v f₂ (deriv f₂) y)
        (tiltStep α₂ v f₂ (deriv f₂) y)
      have hf₁_1 : ∀ a b, |f₁ a - f₁ b| ≤ |a - b| := parisiDyadicBackward_lipschitz_one β ζ₁ n m
      have hf₂_1 : ∀ a b, |f₂ a - f₂ b| ≤ |a - b| := parisiDyadicBackward_lipschitz_one β ζ₂ n m
      have hf₁d_cont : Continuous (deriv f₁) :=
        ((contDiff_succ_iff_deriv (n := 2)).mp hf₁b.contDiff).2.2.continuous
      have hf₂d_cont : Continuous (deriv f₂) :=
        ((contDiff_succ_iff_deriv (n := 2)).mp hf₂b.contDiff).2.2.continuous
      have hB1_bd : ∀ z, |deriv f₂ z| ≤ 1 := hf₂b.abs_deriv_le_one
      have hf₂_2_bd : ∀ a b, |deriv f₂ a - deriv f₂ b| ≤ 1 * |a - b| := fun a b ↦
        (hf₂b.deriv_lipschitz_one a b).trans_eq (one_mul _).symm
      let E := (Real.exp (A * ΔV) - 1) * δ
      have hE0 : 0 ≤ E := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hδ
      have h_ih : ∀ z, |deriv f₁ z - deriv f₂ z| ≤ E := fun z ↦ by
        simpa only [E, ΔV, qNext, r, hrSucc] using ih' z
      have h_step1 : |tiltStep α₁ v f₁ (deriv f₁) y - tiltStep α₁ v f₁ (deriv f₂) y| ≤ E :=
        abs_tiltStep_sub_le hf₁_1 hf₁d_cont hf₂d_cont hf₁b.abs_deriv_le_one hB1_bd hE0 h_ih y
      have hf_diff_lip : ∀ a b, |(f₂ a - f₁ a) - (f₂ b - f₁ b)| ≤ E * |a - b| := fun a b ↦ by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun z ↦ f₂ z - f₁ z) (f' := fun z ↦ deriv f₂ z - deriv f₁ z)
          (C := E)
          (fun z _ ↦ ((hf₂b.contDiff.differentiable (by norm_num) z).hasDerivAt.sub
            (hf₁b.contDiff.differentiable (by norm_num) z).hasDerivAt).hasDerivWithinAt)
          (fun z _ ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm]; exact h_ih z)
          convex_univ (mem_univ b) (mem_univ a)
        simpa [Real.norm_eq_abs] using hmvt
      have h_step2 : |tiltStep α₁ v f₁ (deriv f₂) y - tiltStep α₁ v f₂ (deriv f₂) y| ≤
          parisiCovBound V * 1 * E * v :=
        abs_tiltStep_f_sub_le (parisiCDF_nonnegGen ζ₁ qR) (parisiCDF_le_oneGen ζ₁ qR) hv0 hvV
          zero_le_one zero_le_one hE0 hf₁_1 hf₂_1 hf₂_2_bd hB1_bd hf_diff_lip y
      have h_step3 : |tiltStep α₁ v f₂ (deriv f₂) y - tiltStep α₂ v f₂ (deriv f₂) y| ≤
          parisiCovBound V * 1 * δ * v := by
        have h3 := abs_tiltStep_alpha_sub_le (parisiCDF_nonnegGen ζ₁ qR) (parisiCDF_le_oneGen ζ₁ qR)
          (parisiCDF_nonnegGen ζ₂ qR) (parisiCDF_le_oneGen ζ₂ qR) hv0 hvV zero_le_one zero_le_one
          hf₂_1 hf₂_2_bd hB1_bd y
        exact h3.trans (by
          have := hcdf qR
          have := parisiCovBound_nonneg V
          gcongr)
      have h_step3' : |tiltStep α₁ v f₂ (deriv f₂) y - tiltStep α₂ v f₂ (deriv f₂) y| ≤
          A * δ * v := by
        refine h_step3.trans ?_
        have hle : parisiCovBound V * 1 ≤ A := by
          dsimp only [A]; nlinarith [parisiCovBound_nonneg V, stabB1_nonneg V]
        gcongr
      have h_step2' : |tiltStep α₁ v f₁ (deriv f₂) y - tiltStep α₁ v f₂ (deriv f₂) y| ≤
          A * E * v := by
        refine h_step2.trans ?_
        have hle : parisiCovBound V * 1 ≤ A := by
          dsimp only [A]; nlinarith [parisiCovBound_nonneg V, stabB1_nonneg V]
        gcongr
      have hcomb : E + A * E * v + A * δ * v =
          ((1 + A * v) * Real.exp (A * ΔV) - 1) * δ := by
        dsimp only [E]; ring
      have hgron_step : (1 + A * v) * Real.exp (A * ΔV) ≤ Real.exp (A * (ΔV + v)) := by
        have h1 : 1 + A * v ≤ Real.exp (A * v) :=
          Real.add_one_le_exp (A * v) |>.trans_eq' (add_comm _ _)
        calc (1 + A * v) * Real.exp (A * ΔV)
            ≤ Real.exp (A * v) * Real.exp (A * ΔV) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (A * (ΔV + v)) := by rw [← Real.exp_add]; congr 1; ring
      have hΔV_next : ΔV + v = pSpinCovDeriv β 1 -
          pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        rw [show 2 ^ n - (m + 1) = r by omega]
        dsimp only [ΔV, v, qR]; ring
      calc |tiltStep α₁ v f₁ (deriv f₁) y - tiltStep α₂ v f₂ (deriv f₂) y|
          ≤ E + A * E * v + A * δ * v := by linarith [htri1, htri2, h_step1, h_step2', h_step3']
        _ = ((1 + A * v) * Real.exp (A * ΔV) - 1) * δ := hcomb
        _ ≤ (Real.exp (A * (ΔV + v)) - 1) * δ := by gcongr
        _ = (Real.exp (A * (pSpinCovDeriv β 1 -
              pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1) * δ := by
            rw [hΔV_next]
  dsimp only
  intro y
  have h1 := h_gron m hm y
  have hΔV_le : pSpinCovDeriv β 1 -
      pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ V := by
    have := pSpinCovDeriv_nonneg (β := β) (by positivity :
      0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
    dsimp only [V]; linarith
  have hexp_sub : Real.exp (A * (pSpinCovDeriv β 1 -
        pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1 ≤
      Real.exp (A * V) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr (by gcongr)) 1
  dsimp only [A, V] at hexp_sub
  exact h1.trans (mul_le_mul_of_nonneg_right hexp_sub hδ)

end UniformCDFLip

section FirstVarExpansion

private noncomputable def parisiDyadicLinVar (β : ℕ → ℝ) (ζ₀ ζ₁ : ParisiMeasure) (n : ℕ) :
    ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, y =>
    if m < 2 ^ n then
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let f₀ := parisiDyadicBackward β ζ₀ n m
      tiltStep (parisiCDF ζ₀ qR) v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y +
        (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v * (deriv f₀ y) ^ 2
    else parisiDyadicLinVar β ζ₀ ζ₁ n m y

private lemma continuous_and_abs_parisiDyadicLinVar_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ₀ ζ₁ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Continuous (parisiDyadicLinVar β ζ₀ ζ₁ n m) ∧
      ∀ y : ℝ, |parisiDyadicLinVar β ζ₀ ζ₁ n m y| ≤
        (1 / 2 : ℝ) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    rw [hq1, sub_self, mul_zero]
    exact ⟨continuous_zero, fun _ ↦ by simp [parisiDyadicLinVar]⟩
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    obtain ⟨ihc, ihb⟩ := ih hlt.le
    obtain ⟨hrSucc, hqR0, hqLe, hqNext1, hv0, -, -⟩ := dyadicStep_succ_bounds hβ hlt
    let r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let f₀ := parisiDyadicBackward β ζ₀ n m
    have hf₀b := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n m hlt.le
    have hf₀d_cont : Continuous (deriv f₀) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hf₀b.contDiff).2.2.continuous
    let B := (1 / 2 : ℝ) *
      (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
    have hB0 : 0 ≤ B := by
      have hq_le1 : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
      have hsub : 0 ≤ pSpinCovDeriv β 1 -
          pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨by positivity, hq_le1⟩
          ⟨zero_le_one, le_rfl⟩ hq_le1)
      dsimp only [B]; positivity
    have heq_fn : parisiDyadicLinVar β ζ₀ ζ₁ n (m + 1) = fun y ↦
        tiltStep (parisiCDF ζ₀ qR) v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y +
          (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v * (deriv f₀ y) ^ 2 := by
      ext y; simp only [parisiDyadicLinVar, hlt, ↓reduceIte]; rfl
    rw [heq_fn]
    refine ⟨(continuous_tiltStep hf₀b.lipschitz_one ihc ihb).add
      (continuous_const.mul (hf₀d_cont.pow 2)), fun y ↦ ?_⟩
    have h1 := abs_tiltStep_le (α := parisiCDF ζ₀ qR) (v := v)
      hf₀b.lipschitz_one ihc hB0 ihb y
    have hF : |parisiCDF ζ₁ qR - parisiCDF ζ₀ qR| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [parisiCDF_nonnegGen ζ₁ qR, parisiCDF_le_oneGen ζ₀ qR],
        by linarith [parisiCDF_le_oneGen ζ₁ qR, parisiCDF_nonnegGen ζ₀ qR]⟩
    have hd_sq : |(deriv f₀ y) ^ 2| ≤ 1 := by
      rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hf₀b.abs_deriv_le_one y
    have h2 : |(1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v * (deriv f₀ y) ^ 2| ≤
        (1 / 2 : ℝ) * v := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hv0]
      calc (1 / 2 : ℝ) * |parisiCDF ζ₁ qR - parisiCDF ζ₀ qR| * v * |(deriv f₀ y) ^ 2|
          ≤ (1 / 2 : ℝ) * 1 * v * 1 := by gcongr
        _ = (1 / 2 : ℝ) * v := by ring
    have hsum : B + (1 / 2 : ℝ) * v = (1 / 2 : ℝ) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      rw [show 2 ^ n - (m + 1) = r by omega]
      dsimp only [B, v, qR, qNext]
      rw [← hrSucc]; ring
    exact (abs_add_le _ _).trans (by linarith)

private lemma continuous_parisiDyadicLinVar {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Continuous (parisiDyadicLinVar β ζ₀ ζ₁ n m) :=
  (continuous_and_abs_parisiDyadicLinVar_le hβ ζ₀ ζ₁ n m hm).1

private lemma abs_parisiDyadicLinVar_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (y : ℝ) :
    |parisiDyadicLinVar β ζ₀ ζ₁ n m y| ≤
      (1 / 2 : ℝ) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
  (continuous_and_abs_parisiDyadicLinVar_le hβ ζ₀ ζ₁ n m hm).2 y

private lemma parisiDyadicLinVar_eq_sum {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (y : ℝ) :
    parisiDyadicLinVar β ζ₀ ζ₁ n m y =
      ∑ j ∈ Finset.range m,
        let r := 2 ^ n - m + j
        let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
        (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
          parisiTiltPullback β ζ₀ n (2 ^ n - m) j
            (fun z ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) z) ^ 2) y := by
  induction m generalizing y with
  | zero => simp [parisiDyadicLinVar]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r₀ : ℕ := 2 ^ n - 1 - m
    have hr0_succ : r₀ + 1 = 2 ^ n - m := by omega
    have hr0_eq : 2 ^ n - (m + 1) = r₀ := by omega
    let qR₀ : ℝ := (r₀ : ℝ) / (2 : ℝ) ^ n
    let qNext₀ : ℝ := ((r₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v₀ : ℝ := pSpinCovDeriv β qNext₀ - pSpinCovDeriv β qR₀
    let f₀ := parisiDyadicBackward β ζ₀ n m
    have hf₀b := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n m hlt.le
    have hstep_def : parisiDyadicLinVar β ζ₀ ζ₁ n (m + 1) y =
        tiltStep (parisiCDF ζ₀ qR₀) v₀ f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y +
          (1 / 2 : ℝ) * (parisiCDF ζ₁ qR₀ - parisiCDF ζ₀ qR₀) * v₀ * (deriv f₀ y) ^ 2 := by
      simp only [parisiDyadicLinVar, hlt, ↓reduceIte]; rfl
    have hfun_ih : parisiDyadicLinVar β ζ₀ ζ₁ n m = fun z ↦
        ∑ j ∈ Finset.range m,
          let r := 2 ^ n - m + j
          let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
          let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
          let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
          (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiTiltPullback β ζ₀ n (2 ^ n - m) j
              (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z :=
      funext fun z ↦ ih hlt.le z
    have h_tilt_sum : ∀ s : ℕ, s ≤ m →
        Continuous (fun z ↦ ∑ j ∈ Finset.range s,
          let r := 2 ^ n - m + j
          let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
          let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
          let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
          (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiTiltPullback β ζ₀ n (2 ^ n - m) j
              (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z) ∧
        tiltStep (parisiCDF ζ₀ qR₀) v₀ f₀
          (fun z ↦ ∑ j ∈ Finset.range s,
            let r := 2 ^ n - m + j
            let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
            let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
            let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
            (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
              parisiTiltPullback β ζ₀ n (2 ^ n - m) j
                (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z) y =
          ∑ j ∈ Finset.range s,
            let r := 2 ^ n - m + j
            let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
            let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
            let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
            (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
              parisiTiltPullback β ζ₀ n r₀ (j + 1)
                (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) y := by
      intro s
      induction s with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty]
        refine ⟨continuous_zero, ?_⟩
        have h0 := tiltStep_const_mul (α := parisiCDF ζ₀ qR₀) (v := v₀) f₀ 0 (fun _ ↦ 1) y
        simpa [tiltStep_one hf₀b.lipschitz_one y] using h0
      | succ s ihs =>
        intro hs
        obtain ⟨hc_s, heq_s⟩ := ihs (Nat.le_of_succ_le hs)
        let rS := 2 ^ n - m + s
        have hrS_le : 2 ^ n - (rS + 1) ≤ 2 ^ n := Nat.sub_le _ _
        have hS_b := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n (2 ^ n - (rS + 1)) hrS_le
        have hS_dc : Continuous (fun w ↦
            (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rS + 1))) w) ^ 2) :=
          (((contDiff_succ_iff_deriv (n := 2)).mp hS_b.contDiff).2.2.continuous).pow 2
        have hS_db : ∀ w, |(deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rS + 1))) w) ^ 2| ≤ 1 :=
          fun w ↦ by rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hS_b.abs_deriv_le_one w
        let pbS := parisiTiltPullback β ζ₀ n (2 ^ n - m) s
          (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rS + 1))) w) ^ 2)
        have hpbS_c : Continuous pbS :=
          continuous_parisiTiltPullback β ζ₀ n (2 ^ n - m) s hS_dc zero_le_one hS_db
        have hpbS_b : ∀ w, |pbS w| ≤ 1 :=
          abs_parisiTiltPullback_le β ζ₀ n (2 ^ n - m) s hS_dc zero_le_one hS_db
        let qRS : ℝ := (rS : ℝ) / (2 : ℝ) ^ n
        let qNextS : ℝ := ((rS + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let cS : ℝ := (1 / 2 : ℝ) * (parisiCDF ζ₁ qRS - parisiCDF ζ₀ qRS) *
          (pSpinCovDeriv β qNextS - pSpinCovDeriv β qRS)
        let Bsum : ℝ := ∑ j ∈ Finset.range s,
          |(1 / 2 : ℝ) * (parisiCDF ζ₁ (((2 ^ n - m + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₀ (((2 ^ n - m + j : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
            (pSpinCovDeriv β (((2 ^ n - m + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((2 ^ n - m + j : ℕ) : ℝ) / (2 : ℝ) ^ n))|
        have hb_s : ∀ z, |∑ j ∈ Finset.range s,
            let r := 2 ^ n - m + j
            let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
            let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
            let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
            (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
              parisiTiltPullback β ζ₀ n (2 ^ n - m) j
                (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z| ≤
            Bsum := fun z ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          let rJ := 2 ^ n - m + j
          have hJb := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n
            (2 ^ n - (rJ + 1)) (Nat.sub_le _ _)
          have hJdc : Continuous (fun w ↦
              (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rJ + 1))) w) ^ 2) :=
            (((contDiff_succ_iff_deriv (n := 2)).mp hJb.contDiff).2.2.continuous).pow 2
          have hJdb : ∀ w, |(deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rJ + 1))) w) ^ 2| ≤ 1 :=
            fun w ↦ by rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hJb.abs_deriv_le_one w
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_parisiTiltPullback_le β ζ₀ n (2 ^ n - m) j hJdc zero_le_one hJdb z)
        have hc_single : Continuous (fun z ↦ cS * pbS z) := continuous_const.mul hpbS_c
        have hb_single : ∀ z, |cS * pbS z| ≤ |cS| := fun z ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hpbS_b z)
        have hsum_add : (fun z ↦ ∑ j ∈ Finset.range (s + 1),
            let r := 2 ^ n - m + j
            let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
            let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
            let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
            (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
              parisiTiltPullback β ζ₀ n (2 ^ n - m) j
                (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z) =
            fun z ↦ (∑ j ∈ Finset.range s,
              let r := 2 ^ n - m + j
              let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
              let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
              let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
              (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
                parisiTiltPullback β ζ₀ n (2 ^ n - m) j
                  (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) w) ^ 2) z) +
              cS * pbS z := by
          ext z; exact Finset.sum_range_succ _ s
        refine ⟨by rw [hsum_add]; exact hc_s.add hc_single, ?_⟩
        rw [hsum_add, tiltStep_add hf₀b.lipschitz_one hc_s hc_single hb_s hb_single y,
          heq_s, tiltStep_const_mul, Finset.sum_range_succ]
        congr 1
        dsimp only [cS, pbS]
        congr 1
        have hpull : tiltStep (parisiCDF ζ₀ qR₀) v₀ (parisiDyadicBackward β ζ₀ n m)
            (parisiTiltPullback β ζ₀ n (2 ^ n - m) s
              (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (rS + 1))) w) ^ 2)) y =
            parisiTiltPullback β ζ₀ n r₀ (s + 1)
              (fun w ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (2 ^ n - m + s + 1))) w) ^ 2)
              y := by
          dsimp only [qR₀, v₀, qNext₀, rS]
          rw [parisiTiltPullback_succ_left, hr0_succ, show 2 ^ n - (2 ^ n - m) = m by omega]
        exact hpull
    rw [hstep_def, hfun_ih, (h_tilt_sum m le_rfl).2, hr0_eq, Finset.sum_range_succ']
    have h0 : (1 / 2 : ℝ) * (parisiCDF ζ₁ qR₀ - parisiCDF ζ₀ qR₀) * v₀ * (deriv f₀ y) ^ 2 =
        (1 / 2 : ℝ) * (parisiCDF ζ₁ ((r₀ : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₀ ((r₀ : ℝ) / (2 : ℝ) ^ n)) *
          (pSpinCovDeriv β (((r₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r₀ : ℝ) / (2 : ℝ) ^ n)) *
          parisiTiltPullback β ζ₀ n r₀ 0
            (fun z ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r₀ + 1))) z) ^ 2) y := by
      simp only [parisiTiltPullback_zero, show 2 ^ n - (r₀ + 1) = m by omega]; rfl
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [show 2 ^ n - m + j = r₀ + (j + 1) by omega]

private lemma abs_parisiDyadicBackward_convexComb_firstVar {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ₀ ζ₁ : ParisiMeasure)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hab : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1) (n m : ℕ) (hm : m ≤ 2 ^ n)
    (y : ℝ) :
    let ζ_ε := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    let V := pSpinCovDeriv β 1
    let C₁ := parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1) ^ 2 +
      parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1)
    let M_max := 3 * Real.exp (3 * parisiCovBound V * V) - 1
    let C₂ := ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V + parisiMomConst V 1) *
      Real.sqrt (pSpinCovSecondDeriv β 1)
    |(parisiDyadicBackward β ζ_ε n m y - parisiDyadicBackward β ζ₀ n m y) -
        ε * parisiDyadicLinVar β ζ₀ ζ₁ n m y| ≤
      (C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n)) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  dsimp only
  let ζ_ε := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  let V := pSpinCovDeriv β 1
  let L_d := Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1
  let C₁ := parisiCovBound V * L_d ^ 2 + parisiCovBound V * L_d
  let M_max := 3 * Real.exp (3 * parisiCovBound V * V) - 1
  let C₂ := ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V + parisiMomConst V 1) *
    Real.sqrt (pSpinCovSecondDeriv β 1)
  have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have hsb1 : 0 ≤ stabB1 V := stabB1_nonneg V
  have hLd0 : 0 ≤ L_d :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hcb0 (by linarith)) hV0))
  have hC1_0 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hMmax0 : 0 ≤ M_max := by
    have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
      Real.one_le_exp (by positivity)
    dsimp only [M_max]; linarith
  have hC2_0 : 0 ≤ C₂ := by
    have hmom0 := parisiMomConst_nonneg V 1
    dsimp only [C₂]; positivity
  have ha_real : (ENNReal.ofReal (1 - ε)).toReal = 1 - ε := ENNReal.toReal_ofReal (by linarith)
  have hb_real : (ENNReal.ofReal ε).toReal = ε := ENNReal.toReal_ofReal hε0
  have hcdf_eq : ∀ t : ℝ, parisiCDF ζ_ε t - parisiCDF ζ₀ t =
      ε * (parisiCDF ζ₁ t - parisiCDF ζ₀ t) := fun t ↦ by
    dsimp only [ζ_ε]; rw [parisiCDF_convexCombGen, ha_real, hb_real]; ring
  have hcdf_bd : ∀ t : ℝ, |parisiCDF ζ_ε t - parisiCDF ζ₀ t| ≤ ε := fun t ↦ by
    rw [hcdf_eq t, abs_mul, abs_of_nonneg hε0]
    have hF : |parisiCDF ζ₁ t - parisiCDF ζ₀ t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [parisiCDF_nonnegGen ζ₁ t, parisiCDF_le_oneGen ζ₀ t],
        by linarith [parisiCDF_le_oneGen ζ₁ t, parisiCDF_nonnegGen ζ₀ t]⟩
    exact mul_le_of_le_one_right hε0 hF
  induction m generalizing y with
  | zero => simp [parisiDyadicLinVar]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α₀ := parisiCDF ζ₀ qR
    let α₁ := parisiCDF ζ₁ qR
    let α_ε := parisiCDF ζ_ε qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    obtain ⟨hqR0, hqLe, hqNext1, hv0, hvV, -⟩ :=
      dyadicStep_v_bounds hβ (by omega : r + 1 ≤ 2 ^ n)
    let f₀ := parisiDyadicBackward β ζ₀ n m
    let f_ε := parisiDyadicBackward β ζ_ε n m
    let φ : ℝ → ℝ := fun z ↦ f_ε z - f₀ z
    have hf₀b_raw := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n m hlt.le
    have hΔV_le : pSpinCovDeriv β 1 -
        pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ V := by
      have := pSpinCovDeriv_nonneg (β := β) (by positivity :
        0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
      dsimp only [V]; linarith
    have hf₀b : HasParisiBounds M_max f₀ :=
      ⟨hf₀b_raw.contDiff, hf₀b_raw.abs_deriv_le_one, hf₀b_raw.deriv2_nonneg,
        hf₀b_raw.deriv2_le_one_sub_sq, fun z ↦ (hf₀b_raw.abs_deriv3_le z).trans (by
          dsimp only [M_max]; gcongr)⟩
    have hf_εb := hasParisiBounds_parisiDyadicBackward hβ ζ_ε n m hlt.le
    have hφ_b : ∀ z, |φ z| ≤ (parisiCovBound V / 2) * V * ε := fun z ↦
      (abs_parisiDyadicBackward_sub_of_sup_cdf_le hβ ζ_ε ζ₀ hε0 hcdf_bd n m hlt.le z).trans (by
        have h1 := hΔV_le
        gcongr)
    have hφ_deriv_bd : ∀ z, |deriv φ z| ≤ L_d * ε := fun z ↦ by
      have hd_eq : deriv φ z = deriv f_ε z - deriv f₀ z :=
        deriv_sub (hf_εb.contDiff.differentiable (by decide) z)
          (hf₀b.contDiff.differentiable (by decide) z)
      rw [hd_eq]
      exact abs_deriv_parisiDyadicBackward_sub_of_sup_cdf_le hβ ζ_ε ζ₀ hε0 hcdf_bd n m hlt.le z
    have hφ_lip : ∀ a b, |φ a - φ b| ≤ (L_d * ε) * |a - b| := fun a b ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun z ↦ deriv f_ε z - deriv f₀ z) (C := L_d * ε)
        (fun z _ ↦ ((hf_εb.contDiff.differentiable (by decide) z).hasDerivAt.fun_sub
          (hf₀b.contDiff.differentiable (by decide) z).hasDerivAt).hasDerivWithinAt)
        (fun z _ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_deriv_parisiDyadicBackward_sub_of_sup_cdf_le hβ ζ_ε ζ₀ hε0 hcdf_bd
            n m hlt.le z)
        convex_univ (mem_univ b) (mem_univ a)
      simpa [Real.norm_eq_abs] using hmvt
    have hf_add : ∀ a b, |(f₀ a + φ a) - (f₀ b + φ b)| ≤ |a - b| := fun a b ↦ by
      simp only [φ, add_sub_cancel]; exact hf_εb.lipschitz_one a b
    have h_term1 : |parisiStepOp α_ε v f_ε y - parisiStepOp α_ε v f₀ y -
        tiltStep α_ε v f₀ φ y| ≤ parisiCovBound V * L_d ^ 2 * ε ^ 2 * v := by
      have h1 := abs_parisiStepOp_add_sub_tiltStep (parisiCDF_nonnegGen ζ_ε qR)
        (parisiCDF_le_oneGen ζ_ε qR) hv0 hvV (by positivity) (mul_nonneg hLd0 hε0)
        hf₀b.lipschitz_one hf_add hφ_b hφ_lip y
      have heq_fε : (fun z ↦ f₀ z + φ z) = f_ε := funext fun z ↦ by dsimp only [φ]; ring
      rw [heq_fε] at h1
      exact h1.trans_eq (by ring)
    have h_term2 : |tiltStep α_ε v f₀ φ y - tiltStep α₀ v f₀ φ y| ≤
        parisiCovBound V * L_d * ε ^ 2 * v := by
      have h2 := abs_tiltStep_alpha_sub_le (parisiCDF_nonnegGen ζ_ε qR) (parisiCDF_le_oneGen ζ_ε qR)
        (parisiCDF_nonnegGen ζ₀ qR) (parisiCDF_le_oneGen ζ₀ qR) hv0 hvV (mul_nonneg hLd0 hε0)
        (by positivity) hf₀b.lipschitz_one hφ_lip hφ_b y
      calc |tiltStep α_ε v f₀ φ y - tiltStep α₀ v f₀ φ y|
          ≤ parisiCovBound V * (L_d * ε) * |α_ε - α₀| * v := h2
        _ ≤ parisiCovBound V * (L_d * ε) * ε * v := by gcongr; exact hcdf_bd qR
        _ = parisiCovBound V * L_d * ε ^ 2 * v := by ring
    let B_ih := (C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n)) *
      (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))
    have hB_ih0 : 0 ≤ B_ih := by
      have h2 := pSpinCovSecondDeriv_nonneg (β := β) zero_le_one
      have hq_le1 : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
      have hsub : 0 ≤ pSpinCovDeriv β 1 -
          pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨by positivity, hq_le1⟩
          ⟨zero_le_one, le_rfl⟩ hq_le1)
      dsimp only [B_ih]; positivity
    let ψ : ℝ → ℝ := fun z ↦ φ z - ε * parisiDyadicLinVar β ζ₀ ζ₁ n m z
    have hψ_c : Continuous ψ :=
      ((hf_εb.contDiff.continuous.sub hf₀b.contDiff.continuous).sub
        (continuous_const.mul (continuous_parisiDyadicLinVar hβ ζ₀ ζ₁ n m hlt.le)))
    have hψ_b : ∀ z, |ψ z| ≤ B_ih := fun z ↦ by simpa only [ψ, φ] using ih hlt.le z
    have h_term3 : |tiltStep α₀ v f₀ φ y -
        ε * tiltStep α₀ v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y| ≤ B_ih := by
      have hsub := tiltStep_sub (α := α₀) (v := v) (φ₁ := φ)
        (φ₂ := fun z ↦ ε * parisiDyadicLinVar β ζ₀ ζ₁ n m z) hf₀b.lipschitz_one
        (hf_εb.contDiff.continuous.sub hf₀b.contDiff.continuous)
        (continuous_const.mul (continuous_parisiDyadicLinVar hβ ζ₀ ζ₁ n m hlt.le))
        hφ_b (B₂ := ε * ((1 / 2 : ℝ) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))))
        (fun z ↦ by
          rw [abs_mul, abs_of_nonneg hε0]
          exact mul_le_mul_of_nonneg_left
            (abs_parisiDyadicLinVar_le hβ ζ₀ ζ₁ n m hlt.le z) hε0) y
      have hcm := tiltStep_const_mul (α := α₀) (v := v) f₀ ε (parisiDyadicLinVar β ζ₀ ζ₁ n m) y
      have heq_sub : (fun z ↦ φ z - ε * parisiDyadicLinVar β ζ₀ ζ₁ n m z) = ψ := rfl
      rw [← hcm, ← hsub, heq_sub]
      exact abs_tiltStep_le hf₀b.lipschitz_one hψ_c hB_ih0 hψ_b y
    have hv_step : v ≤ pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) := by
      have h1 := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hqR0 hqLe hqNext1
      have hd : qNext - qR = 1 / (2 : ℝ) ^ n := by dsimp only [qR, qNext]; push_cast; ring
      rw [hd] at h1; exact h1
    have hsqrt_v : Real.sqrt v ≤ Real.sqrt (pSpinCovSecondDeriv β 1) *
        Real.sqrt (1 / (2 : ℝ) ^ n) := by
      calc Real.sqrt v ≤ Real.sqrt (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) :=
            Real.sqrt_le_sqrt hv_step
        _ = Real.sqrt (pSpinCovSecondDeriv β 1) * Real.sqrt (1 / (2 : ℝ) ^ n) :=
            Real.sqrt_mul (pSpinCovSecondDeriv_nonneg zero_le_one) _
    have h_term4 : |parisiStepOp α_ε v f₀ y - parisiStepOp α₀ v f₀ y -
        (1 / 2 : ℝ) * (α_ε - α₀) * v * (deriv f₀ y) ^ 2| ≤
        C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n) * v := by
      have h4 := abs_parisiStepOp_alpha_approx (parisiCDF_nonnegGen ζ_ε qR)
        (parisiCDF_le_oneGen ζ_ε qR) (parisiCDF_nonnegGen ζ₀ qR) (parisiCDF_le_oneGen ζ₀ qR)
        hv0 hvV hMmax0 hf₀b y
      refine h4.trans ?_
      have hcd := hcdf_bd qR
      have hmom0 := parisiMomConst_nonneg V 1
      calc ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V + parisiMomConst V 1) *
            |α_ε - α₀| * (v * Real.sqrt v)
          ≤ ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V + parisiMomConst V 1) *
              ε * (v * (Real.sqrt (pSpinCovSecondDeriv β 1) * Real.sqrt (1 / (2 : ℝ) ^ n))) := by
            gcongr
        _ = C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n) * v := by dsimp only [C₂]; ring
    have hbw1 : parisiDyadicBackward β ζ_ε n (m + 1) y = parisiStepOp α_ε v f_ε y := by
      rw [parisiDyadicBackward_succ_lt β ζ_ε n m hlt]
    have hbw0 : parisiDyadicBackward β ζ₀ n (m + 1) y = parisiStepOp α₀ v f₀ y := by
      rw [parisiDyadicBackward_succ_lt β ζ₀ n m hlt]
    have hlin_s : parisiDyadicLinVar β ζ₀ ζ₁ n (m + 1) y =
        tiltStep α₀ v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y +
          (1 / 2 : ℝ) * (α₁ - α₀) * v * (deriv f₀ y) ^ 2 := by
      simp only [parisiDyadicLinVar, hlt, ↓reduceIte]; rfl
    have hα_diff : α_ε - α₀ = ε * (α₁ - α₀) := hcdf_eq qR
    have hrhs : B_ih + (parisiCovBound V * L_d ^ 2 * ε ^ 2 * v +
          parisiCovBound V * L_d * ε ^ 2 * v + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n) * v) =
        (C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n)) *
          (pSpinCovDeriv β 1 -
            pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      rw [show 2 ^ n - (m + 1) = r by omega]
      dsimp only [B_ih, C₁, v, qR, qNext]
      rw [← hrSucc]; ring
    calc |parisiDyadicBackward β ζ_ε n (m + 1) y - parisiDyadicBackward β ζ₀ n (m + 1) y -
          ε * parisiDyadicLinVar β ζ₀ ζ₁ n (m + 1) y|
        = |((parisiStepOp α_ε v f_ε y - parisiStepOp α_ε v f₀ y - tiltStep α_ε v f₀ φ y) +
              (tiltStep α_ε v f₀ φ y - tiltStep α₀ v f₀ φ y)) +
            ((tiltStep α₀ v f₀ φ y -
                ε * tiltStep α₀ v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y) +
              (parisiStepOp α_ε v f₀ y - parisiStepOp α₀ v f₀ y -
                (1 / 2 : ℝ) * (α_ε - α₀) * v * (deriv f₀ y) ^ 2))| := by
          congr 1; rw [hbw1, hbw0, hlin_s, hα_diff]; ring
      _ ≤ |(parisiStepOp α_ε v f_ε y - parisiStepOp α_ε v f₀ y - tiltStep α_ε v f₀ φ y) +
              (tiltStep α_ε v f₀ φ y - tiltStep α₀ v f₀ φ y)| +
            |(tiltStep α₀ v f₀ φ y -
                ε * tiltStep α₀ v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y) +
              (parisiStepOp α_ε v f₀ y - parisiStepOp α₀ v f₀ y -
                (1 / 2 : ℝ) * (α_ε - α₀) * v * (deriv f₀ y) ^ 2)| := abs_add_le _ _
      _ ≤ (|parisiStepOp α_ε v f_ε y - parisiStepOp α_ε v f₀ y - tiltStep α_ε v f₀ φ y| +
              |tiltStep α_ε v f₀ φ y - tiltStep α₀ v f₀ φ y|) +
            (|tiltStep α₀ v f₀ φ y -
                ε * tiltStep α₀ v f₀ (parisiDyadicLinVar β ζ₀ ζ₁ n m) y| +
              |parisiStepOp α_ε v f₀ y - parisiStepOp α₀ v f₀ y -
                (1 / 2 : ℝ) * (α_ε - α₀) * v * (deriv f₀ y) ^ 2|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n)) *
            (pSpinCovDeriv β 1 -
              pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
          linarith [h_term1, h_term2, h_term3, h_term4, hrhs]

private lemma parisiTiltExpect_abs_le {α v V : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiTiltExpect α v f x (fun z ↦ |z|) ≤ parisiMomConst V 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hzpos := parisiTiltZ_pos (α := α) (v := v) hf x
  have hden : (parisiTiltZ α v f x)⁻¹ ≤ Real.exp (Real.sqrt V - α * f x) := by
    rw [inv_le_iff_one_le_mul₀ hzpos]
    have hlow := parisiTiltZ_ge_exp_sub hα0 hα1 hv0 hvV hf x
    calc (1 : ℝ) = Real.exp (Real.sqrt V - α * f x) * Real.exp (α * f x - Real.sqrt V) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (Real.sqrt V - α * f x) * parisiTiltZ α v f x :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hint1 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * |z|) γ :=
    integrable_exp_alpha_step_mul_pow hf x continuous_abs.aestronglyMeasurable
      (C := 1) (k := 1) fun z ↦ by
        rw [pow_one, abs_abs, one_mul]
        exact le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
  have hint2 : Integrable (fun z ↦
      Real.exp (α * f x) * (Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1))) γ :=
    (((integrable_exp_mul_abs_gaussianReal (Real.sqrt V)).add
      (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V) 1)).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)).const_mul (Real.exp (α * f x))
  have hnum : ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ ≤
      Real.exp (α * f x) * ∫ z, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono hint1 hint2 fun z ↦ ?_
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hsq : Real.sqrt v ≤ Real.sqrt V := Real.sqrt_le_sqrt hvV
    have hexp_pt : Real.exp (α * f (x + z * Real.sqrt v)) ≤
        Real.exp (α * f x) * Real.exp (Real.sqrt V * |z|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hab : α * (f (x + z * Real.sqrt v) - f x) ≤ Real.sqrt V * |z| := by
        calc α * (f (x + z * Real.sqrt v) - f x)
            ≤ α * |f (x + z * Real.sqrt v) - f x| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hα0
          _ ≤ 1 * (|z| * Real.sqrt V) := by
              gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg z))
          _ = Real.sqrt V * |z| := by ring
      linarith
    have hz1 : |z| ≤ 1 + |z| ^ 1 := by rw [pow_one]; linarith
    calc Real.exp (α * f (x + z * Real.sqrt v)) * |z|
        ≤ (Real.exp (α * f x) * Real.exp (Real.sqrt V * |z|)) * (1 + |z| ^ 1) :=
          mul_le_mul hexp_pt hz1 (abs_nonneg z) (by positivity)
      _ = Real.exp (α * f x) * (Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1)) := by ring
  rw [parisiTiltExpect_def, parisiMomConst_def]
  have hprod : (parisiTiltZ α v f x)⁻¹ *
        ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ ≤
      Real.exp (Real.sqrt V - α * f x) *
        (Real.exp (α * f x) * ∫ z, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1) ∂γ) :=
    mul_le_mul hden hnum (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg z))
      (Real.exp_pos _).le
  refine hprod.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma abs_tiltStep_sq_deriv_sub_le {α v V : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ} {M : ℝ} (hf : HasParisiBounds M f) (x : ℝ) :
    |tiltStep α v f (fun y ↦ (deriv f y) ^ 2) x - (deriv f x) ^ 2| ≤
      2 * parisiMomConst V 1 * Real.sqrt v := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
  have hsq_cont : Continuous (fun y ↦ (deriv f y) ^ 2) := hf1_cont.pow 2
  have hsq_bd : ∀ y, |(deriv f y) ^ 2| ≤ 1 := fun y ↦ by
    rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hf.abs_deriv_le_one y
  have h_sub : tiltStep α v f (fun y ↦ (deriv f y) ^ 2) x - (deriv f x) ^ 2 =
      tiltStep α v f (fun y ↦ (deriv f y) ^ 2 - (deriv f x) ^ 2) x := by
    rw [tiltStep_sub hf.lipschitz_one hsq_cont continuous_const hsq_bd
      (fun _ ↦ by rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hf.abs_deriv_le_one x) x,
      show (fun _ : ℝ ↦ (deriv f x) ^ 2) = fun _ ↦ (deriv f x) ^ 2 * 1 by ext _; ring,
      tiltStep_const_mul, tiltStep_one hf.lipschitz_one x, mul_one]
  rw [h_sub, tiltStep_def, parisiTiltExpect_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le)]
  have h_m : AEStronglyMeasurable (fun z ↦ (deriv f (x + z * Real.sqrt v)) ^ 2 -
      (deriv f x) ^ 2) γ :=
    ((hf1_cont.comp (continuous_const.add
      (continuous_id.mul continuous_const))).pow 2 |>.sub continuous_const).aestronglyMeasurable
  have hint_diff : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) *
      ((deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2)) γ :=
    integrable_exp_alpha_step_mul_pow hf.lipschitz_one x h_m (C := 2) (k := 0) fun z ↦ by
      simp only [pow_zero]
      exact (abs_sub _ _).trans (by linarith [hsq_bd (x + z * Real.sqrt v), hsq_bd x])
  have hint_rhs : Integrable (fun z ↦
      (2 * Real.sqrt v) * (Real.exp (α * f (x + z * Real.sqrt v)) * |z|)) γ :=
    (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf.lipschitz_one x
      continuous_abs.aestronglyMeasurable (C := 1) (k := 1) fun z ↦ by
        rw [pow_one, abs_abs, one_mul]
        exact le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)).const_mul
      (2 * Real.sqrt v)
  have h_int_bd : |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
        ((deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2) ∂γ| ≤
      2 * Real.sqrt v * ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono hint_diff.abs hint_rhs fun z ↦ ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq_lip : |(deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2| ≤
        2 * Real.sqrt v * |z| := by
      rw [show (deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2 =
        (deriv f (x + z * Real.sqrt v) + deriv f x) *
          (deriv f (x + z * Real.sqrt v) - deriv f x) by ring, abs_mul]
      have hd := hf.deriv_lipschitz_one (x + z * Real.sqrt v) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
      calc |deriv f (x + z * Real.sqrt v) + deriv f x| *
            |deriv f (x + z * Real.sqrt v) - deriv f x|
          ≤ 2 * (|z| * Real.sqrt v) := mul_le_mul ((abs_add_le _ _).trans (by
              linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v), hf.abs_deriv_le_one x]))
            hd (abs_nonneg _) zero_le_two
        _ = 2 * Real.sqrt v * |z| := by ring
    calc Real.exp (α * f (x + z * Real.sqrt v)) *
          |(deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2|
        ≤ Real.exp (α * f (x + z * Real.sqrt v)) * (2 * Real.sqrt v * |z|) :=
          mul_le_mul_of_nonneg_left hsq_lip (Real.exp_pos _).le
      _ = 2 * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) * |z|) := by ring
  have hm := parisiTiltExpect_abs_le hα0 hα1 hv0 hvV hf.lipschitz_one x
  rw [parisiTiltExpect_def] at hm
  calc (parisiTiltZ α v f x)⁻¹ *
        |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
          ((deriv f (x + z * Real.sqrt v)) ^ 2 - (deriv f x) ^ 2) ∂γ|
      ≤ (parisiTiltZ α v f x)⁻¹ *
          (2 * Real.sqrt v * ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ) :=
        mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le)
    _ = 2 * Real.sqrt v * ((parisiTiltZ α v f x)⁻¹ *
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ) := by ring
    _ ≤ 2 * Real.sqrt v * parisiMomConst V 1 :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 2 * parisiMomConst V 1 * Real.sqrt v := by ring

lemma abs_parisiDyadicInit_convexComb_firstVar {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ₀ ζ₁ : ParisiMeasure)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hab : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1) (n : ℕ) (h : ℝ) :
    let ζ_ε := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    let V := pSpinCovDeriv β 1
    let C₁ := (parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1) ^ 2 +
      parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1)) * V
    let M_max := 3 * Real.exp (3 * parisiCovBound V * V) - 1
    let C₂ := ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V +
        2 * parisiMomConst V 1) * Real.sqrt (pSpinCovSecondDeriv β 1) * V
    |(parisiDyadicInit β ζ_ε n h - parisiDyadicInit β ζ₀ n h) -
        ε * (1 / 2 : ℝ) * ∑ r ∈ Finset.range (2 ^ n),
          (parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
            parisiPullbackGradSq β ζ₀ n (r + 1) h| ≤
      C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ n) := by
  let ζ_ε := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  let V := pSpinCovDeriv β 1
  have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  have h1 := abs_parisiDyadicBackward_convexComb_firstVar hβ ζ₀ ζ₁ hε0 hε1 hab n (2 ^ n) le_rfl h
  dsimp only at h1
  rw [Nat.sub_self, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero] at h1
  have hlin_sum := parisiDyadicLinVar_eq_sum hβ ζ₀ ζ₁ n (2 ^ n) le_rfl h
  rw [Nat.sub_self] at hlin_sum
  simp only [Nat.zero_add] at hlin_sum
  let S_pb : ℝ := ∑ r ∈ Finset.range (2 ^ n),
    (parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
      (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
      parisiPullbackGradSq β ζ₀ n (r + 1) h
  have hS_diff : |parisiDyadicLinVar β ζ₀ ζ₁ n (2 ^ n) h - (1 / 2 : ℝ) * S_pb| ≤
      parisiMomConst V 1 * Real.sqrt (pSpinCovSecondDeriv β 1) * V *
        Real.sqrt (1 / (2 : ℝ) ^ n) := by
    rw [hlin_sum]
    dsimp only [S_pb]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.range (2 ^ n),
        |(1 / 2 : ℝ) * (parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
            parisiTiltPullback β ζ₀ n 0 r
              (fun z ↦ (deriv (parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))) z) ^ 2) h -
          (1 / 2 : ℝ) *
            ((parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
              (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
              parisiPullbackGradSq β ζ₀ n (r + 1) h)| ≤
          (parisiMomConst V 1 * Real.sqrt (pSpinCovSecondDeriv β 1) *
            Real.sqrt (1 / (2 : ℝ) ^ n)) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) := by
      intro r hr
      have hr_lt := Finset.mem_range.mp hr
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let f := parisiDyadicBackward β ζ₀ n (2 ^ n - (r + 1))
      obtain ⟨hqR0, hqLe, hqNext1, hv0, hvV, -⟩ := dyadicStep_v_bounds hβ hr_lt
      have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ₀ n (2 ^ n - (r + 1)) (Nat.sub_le _ _)
      have hpb_eq : parisiPullbackGradSq β ζ₀ n (r + 1) h =
          parisiTiltPullback β ζ₀ n 0 r (tiltStep (parisiCDF ζ₀ qR) v f
            (fun y ↦ (deriv f y) ^ 2)) h := by
        rw [parisiPullbackGradSq_def, parisiTiltPullback_succ_right, Nat.zero_add]
      have hf1_cont : Continuous (deriv f) :=
        ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
      have hfc1 : Continuous (fun y ↦ (deriv f y) ^ 2) := hf1_cont.pow 2
      have hfb1 : ∀ y, |(deriv f y) ^ 2| ≤ 1 := fun y ↦ by
        rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hfb.abs_deriv_le_one y
      have hfc2 : Continuous (tiltStep (parisiCDF ζ₀ qR) v f (fun y ↦ (deriv f y) ^ 2)) :=
        continuous_tiltStep hfb.lipschitz_one hfc1 hfb1
      have hfb2 : ∀ y, |tiltStep (parisiCDF ζ₀ qR) v f (fun y ↦ (deriv f y) ^ 2) y| ≤ 1 :=
        fun y ↦ abs_tiltStep_le hfb.lipschitz_one hfc1 zero_le_one hfb1 y
      have h_pb_diff : |parisiTiltPullback β ζ₀ n 0 r (fun y ↦ (deriv f y) ^ 2) h -
          parisiPullbackGradSq β ζ₀ n (r + 1) h| ≤ 2 * parisiMomConst V 1 * Real.sqrt v := by
        rw [hpb_eq, ← parisiTiltPullback_sub β ζ₀ n 0 r hfc1 hfc2 zero_le_one zero_le_one
          hfb1 hfb2 h]
        refine abs_parisiTiltPullback_le β ζ₀ n 0 r (hfc1.sub hfc2)
          (by have := parisiMomConst_nonneg V 1; positivity) (fun y ↦ ?_) h
        change |(deriv f y) ^ 2 -
          tiltStep (parisiCDF ζ₀ qR) v f (fun y ↦ (deriv f y) ^ 2) y| ≤ _
        rw [abs_sub_comm]
        exact abs_tiltStep_sq_deriv_sub_le (parisiCDF_nonnegGen ζ₀ qR) (parisiCDF_le_oneGen ζ₀ qR)
          hv0 hvV hfb y
      have hv_step : v ≤ pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) := by
        have h2 := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hqR0 hqLe hqNext1
        have hd : qNext - qR = 1 / (2 : ℝ) ^ n := by dsimp only [qR, qNext]; push_cast; ring
        rw [hd] at h2; exact h2
      have hsqrt_v : Real.sqrt v ≤ Real.sqrt (pSpinCovSecondDeriv β 1) *
          Real.sqrt (1 / (2 : ℝ) ^ n) :=
        (Real.sqrt_le_sqrt hv_step).trans_eq
          (Real.sqrt_mul (pSpinCovSecondDeriv_nonneg zero_le_one) _)
      have hF : |parisiCDF ζ₁ qR - parisiCDF ζ₀ qR| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [parisiCDF_nonnegGen ζ₁ qR, parisiCDF_le_oneGen ζ₀ qR],
          by linarith [parisiCDF_le_oneGen ζ₁ qR, parisiCDF_nonnegGen ζ₀ qR]⟩
      have hfactor : (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiTiltPullback β ζ₀ n 0 r (fun z ↦ (deriv f z) ^ 2) h -
          (1 / 2 : ℝ) * ((parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiPullbackGradSq β ζ₀ n (r + 1) h) =
          (1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            (parisiTiltPullback β ζ₀ n 0 r (fun z ↦ (deriv f z) ^ 2) h -
              parisiPullbackGradSq β ζ₀ n (r + 1) h) := by ring
      change |(1 / 2 : ℝ) * (parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiTiltPullback β ζ₀ n 0 r (fun z ↦ (deriv f z) ^ 2) h -
          (1 / 2 : ℝ) * ((parisiCDF ζ₁ qR - parisiCDF ζ₀ qR) * v *
            parisiPullbackGradSq β ζ₀ n (r + 1) h)| ≤ _
      rw [hfactor, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hv0]
      have hmom0 := parisiMomConst_nonneg V 1
      calc (1 / 2 : ℝ) * |parisiCDF ζ₁ qR - parisiCDF ζ₀ qR| * v *
            |parisiTiltPullback β ζ₀ n 0 r (fun z ↦ (deriv f z) ^ 2) h -
              parisiPullbackGradSq β ζ₀ n (r + 1) h|
          ≤ (1 / 2 : ℝ) * 1 * v * (2 * parisiMomConst V 1 * Real.sqrt v) := by gcongr
        _ ≤ (1 / 2 : ℝ) * 1 * v *
              (2 * parisiMomConst V 1 * (Real.sqrt (pSpinCovSecondDeriv β 1) *
                Real.sqrt (1 / (2 : ℝ) ^ n))) := by gcongr
        _ = (parisiMomConst V 1 * Real.sqrt (pSpinCovSecondDeriv β 1) *
              Real.sqrt (1 / (2 : ℝ) ^ n)) * v := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.mul_sum]
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n))
      (2 ^ n)
    have htel_eq : (∑ k ∈ Finset.range (2 ^ n),
        (pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n))) = V := by
      simpa [pSpinCovDeriv_zero_right] using htel
    rw [htel_eq]; ring
  have hε_S : |ε * parisiDyadicLinVar β ζ₀ ζ₁ n (2 ^ n) h - ε * ((1 / 2 : ℝ) * S_pb)| ≤
      parisiMomConst V 1 * Real.sqrt (pSpinCovSecondDeriv β 1) * V *
        (ε * Real.sqrt (1 / (2 : ℝ) ^ n)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hε0]
    exact (mul_le_mul_of_nonneg_left hS_diff hε0).trans_eq (by ring)
  change |(parisiDyadicInit β ζ_ε n h - parisiDyadicInit β ζ₀ n h) - ε * (1 / 2 : ℝ) * S_pb| ≤ _
  have hsplit : (parisiDyadicInit β ζ_ε n h - parisiDyadicInit β ζ₀ n h) -
        ε * (1 / 2 : ℝ) * S_pb =
      ((parisiDyadicBackward β ζ_ε n (2 ^ n) h - parisiDyadicBackward β ζ₀ n (2 ^ n) h) -
        ε * parisiDyadicLinVar β ζ₀ ζ₁ n (2 ^ n) h) +
      (ε * parisiDyadicLinVar β ζ₀ ζ₁ n (2 ^ n) h - ε * ((1 / 2 : ℝ) * S_pb)) := by
    simp only [parisiDyadicInit_def]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end FirstVarExpansion

end ProbabilityTheory
