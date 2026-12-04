module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Gaussian Covariance Interpolation for Log-Sum-Exp

Provides the finite-Gaussian covariance interpolation derivative
(`hasDerivAt_integral_logSumExp_interp`) and integrated formula (`integral_logSumExp_interp_sub_eq`)
for general finite state spaces.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### General finite-Gaussian covariance interpolation for log-sum-exp -/

section FiniteGaussianInterp

private lemma integrable_abs_eval_pi_gaussian {α : Type*} [Fintype α] (p : α) :
    Integrable (fun g : α → ℝ ↦ |g p|) (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) p
  have h2 : MemLp (fun g : α → ℝ ↦ g p) 2 (Measure.pi fun _ : α ↦ gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hmp
  simpa [Real.norm_eq_abs] using (h2.integrable one_le_two).norm

private lemma integrable_logSumExp_linear_gaussian {α S : Type*} [Fintype α] [Fintype S]
    [Nonempty S] (b : S → ℝ) (a : α → S → ℝ) :
    Integrable (fun g : α → ℝ ↦ Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a p σ))
      (Measure.pi fun _ : α ↦ gaussianReal 0 1) := by
  let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  have hcont : Continuous
      (fun g : α → ℝ ↦ Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a p σ)) := by
    rw [show (fun g : α → ℝ ↦ Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a p σ)) =
        fun g ↦ Real.log (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)) by
      ext g; exact Finset.logSumExp_def _ _]
    exact Continuous.log (continuous_finsetSum Finset.univ fun σ _ ↦
      Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_apply p).mul continuous_const)))
      fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let C₀ : ℝ := Real.log (Fintype.card S : ℝ) + ‖b‖
  let dom (g : α → ℝ) : ℝ := C₀ + ∑ p : α, ‖a p‖ * |g p|
  have hdom_int : Integrable dom μ :=
    (integrable_const C₀).add (integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_abs_eval_pi_gaussian p).const_mul ‖a p‖)
  refine hdom_int.mono' hcont.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  have hE (σ : S) : |b σ + ∑ p : α, g p * a p σ| ≤ ‖b‖ + ∑ p : α, ‖a p‖ * |g p| := by
    have hb : |b σ| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b σ
    have hs : |∑ p : α, g p * a p σ| ≤ ∑ p : α, ‖a p‖ * |g p| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a p) σ)
        (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hb hs)
  set M : ℝ := ‖b‖ + ∑ p : α, ‖a p‖ * |g p|
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  have hZ_pos : 0 < ∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlo : -M ≤ Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a p σ) := by
    rw [Finset.logSumExp_def]
    have h1 := (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE σ₀))).trans
      (Finset.single_le_sum (f := fun σ : S ↦ Real.exp (b σ + ∑ p : α, g p * a p σ))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀))
    have h2 := Real.log_le_log (Real.exp_pos (-M)) h1
    rwa [Real.log_exp] at h2
  have hhi : Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a p σ) ≤ C₀ + ∑ p : α,
      ‖a p‖ * |g p| := by
    rw [Finset.logSumExp_def]
    have h1 : (∑ σ : S, Real.exp (b σ + ∑ p : α, g p * a p σ)) ≤
        (Fintype.card S : ℝ) * Real.exp M :=
      (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hE σ))).trans_eq (by simp)
    have h2 := Real.log_le_log hZ_pos h1
    rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
      Real.log_exp] at h2
    exact h2.trans_eq (by dsimp only [C₀, M]; ring)
  have hc0 : 0 ≤ Real.log (Fintype.card S : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by dsimp only [dom, C₀, M] at *; linarith, hhi⟩

private lemma continuous_logSumExp_interp {α S : Type*} [Fintype α] [Fintype S] [Nonempty S]
    (b : S → ℝ) (c₁ c₂ c₀ : α → S → ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ g : α → ℝ, Finset.univ.logSumExp
          (fun σ : S ↦ b σ + ∑ p : α, g p * (√(1 - t) * c₁ p σ + √t * c₂ p σ + c₀ p σ))
        ∂(Measure.pi fun _ : α ↦ gaussianReal 0 1))
      (Set.Icc 0 1) := by
  let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let F : ℝ → (α → ℝ) → ℝ := fun t g ↦
    Finset.univ.logSumExp
      (fun σ : S ↦ b σ + ∑ p : α, g p * (√(1 - t) * c₁ p σ + √t * c₂ p σ + c₀ p σ))
  have hF_cont (g : α → ℝ) : Continuous (fun t : ℝ ↦ F t g) := by
    simp_rw [F, Finset.logSumExp_def]
    refine Continuous.log (continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp
      (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦ continuous_const.mul
        ((((continuous_const.sub continuous_id).sqrt.mul continuous_const).add
          (continuous_id.sqrt.mul continuous_const)).add continuous_const))))
      fun t ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let M_p (p : α) : ℝ := ‖c₁ p‖ + ‖c₂ p‖ + ‖c₀ p‖
  let bound (g : α → ℝ) : ℝ :=
    Real.log (Fintype.card S : ℝ) + ‖b‖ + ∑ p : α, M_p p * |g p|
  have hbound_int : Integrable bound μ :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_abs_eval_pi_gaussian p).const_mul (M_p p))
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_of_dominated (F := fun t : Set.Icc 0 1 ↦ F t.1) (bound := bound) ?_ ?_
      hbound_int ?_)
  · intro t
    exact (integrable_logSumExp_linear_gaussian b _).aestronglyMeasurable
  · intro t
    refine ae_of_all _ fun g ↦ ?_
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have hsq1 : √(1 - t.1) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hsq2 : √t.1 ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hE (σ : S) :
        |b σ + ∑ p : α, g p * (√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ)| ≤
          ‖b‖ + ∑ p : α, M_p p * |g p| := by
      have hb : |b σ| ≤ ‖b‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm b σ
      have hs : |∑ p : α, g p * (√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ)| ≤
          ∑ p : α, M_p p * |g p| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have htri : |√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ| ≤
            √(1 - t.1) * |c₁ p σ| + √t.1 * |c₂ p σ| + |c₀ p σ| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
        refine htri.trans ?_
        have h1 : |c₁ p σ| ≤ ‖c₁ p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c₁ p) σ
        have h2 : |c₂ p σ| ≤ ‖c₂ p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c₂ p) σ
        have h3 : |c₀ p σ| ≤ ‖c₀ p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c₀ p) σ
        calc √(1 - t.1) * |c₁ p σ| + √t.1 * |c₂ p σ| + |c₀ p σ|
            ≤ 1 * ‖c₁ p‖ + 1 * ‖c₂ p‖ + ‖c₀ p‖ :=
              add_le_add (add_le_add
                (mul_le_mul hsq1 h1 (abs_nonneg _) zero_le_one)
                (mul_le_mul hsq2 h2 (abs_nonneg _) zero_le_one)) h3
          _ = M_p p := by dsimp only [M_p]; ring
      exact (abs_add_le _ _).trans (add_le_add hb hs)
    set M : ℝ := ‖b‖ + ∑ p : α, M_p p * |g p|
    obtain ⟨σ₀⟩ := ‹Nonempty S›
    have hZ_pos : 0 < ∑ σ : S, Real.exp (b σ +
        ∑ p : α, g p * (√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hlo : -M ≤ F t.1 g := by
      dsimp only [F]; rw [Finset.logSumExp_def]
      have h1 := (Real.exp_le_exp.mpr (neg_le_of_abs_le (hE σ₀))).trans
        (Finset.single_le_sum (f := fun σ : S ↦ Real.exp (b σ +
          ∑ p : α, g p * (√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀))
      have h2 := Real.log_le_log (Real.exp_pos (-M)) h1
      rwa [Real.log_exp] at h2
    have hhi : F t.1 g ≤ bound g := by
      dsimp only [F]; rw [Finset.logSumExp_def]
      have h1 : (∑ σ : S, Real.exp (b σ +
          ∑ p : α, g p * (√(1 - t.1) * c₁ p σ + √t.1 * c₂ p σ + c₀ p σ))) ≤
          (Fintype.card S : ℝ) * Real.exp M :=
        (Finset.sum_le_sum fun σ _ ↦
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hE σ))).trans_eq (by simp)
      have h2 := Real.log_le_log hZ_pos h1
      rw [Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Real.exp_ne_zero _),
        Real.log_exp] at h2
      exact h2.trans_eq (by dsimp only [bound, M]; ring)
    have hc0 : 0 ≤ Real.log (Fintype.card S : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp only [bound, M] at *; linarith, hhi⟩
  · exact ae_of_all _ fun g ↦ (hF_cont g).continuousOn.domRestrict

/-- Exact derivative on `t ∈ (0, 1)` of the interpolated log-sum-exp expectation over finite
independent standard Gaussian couplings with disjoint-channel coefficient families `c₁, c₂, c₀`. -/
theorem hasDerivAt_integral_logSumExp_interp {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] (b : S → ℝ) (c₁ c₂ c₀ : α → S → ℝ)
    (hdisj : ∀ p : α,
      ((∀ σ, c₂ p σ = 0) ∧ (∀ σ, c₀ p σ = 0)) ∨
      ((∀ σ, c₁ p σ = 0) ∧ (∀ σ, c₀ p σ = 0)) ∨
      ((∀ σ, c₁ p σ = 0) ∧ (∀ σ, c₂ p σ = 0)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
    let a (r : ℝ) (p : α) (σ : S) : ℝ := √(1 - r) * c₁ p σ + √r * c₂ p σ + c₀ p σ
    let w (r : ℝ) (g : α → ℝ) (σ : S) : ℝ :=
      Finset.univ.softmax (fun ρ : S ↦ b ρ + ∑ p : α, g p * a r p ρ) σ
    let C₁ (σ τ : S) : ℝ := ∑ p : α, c₁ p σ * c₁ p τ
    let C₂ (σ τ : S) : ℝ := ∑ p : α, c₂ p σ * c₂ p τ
    HasDerivAt (fun r : ℝ ↦ ∫ g : α → ℝ, Finset.univ.logSumExp
        (fun σ : S ↦ b σ + ∑ p : α, g p * a r p σ) ∂μ)
      ((1 / 2 : ℝ) * ∫ g : α → ℝ, ∑ σ : S, ∑ τ : S,
        w t g σ * w t g τ * (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)) ∂μ) t := by
  let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let a (r : ℝ) (p : α) (σ : S) : ℝ := √(1 - r) * c₁ p σ + √r * c₂ p σ + c₀ p σ
  let d (r : ℝ) (p : α) (σ : S) : ℝ :=
    -(2 * √(1 - r))⁻¹ * c₁ p σ + (2 * √r)⁻¹ * c₂ p σ
  let F (r : ℝ) (g : α → ℝ) : ℝ :=
    Finset.univ.logSumExp (fun σ : S ↦ b σ + ∑ p : α, g p * a r p σ)
  let w (r : ℝ) (g : α → ℝ) (σ : S) : ℝ :=
    Finset.univ.softmax (fun ρ : S ↦ b ρ + ∑ p : α, g p * a r p ρ) σ
  let F' (r : ℝ) (g : α → ℝ) : ℝ :=
    ∑ σ : S, w r g σ * ∑ p : α, g p * d r p σ
  let δ : ℝ := min (t / 2) ((1 - t) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let s : Set ℝ := Metric.ball t δ
  have hs_nhd : s ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hs_sub (r : ℝ) (hr : r ∈ s) : t / 2 < r ∧ r < (t + 1) / 2 := by
    have hdr : |r - t| < δ := by simpa [s, Real.dist_eq] using hr
    have h1 : |r - t| < t / 2 := hdr.trans_le (min_le_left _ _)
    have h2 : |r - t| < (1 - t) / 2 := hdr.trans_le (min_le_right _ _)
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsq_pos_t : 0 < √(t / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq_pos_1t : 0 < √((1 - t) / 2) := Real.sqrt_pos.mpr (by linarith)
  let coeffBound (p : α) : ℝ :=
    (2 * √((1 - t) / 2))⁻¹ * ‖c₁ p‖ + (2 * √(t / 2))⁻¹ * ‖c₂ p‖
  let bound (g : α → ℝ) : ℝ := ∑ p : α, coeffBound p * |g p|
  have hbound_int : Integrable bound μ :=
    integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_abs_eval_pi_gaussian p).const_mul (coeffBound p)
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) μ :=
    Eventually.of_forall fun r ↦ (integrable_logSumExp_linear_gaussian b (a r)).aestronglyMeasurable
  have hw_cont (r : ℝ) (σ : S) : Continuous (fun g : α → ℝ ↦ w r g σ) := by
    simp_rw [w, Finset.softmax_apply]
    refine (Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
      fun p _ ↦ (continuous_apply p).mul continuous_const))).div
      (continuous_finsetSum Finset.univ fun ρ _ ↦ Real.continuous_exp.comp
        (continuous_const.add (continuous_finsetSum Finset.univ fun p _ ↦
          (continuous_apply p).mul continuous_const)))
      fun g ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hF'_cont (r : ℝ) : Continuous (F' r) :=
    continuous_finsetSum Finset.univ fun σ _ ↦ (hw_cont r σ).mul
      (continuous_finsetSum Finset.univ fun p _ ↦ (continuous_apply p).mul continuous_const)
  have h_diff : ∀ᵐ g ∂μ, ∀ r ∈ s, HasDerivAt (fun x ↦ F x g) (F' r g) r := by
    refine ae_of_all _ fun g r hr ↦ ?_
    obtain ⟨hr0, hr1⟩ := hs_sub r hr
    have hr_pos : 0 < r := lt_trans (by linarith) hr0
    have h1r_pos : 0 < 1 - r := by linarith
    refine hasDerivAt_logSumExp_comp Finset.univ_nonempty fun σ _ ↦ ?_
    have hsum_d : HasDerivAt (fun x ↦ b σ + ∑ p : α, g p * a x p σ)
        (∑ p : α, g p * d r p σ) r := by
      refine (HasDerivAt.fun_sum fun p _ ↦ ?_).const_add (b σ)
      have h1 : HasDerivAt (fun x ↦ √(1 - x)) (-(2 * √(1 - r))⁻¹) r := by
        have hi : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) r := by
          simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
        have hs := (Real.hasDerivAt_sqrt h1r_pos.ne').comp r hi
        refine hs.congr_deriv ?_
        have hne : 2 * √(1 - r) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr h1r_pos)).ne'
        field_simp [hne]
      have h2 : HasDerivAt (fun x ↦ √x) ((2 * √r)⁻¹) r := by
        simpa [one_div] using Real.hasDerivAt_sqrt hr_pos.ne'
      have ha : HasDerivAt (fun x ↦ a x p σ) (d r p σ) r := by
        simpa [a, d] using ((h1.mul_const (c₁ p σ)).add (h2.mul_const (c₂ p σ))).add_const (c₀ p σ)
      exact ha.const_mul (g p)
    exact hsum_d
  have h_bound : ∀ᵐ g ∂μ, ∀ r ∈ s, ‖F' r g‖ ≤ bound g := by
    refine ae_of_all _ fun g r hr ↦ ?_
    obtain ⟨hr0, hr1⟩ := hs_sub r hr
    have h1r_ge : (1 - t) / 2 ≤ 1 - r := by linarith
    have hd_bd (p : α) (σ : S) : |d r p σ| ≤ coeffBound p := by
      have hd1 : |-(2 * √(1 - r))⁻¹ * c₁ p σ| ≤ (2 * √((1 - t) / 2))⁻¹ * ‖c₁ p‖ := by
        rw [abs_mul, abs_neg, abs_inv,
          abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))]
        have hsq : √((1 - t) / 2) ≤ √(1 - r) := Real.sqrt_le_sqrt h1r_ge
        have hinv : (2 * √(1 - r))⁻¹ ≤ (2 * √((1 - t) / 2))⁻¹ :=
          inv_anti₀ (mul_pos two_pos hsq_pos_1t) (mul_le_mul_of_nonneg_left hsq zero_le_two)
        exact mul_le_mul hinv ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c₁ p) σ)
          (abs_nonneg _) (by positivity)
      have hd2 : |(2 * √r)⁻¹ * c₂ p σ| ≤ (2 * √(t / 2))⁻¹ * ‖c₂ p‖ := by
        rw [abs_mul, abs_inv, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))]
        have hsq : √(t / 2) ≤ √r := Real.sqrt_le_sqrt hr0.le
        have hinv : (2 * √r)⁻¹ ≤ (2 * √(t / 2))⁻¹ :=
          inv_anti₀ (mul_pos two_pos hsq_pos_t) (mul_le_mul_of_nonneg_left hsq zero_le_two)
        exact mul_le_mul hinv ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (c₂ p) σ)
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hd1 hd2)
    have hinner (σ : S) : |∑ p : α, g p * d r p σ| ≤ bound g := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd_bd p σ) (abs_nonneg _)
    rw [Real.norm_eq_abs]
    calc |F' r g| ≤ ∑ σ : S, |w r g σ * ∑ p : α, g p * d r p σ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : S, w r g σ * |∑ p : α, g p * d r p σ| :=
          Finset.sum_congr rfl fun σ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      _ ≤ ∑ σ : S, w r g σ * bound g :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hinner σ)
            (Finset.softmax_nonneg _ _ _)
      _ = bound g := by
          rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhd hF_meas
    (integrable_logSumExp_linear_gaussian b (a t)) (hF'_cont t).aestronglyMeasurable
    h_bound hbound_int h_diff).2
  have hF'_swap : (fun g : α → ℝ ↦ F' t g) =
      fun g ↦ ∑ p : α, ∑ σ : S, d t p σ * (g p * w t g σ) := by
    ext g
    simp_rw [F', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  have h_int_pw (p : α) (σ : S) : Integrable (fun g : α → ℝ ↦ g p * w t g σ) μ := by
    refine (integrable_abs_eval_pi_gaussian p).mono'
      (((continuous_apply p).mul (hw_cont t σ)).aestronglyMeasurable) (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.softmax_le_one _ (Finset.mem_univ σ))
  have h_int_p (p : α) : Integrable (fun g : α → ℝ ↦ ∑ σ : S, d t p σ * (g p * w t g σ)) μ :=
    integrable_finsetSum Finset.univ fun σ _ ↦ (h_int_pw p σ).const_mul _
  have hstein (p : α) (σ : S) :
      (∫ g : α → ℝ, g p * w t g σ ∂μ) =
        ∫ g : α → ℝ, w t g σ * (a t p σ - ∑ τ : S, w t g τ * a t p τ) ∂μ := by
    classical
    let n : ℕ := Fintype.card α - 1
    have hn : Fintype.card α = n + 1 :=
      (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨p⟩)).symm
    let eα : Fin (n + 1) ≃ α := (finCongr hn.symm).trans (Fintype.equivFin α).symm
    let j : Fin (n + 1) := eα.symm p
    let e₁ : (Fin (n + 1) → ℝ) ≃ᵐ (α → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eα
    let e₂ : (Fin (n + 1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (α → ℝ) := e₂.symm.trans e₁
    let μn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let prodM : Measure (ℝ × (Fin n → ℝ)) := (gaussianReal 0 1).prod μn
    have hmp₁ : MeasurePreserving e₁
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) μ :=
      measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) eα
    have hmp₂ : MeasurePreserving e₂
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) prodM :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) j
    have hmp : MeasurePreserving e prodM μ := hmp₁.comp hmp₂.symm
    have he_apply (z : ℝ) (g' : Fin n → ℝ) (q : α) :
        e (z, g') q = (Fin.insertNth (α := fun _ ↦ ℝ) j z g') (eα.symm q) := by
      simp only [e, MeasurableEquiv.trans_apply]
      calc e₁ (e₂.symm (z, g')) q
          = e₁ (e₂.symm (z, g')) (eα (eα.symm q)) := by rw [eα.apply_symm_apply]
        _ = e₂.symm (z, g') (eα.symm q) :=
            MeasurableEquiv.piCongrLeft_apply_apply _ _ _
        _ = (Fin.insertNth (α := fun _ ↦ ℝ) j z g') (eα.symm q) := rfl
    have he_p (z : ℝ) (g' : Fin n → ℝ) : e (z, g') p = z := by
      rw [he_apply]; simp [j]
    have he_succ (z : ℝ) (g' : Fin n → ℝ) (i : Fin n) :
        e (z, g') (eα (j.succAbove i)) = g' i := by
      rw [he_apply, eα.symm_apply_apply]; simp
    have he_ne (g' : Fin n → ℝ) {q : α} (hq : q ≠ p) :
        ∃ i : Fin n, ∀ z : ℝ, e (z, g') q = g' i := by
      have hk : eα.symm q ≠ j := fun h ↦ hq (eα.symm.injective h)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
      refine ⟨i, fun z ↦ ?_⟩
      rw [he_apply, ← hi]; simp
    have hL_prod : (∫ g : α → ℝ, g p * w t g σ ∂μ) =
        ∫ y : ℝ × (Fin n → ℝ), y.1 * w t (e y) σ ∂prodM := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← Prod.mk.eta (p := y)]
      congr 1
      exact he_p y.1 y.2
    have hR_prod : (∫ g : α → ℝ, w t g σ * (a t p σ - ∑ τ : S, w t g τ * a t p τ) ∂μ) =
        ∫ y : ℝ × (Fin n → ℝ),
          w t (e y) σ * (a t p σ - ∑ τ : S, w t (e y) τ * a t p τ) ∂prodM := by
      rw [← hmp.integral_comp']
    have he_cont : Continuous (fun y : ℝ × (Fin n → ℝ) ↦ e y) := by
      refine continuous_pi fun q ↦ ?_
      by_cases hqp : q = p
      · subst hqp
        have heq : (fun y : ℝ × (Fin n → ℝ) ↦ e y q) = fun y ↦ y.1 := funext fun y ↦ by
          rw [← Prod.mk.eta (p := y), he_p]
        rw [heq]
        exact continuous_fst
      · have hk : eα.symm q ≠ j := fun h ↦ hqp (eα.symm.injective h)
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
        have heq : (fun y : ℝ × (Fin n → ℝ) ↦ e y q) = fun y ↦ y.2 i := funext fun y ↦ by
          rw [← Prod.mk.eta (p := y), he_apply, ← hi]; simp
        rw [heq]
        exact (continuous_apply i).comp continuous_snd
    have hL_int : Integrable (fun y : ℝ × (Fin n → ℝ) ↦ y.1 * w t (e y) σ) prodM := by
      have h1 := hmp.integrable_comp_of_integrable (h_int_pw p σ)
      refine h1.congr (.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← Prod.mk.eta (p := y)]
      congr 1
      exact he_p y.1 y.2
    have hR_cont : Continuous (fun y : ℝ × (Fin n → ℝ) ↦
        w t (e y) σ * (a t p σ - ∑ τ : S, w t (e y) τ * a t p τ)) :=
      ((hw_cont t σ).comp he_cont).mul (continuous_const.sub (continuous_finsetSum Finset.univ
        fun τ _ ↦ ((hw_cont t τ).comp he_cont).mul continuous_const))
    have hR_int : Integrable (fun y : ℝ × (Fin n → ℝ) ↦
        w t (e y) σ * (a t p σ - ∑ τ : S, w t (e y) τ * a t p τ)) prodM := by
      refine Integrable.of_bound hR_cont.aestronglyMeasurable (2 * ‖a t p‖) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (Finset.softmax_le_one _ (Finset.mem_univ σ))).trans ?_
      have h1 : |a t p σ| ≤ ‖a t p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) σ
      have h2 : |∑ τ : S, w t (e y) τ * a t p τ| ≤ ‖a t p‖ := by
        calc |∑ τ : S, w t (e y) τ * a t p τ|
            ≤ ∑ τ : S, w t (e y) τ * |a t p τ| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ by
                rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)])
          _ ≤ ∑ τ : S, w t (e y) τ * ‖a t p‖ :=
              Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) τ)
                (Finset.softmax_nonneg _ _ _)
          _ = ‖a t p‖ := by
              rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
      exact (abs_sub _ _).trans (by linarith)
    rw [hL_prod, hR_prod, integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
    refine integral_congr_ae (.of_forall fun g' ↦ ?_)
    dsimp only
    let φ : ℝ → ℝ := fun z ↦ w t (e (z, g')) σ
    let φ' : ℝ → ℝ := fun z ↦
      w t (e (z, g')) σ * (a t p σ - ∑ τ : S, w t (e (z, g')) τ * a t p τ)
    have hφd (z : ℝ) : HasDerivAt φ (φ' z) z := by
      refine hasDerivAt_softmax_comp (f := fun ρ x ↦ b ρ + ∑ q : α, e (x, g') q * a t q ρ)
        (f' := fun ρ ↦ a t p ρ) (Finset.mem_univ σ) fun ρ _ ↦ ?_
      have hterm (q : α) : HasDerivAt (fun x : ℝ ↦ e (x, g') q * a t q ρ)
          (if q = p then a t p ρ else 0) z := by
        by_cases hqp : q = p
        · subst hqp
          have heq : (fun x : ℝ ↦ e (x, g') q * a t q ρ) = fun x ↦ a t q ρ * x := by
            ext x; rw [he_p, mul_comm]
          simp only [heq, ↓reduceIte]
          simpa using (hasDerivAt_id' z).const_mul (a t q ρ)
        · obtain ⟨i, hi⟩ := he_ne g' hqp
          have heq : (fun x : ℝ ↦ e (x, g') q * a t q ρ) = fun _ ↦ g' i * a t q ρ := by
            ext x; rw [hi x]
          simp only [heq, hqp, ↓reduceIte]
          exact hasDerivAt_const z (g' i * a t q ρ)
      refine ((HasDerivAt.fun_sum fun q _ ↦ hterm q).const_add (b ρ)).congr_deriv ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hφ_deriv : deriv φ = φ' := funext fun z ↦ (hφd z).deriv
    have hφ_cont (τ : S) : Continuous (fun z : ℝ ↦ w t (e (z, g')) τ) :=
      (hw_cont t τ).comp (he_cont.comp (continuous_id.prodMk continuous_const))
    have hzg_int : Integrable (fun z ↦ z * φ z) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
        ((continuous_id.mul (hφ_cont σ)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      exact mul_le_of_le_one_right (abs_nonneg z) (Finset.softmax_le_one _ (Finset.mem_univ σ))
    have hφ'_int : Integrable (deriv φ) (gaussianReal 0 1) := by
      rw [hφ_deriv]
      refine Integrable.of_bound
        ((hR_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (2 * ‖a t p‖) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (Finset.softmax_le_one _ (Finset.mem_univ σ))).trans ?_
      have h1 : |a t p σ| ≤ ‖a t p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) σ
      have h2 : |∑ τ : S, w t (e (z, g')) τ * a t p τ| ≤ ‖a t p‖ := by
        calc |∑ τ : S, w t (e (z, g')) τ * a t p τ|
            ≤ ∑ τ : S, w t (e (z, g')) τ * |a t p τ| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ by
                rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)])
          _ ≤ ∑ τ : S, w t (e (z, g')) τ * ‖a t p‖ :=
              Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
                ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) τ)
                (Finset.softmax_nonneg _ _ _)
          _ = ‖a t p‖ := by
              rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
      exact (abs_sub _ _).trans (by linarith)
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
      (fun z ↦ (hφd z).differentiableAt) hzg_int hφ'_int
    rwa [hφ_deriv] at hibp
  have had (p : α) (σ τ : S) :
      a t p τ * d t p σ = -(1 / 2 : ℝ) * (c₁ p τ * c₁ p σ) + (1 / 2 : ℝ) * (c₂ p τ * c₂ p σ) := by
    rcases hdisj p with ⟨h2, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩
    · simp only [a, d, h2 σ, h2 τ, h0 τ, mul_zero, add_zero]
      have hsq : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hsq]
    · simp only [a, d, h1 σ, h1 τ, h0 τ, mul_zero, zero_add, add_zero]
      have hsq : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hsq]
    · simp only [a, d, h1 σ, h1 τ, h2 σ, h2 τ, mul_zero, zero_add, add_zero]
  have hRHS_eq : (∫ g : α → ℝ, F' t g ∂μ) =
      (1 / 2 : ℝ) * ∫ g : α → ℝ, ∑ σ : S, ∑ τ : S,
        w t g σ * w t g τ *
          (-((∑ p : α, c₁ p σ * c₁ p σ) - (∑ p : α, c₁ p σ * c₁ p τ)) +
            ((∑ p : α, c₂ p σ * c₂ p σ) - (∑ p : α, c₂ p σ * c₂ p τ))) ∂μ := by
    rw [hF'_swap, integral_finsetSum Finset.univ fun p _ ↦ h_int_p p]
    have hsum_p : (∑ p : α, ∫ g : α → ℝ, ∑ σ : S, d t p σ * (g p * w t g σ) ∂μ) =
        ∑ p : α, ∫ g : α → ℝ, ∑ σ : S, ∑ τ : S,
          w t g σ * w t g τ * (a t p σ * d t p σ - a t p τ * d t p σ) ∂μ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun σ _ ↦ (h_int_pw p σ).const_mul _]
      simp_rw [integral_const_mul, hstein p, ← integral_const_mul]
      have h_int_term (σ : S) : Integrable (fun g : α → ℝ ↦
          d t p σ * (w t g σ * (a t p σ - ∑ τ : S, w t g τ * a t p τ))) μ := by
        have hc : Continuous (fun g : α → ℝ ↦
            d t p σ * (w t g σ * (a t p σ - ∑ τ : S, w t g τ * a t p τ))) :=
          continuous_const.mul ((hw_cont t σ).mul (continuous_const.sub
            (continuous_finsetSum Finset.univ fun τ _ ↦ (hw_cont t τ).mul continuous_const)))
        refine Integrable.of_bound hc.aestronglyMeasurable (|d t p σ| * (2 * ‖a t p‖))
          (.of_forall fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
        refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
          (Finset.softmax_le_one _ (Finset.mem_univ σ))).trans ?_) (abs_nonneg _)
        have h1 : |a t p σ| ≤ ‖a t p‖ := (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) σ
        have h2 : |∑ τ : S, w t g τ * a t p τ| ≤ ‖a t p‖ := by
          calc |∑ τ : S, w t g τ * a t p τ|
              ≤ ∑ τ : S, w t g τ * |a t p τ| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ by
                  rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _)])
            _ ≤ ∑ τ : S, w t g τ * ‖a t p‖ :=
                Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
                  ((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm (a t p) τ)
                  (Finset.softmax_nonneg _ _ _)
            _ = ‖a t p‖ := by
                rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
        exact (abs_sub _ _).trans (by linarith)
      rw [← integral_finsetSum Finset.univ fun σ _ ↦ h_int_term σ]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have hw1 : ∑ τ : S, w t g τ = 1 := Finset.sum_softmax Finset.univ_nonempty _
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      calc d t p σ * (w t g σ * (a t p σ - ∑ τ : S, w t g τ * a t p τ))
          = w t g σ * (1 * (a t p σ * d t p σ) -
              (∑ τ : S, w t g τ * a t p τ) * d t p σ) := by ring
        _ = w t g σ * (1 * (a t p σ * d t p σ) - ∑ τ : S, w t g τ * (a t p τ * d t p σ)) := by
            simp_rw [Finset.sum_mul, mul_assoc]
        _ = w t g σ * ((∑ τ : S, w t g τ) * (a t p σ * d t p σ) -
              ∑ τ : S, w t g τ * (a t p τ * d t p σ)) := by rw [hw1]
        _ = ∑ τ : S, w t g σ * w t g τ * (a t p σ * d t p σ - a t p τ * d t p σ) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ by ring
    have h_int_p2 (p : α) : Integrable (fun g : α → ℝ ↦ ∑ σ : S, ∑ τ : S,
        w t g σ * w t g τ * (a t p σ * d t p σ - a t p τ * d t p σ)) μ := by
      refine integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
        Integrable.of_bound (((hw_cont t σ).mul (hw_cont t τ)).mul
          continuous_const).aestronglyMeasurable
          |a t p σ * d t p σ - a t p τ * d t p σ| (.of_forall fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _),
        abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_mul (Finset.softmax_le_one _ (Finset.mem_univ σ))
          (Finset.softmax_le_one _ (Finset.mem_univ τ))
          (Finset.softmax_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1))
    rw [hsum_p, ← integral_finsetSum Finset.univ fun p _ ↦ h_int_p2 p, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    have hswap : (∑ p : α, ∑ σ : S, ∑ τ : S,
        w t g σ * w t g τ * (a t p σ * d t p σ - a t p τ * d t p σ)) =
        ∑ σ : S, ∑ τ : S, w t g σ * w t g τ *
          ∑ p : α, (a t p σ * d t p σ - a t p τ * d t p σ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsum_ad : ∑ p : α, (a t p σ * d t p σ - a t p τ * d t p σ) =
        (1 / 2 : ℝ) * (-((∑ p : α, c₁ p σ * c₁ p σ) - (∑ p : α, c₁ p σ * c₁ p τ)) +
          ((∑ p : α, c₂ p σ * c₂ p σ) - (∑ p : α, c₂ p σ * c₂ p τ))) := by
      simp_rw [had, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcomm : ∑ p : α, c₁ p τ * c₁ p σ = ∑ p : α, c₁ p σ * c₁ p τ :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      have hcomm2 : ∑ p : α, c₂ p τ * c₂ p σ = ∑ p : α, c₂ p σ * c₂ p τ :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hcomm, hcomm2]; ring
    rw [hsum_ad]; ring
  exact hmain.congr_deriv hRHS_eq

/-- Integrated covariance-interpolation identity between `t = 0` and `t = 1`. -/
theorem integral_logSumExp_interp_sub_eq {α S : Type*} [Fintype α]
    [Fintype S] [Nonempty S] (b : S → ℝ) (c₁ c₂ c₀ : α → S → ℝ)
    (hdisj : ∀ p : α,
      ((∀ σ, c₂ p σ = 0) ∧ (∀ σ, c₀ p σ = 0)) ∨
      ((∀ σ, c₁ p σ = 0) ∧ (∀ σ, c₀ p σ = 0)) ∨
      ((∀ σ, c₁ p σ = 0) ∧ (∀ σ, c₂ p σ = 0))) :
    let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
    let a (r : ℝ) (p : α) (σ : S) : ℝ := √(1 - r) * c₁ p σ + √r * c₂ p σ + c₀ p σ
    let Φ (r : ℝ) : ℝ := ∫ g : α → ℝ, Finset.univ.logSumExp
      (fun σ : S ↦ b σ + ∑ p : α, g p * a r p σ) ∂μ
    let w (r : ℝ) (g : α → ℝ) (σ : S) : ℝ :=
      Finset.univ.softmax (fun ρ : S ↦ b ρ + ∑ p : α, g p * a r p ρ) σ
    let C₁ (σ τ : S) : ℝ := ∑ p : α, c₁ p σ * c₁ p τ
    let C₂ (σ τ : S) : ℝ := ∑ p : α, c₂ p σ * c₂ p τ
    let Φ' (r : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ g : α → ℝ, ∑ σ : S, ∑ τ : S,
      w r g σ * w r g τ * (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)) ∂μ
    IntervalIntegrable Φ' volume 0 1 ∧ Φ 1 - Φ 0 = ∫ r in (0 : ℝ)..1, Φ' r := by
  let μ : Measure (α → ℝ) := Measure.pi fun _ : α ↦ gaussianReal 0 1
  let a (r : ℝ) (p : α) (σ : S) : ℝ := √(1 - r) * c₁ p σ + √r * c₂ p σ + c₀ p σ
  let Φ (r : ℝ) : ℝ := ∫ g : α → ℝ, Finset.univ.logSumExp
    (fun σ : S ↦ b σ + ∑ p : α, g p * a r p σ) ∂μ
  let w (r : ℝ) (g : α → ℝ) (σ : S) : ℝ :=
    Finset.univ.softmax (fun ρ : S ↦ b ρ + ∑ p : α, g p * a r p ρ) σ
  let C₁ (σ τ : S) : ℝ := ∑ p : α, c₁ p σ * c₁ p τ
  let C₂ (σ τ : S) : ℝ := ∑ p : α, c₂ p σ * c₂ p τ
  let Φ' (r : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ g : α → ℝ, ∑ σ : S, ∑ τ : S,
    w r g σ * w r g τ * (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)) ∂μ
  have hcont : ContinuousOn Φ (Set.Icc 0 1) := continuous_logSumExp_interp b c₁ c₂ c₀
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' r) r := fun r hr ↦
    hasDerivAt_integral_logSumExp_interp b c₁ c₂ c₀ hdisj hr.1 hr.2
  let M_C : ℝ := ∑ p : α, (‖c₁ p‖ ^ 2 + ‖c₂ p‖ ^ 2)
  have hpt (g : α → ℝ) (σ τ : S) :
      |-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)| ≤ 2 * M_C := by
    have h1 (σ' τ' : S) : |C₁ σ' τ'| ≤ ∑ p : α, ‖c₁ p‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, sq]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (c₁ p) σ'))
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (c₁ p) τ'))
        (abs_nonneg _) (norm_nonneg _)
    have h2 (σ' τ' : S) : |C₂ σ' τ'| ≤ ∑ p : α, ‖c₂ p‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, sq]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (c₂ p) σ'))
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (c₂ p) τ'))
        (abs_nonneg _) (norm_nonneg _)
    calc |-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)|
        ≤ |C₁ σ τ - C₁ σ σ| + |C₂ σ σ - C₂ σ τ| := by
          simpa only [neg_sub] using abs_add_le (C₁ σ τ - C₁ σ σ) (C₂ σ σ - C₂ σ τ)
      _ ≤ (|C₁ σ τ| + |C₁ σ σ|) + (|C₂ σ σ| + |C₂ σ τ|) :=
          add_le_add (abs_sub (C₁ σ τ) (C₁ σ σ)) (abs_sub (C₂ σ σ) (C₂ σ τ))
      _ ≤ 2 * ∑ p : α, ‖c₁ p‖ ^ 2 + 2 * ∑ p : α, ‖c₂ p‖ ^ 2 := by
          linarith [h1 σ σ, h1 σ τ, h2 σ σ, h2 σ τ]
      _ = 2 * M_C := by simp only [M_C, Finset.sum_add_distrib]; ring
  have hsum_bd (r : ℝ) (g : α → ℝ) :
      |∑ σ : S, ∑ τ : S, w r g σ * w r g τ *
        (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ))| ≤ 2 * M_C := by
    calc |∑ σ : S, ∑ τ : S, w r g σ * w r g τ *
          (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ))|
        ≤ ∑ σ : S, ∑ τ : S, w r g σ * w r g τ *
            |-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Finset.softmax_nonneg _ _ _),
            abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
      _ ≤ ∑ σ : S, ∑ τ : S, w r g σ * w r g τ * (2 * M_C) := by
          refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hpt g σ τ)
            (mul_nonneg (Finset.softmax_nonneg _ _ _) (Finset.softmax_nonneg _ _ _))
      _ = 2 * M_C := by
          have hτ (σ : S) :
              (∑ τ : S, w r g σ * w r g τ * (2 * M_C)) = w r g σ * (2 * M_C) := by
            calc ∑ τ : S, w r g σ * w r g τ * (2 * M_C)
                = ∑ τ : S, w r g τ * (w r g σ * (2 * M_C)) :=
                  Finset.sum_congr rfl fun τ _ ↦ by ring
              _ = (∑ τ : S, w r g τ) * (w r g σ * (2 * M_C)) := by rw [← Finset.sum_mul]
              _ = w r g σ * (2 * M_C) := by
                  rw [Finset.sum_softmax Finset.univ_nonempty _, one_mul]
          simp_rw [hτ]
          rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty _, one_mul]
  have hw_cont_rg (σ : S) : Continuous (fun p : ℝ × (α → ℝ) ↦ w p.1 p.2 σ) := by
    simp_rw [w, Finset.softmax_apply]
    have hexp (ρ : S) : Continuous (fun p : ℝ × (α → ℝ) ↦
        Real.exp (b ρ + ∑ q : α, p.2 q * a p.1 q ρ)) :=
      Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
        fun q _ ↦ ((continuous_apply q).comp continuous_snd).mul
          ((((continuous_const.sub continuous_fst).sqrt.mul continuous_const).add
            (continuous_fst.sqrt.mul continuous_const)).add continuous_const)))
    exact (hexp σ).div (continuous_finsetSum Finset.univ fun ρ _ ↦ hexp ρ)
      fun p ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hΦ'_cont : Continuous Φ' := by
    refine continuous_const.mul (continuous_of_dominated
      (F := fun r g ↦ ∑ σ : S, ∑ τ : S, w r g σ * w r g τ *
        (-(C₁ σ σ - C₁ σ τ) + (C₂ σ σ - C₂ σ τ)))
      (bound := fun _ ↦ 2 * M_C) ?_ ?_ (integrable_const _) ?_)
    · intro r
      exact (continuous_finsetSum Finset.univ fun σ _ ↦
        continuous_finsetSum Finset.univ fun τ _ ↦
          (((hw_cont_rg σ).comp (continuous_const.prodMk continuous_id)).mul
            ((hw_cont_rg τ).comp (continuous_const.prodMk continuous_id))).mul
            continuous_const).aestronglyMeasurable
    · intro r
      refine ae_of_all _ fun g ↦ ?_
      rw [Real.norm_eq_abs]
      exact hsum_bd r g
    · refine ae_of_all _ fun g ↦ continuous_finsetSum Finset.univ fun σ _ ↦
        continuous_finsetSum Finset.univ fun τ _ ↦
          (((hw_cont_rg σ).comp (continuous_id.prodMk continuous_const)).mul
            ((hw_cont_rg τ).comp (continuous_id.prodMk continuous_const))).mul
            continuous_const
  have h_int : IntervalIntegrable Φ' volume 0 1 := hΦ'_cont.continuousOn.intervalIntegrable
  exact ⟨h_int,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv h_int).symm⟩

end FiniteGaussianInterp

end ProbabilityTheory
