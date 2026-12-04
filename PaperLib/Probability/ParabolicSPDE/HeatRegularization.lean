module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Heat Kernel Regularization and Space-Time Smooth Cutoff Potentials

This module collects the parabolic heat-kernel estimates needed for the Walsh Green-kernel
representation:

* `integral_heatKernel_sub_mul_eq_convolution` and
  `integral_heatKernel_sub_mul_eq_heatCauchyPotential`: identification of
  `∫ y, K_t(x - y) * f y` with `(K_t ⋆ f) x` and `heatCauchyPotential f t x`.
* `continuousOn_integral_heatKernel_sub` and `continuous_integral_heatKernel_sub`:
  joint continuity on `[0, a] × ℝ^d` (`a < t`) for bounded measurable data.
* `timeCutoff`: smooth strictly positive bounded time cutoff equal to `t + ε - s` on `[0, t]`.
* `contDiff_two_integral_heatKernel_one_mul_comp` and `contDiff_heatCauchyPotential_timeCutoff`:
  space-time $C^{1,2}_b$ regularity and uniform derivative bounds for
  `(s, x) ↦ heatCauchyPotential h (timeCutoff t ε ht hε s) x`, solving `∂_s φ + Δ φ = 0` on
  `[0, t]`.
* Heat-kernel mollification bounds for bounded continuous data (`contDiff_two_heatKernel_conv`
  and `tendsto_heatKernel_conv_inv_succ`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real TauCeti InnerProductSpace Laplacian
open scoped NNReal ENNReal Convolution ContDiff

namespace ProbabilityTheory

section HeatKernelIntegrals

variable {d : ℕ}

/-- Identification of `∫ y, K_t(x - y) * f y` with the heat convolution `(K_t ⋆ f) x`. -/
theorem integral_heatKernel_sub_mul_eq_convolution (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), heatKernel t (x - y) * f y = (heatKernel t ⋆ f) x := by
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel t y * f (x - y)) volume x
  simpa only [sub_sub_cancel, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h

/-- Identification of `∫ y, K_t(x - y) * f y` with `heatCauchyPotential f t x` for `t > 0`. -/
theorem integral_heatKernel_sub_mul_eq_heatCauchyPotential {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), heatKernel t (x - y) * f y =
      heatCauchyPotential f t x := by
  rw [integral_heatKernel_sub_mul_eq_convolution, heatCauchyPotential_eq_convolution f ht]

/-- `L^∞` contraction bound for `∫ y, K_t(x - y) * f y`. -/
theorem abs_integral_heatKernel_sub_mul_le {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    |∫ y : EuclideanSpace ℝ (Fin d), heatKernel t (x - y) * f y| ≤ C := by
  have hM : ∀ᵐ y, ‖f y‖ ≤ C := ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y
  rw [integral_heatKernel_sub_mul_eq_convolution, ← Real.norm_eq_abs]
  exact norm_heatKernel_convolution_le ht hM x

/-- Pointwise convergence of heat-kernel integrals under bounded pointwise convergence of
measurable data. -/
theorem tendsto_integral_heatKernel_sub_of_tendsto {t : ℝ} (ht : 0 < t)
    {fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ n, Measurable (fn n)) {C : ℝ} (hbdd : ∀ n y, |fn n y| ≤ C)
    (hlim : ∀ y, Tendsto (fun n ↦ fn n y) atTop (𝓝 (f y)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ∫ y : EuclideanSpace ℝ (Fin d), heatKernel t (x - y) * fn n y)
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), heatKernel t (x - y) * f y)) := by
  have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ heatKernel t (x - y)) :=
    (integrable_heatKernel ht).comp_sub_left x
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ heatKernel t (x - y) * max C 0)
    (fun n ↦ (((contDiff_heatKernel (k := 0) t).continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul (hmeas n)).aestronglyMeasurable)
    (hK_int.mul_const (max C 0))
    (fun n ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos ht _).le]
      exact mul_le_mul_of_nonneg_left ((hbdd n y).trans (le_max_left _ _))
        (heatKernel_pos ht _).le)
    (Eventually.of_forall fun y ↦ (hlim y).const_mul (heatKernel t (x - y)))

/-- Joint continuity on `[0, a] × ℝ^d` (`a < t`) of `(r, x) ↦ ∫ y, K_{t - r}(x - y) * f y`
for any bounded measurable function `f`. -/
theorem continuousOn_integral_heatKernel_sub {t a : ℝ≥0} (ha : a < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), heatKernel ((t : ℝ) - q.1) (q.2 - y) * f y)
      (Icc (0 : ℝ) a ×ˢ Set.univ) := by
  rcases hf_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let t₀ : ℝ := (t : ℝ) - (a : ℝ)
  let t₁ : ℝ := (t : ℝ)
  have ht₀ : 0 < t₀ := sub_pos.mpr (by exact_mod_cast ha)
  have ht₁ : 0 < t₁ := lt_of_le_of_lt a.coe_nonneg (by exact_mod_cast ha)
  intro ⟨r₀, x₀⟩ hq₀
  let D : ℝ := (4 * π * t₀) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
    exp (1 / (4 * t₀)) * (8 * π * t₁) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) * C'
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ D * heatKernel (2 * t₁) (x₀ - y)
  have hbound_int : Integrable bound :=
    ((integrable_heatKernel (by positivity : 0 < 2 * t₁)).comp_sub_left x₀).const_mul D
  have hnhds : {q : ℝ × EuclideanSpace ℝ (Fin d) | q.1 ∈ Icc (0 : ℝ) a ∧ ‖q.2 - x₀‖ < 1} ∈
      𝓝[Icc (0 : ℝ) a ×ˢ Set.univ] (r₀, x₀) := by
    have hball : {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖q.2 - x₀‖ < 1} ∈ 𝓝 (r₀, x₀) := by
      have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖q.2 - x₀‖ < 1} :=
        isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const
      exact hopen.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with q hq1 hq2
    exact ⟨hq1.1, hq2⟩
  refine continuousWithinAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hnhds] with q _
    exact (((contDiff_heatKernel (k := 0) ((t : ℝ) - q.1)).continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul hf_meas).aestronglyMeasurable
  · filter_upwards [hnhds] with ⟨r, x⟩ ⟨hr, hx⟩
    refine Eventually.of_forall fun y ↦ ?_
    have htr_lo : t₀ ≤ (t : ℝ) - r := by dsimp only [t₀]; linarith [hr.2]
    have htr_hi : (t : ℝ) - r ≤ t₁ := by dsimp only [t₁]; linarith [hr.1]
    have htr_pos : 0 < (t : ℝ) - r := lt_of_lt_of_le ht₀ htr_lo
    have hpref : (4 * π * ((t : ℝ) - r)) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) ≤
        (4 * π * t₀) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by
        have : (0 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Nat.cast_nonneg _
        linarith)
      nlinarith [Real.pi_pos]
    have hnorm_sq : ‖x₀ - y‖ ^ 2 / 2 - 1 ≤ ‖x - y‖ ^ 2 := by
      have htri : ‖x₀ - y‖ ≤ ‖x - y‖ + 1 := by
        have h1 : x₀ - y = (x - y) - (x - x₀) := by abel
        calc ‖x₀ - y‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by rw [h1]; exact norm_sub_le _ _
          _ ≤ ‖x - y‖ + 1 := by linarith
      have hsq : ‖x₀ - y‖ ^ 2 ≤ (‖x - y‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖x - y‖ - 1)]
    have hexp_arg : -‖x - y‖ ^ 2 / (4 * ((t : ℝ) - r)) ≤
        1 / (4 * t₀) + (-‖x₀ - y‖ ^ 2 / (8 * t₁)) := by
      have h1 : -‖x - y‖ ^ 2 / (4 * ((t : ℝ) - r)) ≤
          (1 - ‖x₀ - y‖ ^ 2 / 2) / (4 * ((t : ℝ) - r)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (1 - ‖x₀ - y‖ ^ 2 / 2) / (4 * ((t : ℝ) - r)) =
          1 / (4 * ((t : ℝ) - r)) - ‖x₀ - y‖ ^ 2 / (8 * ((t : ℝ) - r)) := by
        have hne : (t : ℝ) - r ≠ 0 := htr_pos.ne'
        field_simp; ring
      have h3 : 1 / (4 * ((t : ℝ) - r)) ≤ 1 / (4 * t₀) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : ‖x₀ - y‖ ^ 2 / (8 * t₁) ≤ ‖x₀ - y‖ ^ 2 / (8 * ((t : ℝ) - r)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h5 : -‖x₀ - y‖ ^ 2 / (8 * t₁) = -(‖x₀ - y‖ ^ 2 / (8 * t₁)) := neg_div _ _
      linarith
    have hexp : exp (-‖x - y‖ ^ 2 / (4 * ((t : ℝ) - r))) ≤
        exp (1 / (4 * t₀)) * exp (-‖x₀ - y‖ ^ 2 / (8 * t₁)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_arg
    have hK2 : exp (-‖x₀ - y‖ ^ 2 / (8 * t₁)) =
        (8 * π * t₁) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
          heatKernel (2 * t₁) (x₀ - y) := by
      have h8pos : 0 < 8 * π * t₁ := by positivity
      have hmul1 : (8 * π * t₁) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
          (8 * π * t₁) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add h8pos]
        have hzero : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 +
            -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 = 0 := by ring
        rw [hzero, Real.rpow_zero]
      rw [heatKernel_apply, ← mul_assoc, show 4 * π * (2 * t₁) = 8 * π * t₁ by ring,
        show -‖x₀ - y‖ ^ 2 / (4 * (2 * t₁)) = -‖x₀ - y‖ ^ 2 / (8 * t₁) by ring,
        hmul1, one_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos htr_pos _).le, heatKernel_apply]
    have hf_le : |f y| ≤ C' := (hC y).trans (le_max_left _ _)
    have hK_le : (4 * π * ((t : ℝ) - r)) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        exp (-‖x - y‖ ^ 2 / (4 * ((t : ℝ) - r))) ≤
        (4 * π * t₀) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        (exp (1 / (4 * t₀)) * exp (-‖x₀ - y‖ ^ 2 / (8 * t₁))) :=
      mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    calc (4 * π * ((t : ℝ) - r)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
            exp (-‖x - y‖ ^ 2 / (4 * ((t : ℝ) - r))) * |f y|
        ≤ ((4 * π * t₀) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
            (exp (1 / (4 * t₀)) * exp (-‖x₀ - y‖ ^ 2 / (8 * t₁)))) * C' :=
          mul_le_mul hK_le hf_le (abs_nonneg _) (by positivity)
      _ = bound y := by rw [hK2]; dsimp only [bound, D]; ring
  · refine Eventually.of_forall fun y ↦ ?_
    have htr₀_ne : 4 * π * ((t : ℝ) - r₀) ≠ 0 := by
      have : 0 < (t : ℝ) - r₀ := lt_of_lt_of_le ht₀ (by dsimp only [t₀]; linarith [hq₀.1.2])
      positivity
    have hcont_K : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        heatKernel ((t : ℝ) - q.1) (q.2 - y) * f y) (r₀, x₀) := by
      simp only [heatKernel_apply]
      have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (4 * π * ((t : ℝ) - q.1)) ^
            (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)) (r₀, x₀) :=
        ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousAt.rpow_const
          (Or.inl htr₀_ne))
      have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          exp (-‖q.2 - y‖ ^ 2 / (4 * ((t : ℝ) - q.1)))) (r₀, x₀) := by
        have hden : 4 * ((t : ℝ) - r₀) ≠ 0 := by
          have : 0 < (t : ℝ) - r₀ := lt_of_lt_of_le ht₀ (by dsimp only [t₀]; linarith [hq₀.1.2])
          positivity
        exact Real.continuous_exp.continuousAt.comp
          ((((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousAt).div
            (continuous_const.mul (continuous_const.sub continuous_fst)).continuousAt hden)
      exact (h1.mul h2).mul continuousAt_const
    exact hcont_K.continuousWithinAt

/-- Continuity in space of `x ↦ ∫ y, K_t(x - y) * f y` for `t > 0` and bounded measurable `f`. -/
theorem continuous_integral_heatKernel_sub {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), heatKernel (t : ℝ) (x - y) * f y) := by
  have h := continuousOn_integral_heatKernel_sub (a := 0) ht hf_meas hf_bdd
  have hcomp : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), heatKernel ((t : ℝ) - 0) (x - y) * f y) Set.univ :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨⟨le_rfl, le_rfl⟩, trivial⟩)
  simpa only [sub_zero] using continuousOn_univ.mp hcomp

end HeatKernelIntegrals

/-! ### Smooth Positive Bounded Time Cutoff -/

section TimeCutoff

/-- Smooth bump centered at `t / 2` with inner radius `t / 2 + ε / 4` and outer radius
`t / 2 + ε / 2`. -/
noncomputable def timeBump (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) : ContDiffBump (t / 2) where
  rIn := t / 2 + ε / 4
  rOut := t / 2 + ε / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Smooth strictly positive bounded time cutoff equal to `t + ε - s` on `[0, t]` and constant
`ε / 2` outside `(-ε/2, t + ε/2)`. -/
noncomputable def timeCutoff (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) (s : ℝ) : ℝ :=
  ε / 2 + timeBump t ε ht hε s * (t + ε / 2 - s)

lemma contDiff_timeCutoff {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ContDiff ℝ 2 (timeCutoff t ε ht hε) :=
  contDiff_const.add ((timeBump t ε ht hε).contDiff.mul (contDiff_const.sub contDiff_id))

lemma half_le_timeCutoff {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (s : ℝ) :
    ε / 2 ≤ timeCutoff t ε ht hε s := by
  dsimp only [timeCutoff]
  by_cases hs : s < t + ε / 2
  · have h1 : 0 ≤ timeBump t ε ht hε s := (timeBump t ε ht hε).nonneg
    have h2 : 0 ≤ t + ε / 2 - s := by linarith
    linarith [mul_nonneg h1 h2]
  · push Not at hs
    have hdist : (timeBump t ε ht hε).rOut ≤ dist s (t / 2) := by
      rw [Real.dist_eq]
      have : t / 2 + ε / 2 ≤ s - t / 2 := by linarith
      exact this.trans (le_abs_self _)
    rw [(timeBump t ε ht hε).zero_of_le_dist hdist, zero_mul, add_zero]

lemma timeCutoff_eventuallyEq_on_Icc {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    timeCutoff t ε ht hε =ᶠ[𝓝 s] fun r ↦ t + ε - r := by
  have hmem : s ∈ ball (t / 2) (timeBump t ε ht hε).rIn := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [timeBump]
    constructor <;> linarith [hs.1, hs.2]
  filter_upwards [isOpen_ball.mem_nhds hmem] with r hr
  have h1 : timeBump t ε ht hε r = 1 :=
    (timeBump t ε ht hε).one_of_mem_closedBall (ball_subset_closedBall hr)
  simp only [timeCutoff, h1, one_mul]
  ring

lemma timeCutoff_eq_on_Icc {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc 0 t) :
    timeCutoff t ε ht hε s = t + ε - s :=
  (timeCutoff_eventuallyEq_on_Icc ht hε hs).self_of_nhds

lemma deriv_timeCutoff_eq_neg_one_on_Icc {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    deriv (timeCutoff t ε ht hε) s = -1 := by
  rw [(timeCutoff_eventuallyEq_on_Icc ht hε hs).deriv_eq]
  have h : HasDerivAt (fun r : ℝ ↦ t + ε - r) (0 - 1) s :=
    (hasDerivAt_const s (t + ε)).sub (hasDerivAt_id s)
  rw [zero_sub] at h
  exact h.deriv

lemma hasCompactSupport_timeCutoff_sub {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    HasCompactSupport (fun s ↦ timeCutoff t ε ht hε s - ε / 2) := by
  have heq : (fun s ↦ timeCutoff t ε ht hε s - ε / 2) =
      fun s ↦ timeBump t ε ht hε s * (t + ε / 2 - s) := by
    ext s; simp [timeCutoff]
  rw [heq]
  exact (timeBump t ε ht hε).hasCompactSupport.mul_right

lemma exists_bound_deriv_timeCutoff {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ C, ∀ s, |deriv (timeCutoff t ε ht hε) s| ≤ C := by
  have hsupp : HasCompactSupport (deriv (timeCutoff t ε ht hε)) := by
    have h : deriv (fun s ↦ timeCutoff t ε ht hε s - ε / 2) = deriv (timeCutoff t ε ht hε) := by
      ext s; exact deriv_sub_const (ε / 2)
    rw [← h]
    exact (hasCompactSupport_timeCutoff_sub ht hε).deriv
  have hcont : Continuous (deriv (timeCutoff t ε ht hε)) :=
    (contDiff_timeCutoff ht hε).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨C, fun s ↦ by simpa [Real.norm_eq_abs] using hC s⟩

lemma hasCompactSupport_sqrt_timeCutoff_sub {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    HasCompactSupport (fun s ↦ √(timeCutoff t ε ht hε s) - √(ε / 2)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_timeCutoff_sub ht hε).isCompact fun s hs ↦ ?_
  rw [Function.mem_support] at hs
  apply subset_tsupport
  rw [Function.mem_support]
  intro h0
  have heq : timeCutoff t ε ht hε s = ε / 2 := sub_eq_zero.mp h0
  exact hs (by rw [heq, sub_self])

lemma exists_bound_deriv_sqrt_timeCutoff {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (∃ D₁, ∀ s, |deriv (fun r ↦ √(timeCutoff t ε ht hε r)) s| ≤ D₁) ∧
      (∃ D₂, ∀ s, |deriv (deriv (fun r ↦ √(timeCutoff t ε ht hε r))) s| ≤ D₂) := by
  let σ : ℝ → ℝ := fun r ↦ √(timeCutoff t ε ht hε r)
  have hσ : ContDiff ℝ 2 σ :=
    (contDiff_timeCutoff ht hε).sqrt fun s ↦
      (lt_of_lt_of_le (half_pos hε) (half_le_timeCutoff ht hε s)).ne'
  have hsupp1 : HasCompactSupport (deriv σ) := by
    have h : deriv (fun r ↦ σ r - √(ε / 2)) = deriv σ := by
      ext s; exact deriv_sub_const _
    rw [← h]
    exact (hasCompactSupport_sqrt_timeCutoff_sub ht hε).deriv
  have hsupp2 : HasCompactSupport (deriv (deriv σ)) := hsupp1.deriv
  have hcont1 : Continuous (deriv σ) := hσ.continuous_deriv (by norm_num)
  have hcont2 : Continuous (deriv (deriv σ)) := by
    have h1 : ContDiff ℝ 1 (deriv σ) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hσ
      exact (contDiff_succ_iff_deriv.mp hσ).2.2
    exact h1.continuous_deriv le_rfl
  obtain ⟨D₁, hD₁⟩ := hcont1.bounded_above_of_compact_support hsupp1
  obtain ⟨D₂, hD₂⟩ := hcont2.bounded_above_of_compact_support hsupp2
  exact ⟨⟨D₁, fun s ↦ by simpa [Real.norm_eq_abs] using hD₁ s⟩,
    ⟨D₂, fun s ↦ by simpa [Real.norm_eq_abs] using hD₂ s⟩⟩

end TimeCutoff

/-! ### Space-Time $C^2$ Regularity of Time-Reparametrized Cauchy Heat Potentials -/

section SpaceTimeRegularity

variable {d : ℕ}

private lemma opNorm_fst_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.fst ℝ ℝ E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa only [one_mul, ContinuousLinearMap.coe_fst'] using norm_fst_le p

private lemma opNorm_snd_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.snd ℝ ℝ E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa only [one_mul, ContinuousLinearMap.coe_snd'] using norm_snd_le p

private lemma opNorm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using c.le_opNorm x)
      (norm_nonneg v)

private noncomputable def compSndMap (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ).flip
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private lemma opNorm_compSndMap_le (d : ℕ) : ‖compSndMap d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  calc ‖compSndMap d u‖
      = ‖u.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖ := rfl
    _ ≤ ‖u‖ * ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖u‖ * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_snd_le_one (EuclideanSpace ℝ (Fin d))) (norm_nonneg _)
    _ = ‖u‖ := mul_one _

private noncomputable def heatCompArg (σ : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  p.2 - σ p.1 • y

private noncomputable def heatCompArgDeriv (σ : ℝ → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)) -
    (deriv σ s • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight y

private noncomputable def heatCompG1 (h : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  heatKernel 1 y • (compSndMap d (fderiv ℝ h (heatCompArg σ p y)) -
    (deriv σ p.1 * fderiv ℝ h (heatCompArg σ p y) y) •
      ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private lemma hasFDerivAt_heatCompArg {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatCompArg σ q y)
      (heatCompArgDeriv σ p.1 y) p := by
  have h1 : HasDerivAt σ (deriv σ p.1) p.1 := (hσ p.1).hasDerivAt
  have hσp : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ σ q.1)
      (deriv σ p.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) p :=
    h1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)))
  exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d))).sub (hσp.smul_const y)

private lemma norm_heatCompArgDeriv_le {σ : ℝ → ℝ} {D₁ : ℝ} (hD₁ : ∀ s, |deriv σ s| ≤ D₁)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖heatCompArgDeriv σ s y‖ ≤ 1 + max D₁ 0 * ‖y‖ := by
  have h1 := opNorm_snd_le_one (EuclideanSpace ℝ (Fin d))
  have h2 : ‖(deriv σ s • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight y‖ ≤
      max D₁ 0 * ‖y‖ := by
    calc ‖(deriv σ s • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight y‖
        ≤ ‖deriv σ s • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ :=
          opNorm_smulRight_le _ _
      _ = |deriv σ s| * ‖ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ max D₁ 0 * 1 * ‖y‖ := by
          gcongr
          · exact (hD₁ s).trans (le_max_left _ _)
          · exact opNorm_fst_le_one (EuclideanSpace ℝ (Fin d))
      _ = max D₁ 0 * ‖y‖ := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma norm_heatCompG1_le {h : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ → ℝ}
    {C₁ D₁ : ℝ} (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hD₁ : ∀ s, |deriv σ s| ≤ D₁)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖heatCompG1 h σ p y‖ ≤
      max C₁ 0 * heatKernel 1 y + (max D₁ 0 * max C₁ 0) * (‖y‖ * heatKernel 1 y) := by
  set C₁' : ℝ := max C₁ 0
  set D₁' : ℝ := max D₁ 0
  have h1 : ‖compSndMap d (fderiv ℝ h (heatCompArg σ p y))‖ ≤ C₁' :=
    ((compSndMap d).le_opNorm _).trans
      ((mul_le_mul (opNorm_compSndMap_le d) ((hC₁ _).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h2 : ‖(deriv σ p.1 * fderiv ℝ h (heatCompArg σ p y) y) •
      ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ D₁' * C₁' * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hhy : |fderiv ℝ h (heatCompArg σ p y) y| ≤ C₁' * ‖y‖ := by
      simpa [Real.norm_eq_abs] using ((fderiv ℝ h (heatCompArg σ p y)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right ((hC₁ _).trans (le_max_left _ _)) (norm_nonneg y))
    calc |deriv σ p.1| * |fderiv ℝ h (heatCompArg σ p y) y| *
            ‖ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))‖
        ≤ (D₁' * (C₁' * ‖y‖)) * 1 :=
          mul_le_mul (mul_le_mul ((hD₁ _).trans (le_max_left _ _)) hhy (abs_nonneg _)
            (le_max_right _ _)) (opNorm_fst_le_one _) (norm_nonneg _) (by positivity)
      _ = D₁' * C₁' * ‖y‖ := by ring
  rw [heatCompG1, norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos y).le]
  calc heatKernel 1 y * ‖compSndMap d (fderiv ℝ h (heatCompArg σ p y)) -
          (deriv σ p.1 * fderiv ℝ h (heatCompArg σ p y) y) •
            ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))‖
      ≤ heatKernel 1 y * (C₁' + D₁' * C₁' * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
          (heatKernel_pos one_pos y).le
    _ = C₁' * heatKernel 1 y + (D₁' * C₁') * (‖y‖ * heatKernel 1 y) := by ring

private lemma continuous_heatCompG1_y {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) (σ : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ heatCompG1 h σ p y) := by
  have hΦ_y : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ heatCompArg σ p y) :=
    continuous_const.sub (continuous_const_smul (σ p.1))
  have hdf_y : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ h (heatCompArg σ p y)) :=
    (hh.continuous_fderiv (by norm_num)).comp hΦ_y
  refine (contDiff_heatKernel (k := 0) 1).continuous.smul ?_
  refine ((compSndMap d).continuous.comp hdf_y).sub ?_
  exact (continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp
    (hdf_y.prodMk continuous_id))).smul continuous_const

private lemma hasFDerivAt_integral_heatKernel_one_mul_comp
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) {D₁ : ℝ} (hD₁ : ∀ s, |deriv σ s| ≤ D₁)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ y : EuclideanSpace ℝ (Fin d), heatKernel 1 y * h (heatCompArg σ q y))
      (∫ y : EuclideanSpace ℝ (Fin d), heatCompG1 h σ p y) p := by
  let E := EuclideanSpace ℝ (Fin d)
  have hK0_int : Integrable (fun y : E ↦ heatKernel 1 y) := integrable_heatKernel one_pos
  have hK1_int : Integrable (fun y : E ↦ ‖y‖ * heatKernel 1 y) := by
    simpa only [rpow_one] using integrable_norm_rpow_mul_heatKernel (E := E) one_pos zero_le_one
  have hmeas_q : ∀ q : ℝ × E, AEStronglyMeasurable
      (fun y : E ↦ heatKernel 1 y * h (heatCompArg σ q y)) volume := fun q ↦
    ((contDiff_heatKernel (k := 0) 1).continuous.mul
      (hh.continuous.comp (continuous_const.sub (continuous_const_smul (σ q.1))))
    ).aestronglyMeasurable
  have hint_p : Integrable (fun y : E ↦ heatKernel 1 y * h (heatCompArg σ p y)) :=
    (hK0_int.mul_const (max C₀ 0)).mono' (hmeas_q p) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos one_pos y).le]
      exact mul_le_mul_of_nonneg_left ((hC₀ _).trans (le_max_left _ _))
        (heatKernel_pos one_pos y).le)
  have hG_deriv : ∀ q y, HasFDerivAt
      (fun r : ℝ × E ↦ heatKernel 1 y * h (heatCompArg σ r y)) (heatCompG1 h σ q y) q := by
    intro q y
    have hcomp := (hh.differentiable (by norm_num) (heatCompArg σ q y)).hasFDerivAt.comp q
      (hasFDerivAt_heatCompArg (hσ.differentiable (by norm_num)) q y)
    have heq : (fderiv ℝ h (heatCompArg σ q y)).comp (heatCompArgDeriv σ q.1 y) =
        compSndMap d (fderiv ℝ h (heatCompArg σ q y)) -
          (deriv σ q.1 * fderiv ℝ h (heatCompArg σ q y) y) •
            ContinuousLinearMap.fst ℝ ℝ E := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [compSndMap, heatCompArgDeriv, ContinuousLinearMap.comp_apply,
        FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, map_sub, map_smul, smul_eq_mul]
      ring
    rw [heq] at hcomp
    exact hcomp.const_mul (heatKernel 1 y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun y ↦ max C₁ 0 * heatKernel 1 y +
      (max D₁ 0 * max C₁ 0) * (‖y‖ * heatKernel 1 y))
    Filter.univ_mem (Filter.Eventually.of_forall hmeas_q) hint_p
    (continuous_heatCompG1_y hh σ p).aestronglyMeasurable
    (Eventually.of_forall fun y q _ ↦ norm_heatCompG1_le hC₁ hD₁ q y)
    ((hK0_int.const_mul (max C₁ 0)).add (hK1_int.const_mul (max D₁ 0 * max C₁ 0)))
    (Eventually.of_forall fun y q _ ↦ hG_deriv q y)

private noncomputable def heatCompG2 (h : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :=
  let E := EuclideanSpace ℝ (Fin d)
  let D2L := (fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y)
  let DB : (ℝ × E) →L[ℝ] ℝ :=
    (fderiv ℝ h (heatCompArg σ p y) y) •
      (deriv (deriv σ) p.1 • ContinuousLinearMap.fst ℝ ℝ E) +
    deriv σ p.1 • ((ContinuousLinearMap.apply ℝ ℝ y).comp D2L)
  heatKernel 1 y • ((compSndMap d).comp D2L -
    DB.smulRight (ContinuousLinearMap.fst ℝ ℝ E))

private lemma hasFDerivAt_heatCompG1 {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatCompG1 h σ q y)
      (heatCompG2 h σ p y) p := by
  let E := EuclideanSpace ℝ (Fin d)
  have hσ'_cd1 : ContDiff ℝ 1 (deriv σ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hσ
    exact (contDiff_succ_iff_deriv.mp hσ).2.2
  have hh'_diff : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hΦ := hasFDerivAt_heatCompArg (hσ.differentiable (by norm_num)) p y
  have hdf2 : HasFDerivAt (fun q : ℝ × E ↦ fderiv ℝ h (heatCompArg σ q y))
      ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y)) p :=
    (hh'_diff (heatCompArg σ p y)).hasFDerivAt.comp p hΦ
  have hA := (compSndMap d).hasFDerivAt.comp p hdf2
  have hσ'p : HasFDerivAt (fun q : ℝ × E ↦ deriv σ q.1)
      (deriv (deriv σ) p.1 • ContinuousLinearMap.fst ℝ ℝ E) p :=
    ((hσ'_cd1.differentiable one_ne_zero p.1).hasDerivAt).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E))
  have heval := (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp p hdf2
  have hB := hσ'p.mul heval
  rw [add_comm] at hB
  exact (hA.sub (hB.smul_const (ContinuousLinearMap.fst ℝ ℝ E))).const_smul (heatKernel 1 y)

private lemma norm_heatCompG2_le {h : EuclideanSpace ℝ (Fin d) → ℝ} {σ : ℝ → ℝ}
    {C₁ C₂ D₁ D₂ : ℝ} (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    (hD₁ : ∀ s, |deriv σ s| ≤ D₁) (hD₂ : ∀ s, |deriv (deriv σ) s| ≤ D₂)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖heatCompG2 h σ p y‖ ≤
      max C₂ 0 * heatKernel 1 y +
        (max C₂ 0 * max D₁ 0 + max D₂ 0 * max C₁ 0 + max D₁ 0 * max C₂ 0) *
          (‖y‖ * heatKernel 1 y) +
        (max D₁ 0 * max C₂ 0 * max D₁ 0) * (‖y‖ ^ 2 * heatKernel 1 y) := by
  let E := EuclideanSpace ℝ (Fin d)
  set C₁' : ℝ := max C₁ 0
  set C₂' : ℝ := max C₂ 0
  set D₁' : ℝ := max D₁ 0
  set D₂' : ℝ := max D₂ 0
  have hD2L : ‖(fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y)‖ ≤
      C₂' * (1 + D₁' * ‖y‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hC₂ _).trans (le_max_left _ _)) (norm_heatCompArgDeriv_le hD₁ p.1 y)
        (norm_nonneg _) (le_max_right _ _))
  have hA_norm : ‖(compSndMap d).comp
      ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y))‖ ≤
      C₂' * (1 + D₁' * ‖y‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (opNorm_compSndMap_le d) hD2L (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hB1 : ‖(fderiv ℝ h (heatCompArg σ p y) y) •
      (deriv (deriv σ) p.1 • ContinuousLinearMap.fst ℝ ℝ E)‖ ≤ D₂' * C₁' * ‖y‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hhy : |fderiv ℝ h (heatCompArg σ p y) y| ≤ C₁' * ‖y‖ := by
      simpa [Real.norm_eq_abs] using ((fderiv ℝ h (heatCompArg σ p y)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right ((hC₁ _).trans (le_max_left _ _)) (norm_nonneg y))
    calc |fderiv ℝ h (heatCompArg σ p y) y| *
            (|deriv (deriv σ) p.1| * ‖ContinuousLinearMap.fst ℝ ℝ E‖)
        ≤ (C₁' * ‖y‖) * (D₂' * 1) :=
          mul_le_mul hhy (mul_le_mul ((hD₂ _).trans (le_max_left _ _)) (opNorm_fst_le_one E)
            (norm_nonneg _) (le_max_right _ _)) (by positivity) (by positivity)
      _ = D₂' * C₁' * ‖y‖ := by ring
  have hB2 : ‖deriv σ p.1 • ((ContinuousLinearMap.apply ℝ ℝ y).comp
      ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y)))‖ ≤
      D₁' * (‖y‖ * (C₂' * (1 + D₁' * ‖y‖))) := by
    rw [norm_smul, Real.norm_eq_abs]
    have happly_norm : ‖ContinuousLinearMap.apply ℝ ℝ y‖ ≤ ‖y‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ by
        simpa only [ContinuousLinearMap.apply_apply, mul_comm] using u.le_opNorm y
    have happ : ‖(ContinuousLinearMap.apply ℝ ℝ y).comp
        ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y))‖ ≤
        ‖y‖ * (C₂' * (1 + D₁' * ‖y‖)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul happly_norm hD2L (norm_nonneg _) (norm_nonneg y))
    exact mul_le_mul ((hD₁ _).trans (le_max_left _ _)) happ (norm_nonneg _) (le_max_right _ _)
  have hDB_norm : ‖((fderiv ℝ h (heatCompArg σ p y) y) •
      (deriv (deriv σ) p.1 • ContinuousLinearMap.fst ℝ ℝ E) +
      deriv σ p.1 • ((ContinuousLinearMap.apply ℝ ℝ y).comp
        ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ p y)).comp (heatCompArgDeriv σ p.1 y)))).smulRight
      (ContinuousLinearMap.fst ℝ ℝ E)‖ ≤
      D₂' * C₁' * ‖y‖ + D₁' * (‖y‖ * (C₂' * (1 + D₁' * ‖y‖))) :=
    (opNorm_smulRight_le _ _).trans ((mul_le_mul ((norm_add_le _ _).trans (add_le_add hB1 hB2))
      (opNorm_fst_le_one E) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  dsimp only [heatCompG2]
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos one_pos y).le]
  calc heatKernel 1 y * _
      ≤ heatKernel 1 y * (C₂' * (1 + D₁' * ‖y‖) +
          (D₂' * C₁' * ‖y‖ + D₁' * (‖y‖ * (C₂' * (1 + D₁' * ‖y‖))))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hA_norm hDB_norm))
          (heatKernel_pos one_pos y).le
    _ = C₂' * heatKernel 1 y +
          (C₂' * D₁' + D₂' * C₁' + D₁' * C₂') * (‖y‖ * heatKernel 1 y) +
          (D₁' * C₂' * D₁') * (‖y‖ ^ 2 * heatKernel 1 y) := by ring

private lemma continuous_heatCompG2 {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) :
    Continuous (Function.uncurry (heatCompG2 h σ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hσ'_cd1 : ContDiff ℝ 1 (deriv σ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hσ
    exact (contDiff_succ_iff_deriv.mp hσ).2.2
  have hh'_cd1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hΦ_cont : Continuous (fun q : (ℝ × E) × E ↦ heatCompArg σ q.1 q.2) :=
    (continuous_snd.comp continuous_fst).sub
      ((hσ.continuous.comp (continuous_fst.comp continuous_fst)).smul continuous_snd)
  have hσ'_cont : Continuous (deriv σ) := hσ.continuous_deriv (by norm_num)
  have hσ''_cont : Continuous (deriv (deriv σ)) := hσ'_cd1.continuous_deriv le_rfl
  have hdf1_cont : Continuous (fun q : (ℝ × E) × E ↦ fderiv ℝ h (heatCompArg σ q.1 q.2)) :=
    (hh.continuous_fderiv (by norm_num)).comp hΦ_cont
  have hdf2_cont :
      Continuous (fun q : (ℝ × E) × E ↦ fderiv ℝ (fderiv ℝ h) (heatCompArg σ q.1 q.2)) :=
    (hh'_cd1.continuous_fderiv one_ne_zero).comp hΦ_cont
  have hL_cont : Continuous (fun q : (ℝ × E) × E ↦ heatCompArgDeriv σ q.1.1 q.2) := by
    have hsmulR : Continuous (fun r : ((ℝ × E) →L[ℝ] ℝ) × E ↦ r.1.smulRight r.2) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × E) E).isBoundedBilinearMap.continuous
    exact continuous_const.sub (hsmulR.comp
      (((hσ'_cont.comp (continuous_fst.comp continuous_fst)).smul continuous_const).prodMk
        continuous_snd))
  have hD2L_cont : Continuous (fun q : (ℝ × E) × E ↦
      (fderiv ℝ (fderiv ℝ h) (heatCompArg σ q.1 q.2)).comp (heatCompArgDeriv σ q.1.1 q.2)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × E) E (E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp
      (hdf2_cont.prodMk hL_cont)
  have hA_cont :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) (E →L[ℝ] ℝ) ((ℝ × E) →L[ℝ] ℝ))
      (compSndMap d)).continuous.comp hD2L_cont
  have hDB_cont : Continuous (fun q : (ℝ × E) × E ↦
      (fderiv ℝ h (heatCompArg σ q.1 q.2) q.2) •
        (deriv (deriv σ) q.1.1 • ContinuousLinearMap.fst ℝ ℝ E) +
      deriv σ q.1.1 • ((ContinuousLinearMap.apply ℝ ℝ q.2).comp
        ((fderiv ℝ (fderiv ℝ h) (heatCompArg σ q.1 q.2)).comp
          (heatCompArgDeriv σ q.1.1 q.2)))) := by
    have ht1 :=
      (isBoundedBilinearMap_apply.continuous.comp (hdf1_cont.prodMk continuous_snd)).smul
        ((hσ''_cont.comp (continuous_fst.comp continuous_fst)).smul
          (continuous_const (y := ContinuousLinearMap.fst ℝ ℝ E)))
    have h1 : Continuous (fun y : E ↦ ContinuousLinearMap.apply ℝ ℝ y) :=
      (LinearMap.mkContinuous
        { toFun := fun y : E ↦ ContinuousLinearMap.apply ℝ ℝ y
          map_add' := fun y₁ y₂ ↦ by ext L; simp
          map_smul' := fun c y ↦ by ext L; simp }
        1 fun y ↦ by
          rw [one_mul]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun L ↦ by
            simpa [mul_comm] using L.le_opNorm y).continuous
    have happ_cont :=
      (ContinuousLinearMap.compL ℝ (ℝ × E) (E →L[ℝ] ℝ) ℝ).isBoundedBilinearMap.continuous.comp
        ((h1.comp continuous_snd).prodMk hD2L_cont)
    exact ht1.add ((hσ'_cont.comp (continuous_fst.comp continuous_fst)).smul happ_cont)
  have hsmulFst :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) ((ℝ × E) →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp hDB_cont
  exact ((contDiff_heatKernel (k := 0) 1).continuous.comp continuous_snd).smul
    (hA_cont.sub hsmulFst)

/-- Joint space-time `C^2` regularity of `(s, x) ↦ ∫ y, K_1(y) * h(x - σ(s) • y)` for `C^2`
bounded-derivative `h` and `C^2` bounded-derivative `σ`. -/
theorem contDiff_two_integral_heatKernel_one_mul_comp
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    {D₁ D₂ : ℝ} (hD₁ : ∀ s, |deriv σ s| ≤ D₁) (hD₂ : ∀ s, |deriv (deriv σ) s| ≤ D₂) :
    ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), heatKernel 1 y * h (p.2 - σ p.1 • y)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hK0_int : Integrable (fun y : E ↦ heatKernel 1 y) := integrable_heatKernel one_pos
  have hK1_int : Integrable (fun y : E ↦ ‖y‖ * heatKernel 1 y) := by
    simpa only [rpow_one] using integrable_norm_rpow_mul_heatKernel (E := E) one_pos zero_le_one
  have hK2_int : Integrable (fun y : E ↦ ‖y‖ ^ 2 * heatKernel 1 y) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] using
      integrable_norm_rpow_mul_heatKernel (E := E) one_pos (by norm_num : (0 : ℝ) ≤ 2)
  have hF_deriv : ∀ p : ℝ × E, HasFDerivAt
      (fun q : ℝ × E ↦ ∫ y : E, heatKernel 1 y * h (heatCompArg σ q y))
      (∫ y : E, heatCompG1 h σ p y) p :=
    fun p ↦ hasFDerivAt_integral_heatKernel_one_mul_comp hh hC₀ hC₁ hσ hD₁ p
  have hfderiv_eq :
      fderiv ℝ (fun q : ℝ × E ↦ ∫ y : E, heatKernel 1 y * h (heatCompArg σ q y)) =
        fun p ↦ ∫ y : E, heatCompG1 h σ p y :=
    funext fun p ↦ (hF_deriv p).fderiv
  let K₀ : ℝ := max C₂ 0
  let K₁ : ℝ := max C₂ 0 * max D₁ 0 + max D₂ 0 * max C₁ 0 + max D₁ 0 * max C₂ 0
  let K₂ : ℝ := max D₁ 0 * max C₂ 0 * max D₁ 0
  have hbound2_int : Integrable (fun y : E ↦
      K₀ * heatKernel 1 y + K₁ * (‖y‖ * heatKernel 1 y) + K₂ * (‖y‖ ^ 2 * heatKernel 1 y)) :=
    ((hK0_int.const_mul K₀).add (hK1_int.const_mul K₁)).add (hK2_int.const_mul K₂)
  have hG2_cont : Continuous (Function.uncurry (heatCompG2 h σ)) := continuous_heatCompG2 hh hσ
  have hF1_deriv : ∀ p : ℝ × E, HasFDerivAt
      (fun q : ℝ × E ↦ ∫ y : E, heatCompG1 h σ q y) (∫ y : E, heatCompG2 h σ p y) p := fun p ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun y ↦ K₀ * heatKernel 1 y + K₁ * (‖y‖ * heatKernel 1 y) +
        K₂ * (‖y‖ ^ 2 * heatKernel 1 y))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun q ↦ (continuous_heatCompG1_y hh σ q).aestronglyMeasurable)
      (((hK0_int.const_mul (max C₁ 0)).add (hK1_int.const_mul (max D₁ 0 * max C₁ 0))).mono'
        (continuous_heatCompG1_y hh σ p).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ norm_heatCompG1_le hC₁ hD₁ p y))
      (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y q _ ↦ norm_heatCompG2_le hC₁ hC₂ hD₁ hD₂ q y)
      hbound2_int
      (Eventually.of_forall fun y q _ ↦ hasFDerivAt_heatCompG1 hh hσ q y)
  have hfderiv2_eq : fderiv ℝ (fun q : ℝ × E ↦ ∫ y : E, heatCompG1 h σ q y) =
      fun p ↦ ∫ y : E, heatCompG2 h σ p y :=
    funext fun p ↦ (hF1_deriv p).fderiv
  have hfderiv2_cont : Continuous (fun p : ℝ × E ↦ ∫ y : E, heatCompG2 h σ p y) :=
    continuous_of_dominated
      (fun p ↦ (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p ↦ Eventually.of_forall fun y ↦ norm_heatCompG2_le hC₁ hC₂ hD₁ hD₂ p y)
      hbound2_int
      (Eventually.of_forall fun y ↦ hG2_cont.comp (continuous_id.prodMk continuous_const))
  change ContDiff ℝ 2 (fun q : ℝ × E ↦ ∫ y : E, heatKernel 1 y * h (heatCompArg σ q y))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun p ↦ (hF_deriv p).differentiableAt, fun h ↦ absurd h (by norm_num), ?_⟩
  rw [hfderiv_eq, contDiff_one_iff_fderiv]
  exact ⟨fun p ↦ (hF1_deriv p).differentiableAt, by rw [hfderiv2_eq]; exact hfderiv2_cont⟩

/-- Space-time `C^2` regularity of `(s, x) ↦ heatCauchyPotential h (timeCutoff t ε ht hε s) x`. -/
theorem contDiff_heatCauchyPotential_timeCutoff
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatCauchyPotential h (timeCutoff t ε ht hε p.1) p.2) := by
  let σ : ℝ → ℝ := fun r ↦ √(timeCutoff t ε ht hε r)
  have hσ : ContDiff ℝ 2 σ :=
    (contDiff_timeCutoff ht hε).sqrt fun s ↦
      (lt_of_lt_of_le (half_pos hε) (half_le_timeCutoff ht hε s)).ne'
  obtain ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ := exists_bound_deriv_sqrt_timeCutoff ht hε
  simpa only [heatCauchyPotential_def, smul_eq_mul] using
    contDiff_two_integral_heatKernel_one_mul_comp hh hC₀ hC₁ hC₂ hσ hD₁ hD₂

/-- Time derivative of `r ↦ heatCauchyPotential h (timeCutoff t ε ht hε r) x`. -/
theorem hasDerivAt_heatCauchyPotential_timeCutoff
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ heatCauchyPotential h (timeCutoff t ε ht hε r) x)
      (Δ (heatCauchyPotential h (timeCutoff t ε ht hε s)) x *
        deriv (timeCutoff t ε ht hε) s) s := by
  have hτ_pos : 0 < timeCutoff t ε ht hε s :=
    lt_of_lt_of_le (half_pos hε) (half_le_timeCutoff ht hε s)
  have h1 : HasDerivAt (fun u ↦ heatCauchyPotential h u x)
      (heatCauchyPotential (Δ h) (timeCutoff t ε ht hε s) x) (timeCutoff t ε ht hε s) :=
    hasDerivAt_heatCauchyPotential hh
      (fun y ↦ by simpa [Real.norm_eq_abs] using hC₀ y) hC₁ hC₂ hτ_pos x
  rw [← laplacian_heatCauchyPotential hh hC₁ hC₂] at h1
  have h2 : HasDerivAt (timeCutoff t ε ht hε) (deriv (timeCutoff t ε ht hε) s) s :=
    ((contDiff_timeCutoff ht hε).differentiable (by norm_num) s).hasDerivAt
  exact h1.comp s h2

/-- The backward heat equation `∂_s φ + Δ φ = 0` holds on `[0, t]` for the time-cutoff Cauchy
potential. -/
theorem deriv_add_laplacian_heatCauchyPotential_timeCutoff
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc 0 t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun r ↦ heatCauchyPotential h (timeCutoff t ε ht hε r) x) s +
      Δ (heatCauchyPotential h (timeCutoff t ε ht hε s)) x = 0 := by
  rw [(hasDerivAt_heatCauchyPotential_timeCutoff hh hC₀ hC₁ hC₂ ht hε s x).deriv,
    deriv_timeCutoff_eq_neg_one_on_Icc ht hε hs]
  ring

/-- Uniform bounds on the value, time derivative, spatial gradient, and Laplacian of
`(s, x) ↦ heatCauchyPotential h (timeCutoff t ε ht hε s) x`. -/
theorem bounds_heatCauchyPotential_timeCutoff
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    {C₀ C₁ C₂ : ℝ} (hC₀ : ∀ x, |h x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₁) (hC₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C₂)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (∃ M, ∀ s x, |heatCauchyPotential h (timeCutoff t ε ht hε s) x| ≤ M) ∧
    (∃ M, ∀ s x, |deriv (fun r ↦ heatCauchyPotential h (timeCutoff t ε ht hε r) x) s| ≤ M) ∧
    (∃ M, ∀ s x, ‖fderiv ℝ (heatCauchyPotential h (timeCutoff t ε ht hε s)) x‖ ≤ M) ∧
    (∃ M, ∀ s x, |Δ (heatCauchyPotential h (timeCutoff t ε ht hε s)) x| ≤ M) := by
  have hC₀_norm : ∀ y, ‖h y‖ ≤ C₀ := fun y ↦ by rw [Real.norm_eq_abs]; exact hC₀ y
  have hΔh : ∀ y, ‖Δ h y‖ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) * max C₂ 0 := fun y ↦
    (norm_laplacian_le h y).trans
      (mul_le_mul_of_nonneg_left ((hC₂ y).trans (le_max_left _ _)) (Nat.cast_nonneg _))
  have hΔ_bdd : ∀ s x, |Δ (heatCauchyPotential h (timeCutoff t ε ht hε s)) x| ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) * max C₂ 0 := fun s x ↦ by
    rw [laplacian_heatCauchyPotential hh hC₁ hC₂, ← Real.norm_eq_abs]
    exact norm_heatCauchyPotential_le hΔh (timeCutoff t ε ht hε s) x
  obtain ⟨B, hB⟩ := exists_bound_deriv_timeCutoff ht hε
  refine ⟨⟨C₀, fun s x ↦ by
      rw [← Real.norm_eq_abs]
      exact norm_heatCauchyPotential_le hC₀_norm (timeCutoff t ε ht hε s) x⟩,
    ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) * max C₂ 0 * max B 0, fun s x ↦ by
      rw [(hasDerivAt_heatCauchyPotential_timeCutoff hh hC₀ hC₁ hC₂ ht hε s x).deriv, abs_mul]
      exact mul_le_mul (hΔ_bdd s x) ((hB s).trans (le_max_left _ _)) (abs_nonneg _)
        (by positivity)⟩,
    ⟨C₁, fun s x ↦ by
      rw [fderiv_heatCauchyPotential (hh.of_le one_le_two) hC₁]
      exact norm_heatCauchyPotential_le hC₁ (timeCutoff t ε ht hε s) x⟩,
    ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) * max C₂ 0, hΔ_bdd⟩⟩

end SpaceTimeRegularity

/-! ### Heat-Kernel Mollification of Bounded Continuous Data -/

section Mollification

variable {d : ℕ}

/-- Positive-time heat convolution of bounded continuous data is `C^2` with uniformly bounded
value, gradient, and Hessian. -/
theorem heatKernel_conv_smooth_bounds {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ContDiff ℝ 2 (heatKernel δ ⋆ f) ∧
    (∀ x, |(heatKernel δ ⋆ f) x| ≤ C) ∧
    (∃ C₁, ∀ x, ‖fderiv ℝ (heatKernel δ ⋆ f) x‖ ≤ C₁) ∧
    (∃ C₂, ∀ x, ‖fderiv ℝ (fderiv ℝ (heatKernel δ ⋆ f)) x‖ ≤ C₂) := by
  let _ := hf_cont
  have hM : ∀ᵐ y, ‖f y‖ ≤ C := ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y
  have hcd : ContDiff ℝ ∞ (heatKernel δ ⋆ f) :=
    contDiff_heatKernel_convolution hδ hM
  refine ⟨hcd.of_le (by simp),
    fun x ↦ by simpa [Real.norm_eq_abs] using norm_heatKernel_convolution_le hδ hM x,
    ⟨(∫ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 1 (heatKernel δ) z‖) * C, fun x ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact norm_iteratedFDeriv_heatKernel_convolution_le hδ hM 1 x⟩,
    ⟨(∫ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 (heatKernel δ) z‖) * C, fun x ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact norm_iteratedFDeriv_heatKernel_convolution_le hδ hM 2 x⟩⟩

/-- Pointwise convergence `(K_{1/(n+1)} ⋆ f)(x) → f(x)` for bounded continuous `f`. -/
theorem tendsto_heatKernel_conv_inv_succ {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ (heatKernel (1 / ((n : ℝ) + 1)) ⋆ f) x) atTop (𝓝 (f x)) := by
  have h := tendsto_heatKernel_convolution hf_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y) (hf_cont.continuousAt (x := x))
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  exact h.comp (h1.prodMk tendsto_const_nhds)

end Mollification

end ProbabilityTheory
