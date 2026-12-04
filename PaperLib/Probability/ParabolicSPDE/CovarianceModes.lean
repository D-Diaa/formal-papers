module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Covariance Mode Decomposition, Heat Regularization, and Radial Cutoffs

This module supplies the analytic tools shared by both the uniqueness and existence proofs for the
Mytnik–Xiong random-environment super-Brownian motion martingale problem:

* **Smooth radial cutoffs** (`covRadialCutoff`): a `C^∞_b` family `χ_R` vanishing on `‖x‖ ≤ R / 2`,
  equal to `1` on `‖x‖ ≥ R`, monotone nonincreasing in `R`, with `O(R⁻¹)` gradient and `O(R⁻²)`
  Laplacian.
* **Heat semigroup bridge** (`heatSemigroupApply_eq_heatCauchyPotential`): identifies
  `heatSemigroupApply` with `TauCeti.heatCauchyPotential` and proves `Δ (P_t f) = P_t (Δ f)` for
  all `f` satisfying `IsBoundedC2` (without requiring a full Hessian bound).
* **Cholesky / Schur-complement covariance modes** (`exists_covariance_modes`): constructs
  continuous bounded modes `h_k` for any `IsEnvironmentCovariance g` with `∑_{k < N} h_k(x)^2 ≤
  g(x, x)`, pointwise and compact-uniform convergence `∑_{k < N} h_k(x) h_k(y) → g(x, y)`, and
  smooth heat-regularized finite-rank approximations `g_{N, ε}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal Convolution RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Smooth Radial Cutoffs -/

section RadialCutoff

variable {d : ℕ}

/-- Smooth radial transition profile vanishing on `s ≤ 1 / 4` and equal to `1` on `s ≥ 1`. -/
noncomputable def covRadialCutoffProfile (s : ℝ) : ℝ :=
  Real.smoothTransition ((4 * s - 1) / 3)

/-- Unit-scale smooth radial cutoff `x ↦ covRadialCutoffProfile (‖x‖ ^ 2)`. -/
noncomputable def unitRadialCutoff (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  covRadialCutoffProfile (‖x‖ ^ 2)

/-- Smooth radial cutoff `χ_R(x) = unitRadialCutoff (R⁻¹ • x)`, vanishing on `‖x‖ ≤ R / 2` and
equal to `1` on `‖x‖ ≥ R`. -/
noncomputable def covRadialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitRadialCutoff (R⁻¹ • x)

/-- Definitional equation for `covRadialCutoff`. -/
lemma covRadialCutoff_def (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    covRadialCutoff R x = unitRadialCutoff (R⁻¹ • x) := rfl

@[simp]
theorem covRadialCutoff_zero (x : EuclideanSpace ℝ (Fin d)) :
    covRadialCutoff 0 x = 0 := by
  rw [covRadialCutoff_def, inv_zero, zero_smul]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

@[simp]
theorem covRadialCutoff_apply_zero (R : ℝ) :
    covRadialCutoff R (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [covRadialCutoff_def, smul_zero]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

lemma contDiff_radialCutoffProfile {n : ℕ∞} : ContDiff ℝ n covRadialCutoffProfile :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)

/-- Smoothness of `unitRadialCutoff`. -/
theorem contDiff_unitRadialCutoff {n : ℕ∞} :
    ContDiff ℝ n (unitRadialCutoff (d := d)) :=
  contDiff_radialCutoffProfile.comp (contDiff_id.norm_sq ℝ)

/-- Smoothness of `covRadialCutoff R`. -/
theorem contDiff_radialCutoff {n : ℕ∞} (R : ℝ) :
    ContDiff ℝ n (covRadialCutoff (d := d) R) :=
  contDiff_unitRadialCutoff.comp (contDiff_const_smul R⁻¹)

/-- `covRadialCutoff R x` is nonnegative. -/
theorem covRadialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ covRadialCutoff R x :=
  Real.smoothTransition.nonneg _

/-- `covRadialCutoff R x` is at most `1`. -/
theorem covRadialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    covRadialCutoff R x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `unitRadialCutoff` vanishes on `‖x‖ ≤ 1 / 2`. -/
theorem unitRadialCutoff_eq_zero_of_norm_le {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) :
    unitRadialCutoff x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  linarith

/-- `unitRadialCutoff` equals `1` on `1 ≤ ‖x‖`. -/
theorem unitRadialCutoff_eq_one_of_le_norm {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    unitRadialCutoff x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  linarith

/-- `covRadialCutoff R` vanishes on `‖x‖ ≤ R / 2` for `R > 0`. -/
theorem covRadialCutoff_eq_zero_of_norm_le {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R / 2) :
    covRadialCutoff R x = 0 := by
  apply unitRadialCutoff_eq_zero_of_norm_le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
  linarith

/-- `covRadialCutoff R` equals `1` on `R ≤ ‖x‖` for `R > 0`. -/
theorem covRadialCutoff_eq_one_of_le_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : R ≤ ‖x‖) :
    covRadialCutoff R x = 1 := by
  apply unitRadialCutoff_eq_one_of_le_norm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), le_inv_mul_iff₀ hR]
  linarith

/-- `covRadialCutoff R` is antitone in `R > 0`. -/
theorem covRadialCutoff_anti {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    covRadialCutoff R₂ x ≤ covRadialCutoff R₁ x := by
  apply Real.smoothTransition.monotone
  have hR₂ : 0 < R₂ := hR₁.trans_le hR
  have hinv : R₂⁻¹ ≤ R₁⁻¹ := inv_anti₀ hR₁ hR
  have hnorm : ‖R₂⁻¹ • x‖ ≤ ‖R₁⁻¹ • x‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR₂), abs_of_pos (inv_pos.mpr hR₁)]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg x)
  have hsq : ‖R₂⁻¹ • x‖ ^ 2 ≤ ‖R₁⁻¹ • x‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (R₂⁻¹ • x), norm_nonneg (R₁⁻¹ • x)]) hnorm
  linarith

/-- `1 - covRadialCutoff R` has compact support for `R > 0`. -/
theorem hasCompactSupport_one_sub_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - covRadialCutoff R x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hx (by rw [covRadialCutoff_eq_one_of_le_norm hR hlt.le, sub_self])

/-- `fderiv` of `unitRadialCutoff` vanishes outside `ball 0 1`. -/
lemma fderiv_unitRadialCutoff_eq_zero_of_one_lt {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    fderiv ℝ (unitRadialCutoff (d := d)) x = 0 := by
  have hev : unitRadialCutoff (d := d) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact unitRadialCutoff_eq_one_of_le_norm (le_of_lt hy)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- `Δ` of `unitRadialCutoff` vanishes outside `ball 0 1`. -/
lemma laplacian_unitRadialCutoff_eq_zero_of_one_lt {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    Δ (unitRadialCutoff (d := d)) x = 0 := by
  have hev : unitRadialCutoff (d := d) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact unitRadialCutoff_eq_one_of_le_norm (le_of_lt hy)
  rw [(laplacian_congr_nhds hev).eq_of_nhds]; simp

/-- Uniform `O(R⁻¹)` gradient and `O(R⁻²)` Laplacian bounds for `covRadialCutoff R`. -/
theorem exists_radialCutoff_deriv_bounds (d : ℕ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (covRadialCutoff R) x‖ ≤ C₁ / R ∧ |Δ (covRadialCutoff R) x| ≤ C₂ / R ^ 2 := by
  have hcont1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ unitRadialCutoff y‖) :=
    ((contDiff_unitRadialCutoff (n := 2)).continuous_fderiv (by norm_num)).norm
  have hcont2 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ |Δ (unitRadialCutoff (d := d)) y|) :=
    (contDiff_unitRadialCutoff (n := 2)).continuous_laplacian.abs
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := isCompact_closedBall 0 2
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max C₁ 0, le_max_right _ _, max C₂ 0, le_max_right _ _, fun {R} hR x ↦ ?_⟩
  have hbd1 : ∀ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ unitRadialCutoff y‖ ≤ max C₁ 0 := by
    intro y
    by_cases hy : ‖y‖ ≤ 2
    · have h := hC₁ y (mem_closedBall_zero_iff.mpr hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    · push Not at hy
      rw [fderiv_unitRadialCutoff_eq_zero_of_one_lt (by linarith), norm_zero]
      exact le_max_right _ _
  have hbd2 : ∀ y : EuclideanSpace ℝ (Fin d), |Δ unitRadialCutoff y| ≤ max C₂ 0 := by
    intro y
    by_cases hy : ‖y‖ ≤ 2
    · have h := hC₂ y (mem_closedBall_zero_iff.mpr hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    · push Not at hy
      rw [laplacian_unitRadialCutoff_eq_zero_of_one_lt (by linarith), abs_zero]
      exact le_max_right _ _
  constructor
  · have hfd : HasFDerivAt (covRadialCutoff R)
        ((fderiv ℝ unitRadialCutoff (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _)) x := by
      have h1 := ((contDiff_unitRadialCutoff (n := 2)).differentiable (by norm_num)
        (R⁻¹ • x)).hasFDerivAt
      have h2 := (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt (x := x)
      exact h1.comp x h2
    rw [hfd.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbd1 _) hR.le
  · have hΔ := congrFun (TauCeti.laplacian_comp_smul_right R⁻¹ (unitRadialCutoff (d := d))) x
    change Δ (covRadialCutoff R) x = (R⁻¹) ^ 2 • Δ unitRadialCutoff (R⁻¹ • x) at hΔ
    rw [hΔ, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbd2 _) (sq_nonneg R)

/-- `covRadialCutoff R` belongs to `IsBoundedC2` for every `R > 0`. -/
theorem isBoundedC2_radialCutoff {R : ℝ} (hR : 0 < R) :
    IsBoundedC2 (covRadialCutoff (d := d) R) := by
  obtain ⟨C₁, _, C₂, _, hbd⟩ := exists_radialCutoff_deriv_bounds d
  refine ⟨contDiff_radialCutoff R,
    ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [covRadialCutoff_nonneg R x], covRadialCutoff_le_one R x⟩⟩,
    ⟨C₁ / R, fun x ↦ (hbd hR x).1⟩, ⟨C₂ / R ^ 2, fun x ↦ (hbd hR x).2⟩⟩

end RadialCutoff

/-! ### 2. Heat Semigroup Bridge and Smoothing of `IsBoundedC2` -/

section HeatSemigroupBridge

variable {d : ℕ}

/-- At positive times, `heatSemigroupApply t f` equals `heatKernel t ⋆ f`. -/
theorem heatSemigroupApply_eq_convolution {t : ℝ≥0} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    heatSemigroupApply t f = TauCeti.heatKernel (t : ℝ) ⋆ f := by
  ext x
  rw [heatSemigroupApply_of_pos ht, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel (t : ℝ) z * f (x - z)) volume x
  simpa only [sub_sub_cancel] using h

/-- For every `t : ℝ≥0`, `heatSemigroupApply t f x` equals `TauCeti.heatCauchyPotential f t x`. -/
theorem heatSemigroupApply_eq_heatCauchyPotential (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t f x = TauCeti.heatCauchyPotential f (t : ℝ) x := by
  by_cases ht : 0 < t
  · rw [TauCeti.heatCauchyPotential_eq_convolution f (NNReal.coe_pos.mpr ht) x,
      ← heatSemigroupApply_eq_convolution ht f]
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simp [TauCeti.heatCauchyPotential_zero]

/-- `L^∞` contraction of `heatSemigroupApply`. -/
theorem abs_heatSemigroupApply_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    |heatSemigroupApply t f x| ≤ M := by
  rw [heatSemigroupApply_eq_heatCauchyPotential]
  simpa only [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (g := f)
    (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) (t : ℝ) x

/-- Positivity preservation of `heatSemigroupApply`. -/
theorem heatSemigroupApply_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ heatSemigroupApply t f x := by
  by_cases ht : 0 < t
  · rw [heatSemigroupApply_of_pos ht]
    exact integral_nonneg fun y ↦
      mul_nonneg (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr ht) _).le (hf y)
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simpa using hf x

/-- Integrability of the heat kernel integrand for bounded measurable `f`. -/
lemma integrable_heatKernel_mul_of_bdd {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.heatKernel (t : ℝ) (x - y) * f y) := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hK : Integrable (fun y ↦ TauCeti.heatKernel (t : ℝ) (x - y)) :=
    (TauCeti.integrable_heatKernel ht').comp_sub_left x
  refine (hK.mul_const M).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (((TauCeti.contDiff_heatKernel (k := 0) (t : ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).measurable.mul hf).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht' _)]
    exact mul_le_mul_of_nonneg_left (hM y) (TauCeti.heatKernel_pos ht' _).le

/-- Monotonicity of `heatSemigroupApply` on bounded measurable functions. -/
theorem heatSemigroupApply_mono {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hM₁ : ∃ C, ∀ y, |f₁ y| ≤ C)
    (hf₂ : Measurable f₂) (hM₂ : ∃ C, ∀ y, |f₂ y| ≤ C)
    (hle : ∀ y, f₁ y ≤ f₂ y) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t f₁ x ≤ heatSemigroupApply t f₂ x := by
  by_cases ht : 0 < t
  · obtain ⟨C₁, hC₁⟩ := hM₁; obtain ⟨C₂, hC₂⟩ := hM₂
    rw [heatSemigroupApply_of_pos ht, heatSemigroupApply_of_pos ht]
    exact integral_mono (integrable_heatKernel_mul_of_bdd ht hf₁ hC₁ x)
      (integrable_heatKernel_mul_of_bdd ht hf₂ hC₂ x) fun y ↦
      mul_le_mul_of_nonneg_left (hle y)
        (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr ht) _).le
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simpa using hle x

/-- Additivity of `heatSemigroupApply` on bounded measurable functions. -/
theorem heatSemigroupApply_add {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hM₁ : ∃ C, ∀ y, |f₁ y| ≤ C)
    (hf₂ : Measurable f₂) (hM₂ : ∃ C, ∀ y, |f₂ y| ≤ C)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t (fun y ↦ f₁ y + f₂ y) x =
      heatSemigroupApply t f₁ x + heatSemigroupApply t f₂ x := by
  by_cases ht : 0 < t
  · obtain ⟨C₁, hC₁⟩ := hM₁; obtain ⟨C₂, hC₂⟩ := hM₂
    rw [heatSemigroupApply_of_pos ht, heatSemigroupApply_of_pos ht, heatSemigroupApply_of_pos ht]
    simp_rw [mul_add]
    exact integral_add (integrable_heatKernel_mul_of_bdd ht hf₁ hC₁ x)
      (integrable_heatKernel_mul_of_bdd ht hf₂ hC₂ x)
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simp

/-- Scalar linearity of `heatSemigroupApply`. -/
theorem heatSemigroupApply_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t (fun y ↦ c * f y) x = c * heatSemigroupApply t f x := by
  by_cases ht : 0 < t
  · rw [heatSemigroupApply_of_pos ht, heatSemigroupApply_of_pos ht, ← integral_const_mul]
    congr 1 with y; ring
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simp

/-- Semigroup composition law `P_{s+t} f = P_s (P_t f)` for bounded continuous `f`. -/
theorem heatSemigroupApply_add_time {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hM : ∃ C, ∀ y, |f y| ≤ C) (s t : ℝ≥0) :
    heatSemigroupApply (s + t) f = heatSemigroupApply s (heatSemigroupApply t f) := by
  obtain ⟨C, hC⟩ := hM
  let fb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
  have h := congrArg (fun T ↦ (T fb : EuclideanSpace ℝ (Fin d) → ℝ))
    (TauCeti.heatCauchyPotentialBCF_add (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) s.coe_nonneg
      t.coe_nonneg)
  ext x
  have hx := congrFun h x
  have hfb_coe : (fb : EuclideanSpace ℝ (Fin d) → ℝ) = f := rfl
  have hinner : heatSemigroupApply t f = TauCeti.heatCauchyPotential f (t : ℝ) := by
    ext y; exact heatSemigroupApply_eq_heatCauchyPotential t f y
  have hinner' : (TauCeti.heatCauchyPotentialBCF (t : ℝ) fb : EuclideanSpace ℝ (Fin d) → ℝ) =
      TauCeti.heatCauchyPotential f (t : ℝ) := by
    ext y; exact TauCeti.heatCauchyPotentialBCF_apply (t : ℝ) fb y
  rw [heatSemigroupApply_eq_heatCauchyPotential, heatSemigroupApply_eq_heatCauchyPotential,
    NNReal.coe_add, hinner]
  simpa only [ContinuousLinearMap.comp_apply, TauCeti.heatCauchyPotentialBCF_apply,
    hfb_coe, hinner'] using hx

/-- Smoothness of `heatSemigroupApply t f` at positive time for bounded measurable `f`. -/
theorem contDiff_heatSemigroupApply {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hM : ∃ C, ∀ y, |f y| ≤ C) :
    ContDiff ℝ (⊤ : ℕ∞) (heatSemigroupApply t f) := by
  have _ := hf
  obtain ⟨C, hC⟩ := hM
  rw [heatSemigroupApply_eq_convolution ht]
  exact TauCeti.contDiff_heatKernel_convolution (NNReal.coe_pos.mpr ht)
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hC y)

/-- `heatSemigroupApply t f` belongs to `IsBoundedC2` at positive time for bounded
measurable `f`. -/
theorem isBoundedC2_heatSemigroupApply {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hM : ∃ C, ∀ y, |f y| ≤ C) :
    IsBoundedC2 (heatSemigroupApply t f) := by
  obtain ⟨C, hC⟩ := hM
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hCn : ∀ᵐ y, ‖f y‖ ≤ C := ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hC y
  refine ⟨(contDiff_heatSemigroupApply ht hf ⟨C, hC⟩).of_le (by simp),
    ⟨C, abs_heatSemigroupApply_le hC t⟩, ?_, ?_⟩
  · refine ⟨(∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t : ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) z‖) * C, fun x ↦ ?_⟩
    rw [heatSemigroupApply_eq_convolution ht, ← norm_iteratedFDeriv_one]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht' hCn 1 x
  · refine ⟨(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) *
      ((∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (t : ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) z‖) * C), fun x ↦ ?_⟩
    rw [heatSemigroupApply_eq_convolution ht]
    refine (TauCeti.norm_laplacian_le (TauCeti.heatKernel (t : ℝ) ⋆ f) x).trans ?_
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht' hCn 2 x) (Nat.cast_nonneg _)

/-- Pointwise convergence `P_t f x → f x` as `t → 0` for bounded continuous `f`. -/
theorem tendsto_heatSemigroupApply_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hM : ∃ C, ∀ y, |f y| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ≥0 ↦ heatSemigroupApply t f x) (𝓝 0) (𝓝 (f x)) := by
  obtain ⟨C, hC⟩ := hM
  have hcont : Continuous (fun t : ℝ≥0 ↦ TauCeti.heatCauchyPotential f (t : ℝ) x) :=
    (TauCeti.continuous_heatCauchyPotential (g := f) hf
      (fun y ↦ by simpa only [Real.norm_eq_abs] using hC y)).comp
      (NNReal.continuous_coe.prodMk (continuous_const (y := x)))
  have hlim := hcont.continuousAt.tendsto (x := (0 : ℝ≥0))
  simpa only [heatSemigroupApply_eq_heatCauchyPotential, NNReal.coe_zero,
    TauCeti.heatCauchyPotential_zero] using hlim

/-- For `f ∈ C¹` with bounded gradient, `‖fderiv (P_t f) x‖ ≤ sup ‖fderiv f‖`. -/
theorem norm_fderiv_heatSemigroupApply_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {M₁ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (heatSemigroupApply t f) x‖ ≤ M₁ := by
  have heq : heatSemigroupApply t f = TauCeti.heatCauchyPotential f (t : ℝ) := by
    ext y; exact heatSemigroupApply_eq_heatCauchyPotential t f y
  rw [heq, TauCeti.fderiv_heatCauchyPotential hf hM₁ (t : ℝ)]
  exact TauCeti.norm_heatCauchyPotential_le hM₁ (t : ℝ) x

/-- Pointwise Cauchy–Schwarz inequality for `heatSemigroupApply`: `(P_t f x)^2 ≤ P_t (f^2) x`. -/
theorem sq_heatSemigroupApply_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hM : ∃ C, ∀ y, |f y| ≤ C)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (heatSemigroupApply t f x) ^ 2 ≤ heatSemigroupApply t (fun y ↦ (f y) ^ 2) x := by
  by_cases ht : 0 < t
  · obtain ⟨C, hC⟩ := hM
    set a := heatSemigroupApply t f x
    have hf2_meas : Measurable (fun y ↦ (f y) ^ 2) := hf.pow_const 2
    have hf2_bdd : ∃ C', ∀ y, |(f y) ^ 2| ≤ C' :=
      ⟨C ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2⟩
    have hnonneg : 0 ≤ heatSemigroupApply t (fun y ↦ (f y - a) ^ 2) x :=
      heatSemigroupApply_nonneg (fun y ↦ sq_nonneg _) t x
    have hexpand : (fun y ↦ (f y - a) ^ 2) =
        fun y ↦ ((f y) ^ 2 + (-2 * a) * f y) + a ^ 2 := by ext y; ring
    have h1 := heatSemigroupApply_add
      (f₁ := fun y ↦ (f y) ^ 2 + (-2 * a) * f y) (f₂ := fun _ ↦ a ^ 2)
      (hf2_meas.add (hf.const_mul (-2 * a)))
      ⟨C ^ 2 + |-2 * a| * C, fun y ↦ by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)⟩
      measurable_const ⟨a ^ 2, fun _ ↦ (abs_of_nonneg (sq_nonneg a)).le⟩ t x
    have h2 := heatSemigroupApply_add
      (f₁ := fun y ↦ (f y) ^ 2) (f₂ := fun y ↦ (-2 * a) * f y)
      hf2_meas hf2_bdd (hf.const_mul (-2 * a))
      ⟨|-2 * a| * C, fun y ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)⟩ t x
    rw [hexpand, h1, h2, heatSemigroupApply_const_mul, heatSemigroupApply_const] at hnonneg
    nlinarith
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simp

/-- Product of an `IsBoundedC2` function with `1 - covRadialCutoff R` is `IsBoundedC2` with compact
support, uniformly bounded value/gradient/Laplacian for `R ≥ 1`, and converges pointwise with its
Laplacian as `R → ∞`. -/
theorem isBoundedC2_mul_one_sub_radialCutoff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) :
    ∃ M₀ ≥ 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      (∀ {R : ℝ}, 1 ≤ R →
        IsBoundedC2 (fun x ↦ f x * (1 - covRadialCutoff R x)) ∧
        HasCompactSupport (fun x ↦ f x * (1 - covRadialCutoff R x)) ∧
        (∀ x, |f x * (1 - covRadialCutoff R x)| ≤ M₀) ∧
        (∀ x, ‖fderiv ℝ (fun y ↦ f y * (1 - covRadialCutoff R y)) x‖ ≤ M₁) ∧
        (∀ x, |Δ (fun y ↦ f y * (1 - covRadialCutoff R y)) x| ≤ M₂)) ∧
      (∀ x, ∀ᶠ R : ℝ in atTop, f x * (1 - covRadialCutoff R x) = f x ∧
        Δ (fun y ↦ f y * (1 - covRadialCutoff R y)) x = Δ f x) := by
  obtain ⟨C₀, hC₀⟩ := hf.2.1
  obtain ⟨C₁, hC₁⟩ := hf.2.2.1
  obtain ⟨C₂, hC₂⟩ := hf.2.2.2
  obtain ⟨K₁, hK₁, K₂, hK₂, hχ⟩ := exists_radialCutoff_deriv_bounds d
  set B₀ := max C₀ 0
  set B₁ := max C₁ 0
  set B₂ := max C₂ 0
  have hB₀ : ∀ x, |f x| ≤ B₀ := fun x ↦ (hC₀ x).trans (le_max_left _ _)
  have hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁ := fun x ↦ (hC₁ x).trans (le_max_left _ _)
  have hB₂ : ∀ x, |Δ f x| ≤ B₂ := fun x ↦ (hC₂ x).trans (le_max_left _ _)
  refine ⟨B₀, le_max_right _ _, B₁ + B₀ * K₁, by positivity,
    B₂ + 2 * B₁ * K₁ + B₀ * K₂, by positivity, fun {R} hR ↦ ?_, fun x ↦ ?_⟩
  · have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hφc : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - covRadialCutoff R y) :=
      contDiff_const.sub (contDiff_radialCutoff R)
    have hprod_c : ContDiff ℝ 2 (fun y ↦ f y * (1 - covRadialCutoff R y)) := hf.1.mul hφc
    have hsupp : HasCompactSupport (fun y ↦ f y * (1 - covRadialCutoff R y)) :=
      (hasCompactSupport_one_sub_radialCutoff hRpos).mul_left
    have hval : ∀ x, |f x * (1 - covRadialCutoff R x)| ≤ B₀ := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (covRadialCutoff_le_one R x))]
      exact (mul_le_mul_of_nonneg_right (hB₀ x)
        (sub_nonneg.mpr (covRadialCutoff_le_one R x))).trans
        (mul_le_of_le_one_right (le_max_right _ _) (by linarith [covRadialCutoff_nonneg R x]))
    have hgrad_φ : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x‖ ≤ K₁ := fun x ↦ by
      have hfd : fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x =
          -fderiv ℝ (covRadialCutoff R) x := by
        have h1 := ((contDiff_radialCutoff (d := d) (n := 2) R).differentiable
          (by norm_num) x).hasFDerivAt
        exact ((hasFDerivAt_const (1 : ℝ) x).sub h1).fderiv.trans (by simp)
      rw [hfd, norm_neg]
      exact (hχ hRpos x).1.trans (div_le_self hK₁ hR)
    have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun y ↦ f y * (1 - covRadialCutoff R y)) x‖ ≤ B₁ + B₀ * K₁ := by
      intro x
      have hfd := ((hf.1.differentiable (by norm_num) x).hasFDerivAt).mul
        ((hφc.differentiable (by norm_num) x).hasFDerivAt)
      have hfd_eq : fderiv ℝ (fun y ↦ f y * (1 - covRadialCutoff R y)) x =
          f x • fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x +
            (1 - covRadialCutoff R x) • fderiv ℝ f x := hfd.fderiv
      rw [hfd_eq]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖f x • fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x‖ ≤ B₀ * K₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hB₀ x) (hgrad_φ x) (norm_nonneg _) (le_max_right _ _)
      have h2 : ‖(1 - covRadialCutoff R x) • fderiv ℝ f x‖ ≤ B₁ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (covRadialCutoff_le_one R x))]
        exact (mul_le_mul (by linarith [covRadialCutoff_nonneg R x]) (hB₁ x)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith
    have hΔ_φ : ∀ x : EuclideanSpace ℝ (Fin d),
        |Δ (fun y ↦ 1 - covRadialCutoff R y) x| ≤ K₂ := fun x ↦ by
      have h1 : Δ (fun y ↦ 1 - covRadialCutoff R y) x = -Δ (covRadialCutoff R) x := by
        have hsub := ((contDiff_const (c := (1 : ℝ))).contDiffAt (x := x)).laplacian_sub
          ((contDiff_radialCutoff (d := d) (n := 2) R).contDiffAt (x := x))
        have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - covRadialCutoff R y) =
            (fun _ ↦ (1 : ℝ)) - covRadialCutoff R := rfl
        rw [hfun]
        simpa using hsub
      rw [h1, abs_neg]
      have hRsq : 1 ≤ R ^ 2 := by nlinarith
      exact (hχ hRpos x).2.trans (div_le_self hK₂ hRsq)
    have hΔ : ∀ x : EuclideanSpace ℝ (Fin d),
        |Δ (fun y ↦ f y * (1 - covRadialCutoff R y)) x| ≤ B₂ + 2 * B₁ * K₁ + B₀ * K₂ := by
      intro x
      rw [hf.1.contDiffAt.laplacian_fun_mul hφc.contDiffAt]
      have h1 : |f x * Δ (fun y ↦ 1 - covRadialCutoff R y) x| ≤ B₀ * K₂ := by
        rw [abs_mul]; exact mul_le_mul (hB₀ x) (hΔ_φ x) (abs_nonneg _) (le_max_right _ _)
      have h2 : |2 * ⟪∇ f x, ∇ (fun y ↦ 1 - covRadialCutoff R y) x⟫_ℝ| ≤ 2 * B₁ * K₁ := by
        rw [abs_mul, abs_of_pos two_pos]
        have hcs := abs_real_inner_le_norm (∇ f x) (∇ (fun y ↦ 1 - covRadialCutoff R y) x)
        have hgn1 : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := LinearIsometryEquiv.norm_map _ _
        have hgn2 : ‖∇ (fun y ↦ 1 - covRadialCutoff R y) x‖ =
            ‖fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x‖ := LinearIsometryEquiv.norm_map _ _
        rw [hgn1, hgn2] at hcs
        have hmul : ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fun y ↦ 1 - covRadialCutoff R y) x‖ ≤ B₁ * K₁ :=
          mul_le_mul (hB₁ x) (hgrad_φ x) (norm_nonneg _) (le_max_right _ _)
        linarith
      have h3 : |(1 - covRadialCutoff R x) * Δ f x| ≤ B₂ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (covRadialCutoff_le_one R x))]
        exact (mul_le_mul (by linarith [covRadialCutoff_nonneg R x]) (hB₂ x)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [abs_add_le (f x * Δ (fun y ↦ 1 - covRadialCutoff R y) x +
          2 * ⟪∇ f x, ∇ (fun y ↦ 1 - covRadialCutoff R y) x⟫_ℝ) ((1 - covRadialCutoff R x) * Δ f x),
        abs_add_le (f x * Δ (fun y ↦ 1 - covRadialCutoff R y) x)
          (2 * ⟪∇ f x, ∇ (fun y ↦ 1 - covRadialCutoff R y) x⟫_ℝ)]
    exact ⟨⟨hprod_c, ⟨B₀, hval⟩, ⟨B₁ + B₀ * K₁, hgrad⟩, ⟨B₂ + 2 * B₁ * K₁ + B₀ * K₂, hΔ⟩⟩,
      hsupp, hval, hgrad, hΔ⟩
  · filter_upwards [eventually_gt_atTop (2 * ‖x‖ + 1)] with R hR
    have hRpos : 0 < R := by linarith [norm_nonneg x]
    have hxlt : ‖x‖ < R / 2 := by linarith
    have hev : (fun y ↦ f y * (1 - covRadialCutoff R y)) =ᶠ[𝓝 x] f := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxlt] with y hy
      rw [covRadialCutoff_eq_zero_of_norm_le hRpos hy.le, sub_zero, mul_one]
    exact ⟨hev.eq_of_nhds, (laplacian_congr_nhds hev).eq_of_nhds⟩

/-- **Key commutation theorem**: for EVERY `f` satisfying `IsBoundedC2` (without requiring a full
Hessian bound), `Δ (P_t f) = P_t (Δ f)` for all `t : ℝ≥0`. -/
theorem laplacian_heatSemigroupApply_of_isBoundedC2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) (t : ℝ≥0) :
    Δ (heatSemigroupApply t f) = heatSemigroupApply t (Δ f) := by
  by_cases ht : 0 < t
  · obtain ⟨M₀, hM₀, _, _, M₂, hM₂, hcut, hev⟩ := isBoundedC2_mul_one_sub_radialCutoff hf
    have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    have hKint : Integrable (TauCeti.heatKernel (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) :=
      TauCeti.integrable_heatKernel ht'
    have hΔKint : Integrable (Δ (TauCeti.heatKernel (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ)) := by
      have hD2 :=
        TauCeti.integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin d)) ht' 2
      refine (hD2.norm.const_mul (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)).mono' ?_ ?_
      · exact ((TauCeti.contDiff_heatKernel (k := 2) (t : ℝ)).continuous_laplacian
          ).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        refine (TauCeti.norm_laplacian_le _ y).trans ?_
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    ext x
    let fR : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n y ↦ f y * (1 - covRadialCutoff ((n : ℝ) + 1) y)
    have hEq : ∀ n : ℕ,
        (Δ (TauCeti.heatKernel (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ fR n) x =
          (TauCeti.heatKernel (t : ℝ) ⋆ Δ (fR n)) x := fun n ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨hC2n, hsuppn, hvaln, _, _⟩ := hcut hn
      rw [← TauCeti.laplacian_heatKernel_convolution ht' hC2n.measurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hvaln y) x]
      exact congrFun (hsuppn.laplacian_convolution_right _ hKint.locallyIntegrable hC2n.1) x
    have hLHS : Tendsto (fun n : ℕ ↦
        (Δ (TauCeti.heatKernel (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ fR n) x)
        atTop (𝓝 (Δ (heatSemigroupApply t f) x)) := by
      rw [heatSemigroupApply_eq_convolution ht,
        TauCeti.laplacian_heatKernel_convolution ht' hf.measurable.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf.2.1.choose_spec y) x]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ ‖Δ (TauCeti.heatKernel (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) y‖ * M₀)
        (fun n ↦ (((TauCeti.contDiff_heatKernel (k := 2) (t : ℝ)).continuous_laplacian.measurable
          ).mul ((hcut (by linarith [Nat.cast_nonneg (α := ℝ) n])).1.measurable.comp
            (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (hΔKint.norm.mul_const M₀) (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((hcut (by linarith [Nat.cast_nonneg (α := ℝ) n])).2.2.1 _) (abs_nonneg _)
      · have hfn : ∀ᶠ n : ℕ in atTop, fR n (x - y) = f (x - y) :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
            ((hev (x - y)).mono fun _ h ↦ h.1)
        exact tendsto_const_nhds.congr' (hfn.mono fun n hn ↦ by simp only [hn])
    have hRHS : Tendsto (fun n : ℕ ↦ (TauCeti.heatKernel (t : ℝ) ⋆ Δ (fR n)) x)
        atTop (𝓝 (heatSemigroupApply t (Δ f) x)) := by
      rw [heatSemigroupApply_eq_convolution ht]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ TauCeti.heatKernel (t : ℝ) y * M₂)
        (fun n ↦ (((TauCeti.contDiff_heatKernel (k := 0) (t : ℝ)).continuous.measurable).mul
          (((hcut (by linarith [Nat.cast_nonneg (α := ℝ) n])).1.1.continuous_laplacian
            ).measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (hKint.mul_const M₂) (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht' y)]
        exact mul_le_mul_of_nonneg_left
          ((hcut (by linarith [Nat.cast_nonneg (α := ℝ) n])).2.2.2.2 _)
          (TauCeti.heatKernel_pos ht' y).le
      · have hfn : ∀ᶠ n : ℕ in atTop, Δ (fR n) (x - y) = Δ f (x - y) :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
            ((hev (x - y)).mono fun _ h ↦ h.2)
        exact tendsto_const_nhds.congr' (hfn.mono fun n hn ↦ by simp only [hn])
    exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hEq n).symm)
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0
    have h0 : heatSemigroupApply 0 f = f := by ext y; simp
    have h0' : heatSemigroupApply 0 (Δ f) = Δ f := by ext y; simp
    rw [h0, h0']

end HeatSemigroupBridge

/-! ### 3. Cholesky / Schur-Complement Covariance Mode Decomposition -/

section CovarianceModes

variable {d : ℕ}

/-- Symmetric positive semidefinite kernel predicate on `α`. -/
private def IsSymmPSD {α : Type*} (K : α × α → ℝ) : Prop :=
  (∀ x y, K (x, y) = K (y, x)) ∧
  ∀ (n : ℕ) (x : Fin n → α) (c : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j)

private lemma IsSymmPSD.diag_nonneg {α : Type*} {K : α × α → ℝ} (hK : IsSymmPSD K) (x : α) :
    0 ≤ K (x, x) := by
  simpa using hK.2 1 (fun _ ↦ x) (fun _ ↦ 1)

private lemma IsSymmPSD.sq_le_mul_diag {α : Type*} {K : α × α → ℝ} (hK : IsSymmPSD K) (x y : α) :
    K (x, y) ^ 2 ≤ K (x, x) * K (y, y) := by
  have hq : ∀ t : ℝ, 0 ≤ K (x, x) * t ^ 2 + 2 * K (x, y) * t + K (y, y) := fun t ↦ by
    have h := hK.2 2 ![x, y] ![t, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hK.1 y x] at h
    linarith
  rcases eq_or_lt_of_le (hK.diag_nonneg x) with hx0 | hxpos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * K (x, y) * t + K (y, y) := fun t ↦ by
      have := hq t; rw [← hx0, zero_mul, zero_add] at this; exact this
    have hxy : K (x, y) = 0 := by
      by_contra hne
      have h := hlin (-(K (y, y) + 1) / (2 * K (x, y)))
      have hne2 : 2 * K (x, y) ≠ 0 := mul_ne_zero two_ne_zero hne
      rw [mul_div_cancel₀ _ hne2] at h; linarith
    rw [hxy, zero_pow two_ne_zero, ← hx0, zero_mul]
  · have h := hq (-K (x, y) / K (x, x))
    have hmul : 0 ≤ K (x, x) * (K (x, x) * (-K (x, y) / K (x, x)) ^ 2 +
        2 * K (x, y) * (-K (x, y) / K (x, x)) + K (y, y)) :=
      mul_nonneg hxpos.le h
    have halg : K (x, x) * (K (x, x) * (-K (x, y) / K (x, x)) ^ 2 +
        2 * K (x, y) * (-K (x, y) / K (x, x)) + K (y, y)) =
        K (x, x) * K (y, y) - K (x, y) ^ 2 := by
      field_simp [hxpos.ne']; ring
    linarith

private lemma IsSymmPSD.schur_step {α : Type*} {K : α × α → ℝ} (hK : IsSymmPSD K) (q : α) :
    let h : α → ℝ := fun x ↦ if 0 < K (q, q) then K (q, x) / √(K (q, q)) else 0
    IsSymmPSD (fun p ↦ K p - h p.1 * h p.2) := by
  intro h
  by_cases hpos : 0 < K (q, q)
  · refine ⟨fun x y ↦ by dsimp only; rw [hK.1 x y, mul_comm (h x) (h y)], fun n x c ↦ ?_⟩
    set S : ℝ := ∑ i : Fin n, c i * K (q, x i) with hS
    set αc : ℝ := -S / K (q, q)
    let x' : Fin (n + 1) → α := Fin.snoc x q
    let c' : Fin (n + 1) → ℝ := Fin.snoc c αc
    have hpsd := hK.2 (n + 1) x' c'
    have hexpand : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), c' i * c' j * K (x' i, x' j) =
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j)) +
          2 * αc * S + αc ^ 2 * K (q, q) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc, x', c', Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin n, c i * αc * K (x i, q) = αc * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hK.1 (x i) q]; ring
      have h2 : ∑ j : Fin n, αc * c j * K (q, x j) = αc * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring
    have htarget : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (K (x i, x j) - h (x i) * h (x j)) =
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i, x j)) - S ^ 2 / K (q, q) := by
      have hterm : ∀ i j : Fin n, c i * c j * (K (x i, x j) - h (x i) * h (x j)) =
          c i * c j * K (x i, x j) - (c i * K (q, x i)) * (c j * K (q, x j)) / K (q, q) := by
        intro i j
        have hsq : √(K (q, q)) ^ 2 = K (q, q) := Real.sq_sqrt hpos.le
        simp only [h, ite_eq_left hpos]
        field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
        rw [hsq]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        ← Finset.sum_mul, sq, ← hS]
    rw [htarget]
    have halg : 2 * αc * S + αc ^ 2 * K (q, q) = -(S ^ 2 / K (q, q)) := by
      simp only [αc]; field_simp [hpos.ne']; ring
    linarith
  · have hh : ∀ x, h x = 0 := fun x ↦ ite_eq_right hpos
    simpa [hh] using hK

/-- Recursive Cholesky residual kernel `r_n` along a sequence `q : ℕ → E`. -/
private noncomputable def choleskyResidual {α : Type*} (g : α × α → ℝ) (q : ℕ → α) :
    ℕ → α × α → ℝ
  | 0 => g
  | n + 1 =>
      let r := choleskyResidual g q n
      let hn : α → ℝ := fun x ↦ if 0 < r (q n, q n) then r (q n, x) / √(r (q n, q n)) else 0
      fun p ↦ r p - hn p.1 * hn p.2

/-- The `n`-th Cholesky mode function along `q : ℕ → E`. -/
private noncomputable def choleskyMode {α : Type*} (g : α × α → ℝ) (q : ℕ → α) (n : ℕ) (x : α) :
    ℝ :=
  let r := choleskyResidual g q n
  if 0 < r (q n, q n) then r (q n, x) / √(r (q n, q n)) else 0

private lemma choleskyResidual_succ {α : Type*} (g : α × α → ℝ) (q : ℕ → α) (n : ℕ) (p : α × α) :
    choleskyResidual g q (n + 1) p =
      choleskyResidual g q n p - choleskyMode g q n p.1 * choleskyMode g q n p.2 := rfl

private lemma choleskyResidual_eq_sub_sum {α : Type*} (g : α × α → ℝ) (q : ℕ → α) (N : ℕ)
    (p : α × α) :
    choleskyResidual g q N p = g p - ∑ k ∈ Finset.range N, choleskyMode g q k p.1 *
      choleskyMode g q k p.2 := by
  induction N with
  | zero => simp [choleskyResidual]
  | succ N ih =>
    rw [choleskyResidual_succ, ih, Finset.sum_range_succ]; ring

private lemma choleskyResidual_isSymmPSD {α : Type*} {g : α × α → ℝ} (hg : IsSymmPSD g)
    (q : ℕ → α) (N : ℕ) : IsSymmPSD (choleskyResidual g q N) := by
  induction N with
  | zero => exact hg
  | succ N ih => exact ih.schur_step (q N)

private lemma choleskyResidual_continuous {α : Type*} [TopologicalSpace α] {g : α × α → ℝ}
    (hg : Continuous g) (q : ℕ → α) (N : ℕ) :
    Continuous (choleskyResidual g q N) ∧ Continuous (choleskyMode g q N) := by
  induction N with
  | zero =>
    refine ⟨hg, ?_⟩
    change Continuous (fun x ↦ if 0 < g (q 0, q 0) then g (q 0, x) / √(g (q 0, q 0)) else 0)
    split_ifs
    · exact (hg.comp (continuous_const.prodMk continuous_id)).div_const _
    · exact continuous_const
  | succ N ih =>
    have hr : Continuous (choleskyResidual g q (N + 1)) :=
      ih.1.sub ((ih.2.comp continuous_fst).mul (ih.2.comp continuous_snd))
    refine ⟨hr, ?_⟩
    change Continuous (fun x ↦ if 0 < choleskyResidual g q (N + 1) (q (N + 1), q (N + 1))
      then choleskyResidual g q (N + 1) (q (N + 1), x) /
        √(choleskyResidual g q (N + 1) (q (N + 1), q (N + 1)))
      else 0)
    split_ifs
    · exact (hr.comp (continuous_const.prodMk continuous_id)).div_const _
    · exact continuous_const

private lemma choleskyResidual_diag_antitone {α : Type*} (g : α × α → ℝ) (q : ℕ → α) (x : α) :
    Antitone (fun N ↦ choleskyResidual g q N (x, x)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [choleskyResidual_succ]; linarith [mul_self_nonneg (choleskyMode g q n x)]

private lemma choleskyResidual_diag_zero_of_lt {α : Type*} {g : α × α → ℝ} (hg : IsSymmPSD g)
    (q : ℕ → α) {k N : ℕ} (hkN : k < N) :
    choleskyResidual g q N (q k, q k) = 0 := by
  have h1 : choleskyResidual g q (k + 1) (q k, q k) = 0 := by
    rw [choleskyResidual_succ]
    dsimp only [choleskyMode]
    split_ifs with hpos
    · have hsq : √(choleskyResidual g q k (q k, q k)) ^ 2 = choleskyResidual g q k (q k, q k) :=
        Real.sq_sqrt hpos.le
      rw [← sq, div_pow, hsq, sq, mul_div_cancel_right₀ _ hpos.ne', sub_self]
    · have hnn := (choleskyResidual_isSymmPSD hg q k).diag_nonneg (q k)
      linarith
  have hle : choleskyResidual g q N (q k, q k) ≤ choleskyResidual g q (k + 1) (q k, q k) :=
    choleskyResidual_diag_antitone g q (q k) (Nat.succ_le_of_lt hkN)
  have hge : 0 ≤ choleskyResidual g q N (q k, q k) :=
    (choleskyResidual_isSymmPSD hg q N).diag_nonneg (q k)
  linarith

/-- **Covariance mode decomposition**: every admissible covariance kernel `g` admits continuous
bounded modes `h : ℕ → ℝ^d → ℝ` such that `∑_{k < N} h_k(x)^2 ≤ g(x, x) ≤ C_g`,
`∑_{k < N} h_k(x) h_k(y) → g(x, y)` pointwise and uniformly on every compact set, and
`HasSum (fun k ↦ h_k(x) h_k(y)) (g(x, y))`. -/
theorem exists_covariance_modes {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsEnvironmentCovariance g) :
    ∃ (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      0 ≤ C_g ∧ (∀ p, |g p| ≤ C_g) ∧ (∀ k, Continuous (h k)) ∧
      (∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ g (x, x)) ∧
      (∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) ∧
      (∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, h k x * h k y) atTop (𝓝 (g (x, y)))) ∧
      (∀ x y, HasSum (fun k ↦ h k x * h k y) (g (x, y))) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
        ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
          |g (x, y) - ∑ k ∈ Finset.range N, h k x * h k y| < ε) := by
  obtain ⟨C, hC⟩ := hg.2.1
  set C_g := max C 0
  have hCg_nn : 0 ≤ C_g := le_max_right _ _
  have hCg : ∀ p, |g p| ≤ C_g := fun p ↦ (hC p).trans (le_max_left _ _)
  have hpsd : IsSymmPSD g := ⟨hg.2.2.1, hg.2.2.2⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  let h := choleskyMode g q
  let r := choleskyResidual g q
  have hr_psd : ∀ N, IsSymmPSD (r N) := choleskyResidual_isSymmPSD hpsd q
  have hsum_sq : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ g (x, x) := fun N x ↦ by
    have h1 := choleskyResidual_eq_sub_sum g q N (x, x)
    have h2 := (hr_psd N).diag_nonneg x
    simp_rw [sq]; linarith
  have hsum_bdd : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g := fun N x y ↦ by
    have hcs : |∑ k ∈ Finset.range N, h k x * h k y| ^ 2 ≤
        (∑ k ∈ Finset.range N, (h k x) ^ 2) * (∑ k ∈ Finset.range N, (h k y) ^ 2) := by
      rw [sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k ↦ h k x) (fun k ↦ h k y)
    have hgx : g (x, x) ≤ C_g := (le_abs_self _).trans (hCg (x, x))
    have hgy : g (y, y) ≤ C_g := (le_abs_self _).trans (hCg (y, y))
    have hsq : |∑ k ∈ Finset.range N, h k x * h k y| ^ 2 ≤ C_g ^ 2 := by
      refine hcs.trans ?_
      rw [sq]
      exact mul_le_mul ((hsum_sq N x).trans hgx) ((hsum_sq N y).trans hgy)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hCg_nn
    nlinarith [abs_nonneg (∑ k ∈ Finset.range N, h k x * h k y), hCg_nn]
  have hr_diag_tendsto : ∀ x, Tendsto (fun N ↦ r N (x, x)) atTop (𝓝 0) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_d : Continuous (fun y ↦ g (x, x) - 2 * g (x, y) + g (y, y)) :=
      (continuous_const.sub (continuous_const.mul
        (hg.1.comp (continuous_const.prodMk continuous_id)))).add
        (hg.1.comp (continuous_id.prodMk continuous_id))
    have hopen : IsOpen {y | g (x, x) - 2 * g (x, y) + g (y, y) < ε} :=
      isOpen_lt hcont_d continuous_const
    have hmem : x ∈ {y | g (x, x) - 2 * g (x, y) + g (y, y) < ε} := by
      change g (x, x) - 2 * g (x, x) + g (x, x) < ε; linarith
    obtain ⟨k, hy⟩ := hq_dense.exists_mem_open hopen ⟨x, hmem⟩
    refine ⟨k + 1, fun N hN ↦ ?_⟩
    have hqk0 : r N (q k, q k) = 0 :=
      choleskyResidual_diag_zero_of_lt hpsd q (Nat.lt_of_succ_le hN)
    have hcs0 : r N (x, q k) = 0 := by
      have hsq := (hr_psd N).sq_le_mul_diag x (q k)
      rw [hqk0, mul_zero] at hsq
      nlinarith [sq_nonneg (r N (x, q k))]
    have hdiff : r N (x, x) - 2 * r N (x, q k) + r N (q k, q k) =
        (g (x, x) - 2 * g (x, q k) + g (q k, q k)) -
          ∑ j ∈ Finset.range N, (h j x - h j (q k)) ^ 2 := by
      dsimp only [r]
      rw [choleskyResidual_eq_sub_sum, choleskyResidual_eq_sub_sum, choleskyResidual_eq_sub_sum]
      have hsqsum : ∑ j ∈ Finset.range N, (h j x - h j (q k)) ^ 2 =
          ∑ j ∈ Finset.range N, h j x * h j x -
          2 * ∑ j ∈ Finset.range N, h j x * h j (q k) +
          ∑ j ∈ Finset.range N, h j (q k) * h j (q k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hle : r N (x, x) ≤ g (x, x) - 2 * g (x, q k) + g (q k, q k) := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, (h j x - h j (q k)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hr_psd N).diag_nonneg x)]
    exact lt_of_le_of_lt hle hy
  have hr_tendsto : ∀ x y, Tendsto (fun N ↦ r N (x, y)) atTop (𝓝 0) := by
    intro x y
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hr_diag_tendsto x))
      (ε ^ 2 / (C_g + 1)) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hx := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hr_psd N).diag_nonneg x)] at hx
    have hy : r N (y, y) ≤ C_g := by
      have := choleskyResidual_diag_antitone g q y (Nat.zero_le N)
      exact this.trans ((le_abs_self _).trans (hCg (y, y)))
    have hsq : r N (x, y) ^ 2 < ε ^ 2 := by
      calc r N (x, y) ^ 2 ≤ r N (x, x) * r N (y, y) := (hr_psd N).sq_le_mul_diag x y
        _ ≤ r N (x, x) * (C_g + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) ((hr_psd N).diag_nonneg x)
        _ < (ε ^ 2 / (C_g + 1)) * (C_g + 1) :=
            mul_lt_mul_of_pos_right hx (by positivity)
        _ = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (r N (x, y)), abs_nonneg (r N (x, y))]
  have hpt : ∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, h k x * h k y) atTop
      (𝓝 (g (x, y))) := fun x y ↦ by
    have hsub := (tendsto_const_nhds (x := g (x, y))).sub (hr_tendsto x y)
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ by dsimp only [r]; rw [choleskyResidual_eq_sub_sum]; ring
  have hhasSum : ∀ x y, HasSum (fun k ↦ h k x * h k y) (g (x, y)) := fun x y ↦ by
    have hsumm_abs : Summable (fun k ↦ |h k x * h k y|) := by
      refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := C_g) fun N ↦ ?_
      have h1 : ∑ k ∈ Finset.range N, |h k x * h k y| ≤
          (∑ k ∈ Finset.range N, (h k x) ^ 2) / 2 + (∑ k ∈ Finset.range N, (h k y) ^ 2) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|h k x| - |h k y|), sq_abs (h k x), sq_abs (h k y)]
      have hgx : g (x, x) ≤ C_g := (le_abs_self _).trans (hCg (x, x))
      have hgy : g (y, y) ≤ C_g := (le_abs_self _).trans (hCg (y, y))
      linarith [hsum_sq N x, hsum_sq N y]
    have hsumm : Summable (fun k ↦ h k x * h k y) := hsumm_abs.of_abs
    have htend := hsumm.hasSum.tendsto_sum_nat
    have heq := tendsto_nhds_unique htend (hpt x y)
    rw [← heq]
    exact hsumm.hasSum
  have hdini : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ ε > 0,
      ∃ N₀, ∀ N ≥ N₀, ∀ x ∈ K, ∀ y ∈ K,
        |g (x, y) - ∑ k ∈ Finset.range N, h k x * h k y| < ε := by
    intro K hK ε hε
    have hopen : ∀ N, IsOpen {x | r N (x, x) < ε} := fun N ↦
      isOpen_lt ((choleskyResidual_continuous hg.1 q N).1.comp
        (continuous_id.prodMk continuous_id)) continuous_const
    have hcov : K ⊆ ⋃ N : ℕ, {x | r N (x, x) < ε} := fun x _ ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hr_diag_tendsto x)) ε hε
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      have h1 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ((hr_psd N).diag_nonneg x)] at h1
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun N ↦ {x | r N (x, x) < ε}) hopen hcov
    refine ⟨t.sup id, fun N hN x hx y hy ↦ ?_⟩
    obtain ⟨k, hk, hkx⟩ := Set.mem_iUnion₂.mp (ht hx)
    obtain ⟨l, hl, hly⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hrx : r N (x, x) < ε :=
      lt_of_le_of_lt (choleskyResidual_diag_antitone g q x ((Finset.le_sup (f := id) hk).trans hN))
        hkx
    have hry : r N (y, y) < ε :=
      lt_of_le_of_lt (choleskyResidual_diag_antitone g q y ((Finset.le_sup (f := id) hl).trans hN))
        hly
    have hsq : r N (x, y) ^ 2 < ε ^ 2 := by
      calc r N (x, y) ^ 2 ≤ r N (x, x) * r N (y, y) := (hr_psd N).sq_le_mul_diag x y
        _ < ε * ε := mul_lt_mul'' hrx hry ((hr_psd N).diag_nonneg x) ((hr_psd N).diag_nonneg y)
        _ = ε ^ 2 := (sq ε).symm
    rw [← choleskyResidual_eq_sub_sum g q N (x, y)]
    nlinarith [sq_abs (r N (x, y)), abs_nonneg (r N (x, y))]
  exact ⟨C_g, h, hCg_nn, hCg, fun k ↦ (choleskyResidual_continuous hg.1 q k).2,
    hsum_sq, hsum_bdd, hpt, hhasSum, hdini⟩

/-- Finite-rank heat-smoothed covariance kernel `g_{N, ε}(x, y) = ∑_{k < N} (P_ε h_k)(x) *
(P_ε h_k)(y)` satisfies `∑_{k < N} (P_ε h_k)(x)^2 ≤ C_g` and `|g_{N, ε}(x, y)| ≤ C_g`. -/
theorem abs_sum_heatSemigroupApply_modes_le
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {C_g : ℝ}
    (hcont : ∀ k, Continuous (h k))
    (hsum_sq : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hCg : 0 ≤ C_g) (N : ℕ) (ε : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ Finset.range N, (heatSemigroupApply ε (h k) x) ^ 2 ≤ C_g ∧
      |∑ k ∈ Finset.range N,
        heatSemigroupApply ε (h k) x * heatSemigroupApply ε (h k) y| ≤ C_g := by
  have hmode_sq : ∀ k z, (h k z) ^ 2 ≤ C_g := fun k z ↦ by
    calc (h k z) ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), (h j z) ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ (h j z) ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
      _ ≤ C_g := hsum_sq (k + 1) z
  have hmode_bdd : ∀ k, ∃ C, ∀ z, |h k z| ≤ C := fun k ↦ by
    refine ⟨√C_g, fun z ↦ ?_⟩
    have hsq : |h k z| ^ 2 ≤ (√C_g) ^ 2 := by rw [sq_abs, Real.sq_sqrt hCg]; exact hmode_sq k z
    nlinarith [abs_nonneg (h k z), Real.sqrt_nonneg C_g]
  have hsum_add : ∀ n z, ∑ k ∈ Finset.range n, heatSemigroupApply ε (fun w ↦ (h k w) ^ 2) z =
      heatSemigroupApply ε (fun w ↦ ∑ k ∈ Finset.range n, (h k w) ^ 2) z := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      symm
      simpa only [Finset.sum_range_succ] using heatSemigroupApply_add
        (Finset.measurable_sum _ fun k _ ↦ (hcont k).measurable.pow_const 2)
        ⟨C_g, fun w ↦ by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq n w⟩
        ((hcont n).measurable.pow_const 2)
        ⟨C_g, fun w ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hmode_sq n w⟩ ε z
  have hsum_le : ∀ z, ∑ k ∈ Finset.range N, (heatSemigroupApply ε (h k) z) ^ 2 ≤ C_g := by
    intro z
    have h1 : ∑ k ∈ Finset.range N, (heatSemigroupApply ε (h k) z) ^ 2 ≤
        ∑ k ∈ Finset.range N, heatSemigroupApply ε (fun w ↦ (h k w) ^ 2) z :=
      Finset.sum_le_sum fun k _ ↦ sq_heatSemigroupApply_le (hcont k).measurable (hmode_bdd k) ε z
    have h3 : heatSemigroupApply ε (fun w ↦ ∑ k ∈ Finset.range N, (h k w) ^ 2) z ≤
        heatSemigroupApply ε (fun _ ↦ C_g) z :=
      heatSemigroupApply_mono
        (Finset.measurable_sum _ fun k _ ↦ (hcont k).measurable.pow_const 2)
        ⟨C_g, fun w ↦ by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq N w⟩
        measurable_const ⟨C_g, fun _ ↦ (abs_of_nonneg hCg).le⟩ (hsum_sq N) ε z
    rw [heatSemigroupApply_const] at h3
    linarith [hsum_add N z]
  refine ⟨hsum_le x, ?_⟩
  set Sxy := ∑ k ∈ Finset.range N, heatSemigroupApply ε (h k) x * heatSemigroupApply ε (h k) y
  have hcs : |Sxy| ^ 2 ≤
      (∑ k ∈ Finset.range N, (heatSemigroupApply ε (h k) x) ^ 2) *
        (∑ k ∈ Finset.range N, (heatSemigroupApply ε (h k) y) ^ 2) := by
    rw [sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ heatSemigroupApply ε (h k) x) (fun k ↦ heatSemigroupApply ε (h k) y)
  have hsq : |Sxy| ^ 2 ≤ C_g ^ 2 := by
    refine hcs.trans ?_
    rw [sq]
    exact mul_le_mul (hsum_le x) (hsum_le y) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hCg
  nlinarith [abs_nonneg Sxy, hCg]

end CovarianceModes

end ProbabilityTheory
